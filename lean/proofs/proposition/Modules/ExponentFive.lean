import Target

open Finset MvPolynomial

namespace UniqueMultisetSums

def Valid {I G : Type*} [Fintype I] [AddCommGroup G] (g : I → G) : Prop :=
  ∀ k : I → ℕ, (∑ i, k i) = Fintype.card I → (∑ i, k i • g i) = ∑ i, g i →
    k = fun _ => 1

section SignedRelations

variable {I G : Type*} [Fintype I] [AddCommGroup G]

/-- An integral affine relation whose negative coefficients are at least minus one
would change the multiplicities of the original family. -/
theorem affine_relation_zero {g : I → G} (valid : Valid g) (d : I → ℤ)
    (hlower : ∀ i, -1 ≤ d i) (hlen : ∑ i, d i = 0) (hsum : ∑ i, d i • g i = 0) :
    d = 0 := by
  let k (i : I) := (d i+1).toNat
  have hk (i : I) : (k i : ℤ) = d i+1 := Int.toNat_of_nonneg (by linarith [hlower i])
  have hlen' : ∑ i, k i = Fintype.card I := by
    have hcast : ((∑ i, k i : ℕ) : ℤ) = Fintype.card I := by
      simp [Nat.cast_sum,hk,Finset.sum_add_distrib,hlen]
    exact_mod_cast hcast
  have hsum' : ∑ i, k i • g i = ∑ i, g i := by
    simp_rw [← natCast_zsmul,hk,add_smul,one_smul]
    rw [Finset.sum_add_distrib,hsum,zero_add]
  funext i
  have h := hk i
  rw [show k i = 1 from congrFun (valid k hlen' hsum') i] at h
  change d i = 0
  omega

/-- For differences from an anchor, a signed unit relation can always be
oriented to give a valid multiplicity perturbation. -/
theorem signed_relation_zero {n : ℕ} {g : Fin (n+1) → G} (valid : Valid g)
    (c : Fin n → ℤ) (hmin : ∀ i, -1 ≤ c i) (hmax : ∀ i, c i ≤ 1)
    (hc : ∑ i, c i • (g i.succ - g 0) = 0) : c = 0 := by
  have chosen (e : Fin n → ℤ) (he : ∀ i, -1 ≤ e i)
      (hlen : ∑ i, e i ≤ 0) (hsum : ∑ i, e i • (g i.succ - g 0) = 0) : e = 0 := by
    let d : Fin (n+1) → ℤ := Fin.cons (-(∑ i, e i)) e
    have hd (i : Fin (n+1)) : -1 ≤ d i := by
      refine Fin.cases ?_ (fun j => he j) i
      change -1 ≤ -(∑ i, e i)
      omega
    have hl : ∑ i, d i = 0 := by simp [d,Fin.sum_univ_succ]
    have hs : ∑ i, d i • g i = 0 := by
      rw [Fin.sum_univ_succ]
      change (-(∑ i, e i)) • g 0 + (∑ i, e i • g i.succ) = 0
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul] at hsum
      rw [neg_smul,neg_add_eq_sub]
      exact hsum
    funext i
    exact congrFun (affine_relation_zero valid d hd hl hs) i.succ
  by_cases h : ∑ i, c i ≤ 0
  · exact chosen c hmin h hc
  · have he : (fun i => -c i) = 0 := by
      apply chosen
      · intro i
        linarith [hmax i]
      · rw [Finset.sum_neg_distrib]
        omega
      · simp_rw [neg_smul,Finset.sum_neg_distrib,hc,neg_zero]
    funext i
    exact neg_eq_zero.mp (congrFun he i)

end SignedRelations

theorem valid_reindex {I J G : Type*} [Fintype I] [Fintype J] [AddCommGroup G]
    {g : I → G} (valid : Valid g) (e : J ≃ I) : Valid (g ∘ e) := by
  intro k hlen hsum
  let w : I → ℕ := k ∘ e.symm
  have hlen' : ∑ i, w i = Fintype.card I := by
    rw [← e.sum_comp w, ← Fintype.card_congr e]
    simpa [w] using hlen
  have hsum' : ∑ i, w i • g i = ∑ i, g i := by
    rw [← e.sum_comp (fun i => w i • g i), ← e.sum_comp g]
    simpa [w,Function.comp_def] using hsum
  funext j
  simpa [w] using congrFun (valid w hlen' hsum') (e j)

section CanonicalLift

variable {I G : Type*} [Fintype I] [Nonempty I] [AddCommGroup G]

/-- In any finite characteristic, a sufficiently short canonical lift of
the all-ones vector plus an affine relation would give a rival multiset. -/
theorem canonical_lift_long {p : ℕ} [NeZero p] [Module (ZMod p) G]
    {g : I → G} (valid : Valid g) {c : I → ZMod p} (hne : c ≠ 0)
    (hc : ∑ i, c i = 0) (hg : ∑ i, c i • g i = 0) :
    Fintype.card I < ∑ i, (1+c i).val := by
  classical
  by_contra! hsize
  let m (i : I) := (1+c i).val
  let j : I := Classical.choice inferInstance
  let deficit : ℕ := Fintype.card I - ∑ i, m i
  let k (i : I) := m i + if i = j then deficit else 0
  have hm (i : I) : (m i : ZMod p) = 1+c i := ZMod.natCast_zmod_val _
  have hdeficit : (deficit : ZMod p) = 0 := by
    unfold deficit
    rw [Nat.cast_sub hsize, Nat.cast_sum]
    change (Fintype.card I : ZMod p) - (∑ i, (m i : ZMod p)) = 0
    simp_rw [hm]
    rw [Finset.sum_add_distrib,hc]
    simp
  have hlen : ∑ i, k i = Fintype.card I := by
    simp only [k,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact Nat.add_sub_of_le hsize
  have hcoeff (i : I) : (k i : ZMod p) = 1+c i := by
    by_cases h : i = j <;> simp [k,h,hdeficit,hm]
  have hsum : ∑ i, k i • g i = ∑ i, g i := by
    simp_rw [← Nat.cast_smul_eq_nsmul (R := ZMod p), hcoeff, add_smul, one_smul]
    rw [Finset.sum_add_distrib,hg,add_zero]
  apply hne
  funext i
  have hi := hcoeff i
  rw [show k i = 1 from congrFun (valid k hlen hsum) i] at hi
  have hi' : (1 : ZMod p) + 0 = 1 + c i := by simpa using hi
  exact (add_left_cancel hi').symm

theorem canonical_lift_gap {p : ℕ} [NeZero p] [Module (ZMod p) G]
    {g : I → G} (valid : Valid g) {c : I → ZMod p} (hne : c ≠ 0)
    (hc : ∑ i, c i = 0) (hg : ∑ i, c i • g i = 0) :
    Fintype.card I + p ≤ ∑ i, (1+c i).val := by
  let m := ∑ i, (1+c i).val
  have hlt : Fintype.card I < m := canonical_lift_long valid hne hc hg
  have he : (m : ZMod p) = (Fintype.card I : ZMod p) := by
    unfold m
    rw [Nat.cast_sum]
    simp_rw [ZMod.natCast_zmod_val]
    rw [Finset.sum_add_distrib,hc]
    simp
  have hz : ((m-Fintype.card I : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub hlt.le,he,sub_self]
  have hd := (ZMod.natCast_eq_zero_iff _ p).mp hz
  have hh := Nat.le_of_dvd (show 0 < m-Fintype.card I by omega) hd
  omega

end CanonicalLift

abbrev FivePlane := ZMod 5 × ZMod 5

def fivePlaneLabels (a b : FivePlane) : Fin 5 → FivePlane :=
  ![(0,0),(1,0),(0,1),a,b]

def fivePlaneRelation (a b : FivePlane) (s t : ZMod 5) : Fin 5 → ZMod 5 :=
  ![-(s+t)+s*(a.1+a.2)+t*(b.1+b.2), -(s*a.1+t*b.1), -(s*a.2+t*b.2),s,t]

theorem fivePlaneRelation_sum (a b : FivePlane) (s t : ZMod 5) :
    ∑ i, fivePlaneRelation a b s t i = 0 := by
  simp [fivePlaneRelation, Fin.sum_univ_succ]
  ring

theorem fivePlaneRelation_weighted (a b : FivePlane) (s t : ZMod 5) :
    ∑ i, fivePlaneRelation a b s t i • fivePlaneLabels a b i = 0 := by
  ext <;> simp [fivePlaneRelation, fivePlaneLabels, Fin.sum_univ_succ, smul_eq_mul]

def fivePlaneLiftSum (a b : FivePlane) (s t : ZMod 5) : ℕ :=
  (1+(-(s+t)+s*(a.1+a.2)+t*(b.1+b.2))).val +
    (1-(s*a.1+t*b.1)).val + (1-(s*a.2+t*b.2)).val + (1+s).val + (1+t).val

theorem fivePlaneLiftSum_eq (a b : FivePlane) (s t : ZMod 5) :
    (∑ i, (1+fivePlaneRelation a b s t i).val) = fivePlaneLiftSum a b s t := by
  simp [fivePlaneLiftSum, fivePlaneRelation, Fin.sum_univ_succ, sub_eq_add_neg]
  omega

theorem fivePlaneLiftSum_small :
    ∀ a b : FivePlane, ∃ s t : ZMod 5, (s ≠ 0 ∨ t ≠ 0) ∧ fivePlaneLiftSum a b s t ≤ 5 := by
  decide +kernel

theorem fivePlaneLabels_invalid (a b : FivePlane) : ¬Valid (fivePlaneLabels a b) := by
  intro valid
  have _prime : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨s,t,hne,hsmall⟩ := fivePlaneLiftSum_small a b
  have hnonzero : fivePlaneRelation a b s t ≠ 0 := by
    intro he
    have hs : s = 0 := congrFun he 3
    have ht : t = 0 := congrFun he 4
    exact hne.elim (fun h => h hs) (fun h => h ht)
  have h := canonical_lift_long valid hnonzero (fivePlaneRelation_sum a b s t)
    (fivePlaneRelation_weighted a b s t)
  rw [fivePlaneLiftSum_eq,Fintype.card_fin] at h
  omega

theorem valid_comp_addHom {I G H : Type*} [Fintype I] [AddCommGroup G] [AddCommGroup H]
    {g : I → G} (f : G →+ H) (h : Valid (f ∘ g)) : Valid g := by
  intro k hk hs
  apply h k hk
  have he := congrArg f hs
  simpa only [Function.comp_apply,map_sum,map_nsmul] using he

theorem valid_translate {I G : Type*} [Fintype I] [AddCommGroup G]
    {g : I → G} (h : Valid g) (t : G) : Valid (fun i => g i + t) := by
  intro k hlen hs
  apply h k hlen
  simp only [nsmul_add,Finset.sum_add_distrib] at hs
  rw [← Finset.sum_smul,hlen,Finset.sum_const,Finset.card_univ] at hs
  exact add_right_cancel hs

theorem fivePlane_affine_triple {g : Fin 5 → FivePlane} (valid : Valid g) :
    ∃ i j : Fin 5, LinearIndependent (ZMod 5) ![g i - g 0, g j - g 0] := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let d : Fin 5 → FivePlane := fun i => g i - g 0
  have hinj : Function.Injective g := by
    intro a b hab
    by_contra! hne
    let c (i : Fin 5) : ℤ := (if i = a then 1 else 0) - (if i = b then 1 else 0)
    have hb (i : Fin 5) : -1 ≤ c i := by unfold c; split_ifs <;> omega
    have hc : ∑ i, c i = 0 := by simp [c,Finset.sum_sub_distrib]
    have hs : ∑ i, c i • g i = 0 := by
      simp [c,sub_smul,ite_smul,Finset.sum_sub_distrib,hab]
    have he := congrFun (affine_relation_zero valid c hb hc hs) a
    have : c a = 0 := he
    simp [c,hne] at this
  have hne : d 1 ≠ 0 := fun h => (by decide : (1 : Fin 5) ≠ 0) (hinj (sub_eq_zero.mp h))
  by_cases he : ∀ j, d j ∈ Submodule.span (ZMod 5) {d 1}
  · have h (j : Fin 5) : ∃ a : ZMod 5, a • d 1 = d j :=
      Submodule.mem_span_singleton.mp (he j)
    choose f hrel using h
    have hf : Function.Injective f := by
      intro i j hij
      apply hinj
      exact sub_left_inj.mp ((hrel i).symm.trans ((congrArg (fun a : ZMod 5 => a • d 1) hij).trans (hrel j)))
    have hsurj := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simp⟩
    obtain ⟨i,hi⟩ := hsurj.surjective 2
    obtain ⟨j,hj⟩ := hsurj.surjective 3
    have hsum_group : d i + d j = 0 := by
      rw [← hrel i,← hrel j,hi,hj,← add_smul]
      have h23 : (2+3 : ZMod 5) = 0 := by decide
      rw [h23,zero_smul]
    have hi0 : i ≠ 0 := by
      intro hh
      subst i
      have hh0 := hrel 0
      rw [hi] at hh0
      have hh : (2 : ZMod 5) • d 1 ≠ 0 := smul_ne_zero (by decide) hne
      exact hh (by simpa [d] using hh0)
    have hj0 : j ≠ 0 := by
      intro hh
      subst j
      have hh0 := hrel 0
      rw [hj] at hh0
      have hh : (3 : ZMod 5) • d 1 ≠ 0 := smul_ne_zero (by decide) hne
      exact hh (by simpa [d] using hh0)
    have hij : i ≠ j := by
      intro hh
      exact (by decide : (2 : ZMod 5) ≠ 3) (hi.symm.trans (hh ▸ hj))
    let c (r : Fin 5) : ℤ := (if r = 0 then 2 else 0) -
      (if r = i then 1 else 0) - (if r = j then 1 else 0)
    have hmin (r : Fin 5) : -1 ≤ c r := by
      unfold c
      by_cases hi' : r = i <;> by_cases hj' : r = j
      · exact (hij (hi'.symm.trans hj')).elim
      all_goals split_ifs <;> omega
    have hcs : ∑ r, c r = 0 := by simp [c,Finset.sum_sub_distrib]
    have hcg : ∑ r, c r • g r = 0 := by
      simp only [c,sub_smul,ite_smul,zero_smul,one_smul,Finset.sum_sub_distrib,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      change (2 : ℤ) • g 0 - g i - g j = 0
      calc
        (2 : ℤ) • g 0 - g i - g j = -(d i+d j) := by dsimp [d]; abel
        _ = 0 := by rw [hsum_group,neg_zero]

    have hh : c 0 = 0 := congrFun (affine_relation_zero valid c hmin hcs hcg) 0
    simp [c,hi0.symm,hj0.symm] at hh
  · push Not at he
    obtain ⟨j,hj⟩ := he
    refine ⟨j,1,linearIndependent_fin2.mpr ⟨hne,?_⟩⟩
    exact fun a he => hj (Submodule.mem_span_singleton.mpr ⟨a,he⟩)


theorem five_plane_no_valid_family (g : Fin 5 → FivePlane) : ¬ Valid g := by
  classical
  intro valid
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨i,j,hli⟩ := fivePlane_affine_triple valid
  have hvec0 : g i - g 0 ≠ 0 := hli.ne_zero (0 : Fin 2)
  have hvec1 : g j - g 0 ≠ 0 := hli.ne_zero (1 : Fin 2)
  have hi : i ≠ 0 := by
    intro h
    exact hvec0 (by simp [h])
  have hj : j ≠ 0 := by
    intro h
    exact hvec1 (by simp [h])
  have hij : i ≠ j := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (hli.injective (by simp [h]))
  let E := Equiv.swap 1 i
  let e : Fin 5 ≃ Fin 5 := (Equiv.swap 2 (E.symm j)).trans E
  have hE : E 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
  have hE1 : E 1 = i := Equiv.swap_apply_left _ _
  have hpos0 : (0 : Fin 5) ≠ E.symm j := by
    intro h
    have h' := E.eq_symm_apply.mp h
    exact hj (h'.symm.trans hE)
  have hpos1 : (1 : Fin 5) ≠ E.symm j := by
    intro h
    exact hij (hE1.symm.trans (E.eq_symm_apply.mp h))
  have h0 : e 0 = 0 := by
    change E ((Equiv.swap 2 (E.symm j)) 0) = 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hpos0,hE]
  have h1 : e 1 = i := by
    change E ((Equiv.swap 2 (E.symm j)) 1) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hpos1,hE1]
  have h2 : e 2 = j := by
    change E ((Equiv.swap 2 (E.symm j)) 2) = j
    rw [Equiv.swap_apply_left,E.apply_symm_apply]
  let v : Fin 2 → FivePlane := ![g i-g 0,g j-g 0]
  let L := Fintype.linearCombination (ZMod 5) v
  have hL : Function.Bijective L :=
    (Fintype.bijective_iff_injective_and_card L).mpr
      ⟨hli.fintypeLinearCombination_injective, by simp [Fintype.card_prod]⟩
  let E' := LinearEquiv.ofBijective L hL
  let f (t : Fin 5) : FivePlane :=
    (E'.symm (g (e t)-g 0) 0, E'.symm (g (e t)-g 0) 1)
  have hf : Valid f := by
    let q : (Fin 2 → ZMod 5) ≃+ FivePlane :=
      { toFun := fun x => (x 0,x 1)
        invFun := fun x => ![x.1,x.2]
        left_inv := by intro x; funext i; fin_cases i <;> rfl
        right_inv := by intro x; rfl
        map_add' := by intro x y; rfl }
    let F := E'.symm.toAddEquiv.trans q
    have ht := valid_translate (valid_reindex valid e) (-g 0)
    apply valid_comp_addHom F.symm.toAddMonoidHom
    convert ht using 1
    funext t
    change F.symm (F (g (e t)-g 0)) = g (e t) + -g 0
    rw [AddEquiv.symm_apply_apply,sub_eq_add_neg]
  have hf0 : f 0 = (0,0) := by simp [f,h0]
  have hL0 : L ![1,0] = g i-g 0 := by
    simp [L,Fintype.linearCombination_apply,Fin.sum_univ_succ,v]
  have hL1 : L ![0,1] = g j-g 0 := by
    simp [L,Fintype.linearCombination_apply,Fin.sum_univ_succ,v]
  have hf1 : f 1 = (1,0) := by
    have hh : g i-g 0 = E' ![1,0] := hL0.symm
    simp only [f,h1,hh,LinearEquiv.symm_apply_apply]
    rfl
  have hf2 : f 2 = (0,1) := by
    have hh : g j-g 0 = E' ![0,1] := hL1.symm
    simp only [f,h2,hh,LinearEquiv.symm_apply_apply]
    rfl
  have hF : f = fivePlaneLabels (f 3) (f 4) := by
    funext j
    fin_cases j
    · exact hf0
    · exact hf1
    · exact hf2
    · rfl
    · rfl
  rw [hF] at hf
  exact fivePlaneLabels_invalid _ _ hf

theorem valid_subfamily {I J G : Type*} [Fintype I] [Fintype J] [AddCommGroup G]
    {g : I → G} (h : Valid g) (e : J ↪ I) : Valid (g ∘ e) := by
  classical
  intro k hlen hsum
  let S := (univ : Finset J).map e
  have hmem (j : J) : e j ∈ S := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  let w (i : I) : ℕ := if hi : i ∈ S then
    k (Classical.choose (Finset.mem_map.mp hi)) else 1
  have hw (j : J) : w (e j) = k j := by
    rw [show w (e j) = k (Classical.choose (Finset.mem_map.mp (hmem j))) by
      simp only [w,dite_eq_left (hmem j)]]
    congr 1
    exact e.injective (Classical.choose_spec (Finset.mem_map.mp (hmem j))).2
  have hsize : S.card = Fintype.card J := by simp [S]
  have hS : S ⊆ (univ : Finset I) := Finset.subset_univ S
  have hoff : ∀ i ∈ univ \ S, w i = 1 := by
    intro i hi
    exact dite_eq_right (Finset.mem_sdiff.mp hi).2
  have hlen' : ∑ i, w i = Fintype.card I := by
    rw [← Finset.sum_sdiff (f := w) hS]
    rw [Finset.sum_congr rfl hoff]
    have hmap : (∑ i ∈ S, w i) = ∑ j, k j := by
      simp only [S, Finset.sum_map,hw]
    rw [hmap,hlen,Finset.sum_const,Finset.card_sdiff_of_subset hS,Finset.card_univ,hsize]
    have hh : Fintype.card J ≤ Fintype.card I := Fintype.card_le_of_injective e e.injective
    simp
    omega
  have hsum' : ∑ i, w i • g i = ∑ i, g i := by
    rw [← Finset.sum_sdiff (f := fun i => w i • g i) hS,
      ← Finset.sum_sdiff (f := g) hS]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [hoff i hi,one_nsmul]
    · simp only [S, Finset.sum_map, hw]
      exact hsum
  funext j
  simpa only [hw] using congrFun (h w hlen' hsum') (e j)

theorem no_five_labels_in_affine_five_plane {I G : Type*} [Fintype I] [AddCommGroup G]
    {g : I → G} (h : Valid g) (e : Fin 5 ↪ I) (f : FivePlane →+ G) (t : G)
    (coordinates : Fin 5 → FivePlane) (rep : ∀ j, g (e j) = f (coordinates j)+t) : False := by
  have ht := valid_translate (valid_subfamily h e) (-t)
  have hm : (fun j : Fin 5 => (g ∘ e) j + -t) = f ∘ coordinates := by
    funext j
    change g (e j) + -t = f (coordinates j)
    rw [rep,add_neg_cancel_right]
  rw [hm] at ht
  exact five_plane_no_valid_family _ (valid_comp_addHom f ht)

section ThreeIndependentDifferences

variable {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]

theorem valid_injective {I G : Type*} [Fintype I] [AddCommGroup G]
    {g : I → G} (valid : Valid g) : Function.Injective g := by
  classical
  intro a b he
  by_contra! hne
  let c (i : I) : ℤ := (if i = a then 1 else 0) - (if i = b then 1 else 0)
  have hm (i : I) : -1 ≤ c i := by unfold c; split_ifs <;> omega
  have hc : ∑ i, c i = 0 := by simp [c,Finset.sum_sub_distrib]
  have hs : ∑ i, c i • g i = 0 := by
    simp [c,sub_smul,ite_smul,Finset.sum_sub_distrib,he]
  have hz : c a = 0 := congrFun (affine_relation_zero valid c hm hc hs) a
  simp [c,hne] at hz

private theorem selectFive {I : Type*} [Fintype I] (hI : 5 ≤ Fintype.card I) :
    Nonempty (Fin 5 ↪ I) := by
  exact Function.Embedding.nonempty_of_card_le (by simpa using hI)

theorem valid_differences_span_rank_three {I : Type*} [Fintype I] [Nonempty I]
    {g : I → V} (valid : Valid g) (hI : 5 ≤ Fintype.card I) (anchor : I) :
    ∃ i j k : I, LinearIndependent (ZMod 5)
      ![g i-g anchor,g j-g anchor,g k-g anchor] := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let d (i : I) := g i-g anchor
  have escape (f : FivePlane →ₗ[ZMod 5] V)
      (rep : ∀ i, ∃ a, f a = d i) : False := by
    obtain ⟨emb⟩ := selectFive hI
    choose coor hcoor using rep
    exact no_five_labels_in_affine_five_plane valid emb f.toAddMonoidHom (g anchor)
      (coor ∘ emb) (fun j => by change g (emb j) = f (coor (emb j)) + g anchor; rw [hcoor]; exact (sub_add_cancel _ _).symm)
  obtain ⟨i,hi⟩ : ∃ (i : I), d i ≠ 0 := by
    by_contra! allZero
    let zero : FivePlane →ₗ[ZMod 5] V := 0
    exact escape zero (fun i => ⟨0,(allZero i).symm⟩)
  let spanOne : FivePlane →ₗ[ZMod 5] V :=
    { toFun := fun p => p.1 • d i
      map_add' := by intro a b; exact add_smul _ _ _
      map_smul' := by intro a b; simp [smul_smul] }
  obtain ⟨j,hj⟩ : ∃ j, d j ∉ Submodule.span (ZMod 5) {d i} := by
    by_contra! hiAll
    apply escape spanOne
    intro x
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hiAll x)
    exact ⟨(a,0),ha⟩
  have hpair : LinearIndependent (ZMod 5) ![d j,d i] := by
    refine linearIndependent_fin2.mpr ⟨hi,?_⟩
    exact fun a ha => hj (Submodule.mem_span_singleton.mpr ⟨a,ha⟩)
  let spanTwo : FivePlane →ₗ[ZMod 5] V :=
    { toFun := fun p => p.1 • d j + p.2 • d i
      map_add' := by intro a b; change (a.1+b.1) • d j + (a.2+b.2) • d i = _; simp only [add_smul]; abel
      map_smul' := by intro a b; change (a*b.1) • d j + (a*b.2) • d i = _; simp [smul_smul,smul_add] }
  obtain ⟨k,hk⟩ : ∃ k, d k ∉ Submodule.span (ZMod 5) (Set.range ![d j,d i]) := by
    by_contra! allInside
    apply escape spanTwo
    intro x
    have hmem := allInside x
    rw [← Fintype.range_linearCombination] at hmem
    obtain ⟨c,hc⟩ := hmem
    refine ⟨(c 0,c 1),?_⟩
    change c 0 • d j + c 1 • d i = d x
    simpa [Fintype.linearCombination_apply, Fin.sum_univ_succ] using hc
  exact ⟨k,j,i,hpair.finCons hk⟩


end ThreeIndependentDifferences

abbrev TernaryFiveSpace := Fin 3 → ZMod 5

/-- Send one index to its chosen position, keeping the earlier positions fixed. -/
private theorem place_label {I : Type*} [DecidableEq I] (e : I ≃ I) (x y : I) :
    ∃ e' : I ≃ I, e' x = y ∧ ∀ z, z ≠ x → e z ≠ y → e' z = e z := by
  refine ⟨(Equiv.swap x (e.symm y)).trans e,?_,?_⟩
  · simp
  · intro z h hz
    have h' : z ≠ e.symm y := fun h => hz ((e.eq_symm_apply).mp h)
    simp [Equiv.swap_apply_of_ne_of_ne h h']

theorem five_space_normalized {g : Fin 7 → TernaryFiveSpace} (valid : Valid g) :
    ∃ f : Fin 7 → TernaryFiveSpace, Valid f ∧
      f 0 = 0 ∧ f 1 = ![1,0,0] ∧ f 2 = ![0,1,0] ∧ f 3 = ![0,0,1] := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨i,j,k,hi⟩ := valid_differences_span_rank_three valid (by simp) 0
  let v : Fin 3 → TernaryFiveSpace := ![g i-g 0,g j-g 0,g k-g 0]
  have hv : LinearIndependent (ZMod 5) v := hi
  have hi0 : i ≠ 0 := by
    intro h
    exact (hv.ne_zero 0) (by simp [v,h])
  have hj0 : j ≠ 0 := by
    intro h
    exact (hv.ne_zero 1) (by simp [v,h])
  have hk0 : k ≠ 0 := by
    intro h
    exact (hv.ne_zero 2) (by simp [v,h])
  have hij : i ≠ j := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (hv.injective (by simp [v,h]))
  have hik : i ≠ k := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 2) (hv.injective (by simp [v,h]))
  have hjk : j ≠ k := by
    intro h
    exact (by decide : (1 : Fin 3) ≠ 2) (hv.injective (by simp [v,h]))
  obtain ⟨e1,h1,hf1⟩ := place_label (Equiv.refl (Fin 7)) 1 i
  have h10 : e1 0 = 0 := hf1 0 (by decide) hi0.symm
  obtain ⟨e2,h2,hf2⟩ := place_label e1 2 j
  have h20 : e2 0 = 0 := (hf2 0 (by decide) (by rw [h10]; exact hj0.symm)).trans h10
  have h21 : e2 1 = i := (hf2 1 (by decide) (by rw [h1]; exact hij)).trans h1
  obtain ⟨e,h3,hf3⟩ := place_label e2 3 k
  have h0 : e 0 = 0 := (hf3 0 (by decide) (by rw [h20]; exact hk0.symm)).trans h20
  have h1' : e 1 = i := (hf3 1 (by decide) (by rw [h21]; exact hik)).trans h21
  have h2' : e 2 = j := (hf3 2 (by decide) (by rw [h2]; exact hjk)).trans h2
  let L := Fintype.linearCombination (ZMod 5) v
  have hL : Function.Bijective L :=
    (Fintype.bijective_iff_injective_and_card L).mpr
      ⟨hv.fintypeLinearCombination_injective,rfl⟩
  let E := LinearEquiv.ofBijective L hL
  let f (t : Fin 7) : TernaryFiveSpace := E.symm (g (e t)-g 0)
  have hf : Valid f := by
    have ht := valid_translate (valid_reindex valid e) (-g 0)
    apply valid_comp_addHom E.toAddEquiv.toAddMonoidHom
    convert ht using 1
    funext t
    change E (E.symm (g (e t)-g 0)) = g (e t) + -g 0
    rw [LinearEquiv.apply_symm_apply,sub_eq_add_neg]
  refine ⟨f,hf,by simp [f,h0],?_,?_,?_⟩
  · have he : E ![1,0,0] = g i-g 0 := by
      simp [E,L,v,Fintype.linearCombination_apply,Fin.sum_univ_succ]
    simp only [f,h1',← he,LinearEquiv.symm_apply_apply]
  · have he : E ![0,1,0] = g j-g 0 := by
      simp [E,L,v,Fintype.linearCombination_apply,Fin.sum_univ_succ]
    simp only [f,h2',← he,LinearEquiv.symm_apply_apply]
  · have he : E ![0,0,1] = g k-g 0 := by
      simp [E,L,v,Fintype.linearCombination_apply,Fin.sum_univ_succ]
    simp only [f,h3,← he,LinearEquiv.symm_apply_apply]

abbrev FiveSpace := Fin 3 → ZMod 5

def fiveSpaceLabels (a b : FiveSpace) : Fin 6 → FiveSpace :=
  ![0,![1,0,0],![0,1,0],![0,0,1],a,b]

def fiveSpaceRelation (a b : FiveSpace) (s t : ZMod 5) : Fin 6 → ZMod 5 :=
  let v := fun i => s * a i + t * b i
  ![v 0 + v 1 + v 2 - (s+t), -v 0, -v 1, -v 2, s, t]

def fiveSpacePairAllowed (a b : FiveSpace) : Prop :=
  ∀ s t : ZMod 5, (s ≠ 0 ∨ t ≠ 0) →
    6 < ∑ i, (1+fiveSpaceRelation a b s t i).val

theorem fiveSpaceRelation_sum (a b : FiveSpace) (s t : ZMod 5) :
    ∑ i, fiveSpaceRelation a b s t i = 0 := by
  simp [fiveSpaceRelation, Fin.sum_univ_succ]
  ring

theorem fiveSpaceRelation_weighted (a b : FiveSpace) (s t : ZMod 5) :
    ∑ i, fiveSpaceRelation a b s t i • fiveSpaceLabels a b i = 0 := by
  funext j
  fin_cases j <;> simp [fiveSpaceRelation, fiveSpaceLabels, Fin.sum_univ_succ, smul_eq_mul]

theorem fiveSpacePairAllowed_of_valid (a b : FiveSpace) (valid : Valid (fiveSpaceLabels a b)) :
    fiveSpacePairAllowed a b := by
  intro s t h
  have hne : fiveSpaceRelation a b s t ≠ 0 := by
    intro he
    have hs : s = 0 := congrFun he 4
    have ht : t = 0 := congrFun he 5
    exact h.elim (fun h' => h' hs) (fun h' => h' ht)
  have h := canonical_lift_long valid hne (fiveSpaceRelation_sum a b s t)
    (fiveSpaceRelation_weighted a b s t)
  simpa only [Fintype.card_fin] using h

/-- The canonical lift weight, expanded for the finite check. -/
def fiveSpaceLiftSum (a b : FiveSpace) (s t : ZMod 5) : ℕ :=
  let vx := s*a 0 + t*b 0
  let vy := s*a 1 + t*b 1
  let vz := s*a 2 + t*b 2
  (1+(vx+vy+vz-(s+t))).val + (1-vx).val + (1-vy).val + (1-vz).val +
    (1+s).val + (1+t).val

theorem fiveSpaceLiftSum_eq (a b : FiveSpace) (s t : ZMod 5) :
    (∑ i, (1+fiveSpaceRelation a b s t i).val) = fiveSpaceLiftSum a b s t := by
  simp [fiveSpaceLiftSum,fiveSpaceRelation,Fin.sum_univ_succ,sub_eq_add_neg]
  omega

def fiveSpacePairAllowedBool (a b : FiveSpace) : Bool :=
  (List.finRange 5).all fun x => (List.finRange 5).all fun y =>
    let s : ZMod 5 := x
    let t : ZMod 5 := y
    if s = 0 ∧ t = 0 then true else
      decide (6 < fiveSpaceLiftSum a b s t)

theorem fiveSpacePairAllowedBool_of_valid (a b : FiveSpace) (valid : Valid (fiveSpaceLabels a b)) :
    fiveSpacePairAllowedBool a b = true := by
  unfold fiveSpacePairAllowedBool
  rw [List.all_eq_true]
  intro x _
  rw [List.all_eq_true]
  intro y _
  let s : ZMod 5 := x
  let t : ZMod 5 := y
  change (if s = 0 ∧ t = 0 then true else decide (6 < fiveSpaceLiftSum a b s t)) = true
  by_cases h : s = 0 ∧ t = 0
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,decide_eq_true_eq,← fiveSpaceLiftSum_eq]
    exact fiveSpacePairAllowed_of_valid a b valid s t (not_and_or.mp h)

def fiveSpacePoint (n : Fin 125) : FiveSpace :=
  ![((n.val % 5 : ℕ) : ZMod 5), ((n.val / 5 % 5 : ℕ) : ZMod 5), ((n.val / 25 : ℕ) : ZMod 5)]

/-- An upper bound on the compatibility graph of pairs extending the fixed basis. -/
def fiveSpaceEdges : List (Fin 125 × Fin 125) :=
  [
    (7,55), (7,66), (7,82), (7,85), (8,58), (8,65), (8,80), (8,86),
    (11,51), (11,58), (11,77), (11,86), (13,53), (13,55), (13,76), (13,85),
    (16,53), (16,66), (16,76), (16,82), (17,51), (17,65), (17,77), (17,80),
    (27,35), (27,42), (27,65), (27,86), (28,38), (28,40), (28,66), (28,85),
    (35,27), (35,38), (35,53), (35,82), (38,28), (38,35), (38,51), (38,80),
    (40,28), (40,42), (40,58), (40,77), (42,27), (42,40), (42,55), (42,76),
    (51,11), (51,17), (51,38), (51,66), (53,13), (53,16), (53,35), (53,65),
    (55,7), (55,13), (55,42), (55,58), (58,8), (58,11), (58,40), (58,55),
    (65,8), (65,17), (65,27), (65,53), (66,7), (66,16), (66,28), (66,51),
    (76,13), (76,16), (76,42), (76,86), (77,11), (77,17), (77,40), (77,85),
    (80,8), (80,17), (80,38), (80,82), (82,7), (82,16), (82,35), (82,80),
    (85,7), (85,13), (85,28), (85,77), (86,8), (86,11), (86,27), (86,76)]

def fiveSpaceRowCheck (x : Fin 125) : Bool :=
  (List.finRange 125).all fun y =>
    !fiveSpacePairAllowedBool (fiveSpacePoint x) (fiveSpacePoint y) ||
      fiveSpaceEdges.contains (x,y)

def fiveSpaceRowIndex (block : Fin 25) (offset : Fin 5) : Fin 125 :=
  ⟨block.val * 5 + offset.val, by omega⟩

private def rowBlockCheck (block : Fin 25) : Bool :=
  (List.finRange 5).all fun offset => fiveSpaceRowCheck (fiveSpaceRowIndex block offset)

private theorem rowBlock0 : rowBlockCheck 0 = true := by
  decide +kernel

private theorem rowBlock1 : rowBlockCheck 1 = true := by
  decide +kernel

private theorem rowBlock2 : rowBlockCheck 2 = true := by
  decide +kernel

private theorem rowBlock3 : rowBlockCheck 3 = true := by
  decide +kernel

private theorem rowBlock4 : rowBlockCheck 4 = true := by
  decide +kernel

private theorem rowBlock5 : rowBlockCheck 5 = true := by
  decide +kernel

private theorem rowBlock6 : rowBlockCheck 6 = true := by
  decide +kernel

private theorem rowBlock7 : rowBlockCheck 7 = true := by
  decide +kernel

private theorem rowBlock8 : rowBlockCheck 8 = true := by
  decide +kernel

private theorem rowBlock9 : rowBlockCheck 9 = true := by
  decide +kernel

private theorem rowBlock10 : rowBlockCheck 10 = true := by
  decide +kernel

private theorem rowBlock11 : rowBlockCheck 11 = true := by
  decide +kernel

private theorem rowBlock12 : rowBlockCheck 12 = true := by
  decide +kernel

private theorem rowBlock13 : rowBlockCheck 13 = true := by
  decide +kernel

private theorem rowBlock14 : rowBlockCheck 14 = true := by
  decide +kernel

private theorem rowBlock15 : rowBlockCheck 15 = true := by
  decide +kernel

private theorem rowBlock16 : rowBlockCheck 16 = true := by
  decide +kernel

private theorem rowBlock17 : rowBlockCheck 17 = true := by
  decide +kernel

private theorem rowBlock18 : rowBlockCheck 18 = true := by
  decide +kernel

private theorem rowBlock19 : rowBlockCheck 19 = true := by
  decide +kernel

private theorem rowBlock20 : rowBlockCheck 20 = true := by
  decide +kernel

private theorem rowBlock21 : rowBlockCheck 21 = true := by
  decide +kernel

private theorem rowBlock22 : rowBlockCheck 22 = true := by
  decide +kernel

private theorem rowBlock23 : rowBlockCheck 23 = true := by
  decide +kernel

private theorem rowBlock24 : rowBlockCheck 24 = true := by
  decide +kernel

private theorem rowBlockCheck_true (block : Fin 25) : rowBlockCheck block = true := by
  fin_cases block
  · exact rowBlock0
  · exact rowBlock1
  · exact rowBlock2
  · exact rowBlock3
  · exact rowBlock4
  · exact rowBlock5
  · exact rowBlock6
  · exact rowBlock7
  · exact rowBlock8
  · exact rowBlock9
  · exact rowBlock10
  · exact rowBlock11
  · exact rowBlock12
  · exact rowBlock13
  · exact rowBlock14
  · exact rowBlock15
  · exact rowBlock16
  · exact rowBlock17
  · exact rowBlock18
  · exact rowBlock19
  · exact rowBlock20
  · exact rowBlock21
  · exact rowBlock22
  · exact rowBlock23
  · exact rowBlock24

theorem fiveSpaceRowCheck_true (x : Fin 125) : fiveSpaceRowCheck x = true := by
  let b : Fin 25 := ⟨x.val / 5, by omega⟩
  let r : Fin 5 := ⟨x.val % 5, Nat.mod_lt _ (by decide)⟩
  have h := List.all_eq_true.mp (rowBlockCheck_true b) r (List.mem_finRange _)
  have hx : fiveSpaceRowIndex b r = x := by
    apply Fin.ext
    change x.val / 5 * 5 + x.val % 5 = x.val
    omega
  rwa [hx] at h

def fiveSpaceNoTriangle : Bool :=
  fiveSpaceEdges.all fun (x,y) =>
    !fiveSpaceEdges.any fun (u,z) => (x == u) && fiveSpaceEdges.contains (y,z)

theorem fiveSpaceNoTriangle_check : fiveSpaceNoTriangle = true := by
  decide +kernel

theorem valid_of_canonical_lift_long {I G : Type*} [Fintype I] [AddCommGroup G]
    {p : ℕ} [NeZero p] [Module (ZMod p) G] (hp : 1 < p) {g : I → G}
    (obstruction : ∀ c : I → ZMod p, c ≠ 0 →
      (∑ i, c i) = 0 → (∑ i, c i • g i) = 0 →
      Fintype.card I < ∑ i, (1+c i).val) : Valid g := by
  intro k hlen hsum
  let c (i : I) : ZMod p := (k i : ZMod p) - 1
  have hc : ∑ i, c i = 0 := by
    simp only [c,Finset.sum_sub_distrib,Finset.sum_const,nsmul_one,Finset.card_univ]
    rw [← Nat.cast_sum,hlen,sub_self]
  have hg : ∑ i, c i • g i = 0 := by
    simp_rw [c,sub_smul,Nat.cast_smul_eq_nsmul,one_smul]
    rw [Finset.sum_sub_distrib,hsum,sub_self]
  have hrep (i : I) : (1+c i).val ≤ k i := by
    have h : 1+c i = (k i : ZMod p) := by dsimp [c]; abel
    rw [h,ZMod.val_natCast]
    exact Nat.mod_le _ _
  have hz : c = 0 := by
    by_contra! hn
    have hh : (∑ i, (1+c i).val) ≤ ∑ i, k i :=
      Finset.sum_le_sum (fun i _ => hrep i)
    rw [hlen] at hh
    exact (not_lt_of_ge hh) (obstruction c hn hc hg)
  have hl (i : I) : 1 ≤ k i := by
    by_contra! h
    have hk : k i = 0 := by omega
    have he : (1 : ZMod p) = 0 := by
      have h' : c i = 0 := congrFun hz i
      simpa [c,hk] using h'
    have hdiv : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using he)
    exact (by omega : ¬ p ≤ 1) (Nat.le_of_dvd (by decide) hdiv)
  funext i
  have hh : ∀ j ∈ (univ : Finset I), (fun _ : I => (1 : ℕ)) j = k j := by
    apply (Finset.sum_eq_sum_iff_of_le (fun j _ => hl j)).mp
    simpa using hlen.symm
  exact (hh i (Finset.mem_univ _)).symm

theorem fiveSpacePoint_surjective : Function.Surjective fiveSpacePoint := by
  intro a
  have h0 := ZMod.val_lt (a 0)
  have h1 := ZMod.val_lt (a 1)
  have h2 := ZMod.val_lt (a 2)
  refine ⟨⟨(a 0).val + 5*(a 1).val + 25*(a 2).val, by omega⟩,?_⟩
  ext i
  fin_cases i
  · have he : ((a 0).val + 5*(a 1).val + 25*(a 2).val) % 5 = (a 0).val := by omega
    simp [fiveSpacePoint,he]
  · have he : ((a 0).val + 5*(a 1).val + 25*(a 2).val) / 5 % 5 = (a 1).val := by omega
    simp [fiveSpacePoint,he]
  · have he : ((a 0).val + 5*(a 1).val + 25*(a 2).val) / 25 = (a 2).val := by omega
    simp [fiveSpacePoint,he]

theorem fiveSpacePair_no_triangle (a b c : FiveSpace)
    (hab : fiveSpacePairAllowedBool a b = true)
    (hac : fiveSpacePairAllowedBool a c = true)
    (hbc : fiveSpacePairAllowedBool b c = true) : False := by
  obtain ⟨x,rfl⟩ := fiveSpacePoint_surjective a
  obtain ⟨y,rfl⟩ := fiveSpacePoint_surjective b
  obtain ⟨z,rfl⟩ := fiveSpacePoint_surjective c
  have memEdge (i j : Fin 125)
      (h : fiveSpacePairAllowedBool (fiveSpacePoint i) (fiveSpacePoint j) = true) :
      (i,j) ∈ fiveSpaceEdges := by
    have hs := List.all_eq_true.mp (fiveSpaceRowCheck_true i) j (List.mem_finRange _)
    simpa [h] using hs
  have hxy := memEdge x y hab
  have hxz := memEdge x z hac
  have hyz := memEdge y z hbc
  have h := List.all_eq_true.mp fiveSpaceNoTriangle_check (x,y) hxy
  simp at h
  exact h x z hxz rfl hyz

private theorem basis_plus_pair_valid {f : Fin 7 → FiveSpace} (valid : Valid f)
    (h0 : f 0 = 0) (h1 : f 1 = ![1,0,0]) (h2 : f 2 = ![0,1,0]) (h3 : f 3 = ![0,0,1])
    {i j : Fin 7} (hi : 4 ≤ i.val) (hj : 4 ≤ j.val) (hne : i ≠ j) :
    Valid (fiveSpaceLabels (f i) (f j)) := by
  let e₀ : Fin 6 → Fin 7 := ![0,1,2,3,i,j]
  have hein : Function.Injective e₀ := by
    intro a b he
    have hv := congrArg Fin.val he
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    fin_cases a <;> fin_cases b <;> simp [e₀] at hv ⊢ <;> omega
  let e : Fin 6 ↪ Fin 7 := ⟨e₀,hein⟩
  have he : f ∘ e = fiveSpaceLabels (f i) (f j) := by
    funext a
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · rfl
    · rfl
  exact he ▸ valid_subfamily valid e

theorem five_space_no_seven (g : Fin 7 → FiveSpace) : ¬ Valid g := by
  intro valid
  obtain ⟨f,hf,h0,h1,h2,h3⟩ := five_space_normalized valid
  have edge (i j : Fin 7) (hi : 4 ≤ i.val) (hj : 4 ≤ j.val) (hne : i ≠ j) :
      fiveSpacePairAllowedBool (f i) (f j) = true :=
    fiveSpacePairAllowedBool_of_valid _ _ (basis_plus_pair_valid hf h0 h1 h2 h3 hi hj hne)
  exact fiveSpacePair_no_triangle (f 4) (f 5) (f 6)
    (edge 4 5 (by decide) (by decide) (by decide))
    (edge 4 6 (by decide) (by decide) (by decide))
    (edge 5 6 (by decide) (by decide) (by decide))

def fiveSpaceWitness : Fin 6 → FiveSpace := fiveSpaceLabels ![0,1,2] ![2,1,0]

theorem fiveSpaceWitness_check :
    fiveSpacePairAllowedBool (![0,1,2] : FiveSpace) ![2,1,0] = true := by
  decide +kernel

theorem fiveSpaceWitness_valid : Valid fiveSpaceWitness := by
  apply valid_of_canonical_lift_long (p := 5) (by decide)
  intro c hne hc hg
  let a : FiveSpace := ![0,1,2]
  let b : FiveSpace := ![2,1,0]
  have hcoeff : c = fiveSpaceRelation a b (c 4) (c 5) := by
    have hg0 := congrFun hg 0
    have hg1 := congrFun hg 1
    have hg2 := congrFun hg 2
    simp [fiveSpaceWitness,fiveSpaceLabels,Fin.sum_univ_succ,smul_eq_mul] at hg0 hg1 hg2
    rw [Fin.sum_univ_succ] at hc
    simp [Fin.sum_univ_succ] at hc
    funext i
    fin_cases i <;> simp [fiveSpaceRelation,a,b] <;> abel_nf at * <;> grind
  have h4 : ¬(c 4 = 0 ∧ c 5 = 0) := by
    intro h
    exact hne (hcoeff.trans (by simp [h.1,h.2,fiveSpaceRelation]))
  rw [hcoeff]
  change 6 < ∑ i, (1+fiveSpaceRelation a b (c 4) (c 5) i).val
  have ht := fiveSpaceWitness_check
  change fiveSpacePairAllowedBool a b = true at ht
  unfold fiveSpacePairAllowedBool at ht
  have hs := List.all_eq_true.mp ht (c 4) (List.mem_finRange _)
  have hu := List.all_eq_true.mp hs (c 5) (List.mem_finRange _)
  change (if c 4 = 0 ∧ c 5 = 0 then true else
    decide (6 < fiveSpaceLiftSum a b (c 4) (c 5))) = true at hu
  rw [ite_eq_right h4,decide_eq_true_eq,← fiveSpaceLiftSum_eq] at hu
  exact hu

section RankBound

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Squaring in the field with five elements gives a signed unit or zero. -/
private def squareSign (a : ZMod 5) : ℤ :=
  if a ^ 2 = 4 then -1 else (a ^ 2).val

private theorem squareSign_spec (a : ZMod 5) :
    (-1 ≤ squareSign a ∧ squareSign a ≤ 1) ∧
    (squareSign a : ZMod 5) = a ^ 2 ∧
    (squareSign a = 0 → a = 0) := by
  fin_cases a
  · exact ⟨⟨by decide,by decide⟩,rfl,fun _ => rfl⟩
  · refine ⟨⟨by decide,by decide⟩,rfl,?_⟩
    have hn : squareSign (1 : ZMod 5) ≠ 0 := by decide
    exact fun h => (hn h).elim
  · refine ⟨⟨by decide,by decide⟩,rfl,?_⟩
    have hn : squareSign (2 : ZMod 5) ≠ 0 := by decide
    exact fun h => (hn h).elim
  · refine ⟨⟨by decide,by decide⟩,rfl,?_⟩
    have hn : squareSign (3 : ZMod 5) ≠ 0 := by decide
    exact fun h => (hn h).elim
  · refine ⟨⟨by decide,by decide⟩,rfl,?_⟩
    have hn : squareSign (4 : ZMod 5) ≠ 0 := by decide
    exact fun h => (hn h).elim

/-- Nonexistence of signed relations bounds the number of differences by twice
the dimension. Apply Chevalley–Warning to one quadratic per coordinate. -/
theorem five_rank_bound {m r : ℕ} {g : Fin (m+1) → Fin r → ZMod 5}
    (valid : Valid g) : m ≤ 2*r := by
  classical
  by_contra! hm
  let d (i : Fin m) := g i.succ - g 0
  let poly (j : Fin r) : MvPolynomial (Fin m) (ZMod 5) :=
    ∑ i, C (d i j) * X i ^ 2
  have hdegree (j : Fin r) : (poly j).totalDegree ≤ 2 := by
    apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro i _
    apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C, zero_add]
    exact (totalDegree_pow _ _).trans (by simp)
  have hsum : (∑ j, (poly j).totalDegree) < m := by
    have h : (∑ j, (poly j).totalDegree) ≤ ∑ _ : Fin r, 2 :=
      sum_le_sum fun j _ => hdegree j
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have hh : (∑ j, (poly j).totalDegree) ≤ r * 2 := h
    omega
  let Sol := { a : Fin m → ZMod 5 // ∀ j, eval a (poly j) = 0 }
  have hdiv : 5 ∣ Fintype.card Sol := by
    convert char_dvd_card_solutions_of_fintype_sum_lt (f := poly) 5
      (by simpa only [Fintype.card_fin] using hsum) using 2
  have evalpoly (a : Fin m → ZMod 5) (j : Fin r) :
      eval a (poly j) = ∑ i, d i j * a i ^ 2 := by
    simp [poly, map_sum]
  have hzero (a : Sol) : a.val = 0 := by
    let c (i : Fin m) := squareSign (a.val i)
    have hcoeff : ∑ i, c i • d i = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.zero_apply]
      have h := a.property j
      rw [evalpoly] at h
      calc
        (∑ i, (c i • d i) j) = ∑ i, d i j * (a.val i)^2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Int.cast_smul_eq_zsmul (R := ZMod 5), Pi.smul_apply, smul_eq_mul]
          rw [show (c i : ZMod 5) = (a.val i)^2 from (squareSign_spec _).2.1, mul_comm]
        _ = 0 := h
    have hz := signed_relation_zero valid c
      (fun i => (squareSign_spec (a.val i)).1.1)
      (fun i => (squareSign_spec (a.val i)).1.2) hcoeff
    funext i
    exact (squareSign_spec _).2.2 (congrFun hz i)
  let z : Sol := ⟨0,fun j => by rw [evalpoly]; simp⟩
  have : Unique Sol := ⟨⟨z⟩, fun a => Subtype.ext (hzero a)⟩
  simp only [Fintype.card_unique,Nat.dvd_one,show (5 : ℕ) ≠ 1 by decide] at hdiv


end RankBound

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem line_short_lift :
    ∀ g : Fin 3 → ZMod 5, ∃ c : Fin 3 → ZMod 5,
      c ≠ 0 ∧ (∑ i, c i) = 0 ∧ (∑ i, c i * g i) = 0 ∧
      (∑ i, (1+c i).val) ≤ 3 := by
  decide +kernel

private theorem line_no_three (g : Fin 3 → ZMod 5) : ¬ Valid g := by
  intro h
  obtain ⟨c,hn,hc,hg,hshort⟩ := line_short_lift g
  have hh := canonical_lift_long h hn hc (by simpa only [smul_eq_mul] using hg)
  exact (not_lt_of_ge hshort) (by simpa only [Fintype.card_fin] using hh)

private theorem dimension_one_lt_three {m : ℕ} {g : Fin m → Fin 1 → ZMod 5}
    (h : Valid g) : m < 3 := by
  by_contra! hm
  obtain ⟨e⟩ : Nonempty (Fin 3 ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let E := LinearEquiv.funUnique (Fin 1) (ZMod 5) (ZMod 5)
  exact line_no_three _ <| valid_comp_addHom E.symm.toAddEquiv.toAddMonoidHom (by
    convert valid_subfamily h e using 1
    funext i
    exact E.symm_apply_apply _)

private theorem dimension_two_lt_five {m : ℕ} {g : Fin m → Fin 2 → ZMod 5}
    (h : Valid g) : m < 5 := by
  by_contra! hm
  obtain ⟨e⟩ : Nonempty (Fin 5 ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let f : FivePlane →+ (Fin 2 → ZMod 5) :=
    { toFun := fun x => ![x.1,x.2]
      map_zero' := by ext i; fin_cases i <;> rfl
      map_add' := by intro x y; ext i; fin_cases i <;> rfl }
  exact no_five_labels_in_affine_five_plane h e f 0
    (fun j => (g (e j) 0,g (e j) 1)) (by
      intro j
      funext i
      fin_cases i <;> simp [f])

private theorem dimension_three_lt_seven {m : ℕ} {g : Fin m → FiveSpace}
    (h : Valid g) : m < 7 := by
  by_contra! hm
  obtain ⟨e⟩ : Nonempty (Fin 7 ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  exact five_space_no_seven _ (valid_subfamily h e)

theorem odd_order_conjecture_five_space {n r : ℕ} (hn : 0 < n)
    {g : Fin n → Fin r → ZMod 5} (h : Valid g) : 2^n - 1 ≤ 5^r := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hdim : m ≤ 2*r := five_rank_bound h
  rcases r with _ | _ | _ | _ | k
  · have hm : m = 0 := by omega
    subst m
    decide
  · have hm := dimension_one_lt_three h
    have hpow : (2 : ℕ)^(m+1) ≤ 2^2 := pow_le_pow_right' (by decide) (by omega)
    omega
  · have hm := dimension_two_lt_five h
    have hpow : (2 : ℕ)^(m+1) ≤ 2^4 := pow_le_pow_right' (by decide) (by omega)
    omega
  · have hm := dimension_three_lt_seven h
    have hpow : (2 : ℕ)^(m+1) ≤ 2^6 := pow_le_pow_right' (by decide) (by omega)
    omega
  · have hpow : (2 : ℕ)^(m+1) ≤ 2^(2*(k+4)+1) :=
      pow_le_pow_right' (by decide) (by omega)
    have hbase : (2 : ℕ)^(2*(k+4)+1) ≤ 5^(k+4) := by
      rw [show 2*(k+4)+1 = 2*k+9 by omega, pow_add, pow_mul, pow_add]
      norm_num
      have hk : (4 : ℕ)^k ≤ 5^k := pow_le_pow_left' (by decide) _
      omega
    exact (Nat.sub_le _ _).trans (hpow.trans hbase)

theorem odd_order_conjecture_exponent_five {n : ℕ} (hn : 0 < n)
    {G : Type*} [AddCommGroup G] [Fintype G] (hG : ∀ x : G, 5 • x = 0)
    {g : Fin n → G} (valid : Valid g) : 2^n-1 ≤ Fintype.card G := by
  let : Module (ZMod 5) G := AddCommGroup.zmodModule hG
  let B := Module.finBasis (ZMod 5) G
  let E := B.equivFun
  have h : Valid (E ∘ g) :=
    valid_comp_addHom E.symm.toAddEquiv.toAddMonoidHom (by
      convert valid using 1
      funext i
      exact E.symm_apply_apply _)
  have hcard := Fintype.card_congr E.toEquiv
  rw [hcard]
  simpa using odd_order_conjecture_five_space hn h

theorem ums_c1f7_exponent_five (n : ℕ) (hn : 0 < n)
    (G : Type) [AddCommGroup G] [Fintype G] (hG : ∀ x : G, 5 • x = 0)
    (g : Fin n → G)
    (valid : ∀ k : Fin n → ℕ, univ.sum k = n →
        univ.sum (fun i => k i • g i) = univ.sum g → k = fun _ => 1) :
    (2 : ℕ)^n-1 ≤ Fintype.card G :=
  odd_order_conjecture_exponent_five hn hG (show Valid g from by simpa only [Valid,Fintype.card_fin] using valid)

end UniqueMultisetSums
