module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Basic
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Base change to geometric Laurent rings
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La

open CategoryTheory Function

variable (p : ℕ) [Fact p.Prime]

open scoped TensorProduct

private lemma pushout {R S : Type} [CommRing R] [CommRing S]
    (a : ZMod p →+* R) (c : R →+* S) (t : k p →+* S)
    (u : ℤ → R →+ ZMod p) (v : ℤ → S →+ k p)
    (hu : ∀ x y, (∀ j, u j x = u j y) → x = y)
    (hv : ∀ x y, (∀ j, v j x = v j y) → x = y)
    (mul : ∀ j x y, v j (c x * t y) = u j x • y)
    (finite : ∀ x, (Set.range (fun j => v j x)).Finite)
    (coord : ∀ (x : S) (l : k p →+ ZMod p), ∃ y, ∀ j, u j y = l (v j x)) :
    IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom (ck p))
      (CommRingCat.ofHom c) (CommRingCat.ofHom t) := by
  classical
  let := a.toAlgebra
  let := c.toAlgebra
  let := t.toAlgebra
  let := (c.comp a).toAlgebra
  have : IsScalarTower (ZMod p) R S := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (ZMod p) (k p) S :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim ..)
  let b := Module.Free.chooseBasis (ZMod p) (k p)
  let g i := t (b i)
  have m j (r : R) i : v j (r • g i) = u j r • b i := mul ..
  have ind : LinearIndependent R g := by
    rw [linearIndependent_iff']
    intro s f h i hi
    apply hu
    intro j
    rw [map_zero]
    have h' := congrArg (v j) h
    simp_rw [map_sum, m, map_zero] at h'
    exact linearIndependent_iff'.mp b.linearIndependent s (fun i => _) h' i hi
  have span : ⊤ ≤ Submodule.span R (Set.range g) := by
    intro x _
    choose r hr using fun i => coord x (b.coord i).toAddMonoidHom
    let s := (finite x).toFinset.biUnion fun y => (b.repr y).support
    have e : ∑ i ∈ s, r i • g i = x := by
      apply hv
      intro j
      simp_rw [map_sum, m, hr]
      refine Eq.trans ?_ (b.linearCombination_repr (v j x))
      refine (Finset.sum_subset (s₁ := (b.repr (v j x)).support) ?_ ?_).symm
      · exact fun i hi => Finset.mem_biUnion.mpr
          ⟨v j x, (finite x).mem_toFinset.mpr ⟨j,rfl⟩, hi⟩
      · intro i _ hi
        change (b.repr (v j x)) i • b i = 0
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    rw [← e]
    exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  have : Algebra.IsPushout (ZMod p) R (k p) S := by
    let e := (b.baseChange R).equiv (Module.Basis.mk ind span) (Equiv.refl _)
    refine ⟨IsBaseChange.of_equiv e ?_⟩
    intro x
    exact DFunLike.congr_fun (show (e.toLinearMap.restrictScalars (ZMod p)).comp
        (TensorProduct.mk _ _ _ 1) = (IsScalarTower.toAlgHom (ZMod p) (k p) S).toLinearMap from
      b.ext (fun i => by
        change e (1 ⊗ₜ b i) = g i
        unfold e
        rw [← Module.Basis.baseChange_apply, Module.Basis.equiv_apply,
          Module.Basis.mk_apply, Equiv.refl_apply])) _
  exact CommRingCat.isPushout_of_isPushout (ZMod p) R (k p) S

lemma pushout_G :
    IsPushout (CommRingCat.ofHom LaurentPolynomial.C) (CommRingCat.ofHom (ck p))
      (CommRingCat.ofHom (cG p)) (CommRingCat.ofHom LaurentPolynomial.C) := by
  refine pushout p _ _ _
    (fun j => AddMonoidHom.mk' (fun x => x.coeff j) (fun _ _ => rfl))
    (fun j => AddMonoidHom.mk' (fun x => x.coeff j) (fun _ _ => rfl))
    (by intros x y h; ext; apply h) (by intros x y h; ext; apply h) ?_
    (fun x => x.coeff.finite_range) (fun x l => ⟨x.map l, fun _ => rfl⟩)
  intro j x y
  change (Gmap (ck p) x * LaurentPolynomial.C y).coeff j = x.coeff j • y
  have h (a : Gg p) : a.coeff j = (ι false a).coeff j := by
    rw [coeff_ι]; simp [sgn]
  rw [h, map_mul, ι_C]
  change (_ * HahnSeries.single (0 : ℤ) y).coeff _ = _
  rw [HahnSeries.coeff_mul_single, sub_zero, ← h, coeff_Gmap, Algebra.smul_def]
  rfl

open Polynomial in
lemma finite_coeff_L (x : Lg p) : (Set.range x.val.coeff).Finite := by
  have h : Returns (Lequiv (ak p)) x.val := x.property
  obtain ⟨n, hn, e⟩ := h
  let P : Polynomial (k p) := X ^ (p ^ n) - X
  have hP : P ≠ 0 := by
    intro h
    have := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    rw [natDegree_X_pow, natDegree_X] at this
    exact (one_lt_pow₀ (Fact.out (p := p.Prime)).one_lt hn.ne').ne' this
  refine (finite_setOfPred_isRoot hP).subset ?_
  rintro _ ⟨j,rfl⟩
  have it (m : ℕ) : ((Lequiv (ak p))^[m] x.val).coeff j = x.val.coeff j ^ p ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iterate_succ_apply', coeff_Lequiv, ih, pow_succ, pow_mul]
      rfl
  change (X ^ (p ^ n) - X : Polynomial (k p)).eval (x.val.coeff j) = 0
  rw [eval_sub, eval_pow, eval_X, ← it, e, sub_self]

lemma pushout_L :
    IsPushout (CommRingCat.ofHom HahnSeries.C) (CommRingCat.ofHom (ck p))
      (CommRingCat.ofHom (cL p)) (CommRingCat.ofHom (CLg p)) := by
  refine pushout p _ _ _
    (fun j => AddMonoidHom.mk' (fun x => x.coeff j) (fun _ _ => rfl))
    (fun j => AddMonoidHom.mk' (fun x => x.val.coeff j) (fun _ _ => rfl))
    (by intros x y h; ext; apply h) (by intros x y h; ext; apply h)
    ?_ (finite_coeff_L p) (fun x l => ⟨x.val.map l, fun _ => rfl⟩)
  intro j x y
  change ((cL p x).val * (CLg p y).val).coeff j = x.coeff j • y
  rw [val_cL, val_CLg]
  change (_ * HahnSeries.single (0 : ℤ) y).coeff _ = _
  rw [HahnSeries.coeff_mul_single, sub_zero, coeff_Lmap, Algebra.smul_def]
  rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
