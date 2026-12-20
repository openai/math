module

public import OAI.Analysis.Nonarchimedean.Tate.Basic
public import OAI.Analysis.Nonarchimedean.MvTate.Reduction

/-!
# Reduction of the closed unit disc

The reduction of an integral restricted series is a polynomial in one variable.
The resulting ring equivalence is compatible with evaluation at integral points.
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.Tate

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

/-- The coordinate variable in the closed unit ball. -/
def XBall : UnitBall (Tate R 1) := MvTate.XBall ()

@[simp] theorem coe_XBall : (XBall : UnitBall (Tate R 1)).val = X := rfl

omit [NormOneLeOne R] in
theorem norm_coeff_le_one_disc (n : ℕ) (f : Tate R 1) :
    ‖coeff n f‖ ≤ ‖f‖ := MvTate.norm_coeff_le_one_disc _ f

/-- Coefficient extraction on the closed unit ball. -/
def coeffBall (n : ℕ) : UnitBall (Tate R 1) →+ UnitBall R :=
  MvTate.coeffBall (Finsupp.single () n)

@[simp] theorem coe_coeffBall (n : ℕ) (f : UnitBall (Tate R 1)) :
    (coeffBall n f : R) = coeff n f.val := rfl

variable {r : ℝ}

/-- Polynomial description in one variable. -/
def reductionEquiv (hr : 0 < r) :
    Reduction r (Tate R 1) ≃+* Polynomial (Reduction r R) :=
  (MvTate.reductionEquiv hr).trans (MvPolynomial.uniqueAlgEquiv _ Unit).toRingEquiv

abbrev residueEquiv :
    ResidueRing (Tate R 1) ≃+* Polynomial (ResidueRing R) := reductionEquiv one_pos

variable (hr : 0 < r)

@[simp] theorem coeff_reductionEquiv_mk (f : UnitBall (Tate R 1)) (n) :
    (reductionEquiv hr (Reduction.mk r f)).coeff n = Reduction.mk r (coeffBall n f) := by
  unfold reductionEquiv
  rw [RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
    MvPolynomial.coeff_uniqueAlgEquiv, MvTate.coeff_reductionEquiv_mk]
  rfl

@[simp] theorem reductionEquiv_map_C (a : Reduction r R) :
    reductionEquiv hr (Reduction.map r C a) = Polynomial.C a := by
  unfold reductionEquiv
  rw [RingEquiv.trans_apply, MvTate.reductionEquiv_map_C]
  simp

@[simp] theorem reductionEquiv_mk_map_C (a : UnitBall R) :
    reductionEquiv hr (Reduction.mk r (UnitBall.map C a)) = Polynomial.C (Reduction.mk r a) := by
  rw [← Reduction.map_mk, reductionEquiv_map_C]

@[simp] theorem reductionEquiv_mk_XBall :
    reductionEquiv (R := R) hr (Reduction.mk r XBall) = Polynomial.X := by
  unfold reductionEquiv XBall
  rw [RingEquiv.trans_apply, MvTate.reductionEquiv_mk_XBall]
  simp

@[simp] theorem reductionEquiv_symm_C (a : Reduction r R) :
    (reductionEquiv hr).symm (Polynomial.C a) = Reduction.map r C a := by
  apply (reductionEquiv hr).injective; simp

@[simp] theorem reductionEquiv_symm_X :
    (reductionEquiv (R := R) hr).symm Polynomial.X = Reduction.mk r XBall := by
  apply (reductionEquiv hr).injective; simp

include hr in
theorem reduction_hom_ext {D : Type*} [Semiring D]
    {f g : Reduction r (Tate R 1) →+* D}
    (hC : ∀ a, f (Reduction.map r C a) = g (Reduction.map r C a))
    (hX : f (Reduction.mk r XBall) = g (Reduction.mk r XBall)) :
    f = g := MvTate.reduction_hom_ext hr hC fun _ => hX

theorem reductionEquiv_weaken {s : ℝ} (h : r ≤ s) (f : Reduction r (Tate R 1)) :
    reductionEquiv (hr.trans_le h) (Reduction.weaken h f) =
      (reductionEquiv hr f).map (Reduction.weaken h) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

variable (φ : R →+*₁ S)

@[simp] theorem coeffBall_map (n) (f : UnitBall (Tate R 1)) :
    coeffBall n (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall n f) := rfl

theorem reductionEquiv_map (f : Reduction r (Tate R 1)) :
    reductionEquiv hr (Reduction.map r (map φ) f) =
      (reductionEquiv hr f).map (Reduction.map r φ) := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f; ext; simp

@[simp] theorem constantCoeff_reductionEquiv (f : Reduction r (Tate R 1)) :
    Polynomial.constantCoeff (reductionEquiv hr f) = Reduction.map r constantCoeff f := by
  obtain ⟨f, rfl⟩ := Reduction.mk_surjective f
  rw [Reduction.map_mk, Polynomial.constantCoeff_apply, coeff_reductionEquiv_mk]
  congr 1
  apply UnitBall.ext
  rw [coe_coeffBall, UnitBall.coe_map, coeff_zero_eq]

variable [CompleteSpace S] (x : UnitBall S)

@[simp] theorem Ball_map_eval₂_XBall :
    UnitBall.map (eval₂ φ x x.norm_le) XBall = x := UnitBall.ext (eval₂_X ..)

theorem map_eval₂ (f : Reduction r (Tate R 1)) :
    Reduction.map r (eval₂ φ x x.norm_le) f =
      Polynomial.eval₂ (Reduction.map r φ) (Reduction.mk r x) (reductionEquiv hr f) := by
  have h : Reduction.map r (eval₂ φ x x.norm_le) =
      (Polynomial.eval₂RingHom (Reduction.map r φ) (Reduction.mk r x)).comp
        (reductionEquiv hr).toRingHom := by
    apply reduction_hom_ext hr
    · intro a
      rw [← RingHom.comp_apply, ← Reduction.map_comp, eval₂_comp_C]; simp
    · simp
  exact DFunLike.congr_fun h f

end OAI.Analysis.Nonarchimedean.Tate
