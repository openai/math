module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.NF
public import Mathlib.FieldTheory.Galois.Basic

/-! # Restricting Galois automorphisms -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.NF

variable {F K : NF}

abbrev incAlgebra (h : F ≤ K) : Algebra F K :=
  (incl h).toRingHom.toAlgebra

/-- Restriction of a color. -/
def restrictGal (h : F ≤ K) [Normal ℚ F] : Gal(K/ℚ) →* Gal(F/ℚ) :=
  let := incAlgebra h
  AlgEquiv.restrictNormalHom F

theorem incl_restrictGal (h : F ≤ K) [Normal ℚ F] (g : Gal(K/ℚ)) (x : F) :
    incl h ((restrictGal h g) x) = g (incl h x) :=
  let := incAlgebra h
  g.restrictNormal_commutes F x

theorem restrictGal_surj (h : F ≤ K) [Normal ℚ F] [Normal ℚ K] :
    Function.Surjective (restrictGal h) :=
  let := incAlgebra h
  AlgEquiv.restrictNormalHom_surjective K

def liftGal (g : Gal(K/ℚ)) : Gal(KB/ℚ) :=
  g.liftNormal KB

theorem liftGal_coe (g : Gal(K/ℚ)) (x : K) :
    liftGal g x = (g x : KB) :=
  g.liftNormal_commutes KB x

theorem restrictGal_trans {L : NF} (h : F ≤ K) (h' : K ≤ L)
    [Normal ℚ F] [Normal ℚ K] (g : Gal(L/ℚ)) :
    restrictGal h (restrictGal h' g) = restrictGal (h.trans h') g := by
  apply AlgEquiv.ext; intro x
  apply (incl h').injective.comp (incl h).injective
  change incl h' (incl h _) = incl (h.trans h') _
  rw [incl_restrictGal, incl_restrictGal]
  rw [incl_restrictGal]; rfl

theorem restrictGal_refl [Normal ℚ F] (g : Gal(F/ℚ)) :
    restrictGal (le_refl F) g = g := by
  apply AlgEquiv.ext
  intro x
  exact incl_restrictGal _ _ _

theorem liftGal_restrict (h : F ≤ K) [Normal ℚ F] (g : Gal(K/ℚ)) (x : F) :
    liftGal g x = (restrictGal h g x : KB) := by
  simpa [liftGal_coe, ← incl_restrictGal] using liftGal_coe g (incl h x)

/-- The number of colors over any fixed color. -/
theorem card_restrictGal (h : F ≤ K) [IsGalois ℚ F] [IsGalois ℚ K]
    (g : Gal(F/ℚ)) :
    Module.finrank ℚ K = Module.finrank ℚ F * Nat.card {σ // restrictGal h σ = g} := by
  simp only [← IsGalois.card_aut_eq_finrank, ← Nat.card_prod]
  apply Nat.card_congr
  refine (Equiv.sigmaFiberEquiv (restrictGal h)).symm.trans
    ((Equiv.sigmaCongrRight fun a => ?_).trans (Equiv.sigmaEquivProd _ _))
  let x := (restrictGal_surj h (g/a)).choose
  have hx : restrictGal h x = _ := (restrictGal_surj h (g/a)).choose_spec
  refine (Equiv.mulLeft x).subtypeEquiv fun b => ?_
  simp [hx]
  exact ⟨fun e => e.symm ▸ div_mul_cancel g a, fun e => mul_left_cancel (e.trans (div_mul_cancel g a).symm)⟩

end OAI.NumberTheory.BSD.RADCOM.NF
