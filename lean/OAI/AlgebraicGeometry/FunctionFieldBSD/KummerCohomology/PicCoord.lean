module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.PicTate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.AdicCoord

/-!
# Pic and H¹ in coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {k : Type} [CommRing k] [StrictHenselian k] {ℓ : ℕ} [Fact ℓ.Prime]
  {X Y : Scheme.{0}} (z : EtBasis ℓ k)

def picEquiv (s : X ⟶ Sp k) [UniversallyClosed s] :
    Et.cohomQ X ℓ 1 ≃ₗ[ℚ_[ℓ]] Tate.V X.Pic ℓ :=
  (expQ z s 1).trans (.ofBijective _ (toPicQ_bijective s (.of_base s z.invertible)))

lemma picEquiv_apply (s : X ⟶ Sp k) [UniversallyClosed s] (x : Et.cohomQ X ℓ 1) :
    picEquiv z s x = toPicQ ℓ X (expQ z s 1 x) := rfl

variable {s : X ⟶ Sp k} [UniversallyClosed s] {t : Y ⟶ Sp k} [UniversallyClosed t]

lemma picEquiv_pull (f : X ⟶ Y) (hf : f ≫ t = s) (x : Et.cohomQ Y ℓ 1) :
    picEquiv z s (Et.pullQ ℓ 1 f x) = Tate.map ℓ f.picMap (picEquiv z t x) := by
  rw [picEquiv_apply, picEquiv_apply, ← toPicQ_pull, pullQ_expQ, hf]

lemma picEquiv_semilinear (σ : k →+* k) (a b : ℕ)
    (hσ : ∀ n (u : k), u ^ (ℓ ^ n : ℕ) = 1 → σ u ^ a = u ^ b)
    (f : X ⟶ Y) (hf : f ≫ t = s ≫ Sp.map σ) (x : Et.cohomQ Y ℓ 1) :
    b • picEquiv z s (Et.pullQ ℓ 1 f x) =
      a • Tate.map ℓ f.picMap (picEquiv z t x) := by
  rw [picEquiv_apply, picEquiv_apply, ← toPicQ_pull,
    ← map_nsmul, ← semilinear_expQ z σ a b hσ f hf, map_nsmul]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
