module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BaseChange

/-!
# Operations on Frobenius polynomials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


open scoped RepNotation

variable {K : Type} [Field K] [NumberField K] [Places K] (geo : Bool)
    {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k (GalAbs K) V) (σ : Representation k (GalAbs K) W)

variable {ρ σ} in
theorem frobPoly_equiv (e : ρ ≃ᵣ σ) (v : FPlace K) :
    frobPoly geo ρ v = frobPoly geo σ v := by
  rw [frobPoly_eq, frobPoly_eq]
  exact charpoly_inertiaRep_equiv e _ _

theorem frobPoly_prod (v : FPlace K) :
    frobPoly geo (ρ.prod σ) v = frobPoly geo ρ v * frobPoly geo σ v := by
  rw [frobPoly_eq, frobPoly_eq, frobPoly_eq]
  exact charpoly_inertiaRep_prod ρ σ _ _

theorem frobPoly_pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, AddCommGroup (X i)]
    [∀ i, Module k (X i)] [∀ i, FiniteDimensional k (X i)]
    (τ : ∀ i, Representation k (GalAbs K) (X i)) (v : FPlace K) :
    frobPoly geo (Representation.pi τ) v = ∏ i, frobPoly geo (τ i) v := by
  simp_rw [frobPoly_eq]
  exact charpoly_inertiaRep_pi τ _ _

theorem frobPoly_baseChange (S : Type*) [Field S] [Algebra k S] (v : FPlace K) :
    frobPoly geo (ρ.baseChange S) v = (frobPoly geo ρ v).map (algebraMap k S) := by
  rw [frobPoly_eq, frobPoly_eq]
  exact charpoly_inertiaRep_baseChange S ρ _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
