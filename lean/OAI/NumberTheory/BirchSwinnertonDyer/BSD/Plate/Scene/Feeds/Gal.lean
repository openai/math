module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EtaleGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.GalImpl

/-!
# Galois compatibility of push
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing CategoryTheory AlgebraicGeometry
open scoped Common.Analytic

variable {k : Type} [Field k]
variable {X E : QP k} {f : X ⟶ E} {t : ℕ}

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {r : k →+* Ω} {σ τ : Ω →+* ℂ}
  {e : E.space.pt (σ.comp r)} {e' : E.space.pt (τ.comp r)}

/-- Galois compatibility of push over triples.
Push after transport and multiplication by the Tate factor
is transport of push. -/
theorem Scene.Feeds.gal_pour
    (h : (X.scene (σ.comp r)).Feeds (E.scene (σ.comp r)) t e (f.pt (σ.comp r)))
    (h' : (X.scene (τ.comp r)).Feeds (E.scene (τ.comp r)) t e' (f.pt (τ.comp r)))
    (proj : E.Proj) (e₀ : E.space.pt (.id k))
    (he : E.space.map (σ.comp r) rfl e₀ = e)
    (he' : E.space.map (τ.comp r) rfl e₀ = e')
    {A : Type} [CommRing A] [GalTag A] (x : Betti (X.space.pt (σ.comp r)) A) :
    (Dia.of E).gal A r σ τ (h.pour A x) =
      (cycl A (swapGal σ τ)).val ^ t • h'.pour A ((Dia.of X).gal A r σ τ x) := by
  exact h.galPour h' proj e₀ he he' A x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
