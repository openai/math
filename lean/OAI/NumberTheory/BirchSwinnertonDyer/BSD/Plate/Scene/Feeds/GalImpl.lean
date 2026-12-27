module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.GalIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.ZipPour
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.GaloisZip

/-!
# Galois compatibility of push: proof

Over fields this is formal from duality on caches and adjunction for the
tap, which expresses compact pull by the cohomology of an actual map of
diagrams. For general coefficients use the reduction to p-adic fields.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
open Sing CategoryTheory AlgebraicGeometry
open scoped Common.Analytic

variable {k : Type} [Field k]
variable {X E : QP k} {f : X ⟶ E} {t : ℕ}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {r : k →+* Ω} {σ τ : Ω →+* ℂ}
  {e : E.space.pt (σ.comp r)} {e' : E.space.pt (τ.comp r)}

private lemma field
    (h : (X.scene (σ.comp r)).Feeds (E.scene (σ.comp r)) t e (f.pt (σ.comp r)))
    (h' : (X.scene (τ.comp r)).Feeds (E.scene (τ.comp r)) t e' (f.pt (τ.comp r)))
    (proj : E.Proj) (z : E.space.pt (.id k))
    (hz : E.space.map (σ.comp r) rfl z = e)
    (hz' : E.space.map (τ.comp r) rfl z = e')
    (A : Type) [Field A] [GalTag A] : GalPour h h' A :=
  h.zip_pour h' proj z hz hz' (QP.galZip r σ τ A) _
    (QP.galGood r σ τ A) rfl

public theorem galPour
    (h : (X.scene (σ.comp r)).Feeds (E.scene (σ.comp r)) t e (f.pt (σ.comp r)))
    (h' : (X.scene (τ.comp r)).Feeds (E.scene (τ.comp r)) t e' (f.pt (τ.comp r)))
    (proj : E.Proj) (z : E.space.pt (.id k))
    (hz : E.space.map (σ.comp r) rfl z = e)
    (hz' : E.space.map (τ.comp r) rfl z = e')
    (A : Type) [CommRing A] [GalTag A] : GalPour h h' A :=
  galPour_of_padic h h' (fun _ _ => field h h' proj z hz hz' _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
