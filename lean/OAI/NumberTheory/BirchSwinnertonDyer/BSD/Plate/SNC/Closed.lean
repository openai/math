module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.Vista
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.LocalMaps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered

/-!
# Compact interior
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace SNC

open BSD.Common CategoryTheory Filter Set _root_.Topology Topology
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (K : SNC R) (r : R →+* ℂ)
  {L : SNC R} {x : K.X.space.pt r} {y : K.U.space.pt r}

theorem rise_surjective (h : K.U.Proj) : Function.Surjective (K.rise r) :=
  fun x => by
    have := K.rise_dense r x
    rwa [(isCompact_range (K.rise r).continuous).isClosed.closure_eq] at this

theorem W_zero_of_proj (h : K.U.Proj) : K.D.W (.hol r) 0 = ⊤ :=
  Sheaf.Sub.ext fun x => K.D.W_zero_inner _ <|
    (K.rise_range r x).mp (K.rise_surjective r h x)

end SNC

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
