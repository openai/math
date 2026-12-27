module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotSame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HubSplitImpl

/-!
# Peeling spectators from hub gauges

The hub gauges respect peel coordinates. In the scalar case, more
precisely, via literal identity with the peel for the corresponding
plain rectangles.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More
open Log

variable {C : Context} {X Y : Ribbon} {D : C.R.Rect}

theorem hub_scalar (h : More C X D Y) (he : X.leaves = ∅) (hs : X.coeff = 1) (v k l) :
    Knot.Same
      (Dress.peel (X.hubDress C v k l) (C.plain D) (Y.hubDress C v k l))
      (Dress.peel (C.plain (X.frameRect C v k l)) (C.plain D)
        (C.plain (Y.frameRect C v k l))) := by
  exact h.scalar_formula he hs v k l

theorem hub_split (h : More C X D Y) (he : X.leaves = ∅) (v k l) :
    Dress.Split (X.hubDress C v k l) (C.plain D) (Y.hubDress C v k l) := by
  exact h.split_impl he v k l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More
