module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Packets
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Bid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Canvas.Upper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReflect

/-!
The actual kit achieves the goal; and with goal given, the upgrade to the actual kit is affordable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Reel

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {rte : Wind.Route} {D : Stage p N (.fixed L)}
variable {X : Reel r t a rte D.c} {w : World D} {B : ℝ}

open World

lemma of_bid [Engine] {b} {S : D.Basket} {P : ∀ v : World D, w ≤ v → Prop}
    (h : w.Bid b P) (hs : w.Legal S) (k : ∀ v hv, P v hv → v.Has S) :
    w.Afford S b := by
  refine Afford.of_gt fun r hr => ?_
  obtain ⟨v,hv,hp⟩ := h r hr
  exact hv.afford hs (k _ _ hp)

def kit (D : Stage p N (.fixed L)) (X : Reel r t a rte D.c) : World D where
  k k := (X.x k).kit
  good := .of_forall fun k => (X.x k).kit_good

variable (X) (hu : D.U = Wind.mix)
include hu

lemma dock_kit : X.Docked (X.kit D) 0 :=
  dock hu (.of_forall fun k => (X.x k).station_kit)

variable [Engine] [Nontrivial N] [ProfileAPI]

lemma kit_paint : X.page.Paint r a 0 (X.kit D) :=
  ((X.dock_kit hu).dry hu).mp (.of_stock (.of_forall fun _ => Set.subset_union_right))

lemma kit_heads : (X.kit D).Has (fun k => Set.range ((X.x k).head 0)) :=
  let h := X.dock_kit hu
  h.has_heads hu ((X.kit_paint hu).heads h.ready le_rfl)

variable [Nonempty J]

lemma win : Goal r t a (X.kit D) :=
  let h := X.dock_kit hu
  h.print.mp ((X.kit_paint hu).print h.ready)

lemma afford (hs : X.station D 0 ≤ w) (hg : Goal r t a w) :
    w.Afford (fun k => (X.x k).dry) r.maskFee := by
  have h := dock hu hs
  refine of_bid (Canvas.upper h.ready (h.print.mpr hg)) (Legal.extend ?_ hs)
    (fun v hv hp => ((h.extend hv).dry hu).mpr hp)
  exact .of_forall fun k => (X.x k).dry_legal

end Reel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
