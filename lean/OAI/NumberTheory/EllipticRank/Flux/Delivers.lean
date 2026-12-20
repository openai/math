module
public import OAI.NumberTheory.EllipticRank.Flux.Action
public import OAI.NumberTheory.EllipticRank.Flux.Mesh
public import OAI.NumberTheory.EllipticRank.Flux.Delivery
public import OAI.NumberTheory.EllipticRank.Flux.Solver

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

/-- For each menu: band, compile, apply veto and XTR, get delivery. -/
theorem delivers (pt : Plate.Theorem) (xt : Solver) (r : p.toRequest.Setup)
    (t : Template m.C) : d.Delivery t := by
  obtain ⟨b⟩ := d.band
  obtain ⟨k⟩ := pt b.plate
  let w : b.Port := ⟨k⟩
  exact w.delivery (xt (w.noPort r) w.equipped) t
