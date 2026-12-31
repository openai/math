module

public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScalarAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Closes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalLocalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.Base.Dual.DualArtin
import OAI.NumberTheory.Langlands.ArtinLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.EmitterArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualSpindle.DualKernel

/-!
# Dual spindle laws from offset closing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable [HaveCanSpec] [HaveGroupingKit] [ScalarOffset] [ETape.ReversalAPI] [ETape.ReversalLocalAPI]

theorem DualSpindle.Good.laws_of_closes {B : Base} {d : DualSpindle B}
    (h : d.Good) (hc : d.s.Closes d.E.pal Set.univ 1) : d.Laws := by
  have := h.primal
  have := h.emitter
  have hv (F) : (d.color F).Valid := hc.color trivial
  have hl (F) {p} (hp : p ∈ (d.E.artin F).retained) :
      (d.color F).LocalAt p ((d.E.artin F).h p) :=
    emitter_artin (hc.clustered trivial) hp
  have turns : d.etape.Turns d.r B.P :=
    ETape.ReversalAPI.turns hc.valid B.valid_P h.dual.prime
  refine ⟨ScalarOffset.good hc.box d.E.valid_P, hc.valid, hv,
    fun F _ hw H s _ ↦ hc.cell_ev H s trivial hw,
    fun a ↦ hc.refines a trivial trivial, fun _ ↦ hc.clustered trivial,
    hl, turns, ?_, ?_⟩
  · exact fun F ↦ ⟨turns.valid, turns.full, rfl, turns.label (hv F), turns.priced (hv F),
      fun hp ↦ ETape.ReversalLocalAPI.local_turns (hv F) hc.valid B.valid_P h.dual.prime
        (hl F hp) (fun _ _ hm ↦ h.dual.artin_matches hm F)⟩
  · exact fun F _ hw ↦ d.kernel_of_cell h turns (hv F) hw (fun H s _ ↦ hc.cell_ev H s trivial hw)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
