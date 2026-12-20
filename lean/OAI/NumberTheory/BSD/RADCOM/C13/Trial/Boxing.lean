module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Run
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Parent
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Lift
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic

/-!
# Lifting a cone through the cube and its conservation
-/

namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

namespace Run
variable [EvalTheory] {r : Route} {B : Box} {ta tw : ℚ} {e L : ℝ}
    (x : Run r B ta tw e L)
variable [VMark.PECTheory] (τ : ℕ → r.T.E.dyadic)

omit x in
lemma events :
    r.s.toVMark.EventCuts (Y r.d) (zs r.p) 1 (offset r.p τ) :=
  (r.stock.finalStage.toValid.pec (fun _ => r.stock.good) (room r.p)).events
    (offset_valid r.spread τ) (fun _ _ => SignedTag.plus _)

include x

lemma seed_flat :
    (source r.s r.p B ta tw).FlatCut (seedCut r.s r.p B τ e L) :=
  ((events τ).pec (x.safe.valid r.d) B.mass).flat.over
    (fun _ h => r.stock.finalStage.toValid.event_mem (x.safe.event_tail r.spread τ h))

variable {τ} [LoomTheory] [MarkerAPI]

lemma core_bid {X} (flat : x.P.gen.FlatCut X)
    (via : From r.p r.o.J ta tw x.g X (seedCut r.s r.p B τ e L))
    {a c : ℚ} (ha : ta < a) (hc : tw < c) :
    X (r.diag a c) = r.bid B e L a c τ := by
  have ha' (_ : Fin r.d) := ha
  have hc' (_ : Fin r.d) := hc
  have seed : seedCut r.s r.p B τ e L (r.diag a c) =
      cone r.p (r.parent a c) B e L τ :=
    (events τ).dp (x.safe.valid r.d)
      (vw_dp (x.vpos ha)) (hw_dp r.spread (x.zpos hc)) B.mass
  have lift := via (a := fun _ => a) (w := fun _ => c) ha' hc' .zero
  dsimp only at lift
  rw [x.relay.diag ha' hc' .zero, zero_add] at lift
  have hor : zObj r.M r.p (fun _ => c) = r.hor c := literal r.M r.p c
  rw [hor] at lift
  apply r.cone_twist (x.vpos ha) (x.zpos hc)
  · rw [← x.token_gen ha, ← x.diag_core_obj ha hc]
    exact flat.le (x.diag_core ha hc)
  · rw [← seed]
    exact lift

lemma pack [Pen.Laws] {a c} (ha : ta < a) (hc : tw < c)
    (reg : r.D.Reg (r.token B a c) (r.bid B e L a c τ)) :
    ∃ X, x.Cargo τ X := by
  obtain ⟨X,flat,via⟩ := x.relay.lift (x.seed_flat τ)
  have core := x.panel.core
  have both := x.panel.ambient.both
  have refs := refs_mixed r.M r.p
  have regX : x.P.RegCut X := by
    refine flat.reg_all core.toDomain core.bun (x.diag_core ha hc) ?_
    rw [x.diag_core_obj ha hc, x.core_bid flat via ha hc]; exact reg
  have prod := core.product_free refs both x.panel.joint
  have lifts := Conservation.Flat.lift core refs both prod ⟨regX,flat⟩
  refine ⟨_, x.stable.single x.safe via lifts, ?_⟩
  intro a c ha hc
  have eq := lifts.split (x.diag_core ha hc) (refs_zero r.M r.p)
  rw [add_zero, x.core_bid flat via ha hc] at eq
  exact eq

end Run

public theorem boxing [VMark.PECTheory] [LoomTheory] [MarkerAPI] [Pen.Laws] :
    Boxing := ⟨fun _ {_ _ _ _ _ _} x {_ _ _} => x.pack⟩

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
