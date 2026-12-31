module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamScriptAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.Polar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamSolver

-- internal

/-!
# Solving on a cell (Beam.2–3)

For the W/S operator identities see Driver; for steps see Core.
All results here work with LF inputs globally good, trace inputs on the disk
(with duration restriction in the cost); the shifted agreement lemmas
only use LF agreement on the view.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false

-- Keep cell validity explicit in the public API.

set_option linter.unusedVariables false
noncomputable section
public section

open Fifth

@[expose] section

variable [Epoch]

/-- Cut conditions for one field. -/
structure Ends (c : ℋ Cell) (e cost : ℝ) (u : ℋ Feed) (z : ℋ Entry) : Prop where
  start : FedEq c.inputs (c.take z) u
  finish : Fed c.slots e (cost - 5) (c.give z)

/-- Raw (no correction) solution with all licenses. -/
structure RawSolution (c : ℋ Cell) (e cost : ℝ) (f : ℋ LF) (u : ℋ Feed)
    (z : ℋ Entry) : Prop where
  bounds : Bounds c e cost z
  eqn : RawEq c f 0 z
  ends : Ends c e cost u z

/-- Coupled field, equations and estimates (to specify it add
the W/S identities). u, v incoming feeds (actual, comparison). -/
structure Solution (c : ℋ Cell) (e cost : ℝ) (f : ℋ LF) (u v : ℋ Feed)
    (z : ℋ Page) : Prop where
  bounds : PageBounds c e cost z
  eqns : Eqns c f z
  act : Ends c e cost u (z .act)
  cmp : Ends c e cost v (z .cmp)

end

variable [Epoch] [BeamOK] {c : ℋ Cell} {e cost : ℝ} {f f' : ℋ LF} {u v u' v' : ℋ Feed}
  {m : PlotKind} {τ : RefTime}

/-- Solve on valid cell with input cost-parameter `cost ≥ 20`. -/
theorem solve_cost (hc : Ev c.Ok) (hf : BeamLF e f)
    (hcst : 20 ≤ cost)
    (hu : Fed c.inputs e (cost + duration c) u)
    (hv : Fed c.inputs e (cost + duration c) v) :
    Solution c e cost f u v (c.solve f u v) := /-impl-/ by
  have t : Tickets c e cost f u v := ⟨hcst, hf, hu, hv⟩
  exact ⟨t.page_bounds, t.record.eqns, ⟨t.start_act hc, t.finish hc _⟩,
    ⟨t.start_cmp hc, t.finish hc _⟩⟩

theorem solve_solution (hc : Ev c.Ok) (hf : BeamLF e f)
    (hu : disk c e u) (hv : disk c e v) :
    Solution c e 20 f u v (c.solve f u v) :=
  solve_cost hc hf le_rfl hu hv

/-- Preservation of plots by the solver. -/
theorem solve_plots {f : ℋ (ℝ → LF)} {u v : ℋ (ℝ → Feed)}
    (hc : Ev c.Ok)
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → BeamLF e (f t))
    (hu : ∀ t : ℋ ℝ, K.PlotDom m t → disk c e (u t))
    (hv : ∀ t : ℋ ℝ, K.PlotDom m t → disk c e (v t))
    (pf : (view c).Plot m f)
    (pu : FedPlots c.inputs m u) (pv : FedPlots c.inputs m v)
    (r : FieldTag) :
    EntryPlots (view c) m (fun t => c.solve (f t) (u t) (v t) r) := /-impl-/ by
  have h := solve_generated (via := Polar.Tools c) (load := FedPlots c.inputs m)
    hc hf hu hv pu pv (fun p => ⟨p, rfl⟩) r
  exact Polar.plot_pieces fun i => Polar.script_plot hc id (fun _ => id) pf (fun _ => id) (h i).2

/-- Agreement modulo negligible on the macro-past after
a shift follows from agreement on all relevant inputs.
Accounts for both shift and locality. -/
theorem solve_sync (hc : Ev c.Ok) (hf : BeamLF e f)
    (hf' : BeamLF e f')
    (hu : disk c e u) (hv : disk c e v)
    (hu' : disk c e u') (hv' : disk c e v')
    (sf : τ.Agrees (view c) f f')
    (su : τ.has (mark c.ep) → FedEq c.inputs u u')
    (sv : τ.has (mark c.ep) → FedEq c.inputs v v')
    (r : FieldTag) :
    EntrySync (view c) τ (c.solve f u v r) ((c.shift τ.epochs).solve f' u' v' r) := /-impl-/
  (tickets hf hu hv).sync (tickets hf' hu' hv') sf su sv r

theorem solve_real (hc : Ev c.Ok) (hf : BeamLF e f)
    (hu : disk c e u) (hv : disk c e v)
    (ru : FedReal c.inputs u) (rv : FedReal c.inputs v)
    (r : FieldTag) :
    EntryReal (view c) (c.solve f u v r) := /-impl-/
  tickets_mirror (tickets hf hu hv) (tickets hf hu hv) ru rv r

/-! ## Raw solution -/

theorem raw_cost (hc : Ev c.Ok) (hf : BeamLF e f)
    (hcst : 20 ≤ cost)
    (hu : Fed c.inputs e (cost + duration c) u) :
    RawSolution c e cost f u (c.raw f u) := /-impl-/ by
  have h := solve_cost hc hf hcst hu hu
  have k : RawSolution c e cost f u (c.solve f u u .cmp) :=
    ⟨h.bounds.at_field _, h.eqns.cmp, h.cmp⟩
  simpa only [solve_cmp] using k

theorem raw_solution (hc : Ev c.Ok) (hf : BeamLF e f)
    (hu : disk c e u) :
    RawSolution c e 20 f u (c.raw f u) :=
  raw_cost hc hf le_rfl hu

theorem raw_plots {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)}
    (hc : Ev c.Ok)
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → BeamLF e (f t))
    (hu : ∀ t : ℋ ℝ, K.PlotDom m t → disk c e (u t))
    (pf : (view c).Plot m f)
    (pu : FedPlots c.inputs m u) :
    EntryPlots (view c) m (fun t => c.raw (f t) (u t)) := /-impl-/ by
  simpa only [solve_cmp] using solve_plots hc hf hu hu pf pu pu .cmp

theorem raw_sync (hc : Ev c.Ok) (hf : BeamLF e f)
    (hf' : BeamLF e f')
    (hu : disk c e u)
    (hu' : disk c e u')
    (sf : τ.Agrees (view c) f f')
    (su : τ.has (mark c.ep) → FedEq c.inputs u u') :
    EntrySync (view c) τ (c.raw f u) ((c.shift τ.epochs).raw f' u') := /-impl-/ by
  simpa only [solve_cmp] using solve_sync hc hf hf' hu hu hu' hu' sf su su .cmp

theorem raw_real (hc : Ev c.Ok) (hf : BeamLF e f)
    (hu : disk c e u)
    (ru : FedReal c.inputs u) :
    EntryReal (view c) (c.raw f u) := /-impl-/ by
  simpa only [solve_cmp] using solve_real hc hf hu hu ru ru .cmp

/-- Raw uniqueness (no elliptic correction). -/
theorem raw_unique (hc : Ev c.Ok) (hf : BeamLF e f) (hu : disk c e u)
    {z : ℋ Entry} (hz : RawSolution c e 20 f u z) :
    (view c).EnvNull carrier (c.raw f u - z) := /-impl-/ by
  exact raw_versus hf hu (by rw [show (-15 : ℝ) = 5-20 by norm_num]; exact hz.bounds.env)
    hz.eqn (takes_of hz.ends.start)

/-- Raw reduction if there is no metric correction. -/
theorem act_raw_of_bound
    (hc : Ev c.Ok) (hf : BeamLF e f) (hu : disk c e u) (hv : disk c e v)
    (hd : (view c).Null (c.solve f u v .bound).low) :
    (view c).EnvNull carrier (c.solve f u v .act - c.raw f u) := /-impl-/ by
  have t := tickets hf hu hv
  have t' := tickets hf hu hu
  simpa only [solve_cmp] using! (t.record.raw_act t.room.toPatch hf).unique t.room.region
    (t'.record.raw_cmp t.room.toPatch hf) .full
    (hd.congr (Ev.all (sub_zero _).symm))
    (fun _ => Takes.initial_eq t.takes.1 t'.takes.2 .refl)

/-- On the diagonal the corrections vanish. -/
theorem solve_self (hc : Ev c.Ok) (hf : BeamLF e f) (hu : disk c e u) :
    (view c).EnvNull carrier (c.solve f u u .act - c.raw f u) ∧
    ∀ r : FieldTag, r.lowOnly → (view c).EnvNull carrier (c.solve f u u r) := /-impl-/
  raw_diagonal hf hu

theorem raw_zero (hc : Ev c.Ok) (hf : BeamLF e f) :
    (view c).EnvNull carrier (c.raw f 0) := /-impl-/
  raw_from_zero hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
