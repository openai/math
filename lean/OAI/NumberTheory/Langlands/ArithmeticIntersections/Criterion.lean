module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.StageTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Draft.Spans
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Axes.Power
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric
import OAI.NumberTheory.Langlands.LMS.Sequence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Anchor

/-! # Axis supplement: exact inside/outside criterion

Make explicit the scope of our standalone selection variant;
in particular the selected geometry really is specified by
powers, parallelism, and cleanliness. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open EN Arith ProbabilityTheory Filter

variable {K : LabelKit}

namespace GLift

variable {R : Arith} [HaveSys] [Coherent R] {N : Sky K R} (G : GLift N)
    [G.Sound] {v : R.Place} {A : Lab K}

theorem loc_in_range (t) (x : State (N.loc v) A) :
    ∀ᵐ ω ∂v.law, v.sections.rep (G.loc t v x) ω ∈ Set.range (G.fiber t ω).app := by
  have hb := G.blue
  have k := v.sections.toDisintegration.isClosed_rep_mem (.of_forall (fun ω => (G.fiber t ω).closed A))
  have h := k.preimage ((G.loc t v).continuous A)
  refine h.closure_subset (closure_mono ?_ ((N.evalGood v).dense_reg A x))
  intro z hz
  change ∀ᵐ ω ∂v.law, _ ∈ Set.range _
  exact .of_forall (fun ω => ⟨_, (G.eval t ω _ hz).symm⟩)

/-- Even for pairs. -/
theorem loc_law (t) (x y : State (N.loc v) A) :
    ∀ᵐ ω ∂v.law,
      let u := v.sections.rep (G.loc t v x) ω
      let z := v.sections.rep (G.loc t v y) ω
      displacement u z = gaussianReal 0 (dist u z ^ 2).toNNReal := by
  filter_upwards [G.loc_in_range t x, G.loc_in_range t y] with ω hx hy
  obtain ⟨_, ex⟩ := hx
  obtain ⟨_, ey⟩ := hy
  rw [← ex, ← ey]
  dsimp
  rw [G.fiberLaw, (G.fiber t ω).dist_sq]

end GLift

namespace Selection

/-- Standalone criterion theorem. -/
class Criterion : Prop where
  select {K : LabelKit} {o : Loom K} {B : Base} [HaveSun] [B.Valid]
    (S : Stage B o) : S.Valid → ∃ D : Draft S, D.Valid ∧ D.Spans

namespace Draft.Spans
variable {o : Loom K} {B : Base} [HaveSun] [Full B.R] {S : Stage B o}
    {D : Draft S} (h : D.Spans) (hv : D.Valid) {A : Lab K}

include h hv in
theorem gen_iff (x : ∀ t, B.R.generic (S.row t A)) :
    (∃ y, ∀ t, D.gen t y = x t) ↔ S.Woven x ∧
      (∀ t, GeoParallel ((D.gen t).line A) (x t)) ∧
      ∀ t, displacement 0 (x t) = gaussianReal 0 (dist (x t) 0 ^ 2).toNNReal := by
  have := hv.lift
  refine ⟨?_, fun e => h.gen _ e.1 e.2.1 e.2.2⟩
  rintro ⟨y, e⟩
  rw [← funext e]
  refine ⟨h.wovenGen y, fun _ => Print.parallel _ _, fun t => ?_⟩
  change displacement 0 (D.lift.gen t y) = _
  rw [dist_comm, ← (D.lift.gen t).map_zero A, D.lift.genLaw]
  erw [(D.gen t).dist_sq]

include h hv in
theorem loc_iff (v : B.R.Place) (x : ∀ t, v.system (S.row t A)) :
    (∃ y, ∀ t, D.loc t v y = x t) ↔ S.Woven x ∧
      (∀ t, GeoParallel ((D.loc t v).line A) (x t)) ∧
      ∀ t, ∀ᵐ ω ∂v.law, displacement 0 (v.sections.rep (x t) ω) =
        gaussianReal 0 (dist (v.sections.rep (x t) ω) 0 ^ 2).toNNReal := by
  have := hv.lift
  refine ⟨?_, fun e => h.loc _ _ e.1 e.2.1 e.2.2⟩
  rintro ⟨y, e⟩
  rw [← funext e]
  refine ⟨h.wovenLoc _ y, fun _ => Print.parallel _ _, fun t => ?_⟩
  filter_upwards [D.lift.loc_in_range t y] with ω hy
  obtain ⟨z, ez⟩ := hy
  change displacement 0 (v.sections.rep (D.lift.loc t v y) ω) =
    gaussianReal 0 (dist (v.sections.rep (D.lift.loc t v y) ω) 0 ^ 2).toNNReal
  rw [← ez, dist_comm, ← (D.lift.fiber t ω).map_zero A, D.lift.fiberLaw,
    (D.lift.fiber t ω).dist_sq]

open Axes

omit [HaveSun] in
variable (S) in
theorem power_anchor (hs : S.Valid) (A r t cs) :
    Power o.grid S.proto.toSGFun (fun u => S.anchor u A r) t cs :=
  power _ _ _ _ _ fun _ _ _ => hs.combines_anchor ..

include h

/-- Now in the axis formulation too (coherence: when this is
`OrdFrame.loom` use `glue_slot`, `bij_wire`, `initial_wire`, `spare_wire`). -/
theorem powers_gen (y : State D.sky.gen A) :
    ∃ s : Set Axis, sᶜ.Countable ∧ ∀ t m l, (∀ i ∈ l, i ∈ s) →
      Power o.grid S.proto.toSGFun (fun u => D.gen u y) t (route m l) :=
  powers _ _ _ (h.wovenGen y)

theorem powers_loc (v : B.R.Place) (y : State (D.sky.loc v) A) :
    ∃ s : Set Axis, sᶜ.Countable ∧ ∀ t m l, (∀ i ∈ l, i ∈ s) →
      Power o.grid S.proto.toSGFun (fun u => D.loc u v y) t (route m l) :=
  powers _ _ _ (h.wovenLoc _ y)

end Draft.Spans
end Selection
end OAI.NumberTheory.Langlands.ArithmeticIntersections
