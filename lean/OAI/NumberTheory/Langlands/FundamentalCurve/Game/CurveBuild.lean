module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FarAssay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.DoubleOrders
public import OAI.NumberTheory.Langlands.FundamentalCurve.Single
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Leg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Eval

/-! # Curve laws and assay dispatch -/

@[expose] public section
noncomputable section

/-! ### Assays -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2

variable [s.Play g.model]

section

variable [G.Top] [A.Top] [s.Gates g.model]

theorem OperatorRules.single_probed (h : g.OperatorRules s) :
    (g.single s).Probed (g.origin C₁) ((g.stage C₁).probe 1 s) :=
  h.single_localizes.umarks_probed

theorem CurveRules.line_probed (z : g.CurveRules s) (h : g.OperatorRules s)
    (res sep) :
    (g.line res s sep).Probed (g.board res sep C₁) ((g.stage C₁).probe 1 s) := by
  obtain ⟨p,q,d⟩ := (g.stage C₁).disjoint_columns
  refine ⟨g.boardRow p,g.boardRow q,?_⟩
  rw [funext (z.line_board res sep),g.coeff_boardRow,g.coeff_boardRow]
  exact h.single_localizes.assay d

end

variable [g.GraphRules] [G.Places] [G.CalibrationRules]
variable {γ : Ultrafilter G.Far}

theorem OperatorRules.double_probed (h : g.OperatorRules s)
    (esc : γ.toFilter ≤ Ground.Far.escape G) (e : g.Horizon γ)
    (p) : (g.double p).Probed (g.origin (two G.Z p)) (g.farProbe γ) := by
  let B := g.stage (two G.Z p)
  obtain ⟨l,r,d⟩ := B.disjoint_columns
  refine ⟨B.recordChart.step l,B.recordChart.step r,?_⟩
  rw [funext (g.double_on p),B.recordChart.base_step,B.recordChart.base_step]
  exact h.graph_assay esc e d

theorem CurveRules.plane_probed [ContinuousConstSMul G.Z G.Pt]
    (z : g.CurveRules s) (h : g.OperatorRules s)
    (esc : γ.toFilter ≤ Ground.Far.escape G) (e : g.Horizon γ)
    (res sep) :
    (g.plane res sep).Probed (g.board res sep C₂) (g.farProbe γ) := by
  obtain ⟨l,r,d⟩ := (g.stage C₂).disjoint_columns
  refine ⟨g.boardRow l,g.boardRow r,?_⟩
  rw [funext (z.plane_board res sep),g.coeff_boardRow,g.coeff_boardRow]
  exact h.graph_assay esc e d

end OAI.NumberTheory.Langlands.FundamentalCurve.Game

/-! ### Build -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2

open Sites Ground CategoryTheory

variable [G.Top] [A.Top] [s.Play g.model] [s.Gates g.model]
  [g.GraphRules] [G.Places] [G.OrbitRules] [G.IntersectionRules] [G.CalibrationRules]

/-- Construction through the basic curve laws.
Uses a prime escape for graph-order detection, **not** a horizon. -/
theorem build (h : g.OperatorRules s) (t : g.Triple s)
    {γ : Ultrafilter G.Far} (esc : γ.toFilter ≤ Far.escape G) :
    g.CurveRules s := by
  have sdesc (res a) : (g.curve res).Descends (c:=C₁) ((g.single s).ord a) :=
    h.single_descends (h.separated t) _
  have u (res sep a) : g.Along ((g.single s).ord a) ((g.line res s sep).ord a) :=
    fun X => (g.curve res).descend_on _ (sdesc res a) sep X
  have v (res sep a) : g.Along ((g.double ⊥).ord a) ((g.plane res sep).ord a) :=
    fun X => (g.curve res).descend_on _ (g.double_descends res a) sep X
  have uu (res sep a) := ((u res sep a).board).trans (h.single_on a)
  have vv (res sep a) := ((v res sep a).board).trans (g.double_on _ a)
  have sur := h.singleRules.single_chart.regular
  have dur := (g.double_chart ⊥).regular
  refine
    { toSingleRules := h.singleRules
      double := g.double_fracs
      double_chart := g.double_chart
      double_on := g.double_on
      double_regular := fun u => g.double_regular u
      playable := g.playable
      tubeLaw := fun r => g.tubeLaw r
      single_descends := sdesc
      double_descends := fun r => g.double_descends r
      laws := ?_
      line_chart := fun _ _ => along_chart (u _ _) sur
      plane_chart := fun _ _ => along_chart (v _ _) dur
      line_board := uu
      plane_board := vv }
  intro res sep
  specialize u res sep
  specialize v res sep
  refine
    { unary := along_fracs u sur h.singleRules.single.toLaw
      binary := along_fracs v dur (g.double_fracs ⊥).toLaw
      unary_inj := ?_
      binary_inj := ?_
      turn := fun a z => ((u a).sub _).eq_of_eq (u _) (h.singleRules.single_turn _ _)
      shift := fun a x y => ((v a).sub _).eq_of_eq (v _) (g.double_shift _ _ _)
      flip := fun a => ((v a).sub _).eq_of_eq (v _) (g.double_flip _)
      parallel := fun e => ((v _).sub _).bot (g.double_parallel e)
      transverse := fun o k => ((v _).sub _).eq_of_eq (u _) (h.transverse o k)
      triangle := ?_
      tube := fun X i j => (v (.single 1 0) ((g.curve res).point sep X (pair i j))).symm }
  · intro a b e
    have w := (uu res sep a).symm.trans ((congrArg (fun z => z.on (g.board res sep C₁)) e).trans
      (uu res sep b))
    exact le_antisymm (h.single_localizes.reads.reflects w.ge)
      (h.single_localizes.reads.reflects w.le)
  · intro a b e
    have w := (vv res sep a).symm.trans ((congrArg (fun z => z.on (g.board res sep C₂)) e).trans
      (vv res sep b))
    exact le_antisymm (h.graph_reflects esc w.ge) (h.graph_reflects esc w.le)
  · intro a b c e X i j l
    rw [v c,v a,v b]
    exact g.duo_triangle e i j l ((g.curve res).fiber X)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
