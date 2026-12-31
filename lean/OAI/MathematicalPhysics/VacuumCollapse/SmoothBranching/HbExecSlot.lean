module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CellData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecRay

/-!
# FEAS for bridge charts

At positive detuning parameters we need to compute slot data (Vr).
Interfaces:
* `DialExecAPI` at the level of the 1D clock problem;
* `SkillExecAPI` for actually computing at nearby metrics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
open Ultra Hb Feas
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Coordinates on the Euclidean plane -/

instance : Coords Side where
  Index := Fin 2
  get x := fun i => x i

instance : CoordSpace Side where
  add _ _ _ := rfl
  smul _ _ _ := rfl
  le x i := PiLp.norm_apply_le x i
  bound x r hr h := by
    have hh (i : Fin 2) : ‖x i‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) (h i) _
    have e := EuclideanSpace.norm_sq_eq x
    rw [Fin.sum_univ_two] at e
    nlinarith [hh 0, hh 1]
  surj y := ⟨WithLp.toLp 2 y, fun _ => rfl⟩

namespace Feas.Comp
open scoped FilterAll
variable {P : Plan} {W : Work}

lemma side_apply {x : Var Side} (h : Comp P W x) (i : Hy (Fin 2)) : Comp P W (x i) :=
  h.get i

lemma of_side {x : Var Side} (h : ∀ i : Fin 2, Comp P W (x i)) : Comp P W x :=
  Comp.fixed h

lemma side_vec {x : Var Side} (h : Comp P W x) : Comp P W x.ofLp :=
  Comp.pi (fun i => h.side_apply i)

lemma side_mk {x : Var (V 2)} (h : Comp P W x) :
    Comp P W (show Side from WithLp.toLp 2 x) :=
  of_side (fun i => h.app i)

lemma bp {a : Var ℝ} {p q : Var Side} (ha : Comp P W a)
    (hp : Comp P W p) (hq : Comp P W q) : Comp P W (Hb.bp a p q) :=
  (ha.pair hp).pair hq

lemma hb_axis {a : Var ℝ} (ha : Comp P W a) : Comp P W (Hb.axis a) :=
  ha.bp .zero .zero

private lemma ends (s : Hy End) : Ev (s = .stable) ∨ Ev (s = .unstable) :=
  ev_or.mp (.of_forall (by intro; cases s <;> simp))

lemma wing {a : Var ℝ} {p : Var Side} (ha : Comp P W a) (hp : Comp P W p) (s : Hy End) :
    Comp P W (Hb.wing s a p) := by
  rcases ends s with e|e
  · exact (ha.bp hp .zero).congr (here_all by dsimp; rw [¡e]; rfl)
  · exact (ha.bp .zero hp).congr (here_all by dsimp; rw [¡e]; rfl)

lemma hb_side {u : Var BP} (hu : Comp P W u) (s : Hy End) :
    Comp P W (Hb.side s u) := by
  rcases ends s with e|e
  · exact hu.fst.snd.congr (here_all by dsimp; rw [¡e]; rfl)
  · exact hu.snd.congr (here_all by dsimp; rw [¡e]; rfl)

end Feas.Comp

namespace Hb

open Param (YY)
open CPU Set
open Bichar hiding Phase

/-! ## Clock problem -/

class DialExecAPI [DialRecipe] : Prop where
  compute [Session] {p : Precision} {W : Work}
      {q : Hy Dial} (hq : Std YY q) (hr : Ev (DialRecipe.ready q))
      {f : Var (ℝ → ℝ)} (ha : Here W (q.accepts f))
      (hf : ∀ ⦃W' : Work⦄, W' ⊒[model] W → ∀ a : Var ℝ, Comp (plan p) W' a →
        Here W' (a ∈ q.domain) → Comp (plan p) W' (f a))
      (s : Hy End) {D a : Var ℝ} (hD : Comp (plan p) W D) (hx : Comp (plan p) W a)
      (ho : Here W (q.On s D a))
      (hn : Here W (1 ≤ 10^6 * (model.index : ℝ) * D)) :
    Comp (plan p) W (q.clock f s D a)

/-! ## Computing on metrics -/

section

variable [Session]

/-- Request for chart data. Through this API the reference metric, setting,
etc. are fixed across the workload, standard at the YY level. -/
structure Setting.Request [Skill] (p : Precision) (W : Work)
    (s : Hy Setting) (P : Hy ℝ) (U : Hy (Set (V 4))) (g₀ : Hy Met) (g : Var Met) : Prop where
  setting : Std YY s
  ref : Std YY g₀
  length : Std YY P
  region : Std YY U
  ready : Ev (Skill.ready s P)
  pass : Ev (s.pass g₀)
  keep : Ev (s.keep ⊆ U)
  scenery : ∀ [Point], Active W → Scenery 70 g₀ U g
  metric : MetricOracle p W g U
  period : Comp (plan p) W P

lemma Setting.Request.mono [Skill] {p : Precision} {W W' : Work}
    {s : Hy Setting} {P : Hy ℝ} {U : Hy (Set (V 4))} {g₀ : Hy Met} {g : Var Met}
    (h : Setting.Request p W s P U g₀ g) (hr : W' ⊒[model] W) :
    Setting.Request p W' s P U g₀ g :=
  { h with
    scenery := fun a => h.scenery (a.up hr)
    metric := h.metric.mono hr
    period := h.period.mono hr }

/-- Computable and in range, for positive detuning parameters. -/
structure Detuning (p : Precision) (W : Work) (w : Var Window) (D : Var ℝ) : Prop where
  comp : Comp (plan p) W D
  large : Here W (1 ≤ 10^6 * (model.index : ℝ) * D)
  small : Here W (D ≤ w.bound)

lemma Detuning.mono {p : Precision} {W W' : Work} {w : Var Window} {D : Var ℝ}
    (h : Detuning p W w D) (hr : W' ⊒[model] W) : Detuning p W' w D :=
  ⟨h.comp.mono hr, h.large.mono hr, h.small.mono hr⟩

structure Chart.Access (p : Precision) (W : Work) (w : Var Window) (c : Var Chart) : Prop where
  coords {x : Var Phase} (hx : Comp (plan p) W x) (hw : Here W (x ∈ w.domain)) :
    Comp (plan p) W (c.coords x)
  ray {x : Var BP} (hx : Comp (plan p) W x) (hw : Here W (‖x‖ ≤ w.outer)) :
    Comp (plan p) W (c.ray x)
  gauge {x : Var BP} (hx : Comp (plan p) W x) (hw : Here W (‖x‖ ≤ w.outer)) :
    Comp (plan p) W (c.gauge x)
  step {x : Var BP} (hx : Comp (plan p) W x) (hw : Here W (‖x‖ ≤ w.r)) :
    Comp (plan p) W (c.step x)
  d : Comp (plan p) W c.d
  exponent : Comp (plan p) W c.exponent
  clock (s : Hy End) {D : Var ℝ} (hD : Detuning p W w D)
      {a : Var ℝ} (ha : Comp (plan p) W a) (hw : Here W (|a| ≤ w.r)) :
    Comp (plan p) W (c.clock s D a)

structure Address.Access (p : Precision) (W : Work) (c : Var Cell) (P : Hy ℝ)
    (g : Var Met) (s : Hy End) (a : Var Address) : Prop where
  x : Comp (plan p) W a.x
  direction : Comp (plan p) W (a.direction c P g s)
  screen : Comp (plan p) W (a.screen c P g s)
  value {D : Var ℝ} (hD : Detuning p W c.win D) : Comp (plan p) W (a.value c P s D)

/-- What can be computed with a prepared cell. As usual, for use with
refinements apply to `Setting.Request.mono`. -/
structure Cell.Access (p : Precision) (W : Work)
    (P : Hy ℝ) (U : Hy (Set (V 4))) (g₀ : Hy Met) (g : Var Met)
    (c₀ : Hy Cell) (c : Var Cell) : Prop where
  chart : Chart.Access p W c.win c.chart
  turn {x : Var Phase} (hx : Comp (plan p) W x) (hw : Here W (x ∈ c.win.domain)) :
    Comp (plan p) W (c.turn x)
  dir {u : Var BP} (hu : Comp (plan p) W u) (hw : Here W (‖u‖ ≤ c.win.outer)) :
    Comp (plan p) W (c.dir u)
  address {s : Hy End} {a₀ : Hy Address} {a : Var Address}
      (h₀ : Std YY a₀)
      (hg : Ev (a₀.Good c₀ P g₀ s)) (hw : Ev (a₀.within c₀ P g₀ s U))
      (hx : Comp (plan p) W a.x)
      (hn : ∀ [Point], Active W → NearStd YY a₀ a) :
    Address.Access p W c P g s a
  reader {s : Hy End} {z₀ : Hy (V 4)} {z : Var (V 4)} {b : Hy Reader}
      (hb : Std YY b) (h₀ : Std YY z₀)
      (hp : Ev (b.Pass c₀ P g₀ s z₀)) (hw : Ev (b.within c₀ P g₀ s U))
      (hz : Comp (plan p) W z)
      (hn : ∀ [Point], Active W → NearStd YY z₀ z) :
    Address.Access p W c P g s (b.address c P g s z)

lemma Cell.Access.phase {p : Precision} {W : Work} {P : Hy ℝ}
    {U : Hy (Set (V 4))} {g₀ : Hy Met} {g : Var Met} {c₀ : Hy Cell} {c : Var Cell}
    (h : Cell.Access p W P U g₀ g c₀ c)
    {s : Hy End} {z₀ : Hy (V 4)} {z : Var (V 4)} {b : Hy Reader}
    (hb : Std YY b) (h₀ : Std YY z₀)
    (hp : Ev (b.Pass c₀ P g₀ s z₀)) (hw : Ev (b.within c₀ P g₀ s U))
    (hz : Comp (plan p) W z)
    (hn : ∀ [Point], Active W → NearStd YY z₀ z)
    {D : Var ℝ} (hD : Detuning p W c.win D) :
    Comp (plan p) W (b.phase c P g s D z) :=
  (h.reader hb h₀ hp hw hz hn).value hD

end

class SkillExecAPI [Skill] : Prop where
  compute [Session] {p : Precision} {W : Work}
      {s : Hy Setting} {P : Hy ℝ} {U : Hy (Set (V 4))} {g₀ : Hy Met} {g : Var Met}
      (h : Setting.Request p W s P U g₀ g) :
    Cell.Access p W P U g₀ g (s.cell g₀) (s.cell g)

namespace Setting.Request
export Hb.SkillExecAPI (compute)
end Setting.Request

end Hb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
