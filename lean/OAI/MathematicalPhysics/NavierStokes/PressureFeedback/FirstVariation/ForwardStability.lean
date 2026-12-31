module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FirstVariation.WeightsForForwardStability
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.RecognitionOfMotionVariations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Forward stability

Paper III RF.e and RF.m1. Compare the actual first variation to
a trial variation: one script combining the two switched interactions.
The `Scene` specifies assumptions; notably, nominal accuracy in
tight gauge against **seeded** center.

We bootstrap down the error budget: transmission of
errors to neighboring layers always improves the budget (this is
where the weights are important); within each layer we can sharpen
using the pivot estimate.

The root deformation is to match accurately early on. We allow its
error to depend on the returned stress itself; thus, within the same
bootstrap, we'll use the suppression of that stress early.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.FirstVariation

open Analysis.AsymptoticField Expo DifferentialLayer SymbolAlgebra
open LayerSplice (Inputs Outputs result lin)

variable [p : Params] [Scale] {D : Dom Ang}

@[expose] public section

/-! ## Setting up the trial variation -/

/-- Both the leading response and the actual first variation. -/
structure Draft (D : Dom Ang) extends Arena D where
  C : DifferentialLayer.Frame (A D) J
  b : Stack.Seed (A D)
  u : DifferentialLayer.Run (FirstVariation.Tgt (A D)) J
  σ : ℝ
  pulse : DifferentialLayer.Vec (A D)
  e : Early D J
  f : Fast D
  l : Late D J

namespace Draft

variable (H : Draft D)

abbrev cell := H.stack.cell

/-- Actual inputs. -/
def input (i : Layer) := NonlinearStack.dataAt (Stack.dual H.stack) H.u i

/-- Unseeded center. We might as well drop the center
launch since it doesn't affect the linearization. -/
def center (i : Layer) : LayerSplice.Inputs (A D) := (H.C.F i.castSucc, 0, 0, H.C.X i)

/-- Early input: deformation and state. -/
def E (i : Layer) : LayerSplice.Inputs (A D) := (H.e.F i.castSucc, 0, 0, H.e.X i)

/-- Fast input (final layer): actuator and state. -/
def fast : LayerSplice.Inputs (A D) := (0, 0, H.pulse, H.f.X)

/-- Late input: stress and state, in physical prices. -/
def Lraw (i : Layer) : LayerSplice.Inputs (A D) :=
  (0, Fin.lastCases 0 (fun j => H.l.S j.succ) i, 0, H.l.X i)

/-- Late input in cell prices. -/
def L (i : Layer) := H.scale i • H.Lraw i

/-- The three parts of the trial variation together. -/
def script (i : Layer) := H.E i + (if i = last then H.fast else 0) + H.L i

end Draft

/-- Uniform context for comparing a trial to a solution, given the
layer estimates and nominal solver guarantees. The variation's launch
should match very accurately; on the root deformation we impose a
feedback condition from stress, with late discount. -/
structure Scene (D : Dom Ang) extends Draft D where
  trial : Trial probe stack C (k last) rise b pulse e f l σ
  seed : SeedOK (k last) b
  done : NonlinearStack.Done (Stack.dual stack) (Fin.last _) u
  center_ok (i) : Center toArena.tight (toDraft.center i) fee
  near (i) : Near toArena.tight (FirstVariation.base (toDraft.input i))
    (toDraft.center i + seedAt b i)
    (-target - 5 * margin)
  pivot (i) : Coercive (stack.cell i) (C.F i.castSucc) (C.X i).1 (toArena.meter i) fee
    (FirstVariation.var (u.X i) - (toDraft.script i).2.2.2)
  CF_quiet : DifferentialLayer.DPred (A.Indep probe) (C.F last.castSucc)
  v_quiet : DifferentialLayer.VPred (A.Indep probe) (C.X last).1
  F_quiet : DifferentialLayer.DPred (A.Indep probe) (FirstVariation.var (u.F last.castSucc))
  S_quiet : DifferentialLayer.MPred (A.Indep probe) (FirstVariation.var (u.S last.castSucc))
  launch (i) : (toArena.meter i).vec.B
    (FirstVariation.var (u.m i) - if i = last then pulse else 0) (σ - p.B 818)
  feedback (z) : σ ≤ z →
    (toArena.low 0).mat3.B (FirstVariation.var ((Stack.dual stack).stress u 0)) (z - p.B 819) →
    (toArena.low 0).defo.B (FirstVariation.var (u.F 0) - e.F 0) (z - target - 4 * margin)

end

namespace Scene

open Draft
variable (H : Scene D)

section Preparation

/-- Linearization at frozen center. -/
abbrev atCenter (i : Layer) := linear (H.cell i) (H.center i)

/-- Trial output: linearization on the script in presence of seed. -/
def out (i : Layer) :=
  linear (H.cell i) (H.center i + seedAt H.b i) (H.script i)

/-- Demands on this local trial output: tiny residual and stress
matching the late return up to an error (which will be tiny in
physical units). -/
structure Fits (i : Layer) : Prop where
  res : (H.meter i).state.B (H.out i).2.2 (H.σ - target - 4 * margin)
  stress : (plain D).mat3.B ((H.out i).2.1 - H.scale i • H.l.S i) (H.σ + 200 * fee)

theorem early : EarlyOK probe H.stack H.C (H.σ + fee) H.e :=
  H.trial.1

theorem late : LateOK probe H.stack H.C H.rise (H.σ + fee) H.l :=
  H.trial.2.1

theorem pair : Crossing probe (H.cell last) (k last) H.rise (H.stack.ei last.castSucc)
    (H.C.F last.castSucc) (H.C.X last).1 H.b H.pulse
    (H.e.F last.castSucc) (H.e.X last).1 H.f (H.l.X last) (H.l.S last) (H.σ + fee) :=
  H.trial.2.2

theorem actual (i : Layer) :
    FirstVariation.var (LayerSplice.result (H.cell i).dual (H.input i)) =
      (FirstVariation.var (H.u.F i.succ), FirstVariation.Stereo.var (H.u.S i.castSucc), 0) := by
  have hi := Fin.le_last i.succ
  exact Prod.ext (congrArg FirstVariation.var (H.done.F i hi).symm)
    (Prod.ext (congrArg FirstVariation.var (H.done.S i hi).symm)
    (show FirstVariation.var _ = 0 from
      (congrArg FirstVariation.var (H.done.res i hi)).trans FirstVariation.var_zero))

theorem var_supplied (i : Layer) :
    (FirstVariation.var (H.input i)).2.1 = H.scale i • FirstVariation.var
      ((Stack.dual H.stack).stress H.u i.succ) := by
  change FirstVariation.var ((Stack.dual H.stack).supplied H.u i) = _
  rw [← (Stack.scale_supplied (Stack.dual H.stack))]
  ext a b : 1
  simp [Arena.scale, sq]

theorem physical (j) :
    FirstVariation.Stereo.var ((Stack.dual H.stack).stress H.u j) =
      H.stack.ell j ^ 2 • FirstVariation.var (H.u.S j) := by
  ext a b : 1
  simp [Stack.stress, sq]

theorem script_F (i : Layer) : (H.script i).1 = H.e.F i.castSucc := by
  unfold script
  split <;> simp [fast, L, Lraw, E]

theorem script_S (i : Layer) : (H.script i).2.1 = H.scale i • (H.Lraw i).2.1 := by
  unfold script
  split <;> simp [fast, L, E]

theorem script_m (i : Layer) :
    (H.script i).2.2.1 = if i = last then H.pulse else 0 := by
  unfold script
  split <;> simp [fast, L, Lraw, E]

theorem L_last :
    H.L last = (0, 0, 0, H.scale last • H.l.X last) := by
  simp [L, Lraw, last]

theorem LX_quiet : DifferentialLayer.SPred (A.Indep probe) (H.scale last • H.l.X last) := by
  have hs : A.Indep probe (H.scale last) := by
    rw [Arena.scale, sq, H.freq]
    exact (A.indep_const ..).mul (A.indep_const ..)
  exact ⟨fun a => hs.mul (H.late.X_quiet.1 a), hs.mul H.late.X_quiet.2⟩

theorem center_plain [Separated p] (i : Layer) : Center (plain D) (H.center i) fee :=
  ⟨rfl, Carry.ins (fun _ h => Gauge.B.probe_norm h H.wall_edges.2) (H.center_ok i).size⟩

/-! ### Frozen inputs -/

theorem E_plain (i : Layer) : (plain D).ins.B (H.E i) (H.σ + fee) :=
  ⟨H.early.F_le _, Gauge.zero _, Gauge.zero _, H.early.X_le _⟩

theorem L_after (i : Layer) :
    (A.amp (after H.rise)).ins.B (H.L i) (2 * k i + (H.σ + fee)) := by
  apply smul_ins (H.scale_bound i)
  unfold Lraw
  refine ⟨Gauge.zero _, ?_, Gauge.zero _, H.late.X_le i⟩
  cases i using Fin.lastCases with
  | last => simpa using Gauge.zero _
  | cast j => simpa using H.late.S_le j.succ

theorem pulse_plain :
    (plain D).vec.B H.pulse (tau + (H.σ + fee)) :=
  H.pair.pulse_le

theorem wave_rise :
    (A.amp H.rise).state.B H.f.X (tau + (H.σ + fee)) :=
  H.pair.X_le

omit [p : Params] [Scale] in
theorem lin_proj {A : Type} [CommRing A] [Algebra ℚ A]
    (c : DifferentialLayer.Cell A) (x y : LayerSplice.Inputs A) :
    (linear c x y).2.2 = c.lin x.1 x.2.2.2.1 y.1 y.2.1 y.2.2.1 y.2.2.2 := by
  unfold linear; rfl

theorem E_res (i : Layer) : (H.atCenter i (H.E i)).2.2 = 0 :=
  (lin_proj ..).trans (H.early.eqn i)

theorem E_child (i : Layer) : (H.atCenter i (H.E i)).1 = H.e.F i.succ := by
  unfold atCenter linear; exact H.early.child i

theorem Lraw_eqs (i : Fin J) :
    (H.atCenter i.castSucc (H.Lraw i.castSucc)).2.2 = 0 ∧
      (H.atCenter i.castSucc (H.Lraw i.castSucc)).2.1 = H.l.S i.castSucc := by
  rw [Lraw, Fin.lastCases_castSucc]
  exact ⟨(lin_proj ..).trans (H.late.eqn i), by unfold atCenter linear; exact H.late.stress i⟩

theorem out_eq {i : Layer} (hi : i ≠ last) :
    H.out i = H.atCenter i (H.E i) + H.atCenter i (H.L i) := by
  rw [out, seedAt_zero hi, add_zero, script, ite_eq_right hi, add_zero]
  exact linear_add ..

variable [Separated p]

theorem E_meter (i : Layer) : (H.meter i).ins.B (H.E i) H.σ := by
  have h : (H.low i).ins.B (H.E i) H.σ := by
    refine (enter ?_).ins (H.E_plain i)
    rf_rates H.toArena [spacing i]
  by_cases hi : i = last
  · subst i
    exact ⟨enter_quiet.defo h.1 H.early.F_quiet, Gauge.zero _, Gauge.zero _,
      enter_quiet.state h.2.2.2 H.early.X_quiet⟩
  rw [H.meter_eq hi]
  exact h

theorem L_meter (i : Layer) : (H.meter i).ins.B (H.L i) H.σ := by
  have h : (H.low i).ins.B (H.L i) H.σ := by
    refine (slide ?_).ins (H.L_after i)
    rf_rates H.toArena [spacing i]
  by_cases hi : i = last
  · subst i
    rw [H.L_last] at h ⊢
    exact ⟨Gauge.zero _, Gauge.zero _, Gauge.zero _, enter_quiet.state h.2.2.2 H.LX_quiet⟩
  rw [H.meter_eq hi]
  exact h

public theorem fast_meter : (H.meter last).ins.B H.fast H.σ := by
  have c : CarryOn (tone probe) (A.amp H.rise) (tau + (H.σ + fee)) (H.meter last) H.σ := by
    intro x h q
    rw [Arena.meter, A.window_iff, A.osc_eq, q, sub_zero]
    refine ⟨Gauge.zero _, slide ?_ h⟩
    rf_rates H.toArena []
  refine ⟨Gauge.zero _, Gauge.zero _, (enter_window ?_ ?_).vec H.pulse_plain,
    c.state H.wave_rise H.pair.X_tone⟩
  · rf_rates H.toArena [spacing last]
  · rf_rates H.toArena []

/-- The trial variation is bounded within budget in our errors norm. -/
theorem bounded (i : Layer) : (H.meter i).ins.B (H.script i) H.σ := by
  refine ((H.E_meter i).add ?_).add (H.L_meter i)
  split
  · subst i; exact H.fast_meter
  · exact Gauge.zero _

/-- On layers before the final one, the trial meets the matching
conditions by linear superposition, with stress error due to the
early cascade. -/
theorem fits_short (i : Fin J) : H.Fits i.castSucc := by
  let j := i.castSucc
  have e : H.out j =
      H.atCenter j (H.E j) + H.scale j • H.atCenter j (H.Lraw j) :=
    (H.out_eq i.castSucc_ne_last).trans (congrArg _ (H.linear_scale ..))
  constructor
  · rw [e, Prod.snd_add, Prod.snd_add, Prod.smul_snd, Prod.smul_snd,
      H.E_res, (H.Lraw_eqs i).1, smul_zero, add_zero]
    exact Gauge.zero _
  · rw [e, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, (H.Lraw_eqs i).2,
      add_sub_cancel_right]
    exact ((H.plain_ok j).bound (H.center_plain j) (H.E_plain j)).2.1.mono (by lintrop [])

/-- The error in matching the forward child deformation is
concentrated late, at this layer's scale (not the child's). -/
theorem fits_child {i : Layer} (hi : i ≠ last) :
    (A.amp (after H.rise)).defo.B ((H.out i).1 - H.e.F i.succ) (H.σ + 2 * k i + 200 * fee) := by
  rw [H.out_eq hi, Prod.fst_add, H.E_child, add_sub_cancel_left]
  exact ((H.amp_ok i H.good.after).bound (H.center_plain i) (H.L_after i)).1.mono
    (by lintrop [])

end Preparation

/-!
## Trial fit through the pair

On the last layer, the trial-output expansion has

* the early output at center (no seed),
* the mixed interaction of the early input with the seed, including
  the growing wave,
* that of the leading growing wave with the seed, including the
  late return.

This is an **accurate** expansion through the growth, not just a
formal leading-order computation. We bound errors using the `half`
weight and the cell module remainder estimates.

The trial hypothesis ensures the second mixed term solves the residual
equation only on probe-average; it is important that the rest of this
residual is acceptable (we estimate the whole probe fluctuation there).
-/

section Pair

/-! ### Probe algebra -/

theorem stress_quiet : DifferentialLayer.MPred (A.Indep probe) (H.out last).2.1 := by
  intro i j
  unfold out linear LayerSplice.lin Cell.linStress
  exact H.avg_quiet _

theorem slip (F v i) :
    A.avg probe ((H.cell last).fSlip F v i) =
      (H.cell last).fSlip F (A.avg probe ∘ v) i := by
  unfold Cell.fSlip Matrix.mulVec dotProduct
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => (H.avg_quiet (F.1 i j)).avg_mul _)

/-- The fast wave term alone makes no stress contribution. -/
theorem slip_cancel (F) {v w} (hv : DifferentialLayer.VPred (A.Indep probe) v)
    (hw : DifferentialLayer.VPred (tone probe) w) : (H.cell last).linStress F v 0 0 w = 0 := by
  let c := H.cell last
  have a (i) : A.Indep probe (c.fSlip F v i) := by
    unfold A.Indep
    rw [H.slip, show A.avg probe ∘ v = v from funext hv]
  have b (i) : A.avg probe (c.fSlip F w i) = 0 := by
    rw [H.slip, show A.avg probe ∘ w = 0 from funext hw]
    simp [Cell.fSlip]
  have z : c.fSlip 0 v =
    0 := by simp [Cell.fSlip, Cell.parent_zero]
  ext i j : 1
  rw [Cell.linStress, z, zero_add, zero_add, Matrix.map_apply, H.final_avg]
  change c.avg (A.avg probe
     (c.fSlip F v i * c.fSlip F w j + c.fSlip F w i * c.fSlip F v j)) = 0
  rw [mul_comm (c.fSlip F w i), map_add, (a i).avg_mul, (a j).avg_mul, b, b]
  simp

theorem fast_stress : (H.atCenter last H.fast).2.1 = 0 := by
  unfold atCenter linear
  exact H.slip_cancel _ H.v_quiet H.pair.X_tone.1

theorem late_quiet :
    DifferentialLayer.SPred (A.Indep probe) (H.atCenter last (H.L last)).2.2 := by
  rw [H.L_last, atCenter, lin_proj]
  have g := H.quiet
  exact g.lin H.CF_quiet H.v_quiet
    ⟨fun _ _ => g.zero, fun _ _ => g.zero⟩ (fun _ _ => g.zero) (fun _ => g.zero) H.LX_quiet

/-! ### The mixed interactions -/

def leading : LayerSplice.Inputs (A D) := (0, 0, 0, H.f.lead)

/-- Interaction with the seed; `y` varies the center and `t` varies
the seed. -/
abbrev mix (y t : LayerSplice.Inputs (A D)) :=
  square (H.cell last) (H.center last) y (seedAt H.b last) t

/-- First interaction: the wave switch. -/
abbrev start := H.mix (H.E last) H.fast

/-- Second interaction: the return switch. -/
abbrev finish := H.mix H.leading (H.L last)

omit [p : Params] [Scale] in
theorem square_res {A : Type} [CommRing A] [Algebra ℚ A] (c : DifferentialLayer.Cell A)
    (F G X Y m Z n W) :
    (square c (F, 0, 0, X) (G, 0, 0, Y) (0, 0, m, Z) (0, 0, n, W)).2.2 =
      FirstVariation.Stereo.var (c.dual.lin (FirstVariation.both F G)
        (FirstVariation.both X.1 Y.1) 0 0 (FirstVariation.both m n) (FirstVariation.both Z W)) := by
  unfold square linear; rfl

omit [p : Params] [Scale] in
theorem square_stress {A : Type} [CommRing A] [Algebra ℚ A] (c : DifferentialLayer.Cell A)
    (F G X Y m Z n W) :
    (square c (F, 0, 0, X) (G, 0, 0, Y) (0, 0, m, Z) (0, 0, n, W)).2.1 =
      FirstVariation.Stereo.var (c.dual.linStress (FirstVariation.both F G)
        (FirstVariation.both X.1 Y.1) 0 0 (FirstVariation.both Z.1 W.1)) := by
  unfold square linear; rfl

theorem start_res : H.start.2.2 = 0 := by
  rw [start, mix, center, E, seedAt_last, fast, square_res, H.pair.eqn, FirstVariation.var_zero]

theorem finish_tone : DifferentialLayer.SPred (tone probe) H.finish.2.2 := by
  rw [finish, mix, center, leading, seedAt_last, H.L_last, square_res]
  exact H.pair.cross

variable [Separated p]

theorem finish_stress :
    (plain D).mat3.B (H.finish.2.1 - H.scale last • H.l.S last) H.σ := by
  rw [finish, mix, center, leading, seedAt_last, H.L_last, square_stress]
  exact H.pair.stress.mono (by lintrop [spacing last])

/-! ### Error estimates with intermediate weight -/

abbrev halfway := A.amp (D := D) H.half

omit [Separated p] in
theorem fast_err :
    (plain D).ins.B (H.fast - H.leading) (tau + (H.σ + fee)) :=
  ⟨Gauge.refl .., Gauge.refl .., H.pulse_plain.sub (Gauge.zero _), H.pair.err_le⟩

theorem leading_bound : H.halfway.ins.B H.leading (H.σ - blank / 5) := by
  refine ⟨Gauge.zero _, Gauge.zero _, Gauge.zero _, ?_⟩
  apply Gauge.B.of_sub _ ((slide ?_).state H.wave_rise)
  · exact (enter (by rf_rates H.toArena [spacing last])).state H.fast_err.2.2.2.symm
  · rf_rates H.toArena [spacing last]

theorem rest_bound :
    H.halfway.ins.B (H.fast - H.leading + H.L last) (H.σ - 9 * blank / 10) := by
  refine ((enter ?_).ins H.fast_err).add ((slide ?_).ins (H.L_after last))
  · rf_rates H.toArena [spacing last]
  · rf_rates H.toArena [spacing last]

theorem E_bound :
    H.halfway.ins.B (H.E last) (H.σ + fee) :=
  (enter (by rf_rates H.toArena [])).ins (H.E_plain last)

theorem halfway_ok :
    Admissible (H.cell last) (plain D) H.halfway fee solverGap :=
  H.amp_ok _ H.half_good

omit [Scale] in
theorem small_seed : tau + fee ≤ 0 :=
  by lintrop [spacing last]

omit [p : Params] [Separated p] [Scale] in
/-- Assemble the errors in changing center, twice to first order
(with the two interaction terms), once to zeroth order. -/
theorem combine {A : Type} [NormedCommRing A]
    {c s : LayerSplice.Inputs A → LayerSplice.Outputs A} (hc : ∀ a b, c (a + b) = c a + c b)
    (hs : ∀ a b, s (a + b) = s a + s b)
    {e f q l : LayerSplice.Inputs A} {w v : LayerSplice.Outputs A}
      {g : Gauge (LayerSplice.Outputs A)} {r}
    (he : g.B (s e - c e - (w - c f)) r)
    (hq : g.B (s q - c q - (v - c l)) r)
    (hr : g.B (s (f - q + l) - c (f - q + l)) r) :
    g.B (s (e + f + l) - (c e + w + v)) r := by
  let t := f - q + l
  have e₁ : q + t = f + l := by simp [t, ← add_assoc]
  have e₂ : c t = c f + c l - c q := eq_sub_of_add_eq' (by rw [← hc, e₁, hc])
  rw [add_assoc, ← e₁, hs, hs]
  change g.B (s e + (s q + s t) - (c e + w + v)) r
  change g.B (s t - c t) r at hr
  convert (he.add hq).add hr using 1
  rw [e₂]; abel

/-- Proposed expansion (through the two mixed interactions). -/
def expansion : LayerSplice.Outputs (A D) :=
  H.atCenter last (H.E last) + H.start + H.finish

theorem accurate :
    H.halfway.outs.B (H.out last - H.expansion) (H.σ + tau - 4 * blank / 5) := by
  have g := H.halfway_ok
  have x := H.center_plain last
  have s := H.seed.plain last
  have le := small_seed.trans g.nn
  rw [out, script, ite_eq_left rfl, expansion]
  refine combine (linear_add _ _) (linear_add _ _) (q := H.leading) ?_ ?_ ?_
  · exact (g.mixed_err x s le H.E_bound rfl H.fast).mono
      (by lintrop [spacing last])
  · exact (g.mixed_err x s le H.leading_bound rfl (H.L last)).mono
      (by lintrop [spacing last])
  · exact (g.change_center x s le H.rest_bound).mono (by lintrop [])

/-! ### Matching -/

/-- The first mixed output contributes very little to stress: its
large part comes from pure probe oscillations and has zero average. -/
theorem start_stress :
    (plain D).mat3.B H.start.2.1 H.σ := by
  have g := H.plain_ok last
  have h := g.mixed_bound (H.center_plain last) (H.seed.plain last)
    small_seed (H.E_plain last) rfl H.fast
  apply Gauge.B.of_sub _ (H.fast_stress.symm ▸ Gauge.zero _)
  exact h.2.1.mono (by lintrop [spacing last])

theorem expansion_stress :
    (plain D).mat3.B (H.expansion.2.1 - H.scale last • H.l.S last) (H.σ + 200 * fee) := by
  simp only [expansion, Prod.snd_add, Prod.fst_add]
  rw [add_sub_assoc]
  have h := (H.plain_ok last).bound (H.center_plain last) (H.E_plain last)
  have le : H.σ ≤ H.σ + 200 * fee := by lintrop []
  exact ((h.2.1.mono (by lintrop [])).add (H.start_stress.mono le)).add
    (H.finish_stress.mono le)

theorem extract {x y}
    (h : H.halfway.B (x - y) (H.σ + tau - blank / 10))
    (hx : tone probe x) (hy : A.Indep probe y) :
    (H.meter last).B x (H.σ - target - 4 * margin) := by
  rw [Arena.meter, A.window_iff, hx]
  have e : A.osc probe x = A.osc probe (x - y) := by
    rw [map_sub, A.osc_eq probe y, hy, sub_self, sub_zero]
  refine ⟨Gauge.zero _, e.symm ▸ slide ?_ (Gauge.B.amp_osc h probe)⟩
  rf_rates H.toArena []

/-- The residual here need not be small in plain norm: the
second mixed output is only exact on probe-average. Its oscillatory
residual is harmless in the growing probe gauge because it's a
cross term with the small nominal seed. -/
theorem expansion_res :
    (H.meter last).state.B H.expansion.2.2 (H.σ - target - 4 * margin) := by
  simp only [expansion, Prod.snd_add, H.start_res, H.E_res, add_zero, zero_add]
  have h : H.halfway.outs.B (H.finish - H.atCenter last (H.L last))
      (H.σ + tau - blank / 10) :=
    (H.halfway_ok.mixed_bound (H.center_plain last) (H.seed.plain last)
      small_seed H.leading_bound rfl (H.L last)).mono (by lintrop [])
  exact ⟨fun i => H.extract (h.2.2.1 i) (H.finish_tone.1 i) (H.late_quiet.1 i),
    H.extract h.2.2.2 H.finish_tone.2 H.late_quiet.2⟩

theorem fits_last : H.Fits last := by
  constructor
  · refine Gauge.B.of_sub ?_ H.expansion_res
    refine (slide_window ?_ ?_).state H.accurate.2.2
    · rf_rates H.toArena [spacing last]
    · rf_rates H.toArena []
  · refine Gauge.B.trans ?_ H.expansion_stress
    refine (leave ?_).mat H.accurate.2.1
    rf_rates H.toArena [spacing last]

/-- Trial matching on every layer. -/
theorem fits (i : Layer) : H.Fits i :=
  Fin.lastCases H.fits_last H.fits_short i

end Pair

/-! ## Bootstrap -/

/-- Input variation errors. -/
abbrev errors (i : Layer) := FirstVariation.var (H.input i) - H.script i

abbrev combined := Gauge.pi (fun i => (H.meter i).ins)

def Close (r) := H.combined.B H.errors r

def mismatch (i : Layer) := FirstVariation.var (H.u.F i.castSucc) - H.e.F i.castSucc

variable {r : ℝ}

theorem mismatch_meter {i : Layer} (h : (H.low i).defo.B (H.mismatch i) r) :
    (H.meter i).defo.B (FirstVariation.var (H.input i) - H.script i).1 r := by
  rw [Prod.fst_sub, H.script_F]
  change (H.meter i).defo.B (H.mismatch i) r
  by_cases hi : i = last
  · subst i
    apply (enter_quiet (W := H.window last)).defo h
    have a := H.F_quiet
    have b := H.early.F_quiet
    exact ⟨fun j k => (a.1 j k).sub (b.1 j k), fun j k => (a.2 j k).sub (b.2 j k)⟩
  rw [H.meter_eq hi]
  exact h

variable [Separated p]

theorem full : H.combined.Full :=
  Gauge.full_pi fun i => Gauge.Full.ins (H.meter_ok i).normLike.full

theorem incoming_launch (hr : H.σ - target ≤ r) (i : Layer) :
    (H.meter i).vec.B (FirstVariation.var (H.input i) - H.script i).2.2.1 (r - 4 * margin) := by
  rw [Prod.snd_sub, Prod.snd_sub, Prod.fst_sub, H.script_m]
  exact (H.launch i).mono (by lintrop [hr])

section
variable (hr : H.σ - target ≤ r) (h : H.Close r)
include hr h

/-- At current error budget we control the outgoing errors;
for fixed incoming errors we can improve the budget. -/
theorem response (i : Layer) :
    Response (H.meter i) (H.errors i)
      ((FirstVariation.var (H.u.F i.succ), FirstVariation.Stereo.var
        (H.u.S i.castSucc), 0) - H.out i) r margin := by
  rw [← H.actual i]
  exact (H.meter_ok i).respond (M := target)
    (by lintrop []) (by lintrop []) (by lintrop [])
    (H.center_ok i) (H.seed.tight H.toArena i)
    ((H.bounded i).mono (by tiny_linarith only [hr]))
    (H.near i)
    (congrArg (·.2.2) (H.actual i))
    ((H.fits i).res.mono (sub_le_sub_right hr _))
    (H.pivot i) (h i)

/-- Leaving the final meter requires using probe independence of the
stress. -/
theorem stress_error (i : Layer) :
    (H.low i).mat3.B (FirstVariation.var (H.u.S i.castSucc) - (H.out i).2.1) (r + margin) := by
  have z := (H.response hr h i).emit.2.1
  by_cases hi : i = last
  · subst i
    exact leave_quiet.mat z fun a b => (H.S_quiet a b).sub (H.stress_quiet a b)
  rw [← H.meter_eq hi]
  exact z

/-- Comparison error on the physical stress. Two contributions:
outgoing error in this layer's mean weight; and stress discrepancy
of the trial itself, in plain norm. -/
theorem stress (i : Layer) {d : ℝ} {v : Rise}
    (le₁ : ∀ t ∈ D.U, ∀ x ∈ D.W, -(2 * k i) + (r + margin) + H.mean i t x ≤ d + v t x)
    (le₂ : ∀ t ∈ D.U, ∀ x ∈ D.W, -(2 * k i) + (H.σ + 200 * fee) ≤ d + v t x) :
    (A.amp v).mat3.B (FirstVariation.var
      ((Stack.dual H.stack).stress H.u i.castSucc) - H.l.S i) d := by
  have a := H.ell_bound i
  have y := plain_product.smul_mat3 a (H.fits i).stress
  rw [smul_sub, smul_smul, H.cancel_scale, one_smul] at y
  rw [H.physical]
  refine Gauge.B.trans ?_ ((enter le₂).mat y)
  rw [← smul_sub]
  exact (slide le₁).mat (amp_product.smul_mat3 a (H.stress_error hr h i))

/-- The returning stress is suppressed early. Thus the root feedback
condition ensures a good match also for the incoming root deformation. -/
theorem root : (H.low 0).defo.B (H.mismatch 0) (r - 4 * margin) := by
  refine (H.feedback (r + target) (by tiny_linarith only [hr]) ?_).mono (by tiny_linarith only)
  refine (H.stress hr h 0 ?_ ?_).of_sub ((slide ?_).mat (H.late.S_le 0))
  all_goals rf_rates H.toArena [spacing 0, hr]

/-- Forward transmission. Errors are small in the next layer's
meter; the gap between child trial output and forward trial input,
due to the late return, is affordable too. We use that this gap is
concentrated late and comes with the former layer's scale. -/
theorem incoming_F (i : Layer) :
    (H.meter i).defo.B (FirstVariation.var (H.input i) - H.script i).1 (r - 4 * margin) := by
  apply H.mismatch_meter
  cases i using Fin.cases with
  | zero => exact H.root hr h
  | succ j =>
    have z : (H.low j.castSucc).defo.B
        (FirstVariation.var (H.u.F j.succ.castSucc) - (H.out j.castSucc).1) (r + margin) := by
      rw [← H.meter_eq j.castSucc_ne_last]
      exact (H.response hr h j.castSucc).emit.1
    unfold mismatch
    refine ((slide ?_).defo z).trans ((slide ?_).defo (H.fits_child j.castSucc_ne_last))
    · rf_rates H.toArena [next j]
    · rf_rates H.toArena [spacing j.castSucc, next j, hr]

/-- Backward transmission. From layer to predecessor we have the
ratio of squared wavelengths, making transmission cheap even in the
early period and even for the stress matching error. -/
theorem incoming_S (i : Layer) :
    (H.meter i).mat3.B (FirstVariation.var (H.input i) - H.script i).2.1 (r - 4 * margin) := by
  rw [Prod.snd_sub, Prod.fst_sub, H.var_supplied, H.script_S, Lraw]
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, H.physical, H.done.last, FirstVariation.var_zero, Fin.lastCases_last]
    simp only [smul_zero]
    exact Gauge.refl ..
  | cast j =>
    rw [H.meter_eq j.castSucc_ne_last, Fin.lastCases_castSucc]
    rw [← smul_sub]
    let b := 2 * k j.castSucc
    let d := r - 4 * margin
    rw [show r - 4 * margin = b + (d - b) by rw [add_sub_cancel]]
    refine amp_product.smul_mat3 (H.scale_bound _) (H.stress hr h j.succ ?_ ?_)
    · rf_rates H.toArena [next j]
    · rf_rates H.toArena [spacing j.castSucc, next j, hr]

theorem step : H.Close (r - margin) :=
  fun i => (H.response hr h i).improve
    (H.incoming_F hr h i) (H.incoming_S hr h i) (H.incoming_launch hr i)

end

/-- Close the bootstrap. -/
theorem compare : H.Close (H.σ - target) := by
  obtain ⟨_, hz⟩ := H.full H.errors
  apply hz.improve (show 0 < margin by lintrop [])
  intro r hr _ h
  exact H.combined.mono (H.step hr.le h) (le_max_right ..)

/-- Bounded actual variation. -/
public theorem values (i : Layer) : (H.meter i).ins.B (FirstVariation.var (H.input i)) H.σ :=
  ((H.compare i).mono (by lintrop [])).of_sub (H.bounded i)

/-- Thus the late cascade predicts the stress with high accuracy. -/
public theorem accurate_stress :
    (plain D).mat3.B (FirstVariation.var ((Stack.dual H.stack).stress H.u 0) - H.l.S 0)
      (H.σ - p.B 816) := by
  rw [plain, ← A.amp_zero]
  refine H.stress le_rfl H.compare 0 ?_ ?_
  · rf_rates H.toArena [spacing 0]
  · rf_rates H.toArena [spacing 0]

end Scene
end PressureFeedback.FirstVariation

end

end OAI.MathematicalPhysics.NavierStokes
