module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.Wake
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PacketScoreEstimates
import Mathlib.Data.Nat.Choose.Multinomial
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.VectorCalculus.Identities
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Rescaling
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Score

/-!
# Length rescaling and delivering the control signal

A paid realization of a motion schedule approximates the reference
field. `SignalBox.deliver` rescales the realizing field and absorbs
the approximation error into the disturbance of the internal experiment.
The imposed drifts then agree exactly. One public command works for all
small public disturbances.

The conclusion retains the support, derivative cost, pulse timing and
field class of this command. The only condition on the public field class
is that it contains the rescaled fields allowed in the internal experiment.
For example, rescaling preserves harmonicity on the corresponding balls.
For arithmetic, rescaling also preserves the smaller family of four instruments.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Arithmetic
open scoped FastVector

/-! ## Length rescaling

To allow arbitrarily small public workspaces we change units of length.
A public position x corresponds to an internal position s • x, while time
and vorticity are unchanged. Transfer smooth internal chamber solutions
under this change of coordinates (we choose the public and internal
parameters so the vorticity unit matches).
-/

section
structure Zoom (p q : Cell) (s : ℝ) : Prop where
  pos : 0 < s
  period : q.L = s * p.L
  cell : q.h = s * p.h
  v : q.V = p.V / s
  unit : q.unit = p.unit

variable {p q : Cell} {s : ℝ}

/-- A velocity field in internal coordinates, pulled to public coordinates. -/
abbrev shrink {E : Type*} [SMul ℝ E] (s : ℝ) (v : R3 → E) (x : R3) :=
  s⁻¹ • v (s • x)

/-- Pull a time-dependent vorticity in the internal frame back to
public coordinates. -/
def showAt (s : ℝ) (u : ℝ → VF) (t : ℝ) : VF := fun x => u t (s • x)

namespace Zoom
variable (h : Zoom p q s)
include h

theorem box {x : R3} (hx : x ∈ perBox p.L) : s • x ∈ perBox q.L := by
  intro i
  change -q.L / 2 ≤ s * x i ∧ s * x i < q.L / 2
  rw [h.period, ← mul_neg, mul_div_assoc, mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (hx i).1 h.pos.le,
    mul_lt_mul_of_pos_left (hx i).2 h.pos⟩

theorem per {E : Type*} [NormedAddCommGroup E] (f : R3 → E) (x) :
    periodize q.L f (s • x) = periodize p.L (fun y => f (s • y)) x := by
  apply tsum_congr
  intro k
  change f _ = f _
  rw [smul_add, show perShift q.L k = s • perShift p.L k from ?_]
  ext i
  exact (show q.L * (k i : ℝ) = s * (p.L * (k i : ℝ)) by rw [h.period, mul_assoc])

theorem pack (y f x) :
    q.pack (s • y) f (s • x) = p.pack y f x := by
  unfold Cell.pack Port.packet Port.raw
  dsimp only [Cell.port]
  rw [h.per, h.cell]
  simp only [← smul_sub, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ h.pos.ne']

theorem blend_eq {ι : Type} [Fintype ι] (d : ι → R3) (m X x) :
    blend q (fun i => s • d i) m X (s • x) = blend p d m X x := by
  simp only [blend, Finset.sum_apply, Pi.smul_apply, h.pack, h.unit]

theorem fit {y : R3} {R} (hf : q.Fits (s • y) R) : p.Fits y R where
  L_pos := pos_of_mul_pos_right (h.period ▸ hf.L_pos) h.pos.le
  h_pos := pos_of_mul_pos_right (h.cell ▸ hf.h_pos) h.pos.le
  small := by
    have hh := hf.small
    rw [norm_smul, Real.norm_of_nonneg h.pos.le, h.cell, h.period, mul_assoc,
      ← mul_add, mul_div_assoc] at hh
    exact lt_of_mul_lt_mul_left hh h.pos.le

end Zoom

theorem zoom_cx {T : Type*} [TopologicalSpace T] {L L' : ℝ} {I : Set T}
    (hp : L' = s * L) {u : T → VF} (hu : CxPer ∞ L' u I) :
    CxPer ∞ L (fun t x => u t (s • x)) I := by
  refine ⟨hu.toSpatialContDiffOn.comp ((cxOn_const s).smul cxOn_id) (fun _ hx => ⟨hx.1, trivial⟩), ?_⟩
  intro t ht i x
  dsimp only
  rw [smul_add, smul_smul, ← hp]
  exact hu.per t ht i _

theorem zoom_vorts {ν μ : ℝ → ℂ} {v V u : ℝ → VF} {I}
    (hs : 0 < s) (hν : ∀ t, ν t = μ t * s ^ 2)
    (hv : ∀ t ∈ I, V t = shrink s (v t))
    (hu : VorticityEquation ν v 0 u I) :
    VorticityEquation μ V 0 (showAt s u) I := by
  intro x
  refine ⟨(hu (s • x)).cont, fun t ht => ?_⟩
  have vel : V t = (fun y => ((s⁻¹ : ℝ) : ℂ) • v t (s • y)) := by
    rw [hv t ht]; funext y; rw [Complex.coe_smul]
  dsimp only
  unfold showAt
  rw [vel, coordLaplacian_comp_smul, lieTwo_op.const_smul_left, lieTwo_op.comp_smul,
    Complex.coe_smul, inv_smul_smul₀ hs.ne',
    ← Complex.coe_smul (s ^ 2), smul_smul, Complex.ofReal_pow, ← hν]
  exact (hu (s • x)).deriv t ht

/-- Smooth data of one transported chamber component. -/
structure Tracer (L : ℝ) (ν : ℝ → ℂ) (v : ℝ → VF) (a b : ℝ)
    (f : VF) (M : ℝ) (u : ℝ → VF) : Prop
    extends Advects L ν v u (Icc a b) where
  start : u a = f
  cap : ∀ t ∈ Icc a b, SupLe (u t) M

/-- Internal drift and viscosity corresponding to a public experiment. -/
structure Coupled (p q : Cell) (s : ℝ) (H : Command) (e : Env)
    (a b : ℝ) (ν : ℝ → ℂ) (J : ℝ → VF) : Prop extends Zoom p q s where
  posL : 0 < p.L
  le : a ≤ b
  parabolic : Flux.parabolic e.ν
  reg : CxRPer ∞ p.L (imposed p H e) (Icc a b)
  visc (t) : ν t = e.ν t * s ^ 2
  forcing : ∀ t ∈ Icc a b, imposed p H e t = shrink s (J t)

namespace Coupled

variable {H : Command} {e : Env} {a b M : ℝ} {ν : ℝ → ℂ} {J U u : ℝ → VF}
  (h : Coupled p q s H e a b ν J)
include h

theorem stream {t} (ht : t ∈ Icc a b) :
    streaming p H e (showAt s U) t = shrink s (induced q.L J U t) := by
  funext x
  rw [shrink, streaming, induced, induced, smul_add,
    h.period, biotSavart_scale h.pos, inv_smul_smul₀ h.pos.ne', h.forcing t ht]
  rfl

theorem tracer {f g} (hu : Tracer q.L ν (induced q.L J U) a b f M u)
    (hg : ∀ x, f (s • x) = g x) :
    Tracer p.L e.ν (streaming p H e (showAt s U)) a b g M (showAt s u) where
  reg := zoom_cx h.period hu.reg
  sol t ht := by
    funext x
    change coordDivergence (fun x => u t (s • x)) x = 0
    rw [coordDivergence_op.comp_smul, hu.sol t ht, Pi.zero_apply, smul_zero]
  start := by funext x; rw [showAt, hu.start, hg]
  cap t ht x := hu.cap t ht _
  pde := zoom_vorts h.pos h.visc (fun _ ht => h.stream ht) hu.pde

/-- After rescaling, traces give a coupled `Wake`. -/
theorem wake [KernelTheory] [Chamber.ExistCore] {ι : Type} [Fintype ι]
    {d : ι → R3} {m X} {w : ι → ℝ → VF}
    (act : Tracer q.L ν (induced q.L J U) a b
      (blend q (fun i => s • d i) m X) M U)
    (pas : ∀ i, Tracer q.L ν (induced q.L J U) a b
      (q.pack (s • d i) (X i)) M (w i)) :
    Wake p d a b H e m X M (showAt s U) (fun i => showAt s (w i)) := by
  have A := h.tracer act (h.toZoom.blend_eq d m X)
  have B i := h.tracer (pas i) (h.toZoom.pack _ _)
  have vel := h.reg.induced_of_cxPer A.reg h.posL isCompact_Icc
  exact
    { active := Flux.solution_of_vorts h.posL h.le h.parabolic vel A.toAdvects
      moves := fun i => Flux.solution_of_vorts h.posL h.le h.parabolic vel (B i).toAdvects
      initial := A.start
      bulk := A.cap
      start := fun i => (B i).start
      speed := fun i => (B i).cap }

end Coupled

end

/-! ## Delivering the control signal

An internal program uses reference motions; payment supplies admissible
pulses with a very small defect. Use those pulses (rescaled) for the
public experiment. In transferring public conditions to internal ones,
subtract off the defect so the imposed drifts match *exactly*.
-/

section
/-- Numerical margins for this bookkeeping.
`P` public, `σ` public smooth disturbance, `δ` internal disturbance. -/
structure SignalBox (p q : Cell) (s W P σ δ : ℝ) (r : ControlBudget) : Prop
    extends Zoom p q s where
  L : 0 < p.L
  V : 0 < p.V
  half : σ ≤ 1 / 2
  widen : σ ≤ δ
  space : 8 * W < p.L / 2
  period_ok : r.L = q.L
  aperture : r.S ⊆ {x | ‖x‖ ≤ 8 * (s * W)}
  size : 1 ≤ r.P
  time : r.P ≤ P
  rate : s * P⁻¹ ≤ r.P⁻¹
  cost : s⁻¹ * (r.P + r.ε) ≤ P
  weather : s * ((1 + s⁻¹) * (σ / p.V)) + 2 * r.P * r.ε ≤ δ / q.V

structure ScoreBounds (q : Cell) (P : ℝ) (S : MotionSchedule) : Prop where
  le : S.a ≤ S.b
  reg : CxRPer ∞ q.L S.H S.I
  div : ∀ t ∈ S.I, coordDivergence (S.H t) = 0
  bound : ∀ t ∈ S.I, ∀ x, ‖S.H t x‖ ≤ P

variable {p q : Cell} {s W P σ δ : ℝ} {r : ControlBudget} {u w : Command} {S : MotionSchedule}

private theorem Wave.bc {L A B : ℝ} (h : Wave L u A B) (ha : 1 ≤ A) (t) :
    bcNorm 1 (broadcast L u t) ≤ 2 * A * B := by
  have hj : JetBoundOn 1 1 1 (broadcast L u t) univ (2 * A * B) := by
    intro x hx
    have hs := ((h.jet t 1 x hx).lower 1).scale (show 1 ≤ 2 * A by linarith)
    have eq : 2 * A * (A⁻¹ / ((1 : ℕ) + 1 : ℝ)) = 1 := by
      have : 0 < A := zero_lt_one.trans_le ha
      push_cast; field_simp; ring
    rw [eq, pow_one] at hs
    exact hs.map_of_le_one _ norm_ofRealVec_le_one
  exact hj.sup_le univ_nonempty

section
variable {H : Command} {β : ℝ → ℝ} {L W P a b d M : ℝ}
open PotentialSynthesis Metric

/-- The score of a pulse field against the stationary motion bounds the field
itself. If its support fits in a period cell, the same bound applies on the torus. -/
theorem Wave.of_scoreOn {fields : Set (R3 → R3)}
    (g : ScoreOn a b Motion.refl β (closedBall 0 d) fields P M H)
    (pos : 0 < L) (space : d < L / 2) : Wave L H P M :=
  wave_of pos space (fun t x hx => g.support t x (mem_closedBall_zero_iff.not.mpr hx.not_ge))
    g.solenoidal g.smooth g.cost

/-- Read a four-instrument pulse train from a score. -/
theorem Train.of_scoreOn
    (g : ScoreOn a b Motion.refl β (closedBall 0 (8 * W)) (BasicOn (ball 0 W)) P P H) :
    Train β W P a b H :=
  ⟨fun t x hx => g.support t x (mem_closedBall_zero_iff.not.mpr hx.not_ge),
    g.solenoidal, g.allowed, g.pulsed, g.smooth, g.cost⟩

end

namespace SignalBox
variable (h : SignalBox p q s W P σ δ r)
include h

private theorem small : 8 * (s * W) < q.L / 2 := by
  rw [h.period, mul_div_assoc, mul_left_comm]
  exact mul_lt_mul_of_pos_left h.space h.pos

private theorem posq : 0 < q.L := h.period.symm ▸ mul_pos h.pos h.L

private theorem wave {B a b : ℝ} (f : r.Field a b B u) : Wave q.L u r.P B :=
  wave_of h.posq h.small
    (fun t x hx => f.supp t x (fun hm => hx.not_ge (h.aperture hm)))
    f.div f.smooth f.jet

private theorem compact {B a b : ℝ} (f : r.Field a b B u) (t) :
    HasCompactSupport (u t) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..)
    (fun x hx => mem_closedBall_zero_iff.mpr (h.aperture (by
      by_contra hn; exact hx (f.supp _ _ hn))))

/-- Rescale the paid field into public coordinates. -/
private theorem score {a b} {fields : Set (R3 → R3)}
    (move : MapsTo (shrink s) r.A fields) (f : r.PaidBy a b u w) :
    PotentialSynthesis.ScoreOn a b Motion.refl r.β
      (Metric.closedBall 0 (8 * W)) fields P P (fun t => shrink s (w t)) := by
  have ap : r.S ⊆ Metric.closedBall 0 (s * (8 * W)) :=
    fun _ hx => mem_closedBall_zero_iff.mpr (by rw [mul_left_comm]; exact h.aperture hx)
  exact (f.wave_score.subset ap Subset.rfl).zoom (G := Motion.refl)
    (LinearIsometryEquiv.refl ℝ R3) h.pos (zero_lt_one.trans_le h.size) h.time h.rate h.cost
    move le_rfl (by simp [Motion.velocity_refl])

/-- Public disturbance put into internal coordinates. -/
private abbrev stretch (s : ℝ) (g : VF) : VF := fun x => s • g (s⁻¹ • x)

private theorem stretch_bc {k : ℕ} {g : VF} (hg : SpatiallyPeriodic k p.L g) {A}
    (ha : bcNorm k g ≤ A) :
    bcNorm k (stretch s g) ≤ s * ((1 + s⁻¹) ^ k * A) := by
  have pos := h.pos
  have one : 1 ≤ 1 + s⁻¹ := le_add_of_nonneg_right (by positivity)
  have j : JetBoundOn k 1 1 (stretch s g) univ (s * ((1 + s⁻¹) ^ k * A)) := by
    intro x _
    have hj : jetSeminorm k 1 1 (fun y => s⁻¹ • y) x ≤ (1 + s⁻¹) * 1 := by
      rw [jetSeminorm_const_smul (f := fun y : R3 => y) _ contDiffAt_id,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) (jetSeminorm_id.trans (by norm_num))
        (jetSeminorm_nonneg ..) (zero_le_one.trans one)
    have hh := ((hg.jetOn h.L).everywhere _ |>.weaken ha).comp_scale
      (contDiffAt_id.const_smul s⁻¹) one hj
    exact (hh.const_smul s).weaken (by rw [Real.norm_of_nonneg h.pos.le])
  exact j.sup_le univ_nonempty

private theorem stretch_reg {I : Set ℝ} {g : ℝ → VF} (hg : CxRPer ∞ p.L g I) :
    CxRPer ∞ q.L (fun t => stretch s (g t)) I := by
  have eq : p.L = s⁻¹ * q.L := by rw [h.period, inv_mul_cancel_left₀ h.pos.ne']
  refine .of_cxPer h.posq
    ((zoom_cx eq (hg.cxPer h.L)).smul_time (c := fun _ => s) continuousOn_const)
    (fun k hk => ?_)
  obtain ⟨_, hb⟩ := hg.bdd k hk
  exact ⟨_, fun t ht => h.stretch_bc ((hg.slice t ht).of_le hk) (hb t ht)⟩

/-- Environment for internal experiment. Besides rescaling, we
subtract the difference between the score command and the actual
pulses, so that `forcing` matches exactly. -/
private def tune (q : Cell) (s : ℝ) (v : Command) (e : Env) : Env where
  w := (fun t => stretch s (e.w t)) - broadcast q.L v
  ν t := e.ν t * s ^ 2

private theorem tune_small {a b} (f : r.PaidBy a b u w)
    {e : Env} (he : e.Small p.toRoom σ (Icc a b)) :
    (tune q s (u - w) e).Small q.toRoom δ (Icc a b) := by
  have wave := h.wave f.error
  have c := h.stretch_reg he.reg
  have d : CxRPer ∞ q.L (broadcast q.L (u - w)) (Icc a b) :=
    wave.cxB.cxRPer h.posq isCompact_Icc
  refine ⟨⟨c.sub d h.posq, ?_, fun t ht => (he.ν t ht).mul continuousWithinAt_const⟩,
    ?_, ?_⟩
  · intro t ht
    funext x
    have hc := (c.slice t ht).smooth.differentiable (by simp)
    have hd := (d.slice t ht).smooth.differentiable (by simp)
    change coordDivergence (stretch s (e.w t) - broadcast q.L (u - w) t) x = 0
    rw [coordDivergence_op.sub_pi (hc x) (hd x), wave.divB, Pi.zero_apply, sub_zero]
    unfold stretch
    simp only [← Complex.coe_smul s, coordDivergence_op.const_smul,
      coordDivergence_op.comp_smul, he.div t ht,
      Pi.zero_apply, smul_zero]
  · intro t
    have eq : (tune q s (u - w) e).ζ q.toRoom t = e.ζ p.toRoom t := by
      simp only [Env.ζ, tune, h.v, Complex.ofReal_div]
      have nz : (s : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
      field_simp
    rw [eq]
    exact (he.viscosity t).trans h.widen
  · intro t ht
    have hk := nat_le_infty 1
    have hc := h.stretch_bc ((he.reg.slice t ht).of_le hk) (he.w t ht)
    rw [pow_one] at hc
    exact (((c.slice t ht).of_le hk).bcNorm_sub_le ((d.slice t ht).of_le hk) h.posq).trans
      ((add_le_add hc (wave.bc h.size t)).trans h.weather)

private theorem forcing (f : r.PaidBy S.a S.b u w)
    (eq : ∀ t ∈ S.I, S.H t = periodic q.L u t) (e : Env)
    (t) (ht : t ∈ S.I) :
    imposed p (fun t => shrink s (w t)) e t =
      shrink s (S.drift (tune q s (u - w) e) t) := by
  have wp : periodic q.L w t = periodic q.L u t - periodic q.L (u - w) t := by
    rw [periodic, periodic, periodic,
      ← periodize_sub h.posq (h.compact f.field t) (h.compact f.error t),
      Pi.sub_apply, sub_sub_cancel]
  funext x
  have per : periodize p.L (shrink s (w t)) x = s⁻¹ • periodic q.L w t (s • x) := by
    rw [periodic, h.toZoom.per, ← Pi.smul_apply, ← periodize_smul]
    rfl
  rw [imposed, Pi.add_apply, Pi.add_apply, per, wp, shrink,
    MotionSchedule.drift, Pi.add_apply, Pi.add_apply, eq t ht]
  change _ = s⁻¹ • (ofRealVec ℂ _ + (s • e.w t (s⁻¹ • s • x) -
    ofRealVec ℂ (periodic q.L (u - w) t (s • x))))
  rw [Pi.sub_apply, map_smul, map_sub, smul_sub, smul_add, smul_sub,
    inv_smul_smul₀ h.pos.ne', inv_smul_smul₀ h.pos.ne']
  abel

/-- One pulsed field, to be imposed in public coordinates.
To get a solution there, enough (`Coupled.wake`) to solve the
corresponding internal experiment with reference score, for each
public disturbance using an adjusted internal disturbance as below. -/
theorem deliver {fields : Set (R3 → R3)} (move : MapsTo (shrink s) r.A fields)
    (prog : S.Performs r) :
    ScoreBounds q r.P S ∧
    ∃ H, PotentialSynthesis.ScoreOn S.a S.b Motion.refl r.β
      (Metric.closedBall 0 (8 * W)) fields P P H ∧
      ∀ e : Env, e.Small p.toRoom σ S.I →
        ∃ e' : Env, e'.Small q.toRoom δ S.I ∧
          Coupled p q s H e S.a S.b e'.ν (S.drift e') := by
  obtain ⟨le, u, ⟨w, f⟩, eq⟩ := prog
  rw [h.period_ok] at eq
  have g := h.wave f.field
  have t := h.score move f
  refine ⟨⟨le, ((g.cx.mono (subset_univ _)).cxRPer h.posq isCompact_Icc).congr
      (fun i hi => eq i hi), ?_, ?_⟩, _, t, fun e he => ?_⟩
  · intro i hi; rw [eq i hi]; exact g.div i
  · intro i hi x; rw [eq i hi]; exact ((g.jet i 0).everywhere x).norm_le
  have gw := Wave.of_scoreOn t h.L h.space
  exact ⟨_, h.tune_small f he, h.toZoom, h.L, le,
    (near_of_ζ he.ν he.viscosity h.V h.half).visc,
    (gw.cxB.cxRPer h.L isCompact_Icc).add he.reg h.L, fun _ => rfl,
    h.forcing f eq e⟩

end SignalBox

end

end VorticityPreparation.LocalizedVorticity.Arithmetic

end

end OAI.MathematicalPhysics.NavierStokes
