module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.SecondVelocityEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.LP.TransportBoundsAndLocalization

/-!
# Improving the fast caps

We prove the improvement `Limit` to `Strong` conditional on the
moment comparison and initial prices (`Station`).

## Application of the local price laws

Four kinds of load: vortex only, vortex with tangent, impulse and
gauged impulse, scalar gauge. Only vortex-tangent uses the full
Lie coupling (so needs more from the second velocity). This is used on
the active chart only.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys.Fast

open LP VortexLayer

variable {d : Rigging} {k : ℕ} {t s : ℝ}

/-- Inputs to improvement. -/
structure Station (x : Exposure d k) (t) : Prop extends base : Limit x t where
  match_test : ∀ s ∈ (leg t).I, Match x s
  start : Purse x

variable (x : Exposure d k)

/-- Use the coupled diffusion even when not using Lie coupling. -/
def wind (couple : Bool) : Air ℝ where
  v := x.r.v
  v' := if couple then x.v true else 0
  ν _ := x.r.ν
  ν' _ := x.r.ν'
  σ := d.p.V⁻¹

lemma err (c) : (wind x c).err (arena d) = x.v false := by
  funext s y
  rw [Air.err, ofRealVec_real]; rfl

/-- Base curl. -/
def single (i : Tag) : Load ℝ .vorts := .one (x.vor i false) 0

/-- Base curl and tangent curl, on active. -/
def double : Load ℝ .vorts := ⟨x.vor .A false, x.vor .A true, 0, 0⟩

/-- Source after gauging (besides varied diffusion). -/
def push (i : Tag) (t) (y) := cross (x.v true t y) (x.vor i false t y)

/-- Both impulses. -/
def combo (i : Tag) := Load.impulses (x.m i false) (x.m i true) (push x i)

/-- Gauge. -/
def meter (i : Tag) : Load ℝ .scalar := .one (x.B i) ((x.part i).source x.r)

variable {x}

namespace View
variable (h : View x t)
include h

lemma office (c) : Office d.p (arena d) (leg t) (wind x c) := by
  refine ⟨h.runway.good, h.runway.ok.arena _, h.drift.v.one, ?_,
    continuousOnR_of_continuousOn continuousOn_const,
      continuousOnR_of_continuousOn continuousOn_const, h.drift.div, ?_,
    ⟨show 0 ≤ d.p.V⁻¹ by pay [], le_rfl⟩, fun _ _ => h.wet, fun _ _ => h.wet'⟩
  all_goals cases c
  · exact .zero
  · exact h.drift.v'.one
  · exact fun _ _ => coordDivergence_op.zero
  · exact h.drift.div'

lemma one (i) : (single x i).Good d.p (arena d) (leg t) (wind x false) :=
  .one (h.wHigh i false |>.two) (fun _ => (h.wHigh i false).small (by payfund []))
    (h.gauged i).lie.w

lemma pair : (double x).Good d.p (arena d) (leg t) (wind x true) := by
  have f := h.wHigh .A false
  have g := h.wHigh .A true
  refine ⟨f.two, g.two, fun _ => f.small (by payfund []), fun _ => g.small (by payfund []),
    (h.gauged .A).lie.w, ?_⟩
  change VorticityEquation _ _ (fun s y => 0 + x.r.ν' • coordLaplacian (x.vor .A false s) y -
    lieTwo (x.v true s) (x.vor .A false s) y) _ _
  simp only [zero_add]
  exact (h.gauged .A).lie.w'

lemma team (i) : (combo x i).Good d.p (arena d) (leg t) (wind x false) := by
  have f := h.mHigh i false
  have g := h.mHigh i true
  exact .impulses rfl f.two g.two
    (fun _ => f.small (by payfund [])) (fun _ => g.small (by payfund []))
    (h.gauged i).lie.m (h.gauged i).impulse

lemma count (i) : (meter x i).Good d.p (arena d) (leg t) (wind x false) := by
  exact .one (h.scalar i).two (fun _ => (h.scalar i).small (by payfund [])) (h.gauged i).scalar

end View

/-- Pay the impulse source. -/
lemma combo_force {i y} {A}
    (h : ‖x.v true t y‖ * ‖x.vor i false t y‖ ≤ A) : (combo x i).force t y A :=
  ⟨norm_zero.le.trans (le_trans (by positivity) h), (norm_cross_le ..).trans h⟩

lemma combo_emit {i y A} (h : (combo x i).bound t y A) (δ) :
    ‖x.m i δ t y‖ ≤ A := by
  cases δ
  · exact h.1
  · exact h.2

lemma meter_force {i y} {A}
    (h : ‖x.v true t y‖ * ‖x.m i false t y‖ ≤ A) : (meter x i).force t y A :=
  Load.one_force ((norm_dot_le ..).trans h)

lemma meter_left {i y} {A} (ha : 0 ≤ A) :
    (meter x i).bound release y A := by
  apply Load.one_bound
  rw [x.B_start]; exact norm_zero.le.trans ha

namespace Station
variable (h : Station x t)
include h

lemma atTime (hs : s ∈ (leg t).I) : Station x s :=
  ⟨h.base.atTime hs, fun _ hu => h.match_test _ (leg_mono hs hu), h.start⟩

variable [KernelTheory] [SonarLaw d.p ℝ]

lemma mild (y) : MildAt d.p (arena d) (wind x false) t y := by
  apply MildAt.of_small rfl
  · rw [err]; payfund [h.overlay false y]
  · rw [err]; payfund [h.strain y]

variable [Fees d.p]

lemma ping (δ) {y z} (hy : Label d t y z) :
    Ping (x.v δ t) y (col d t z) (d.p.T ^ (-0.13 : ℝ) / d.p.V) :=
  h.labeled (h.match_test _ h.now) δ hy

lemma active_speed (δ) {y} (hy : 0 < flame d .A t y) :
    ‖x.v δ t y‖ ≤ d.p.T ^ (-0.13 : ℝ) / d.p.V := by
  obtain ⟨z, hz⟩ := h.torch.label t h.now hy
  exact (h.ping δ hz).val

lemma cheap (c i) {y} (hy : 0 < flame d i t y) :
    ‖fderiv ℝ (flame d i t) y‖ * price d.p (arena d) (wind x c) t y ≤ 1 := by
  apply affordable _ (norm_nonneg _)
  · payfund [h.gradient i y, h.flare i]
  rw [err, show (wind x c).σ = d.p.V⁻¹ from rfl]
  have g : i ≠ .A → bcNorm 1 (flame d i t) ≤ d.p.V ^ (0.23 : ℝ) := by
    cases i
    · simp
    · exact fun _ => h.flareSp
    · exact fun _ => h.flareP
  by_cases a : i = .A
  · subst i
    payfund [h.gradient .A y, h.flare .A, h.active_speed false hy]
  · payfund [h.gradient i y, g a, h.overlay false y]

lemma quiet (c y) (hc : c = true → 0 < flame d .A t y) : QuietAt d.p (wind x c) t y := by
  unfold QuietAt
  rw [show (wind x c).σ = d.p.V⁻¹ from rfl]
  constructor
  · rw [show imVec ℝ ((wind x c).v t y) = 0 by ext; simp, norm_zero]; pay []
  · cases c
    · change ‖(0 : R3)‖ ≤ _; rw [norm_zero]; pay []
    · exact (h.active_speed true (hc rfl)).trans (by payfund [])

-- Warm cover. In the only coupled case (active), tangent
-- velocity has to be small on the whole outer region.
lemma warm (c i) (coupled : c = true → i = .A) (l u : ℝ)
    (hl : 0 < l := by norm_num) (gap : l + 1e-8 ≤ u := by norm_num) :
    Cover d.p (arena d) (leg t) (wind x c)
      (fun s y => l < flame d i s y) (fun s y => u ≤ flame d i s y) :=
  (cut_warm (h.mask i) l u gap zero_le_one
    (fun _ hs _ hy => (h.atTime hs).cheap c i (hl.trans_le hy.1))).cover (by norm_num)
    fun _ hs _ hy => (h.atTime hs).quiet c _ fun e => coupled e ▸ hl.trans hy

lemma cool (i) (l u : ℝ)
    (hl : 0 < l := by norm_num) (gap : l + 1e-8 ≤ u := by norm_num) :
    Cover d.p (arena d) (leg t) (wind x false)
      (fun s y => flame d i s y < u) (fun s y => flame d i s y ≤ l) :=
  (cut_cold (h.mask i) l u gap zero_le_one
    (fun _ hs _ hy => (h.atTime hs).cheap false i (hl.trans_le hy.1))).cover (by norm_num)
    fun _ hs _ _ => (h.atTime hs).quiet false _ (by simp)

/-! ## Tails on cold zones

We start in a large cold zone and successively restrict it:
pay for vorticity; this pays the impulse source; impulsive
bounds pay the gauge source.
-/

variable {i : Tag} {y : R3}

private lemma frost {l u j A B} {f : Load ℝ j} (hy : flame d i t y ≤ l)
    (good : f.Good d.p (arena d) (leg t) (wind x false))
    (ha : (d.p.bond 156000)⁻¹ ≤ A)
    (left : ∀ y, flame d i release y < u → f.bound release y A)
    (force : ∀ s ∈ (leg t).I, ∀ y, flame d i s y < u → f.force s y A)
    (loss : d.p.tierBudget 251100 * A ≤ B)
    (hl : 0 < l := by norm_num) (gap : l + 1e-8 ≤ u := by norm_num) :
    f.bound t y B := by
  have g := (h.cool i l u hl gap).coarse (h.office false) good h.runway.ground
    (fun _ hs _ _ => (h.atTime hs).mild _) (.inl ha) left force t h.now y hy
  have cost : d.p.tierBudget 117100 * (d.Θ t / d.Θ release) ^ 100 * A ≤ B := by
    payfund [ha, loss, (h.runway.ground.range _ h.left).1, (h.runway.ground.range _ h.now).1,
      (h.runway.ground.range _ h.now).2]
  exact ⟨g.1.trans cost, g.2.trans cost⟩

lemma cold_w (hy : flame d i t y ≤ 0.97) :
    ‖x.vor i false t y‖ ≤ (d.p.bond 13000)⁻¹ :=
  (h.frost hy (u := 0.98) (h.one i) (A := tail d) (by payfund [])
    (fun _ hy => Load.one_bound (h.start.cold hy.le).2)
    (fun _ _ _ _ => Load.one_force (norm_zero.le.trans (by pay [])))
    (by payfund [])).2

lemma cold_m (hy : flame d i t y ≤ 0.96) (δ) :
    ‖x.m i δ t y‖ ≤ (d.p.bond 12000)⁻¹ := by
  apply combo_emit _ δ
  refine h.frost hy (u := 0.97) (h.team i) (A := (d.p.bond 12500)⁻¹)
    (by payfund []) ?_ ?_ (by payfund [])
  · intro y hy
    have g := h.start.cold (i := i) (hy.le.trans (by norm_num))
    exact ⟨(g.1 false).trans (by payfund []), (g.1 true).trans (by payfund [])⟩
  · intro s hs y hy; apply combo_force
    payfund [(h.atTime hs).cold_w (i := i) hy.le, (h.atTime hs).overlay true y]

lemma cold_B (hy : flame d i t y ≤ 0.95) :
    ‖x.B i t y‖ ≤ (d.p.bond 11000)⁻¹ :=
  (h.frost hy (u := 0.96) (h.count i) (A := (d.p.bond 11500)⁻¹)
    (by payfund []) (fun _ _ => meter_left (by pay []))
    (fun s hs y hy => meter_force
      (by payfund [(h.atTime hs).cold_m (i := i) hy.le false, (h.atTime hs).overlay true y]))
    (by payfund [])).2

lemma cold (hy : flame d i t y ≤ 0.94) :
    Wave x i t y (1 * shadow d) (1 * shadow d) :=
  ⟨fun δ => (h.cold_m (hy.trans (by norm_num)) δ).trans (by payfund []),
    (h.cold_w (hy.trans (by norm_num))).trans (by payfund [])⟩

end Station

/-!
## Warm estimates via tame frames

First for the scalar (no growth rate needed). Also for impulse
and vorticity on both parked regions. On the spectator we use the
gain provided by the geometry.
-/

/-- Moving-frame diagonal rate. -/
def speed (d : Rigging) : Tag → ℝ → R3
  | .A => LP.rate d.R
  | .S => LP.rate d.W
  | .P => 0

lemma View.moving (h : View x t) (i : Tag) :
    ∃ w : Reed, w.Good d.p (arena d) (leg t) ∧ w.ρ = speed d i ∧
      ∀ s ∈ (leg t).I, ∀ y, 0.02 ≤ flame d i s y → w.TameAt d.p s y := by
  cases i
  · exact h.torch.moving
  · exact h.spect.moving
  · obtain ⟨w, g, a, b⟩ := h.pilot.moving
    refine ⟨w, g, a.trans ?_, b⟩
    change LP.rate (fun _ => 1) = 0
    ext; simp [LP.rate]

private lemma expo (j : Kind) (z : ℝ) (i : Fin 3) :
    j.growth ((z • !₂[-1, -1, 2] : R3) i) ≤ 2 * |z| := by
  let b : R3 := !₂[-1, -1, 2]
  change j.growth (z * b i) ≤ _
  have a : |b i| ≤ 2 := by fin_cases i <;> norm_num [b]
  refine le_trans (b := |z * b i|) ?_ ?_
  · cases j
    · exact neg_le_abs _
    · exact le_abs_self _
    · exact abs_nonneg _
  · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right a (abs_nonneg _)

/-- Spectator gain from the schedule supplied by the timing. -/
lemma Zone.schedule (h : Zone d t) :
    ∃ w : ℝ → ℝ,
      (∀ s, 1 ≤ w s) ∧
      w t ≤ d.p.E ^ (1000 : ℝ) * (d.W release / d.W t) ^ 2 ∧
      ∀ j C, (d.p.bond 156000)⁻¹ ≤ C →
        Gain d.p (leg t) j (speed d .S) (fun s => w s * C) := by
  obtain ⟨w, c, g⟩ := h.timing.gain
  refine ⟨w, fun s => (g s).1, (g t).2.1, ?_⟩
  intro j C lo
  refine ⟨(fun s _ => by payfund [lo, (g s).1]), fun r => deriv w r * C,
    ⟨(c.continuous.mul continuous_const).continuousOn, fun s _ =>
      (((c.differentiable one_ne_zero s).hasDerivAt.mul_const _).hasDerivWithinAt)⟩,
    ((c.continuous_deriv le_rfl).mul continuous_const).continuousOn, ?_⟩
  intro s _ i
  obtain ⟨a, _, b⟩ := g s
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ b) (by payfund [lo])
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (expo ..) (by pay [a])

namespace Station
variable [KernelTheory] [SonarLaw d.p ℝ] [Fees d.p]
variable (h : Station x t)
include h

private lemma tame (i) (l u) {j A} {f : Load ℝ j}
    (good : f.Good d.p (arena d) (leg t) (wind x false))
    (gain : Gain d.p (leg t) j (speed d i) A)
    (start : ∀ y, f.bound release y (A release))
    (force : ∀ s ∈ (leg t).I, ∀ y, l ≤ flame d i s y → f.force s y (A s))
    (hl : 0.02 ≤ l := by norm_num) (gap : l + 1e-8 ≤ u := by norm_num) :
    ∀ s ∈ (leg t).I, ∀ y, u ≤ flame d i s y → f.bound s y (d.p.tierBudget 117100 * A s) := by
  obtain ⟨w, g, e, b⟩ := h.moving i
  exact (h.warm false i (by simp) l u ((by norm_num : (0 : ℝ) < 0.02).trans_le hl) gap).sheltered
    (h.office false) good g (fun _ hs _ hy => b _ hs _ (hl.trans hy.le))
    (fun _ hs _ _ => (h.atTime hs).mild _) (e.symm ▸ gain) (fun _ _ => start _)
    (fun _ hs _ hy => force _ hs _ hy.le)

lemma scalar_cap (i y) : ‖x.B i t y‖ ≤ d.p.V ^ (-1.8 : ℝ) := by
  rcases le_total (flame d i t y) 0.95 with hy | hy
  · exact (h.cold_B hy).trans (by payfund [])
  have g := h.tame i 0.02 0.95 (h.count i)
    (Gain.const (.inr rfl) (A := d.p.V ^ (-1.9 : ℝ)) (by payfund []))
    (fun _ => meter_left (by pay []))
    (fun s hs z _ => meter_force
      (by payfund [(h.atTime hs).overlay true z, (h.atTime hs).global_m i false z]))
  exact (g _ h.now y hy).2.trans (by payfund [])

-- The two parked regions. Use vorticity output on the larger
-- zone to pay impulse source.
private lemma paid (i) {a b}
    (gm : Gain d.p (leg t) .impulse (speed d i) a)
    (gw : Gain d.p (leg t) .vorts (speed d i) b)
    (ratio : ∀ s ∈ (leg t).I, d.p.V ^ (-0.9 : ℝ) * b s ≤ a s)
    (start : ∀ y, Wave x i release y (a release) (b release))
    {y} (hy : 0.94 ≤ flame d i t y) :
    Wave x i t y (d.p.tierBudget 117100 * a t) (d.p.tierBudget 117100 * b t) := by
  have vort := h.tame i 0.02 0.05 (h.one i) gw (fun y => Load.one_bound (start y).2)
    (fun s hs _ _ => Load.one_force (norm_zero.le.trans (by payfund [gw.1 s hs])))
  have imp := h.tame i 0.05 0.94 (h.team i) gm
    (fun y => ⟨(start y).1 false, (start y).1 true⟩) (fun s hs z hz => by
      apply combo_force
      have w : ‖x.vor i false s z‖ ≤ _ := (vort s hs z hz).2
      payfund [(h.atTime hs).overlay true z, w, ratio s hs, gw.1 s hs])
  exact ⟨combo_emit (imp _ h.now y hy), (vort _ h.now y (le_trans (by norm_num) hy)).2⟩

lemma pilot_cap (y) : Wave x .P t y (1 * pilotM d) (1 * pilotW d) := by
  rcases le_total (flame d .P t y) 0.94 with hy | hy
  · exact (h.cold hy).up (by payfund []) (by payfund [])
  have r : ∀ s ∈ (leg t).I, speed d .P s = 0 := fun _ _ => rfl
  exact (h.paid .P (Gain.const (.inl r) (by payfund [])) (Gain.const (.inl r) (by payfund []))
    (fun _ _ => by payfund []) h.start.pilot hy).up (by payfund []) (by payfund [])

lemma spec_cap (y) :
    Wave x .S t y (1 * specM d t) (1 * specW d t) := by
  rcases le_total (flame d .S t y) 0.94 with hy | hy
  · exact (h.cold hy).up (by payfund [h.docks]) (by payfund [h.docks])
  have r := h.opening.docks
  obtain ⟨w, one, cap, g⟩ := h.schedule
  exact (h.paid .S (g _ (sM d) (by payfund [r]))
    (g _ (sW d) (by payfund [r]))
    (fun s _ => by payfund [r, one s])
    (fun z => (h.start.savings z).up (by pay [one release, r]) (by pay [one release, r])) hy).up
      (by payfund [cap, one t, r, h.deck]) (by payfund [cap, one t, r, h.deck])

/-!
## Active prices via the fixed frame

On the active region we use the fixed columns rather than the moving
tame frames. Transport vorticity including its tangent. The columnar
velocity prices precisely suffice to pay frame rotation.
For the analogous cross-product in the impulse equation (gauge
variation), use determinant cancellation to do it entirely in
column units.
-/

variable {w : Reed}

lemma balance (c) {s} (hs : s ∈ (leg t).I) (mw : Mount d (leg t) w)
    {y} (hy : 0.02 ≤ flame d .A s y) :
    BalanceAt d.p (arena d) (wind x c) w s y := by
  have g := h.atTime hs
  obtain ⟨z, hz⟩ := mw.label _ hs hy
  obtain ⟨a, b⟩ := mw.columns _ hs hy hz
  have k (δ) :
      ‖ofRealMat ℝ (w.C s y) * jacobian (x.v δ s) y *
        ofRealMat ℝ (w.B s y)‖ ≤ (d.p.tierBudget 0)⁻¹ := by
    rw [ofRealMat_real, ofRealMat_real, b, a, jacobian_eq_fderiv, mul_assoc]
    payfund [(g.ping δ hz).grad, g.norm_inv hz.1, g.rate_cap]
  refine ⟨mw.dual _ hs _ hy, ?_, ?_, ?_⟩
  · intro i
    rw [err, show (wind x c).σ = d.p.V⁻¹ from rfl]
    payfund [(g.ping false hz).val, mw.grad _ hs _ hy i]
  · rw [err]; exact k false
  · cases c
    · rw [show (wind x false).v' s = 0 from rfl, jacobian_op.zero]
      simp; pay []
    · exact k true

attribute [local trop_rule] norm_cross_le

lemma wedge {y z} (hz : Label d t y z) :
    ‖transp (col d t z) (push x .A t y)‖ ≤ capital d * M d := by
  rw [push, h.zone.wedge hz.1]
  payfund [h.prices, h.norm_inv hz.1, h.rate_cap, (h.ping true hz).val, (h.pairing hz false).2]

private lemma framed (mw : Mount d (leg t) w) (c) {j} (f : Load ℝ j)
    (good : f.Good d.p (arena d) (leg t) (wind x c))
    (A : ℝ) (ha : (d.p.bond 156000)⁻¹ ≤ A)
    (init : ∀ y, 0.02 ≤ flame d .A release y → f.boundIn w release y A)
    (cost : ∀ s ∈ (leg t).I, ∀ y, 0.02 ≤ flame d .A s y → f.forceIn w s y A)
    {y} (hy : 0.07 ≤ d.ufire t y) :
    f.boundIn w t y (d.p.tierBudget 0 * A) :=
  (h.warm c .A (by simp) 0.02 0.07).framed
    (h.office c) good mw.reg (fun _ hs _ hy => h.balance c hs mw hy.le)
    (Gain.const (.inl (fun _ _ => by rw [mw.rate]; rfl)) ha)
    (fun _ hy => init _ hy.le) (fun _ hs _ hy => cost _ hs _ hy.le) _ h.now _ hy

omit h [KernelTheory] [SonarLaw d.p ℝ] [Fees d.p] in
private lemma reading {y a} :
    ((combo x .A).boundIn w t y (a * M d) ∧ (double x).boundIn w t y (a * N d)) ↔
      Pairing x t y (w.B t y) (w.C t y) a := by
  unfold Load.boundIn Pairing
  rw [Bool.forall_bool]
  rw [Kind.size, Kind.size]
  dsimp only
  rw [ofRealMat_real, ofRealMat_real]
  exact and_and_and_comm

lemma active_cap {y z} (hy : 0.07 ≤ d.ufire t y) (hz : Label d t y z) :
    Pairing x t y (col d t z) (col d t z).inverse (1 * factor d) := by
  obtain ⟨w, mw⟩ := mount x.w.ok h.fast.2
  have start y (hy : 0.02 ≤ flame d .A release y) :
      (combo x .A).boundIn w release y (capital d * M d) ∧
      (double x).boundIn w release y (capital d * N d) := by
    obtain ⟨z, hz⟩ := mw.label _ h.left hy
    obtain ⟨a, b⟩ := mw.columns _ h.left hy hz
    rw [reading, a, b]
    exact h.start.cash hz

  have both : Pairing x t y (w.B t y) (w.C t y) (d.p.tierBudget 0 * capital d) := by
    rw [← reading, mul_assoc, mul_assoc]
    refine ⟨h.framed mw false _ (h.team .A) _ (by payfund [h.prices])
      (fun _ g => (start _ g).1) ?_ hy,
      h.framed mw true _ h.pair _ (by payfund [h.prices]) (fun _ g => (start _ g).2) ?_ hy⟩
    · intro s hs y hy
      obtain ⟨z, hz⟩ := mw.label _ hs hy
      obtain ⟨a, _⟩ := mw.columns _ hs hy hz
      apply Load.one_forceIn (k := .impulse) (g := 0) (G := push x .A)
      rw [Kind.size, ofRealMat_real, a]
      exact (h.atTime hs).wedge hz
    · intro s _ y _
      have zero : ‖ofRealMat ℝ (w.C s y) 0‖ ≤ capital d * N d := by
        simp; payfund [h.prices]
      exact ⟨zero, zero⟩
  obtain ⟨a, b⟩ := mw.columns t h.now (le_trans (by norm_num) hy) hz
  rw [a, b] at both
  exact fun δ => ⟨(both δ).1.trans (by payfund [h.prices]),
    (both δ).2.trans (by payfund [h.prices])⟩

lemma strong : Strong x t :=
  ⟨h.spec_cap, h.pilot_cap, fun _ _ hy => h.cold hy, fun hy hz => h.active_cap hy hz⟩

end Station
end VorticityPreparation.LayerGeneration.Phys.Fast

end

end OAI.MathematicalPhysics.NavierStokes
