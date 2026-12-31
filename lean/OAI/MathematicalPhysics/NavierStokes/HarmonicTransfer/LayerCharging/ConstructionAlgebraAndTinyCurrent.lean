module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Mallet.Reed.Felt
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve

/-!
# Construction algebra and tiny current
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.LayerCharging.Mallet
open Analysis.AsymptoticField Set Filter Skyline ChargingGeometry
open scoped FastPack Topology

-- Use common context within each stage.
variable [Scale] [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
variable [Layout] [Skyline]

/-!
## Building strip fields

Properties preserved by pointwise ring operations and some
horizontal solvers:

* clear rates;
* locality (including across strip boundaries);
* rigid dependence on the calibration constant and through variables.

We keep these bundled (`Build`) so simple expressions and their
properties can both be written compositionally.
-/

section

/-- Inputs of a solve. -/
structure Inp where
  s : Reed
  c : 𝓡
  h : Co Plain

abbrev Inp.Good (p : Inp) (slow : Bool) (r : ℝ) := Blank.Fed slow r p.c p.h

/-- Agreement of all inputs along specified horizontal fibers. -/
structure Match (p p' : Inp) (m m' : Fiber) : Prop where
  cal : p.c = p'.c
  a : m.crop p.h.a = m'.crop p'.h.a
  b : m.crop p.h.b = m'.crop p'.h.b
  i : m.crop p.h.i = m'.crop p'.h.i
  v : p.s.v m.q = p'.s.v m'.q
  wide : p.s.wide m.q = p'.s.wide m'.q
  gamma : gamma p.s.b p.s.i m.q = gamma p'.s.b p'.s.i m'.q

/-- Families varying the calibration and through variables. -/
structure Sweep (slow : Bool) (r : ℝ) (p : 𝓡 → Inp) : Prop where
  reed (z) : (p z).s = (p 0).s
  cal : Disc (fun z => (p z).c)
  co : Disc (fun z => (p z).h)
  good (z) (h : ‖z‖ < 1) : (p z).Good slow r

/-- Properties of admissible ring expressions and solver operations.
The additional argument is a trial iterate during a correction. -/
structure Build (f : Inp → Plain → Plain) : Prop where
  ok {slow r p u} : Inp.Good p slow r → Clear slow r u → Clear slow r (f p u)
  eqn {slow r p u slow' r' p' u' m m'} :
    Inp.Good p slow r → Clear slow r u →
    Inp.Good p' slow' r' → Clear slow' r' u' →
    Match p p' m m' → m.crop u = m'.crop u' →
    m.crop (f p u) = m'.crop (f p' u')
  disc {slow r p} {u : 𝓡 → Plain} : Sweep slow r p →
    Disc u → (∀ z, ‖z‖ < 1 → Clear slow r (u z)) →
    Disc (fun z => f (p z) (u z))

/-- Builds without an extra trial iterate. -/
abbrev Built (f : Inp → Plain) := Build (fun p _ => f p)

variable {slow : Bool} {r : ℝ}

namespace Build

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem trial : Build (fun _ u => u) :=
  ⟨fun _ => id, fun _ _ _ _ _ => id, fun _ h _ => h⟩

variable {f g : Inp → Plain → Plain}

section

omit [MovingLoop.Wind] [MovingLoop.Room]

theorem add (h : Build f) (k : Build g) : Build (fun p u => f p u + g p u) where
  ok a b := (h.ok a b).add (k.ok a b)
  eqn a b c d m e := by rw [map_add, map_add, h.eqn a b c d m e, k.eqn a b c d m e]
  disc a b c := (h.disc a b c).add (k.disc a b c)

theorem sub (h : Build f) (k : Build g) : Build (fun p u => f p u - g p u) where
  ok a b := (h.ok a b).sub (k.ok a b)
  eqn a b c d m e := by rw [map_sub, map_sub, h.eqn a b c d m e, k.eqn a b c d m e]
  disc a b c := (h.disc a b c).sub (k.disc a b c)

theorem mul (h : Build f) (k : Build g) : Build (fun p u => f p u * g p u) where
  ok a b := (h.ok a b).mul (k.ok a b)
  eqn a b c d m e := by
    rw [Fiber.crop_mul, Fiber.crop_mul, h.eqn a b c d m e, k.eqn a b c d m e]
  disc a b c := (h.disc a b c).mul (k.disc a b c)

theorem smul (h : Build f) (t : 𝓡) : Build (fun p u => t • f p u) where
  ok a b := (h.ok a b).smul _
  eqn a b c d m e := by
    rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      h.eqn a b c d m e]
  disc a b c := (Disc.const _).smul (h.disc a b c)

end

theorem since (h : Build f) : Build (fun p u => since (f p u)) where
  ok a b := (h.ok a b).since
  eqn a b c d m e := by rw [Fiber.crop_since, Fiber.crop_since, h.eqn a b c d m e]
  disc a b c := (h.disc a b c).map (LayerCharging.since.restrictScalars 𝓡)

theorem stride (h : Build f) : Build (fun p u => stride (f p u)) where
  ok a b := (h.ok a b).stride a.rate_one
  eqn a b c d m e := by rw [Fiber.crop_stride, Fiber.crop_stride, h.eqn a b c d m e]
  disc a b c := (h.disc a b c).map (LayerCharging.stride.restrictScalars 𝓡)

omit [MovingLoop.Wind] [MovingLoop.Room] in
private theorem static {u : Plain} (ok : ∀ slow r, 1 ≤ r → Clear slow r u)
    (eqn : ∀ m m' : Fiber, m.crop u = m'.crop u) : Build (fun _ _ => u) :=
  ⟨fun a _ => ok _ _ a.rate_one, fun _ _ _ _ _ _ => eqn .., fun _ _ _ => Disc.const _⟩

theorem zero : Build (fun _ _ => 0) :=
  static (fun _ _ _ => Clear.zero) (fun _ _ => by rw [map_zero, map_zero])

theorem one : Build (fun _ _ => 1) :=
  static (fun _ _ => Clear.one) (fun _ _ => by rw [Fiber.crop_one, Fiber.crop_one])

theorem metric : Build (fun _ _ => metric) :=
  static (fun _ _ => Clear.metric) (fun _ _ => by rw [Fiber.crop_metric, Fiber.crop_metric])

theorem invG : Build (fun _ _ => invG) :=
  static (fun _ _ => Clear.invG) (fun _ _ => by rw [Fiber.crop_invG, Fiber.crop_invG])

theorem neg (h : Build f) : Build (fun p u => -f p u) := by
  simpa only [zero_sub] using zero.sub h

section

omit [MovingLoop.Wind] [MovingLoop.Room]

theorem a : Build (fun p _ => p.h.a) where
  ok h _ := h.clear.1
  eqn _ _ _ _ m _ := m.a
  disc s _ _ := s.co.fst

theorem b : Build (fun p _ => p.h.b) where
  ok h _ := h.clear.2.1
  eqn _ _ _ _ m _ := m.b
  disc s _ _ := s.co.snd.fst

theorem i : Build (fun p _ => p.h.i) where
  ok h _ := h.clear.2.2
  eqn _ _ _ _ m _ := m.i
  disc s _ _ := s.co.snd.snd

theorem cal (h : Build f) : Build (fun p u => (p.c ^ 2 - 1) • f p u) where
  ok v w := (h.ok v w).smul _
  eqn v w c d m e := by
    rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      m.cal, h.eqn v w c d m e]
  disc v w c := ((v.cal.pow 2).sub (Disc.const _)).smul (h.disc v w c)

theorem sq (h : Build f) : Build (fun p u => f p u ^ 2) := by
  simp only [pow_two]
  exact h.mul h

end

theorem flux (h : Build f) : Build (fun p u => Co.flux p.h (f p u)) :=
  ((((one.add a).mul h.sq).smul _).add (b.mul h)).add i

theorem vel (h : Build f) : Build (fun p u => Co.vel p.h (f p u)) :=
  ((one.add a).mul h).add b

omit [MovingLoop.Wind] [MovingLoop.Room] in
private theorem strip {F : Reed → Plain}
    (ok : ∀ s slow r, 1 ≤ r → Clear slow r (F s))
    (e : ∀ {p p' m m'}, Match p p' m m' → ∀ x ∈ skin.dom,
      F p.s (m.atP x) = F p'.s (m'.atP x)) :
    Build (fun p _ => F p.s) where
  ok v _ := ok _ _ _ v.rate_one
  eqn _ _ _ _ m _ := TrigonometricField.ext fun x hx => by
    rw [Fiber.crop_apply _ _ hx, Fiber.crop_apply _ _ hx]
    exact e m _ hx
  disc {_ _ p _} v _ _ := (Disc.const (F (p 0).s)).congr
    (fun z _ => congrArg F (v.reed z).symm)

variable [Selected] [SkylineLaw]

theorem V : Build (fun p _ => p.s.V) :=
  strip (fun s _ _ => s.vp.clear) (by
    intro p p' m m' h x hx
    rw [p.s.vp.apply (m.mem hx), p'.s.vp.apply (m'.mem hx)]
    exact congrArg _ h.v)

theorem gamma : Build (fun p _ => pick (gamma p.s.b p.s.i)) :=
  strip (fun _ _ _ => (SkylineLaw.gamma_mask _ _).pickable.clear) (by
    intro p p' m m' h x hx
    rw [(SkylineLaw.gamma_mask _ _).pickable.apply (m.mem hx),
      (SkylineLaw.gamma_mask _ _).pickable.apply (m'.mem hx)]
    exact congrArg _ h.gamma)

variable [Ray] [ReadySlot]

theorem G : Build (fun p _ => p.s.G) :=
  strip (fun s _ _ => s.G_clear) (by
    intro p p' m m' h x hx
    have e : p.s.label (m.atP x) = p'.s.label (m'.atP x) := Prod.ext rfl h.v
    rw [p.s.G_apply (m.mem hx), p'.s.G_apply (m'.mem hx), e])

theorem J : Build (fun p _ => p.s.J) :=
  strip (fun s _ _ => s.J_clear) (by
    intro p p' m m' h x hx
    have e : p.s.label (m.atP x) = p'.s.label (m'.atP x) := Prod.ext rfl h.v
    rw [p.s.J_apply (m.mem hx), p'.s.J_apply (m'.mem hx), e])

theorem felt (h : Build f) : Build (fun p u => p.s.felt (f p u)) where
  ok a b := Reed.felt_clear _ a.rate_one a.rate_le (h.ok a b)
  eqn a b c d m e := Reed.felt_congr _ a.rate_one a.rate_le m.v m.wide
    c.rate_one c.rate_le (h.ok a b) (h.ok c d) (h.eqn a b c d m e)
  disc {slow r p u} a b c := by
    have v := a.good 0 (by simp)
    exact ((p 0).s.felt_disc v.rate_one v.rate_le (h.disc a b c)
      (fun _ hz => h.ok (a.good _ hz) (c _ hz))).congr (fun z _ => by rw [a.reed z])

end Build

variable {f : Inp → Plain}

theorem Built.clear (b : Built f) {p} (h : Inp.Good p slow r) : Clear slow r (f p) :=
  b.ok h Clear.zero

theorem Built.like (b : Built f) {slow' r' p p' m m'}
    (h : Inp.Good p slow r) (h' : Inp.Good p' slow' r') (e : Match p p' m m') :
    m.crop (f p) = m'.crop (f p') :=
  b.eqn h Clear.zero h' Clear.zero e (by rw [map_zero, map_zero])

theorem Built.disk (b : Built f) {p} (h : Sweep slow r p) : Disc (fun z => f (p z)) :=
  b.disc h (Disc.const 0) (fun _ _ => Clear.zero)

end

/-!
## Corrections

We organize four corrections along a triangular system. Each
stays within point-dependent bounds and preserves the symbol,
disc and locality calculus. To invoke the contraction argument
(`IsBox.fixed`), one needs strict slack in bounding the correction
operation but no difference estimates.
-/

section

abbrev loose := scalePowerNorm (-0.5)
abbrev tight := scalePowerNorm (-0.84)

/-- Pointwise bound relative to a weight. -/
@[expose] def Holds (w : PlainPt → ℝ) (a : ℝ) (u : Plain) : Prop :=
  ∀ x ∈ plain.dom, ‖u x‖ ≤ a * w x

structure Correction (f : Inp → Plain → Plain) (w : Inp → PlainPt → ℝ) : Prop
    extends Build f where
  weight (p) : ∀ x ∈ plain.dom, w p x ∈ Icc 0 1
  push {slow r p u} : Inp.Good p slow r → Clear slow r u →
    Holds (w p) loose u → Holds (w p) tight (f p u)

/-- Solution, totalizing the limit of iterations from zero. -/
def correct (f : Inp → Plain → Plain) (p : Inp) : Plain :=
  limUnder atTop (fun n => (f p)^[n] 0)

open scoped Pointwise

namespace Correction

private def box (slow : Bool) (r : ℝ) (w : PlainPt → ℝ) : Set Plain :=
  {u | Clear slow r u ∧ Holds w loose u}

variable {slow : Bool} {r : ℝ} {w : PlainPt → ℝ}

omit [Layout] [Skyline] in
private theorem isBox (hr : 1 ≤ r) (h : ∀ x ∈ plain.dom, w x ∈ Icc 0 1) :
    IsBox (box slow r w) where
  zero := ⟨Clear.zero, fun _ hx =>
    norm_zero.trans_le (mul_nonneg (Real.exp_pos _).le (h _ hx).1)⟩
  add _ _ hu hv := ⟨hu.1.add hv.1, fun _ hx => um_add (hu.2 _ hx) (hv.2 _ hx)⟩
  smul _ _ ha hu := ⟨hu.1.smul _, fun _ hx => by
    rw [TrigonometricField.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hu.2 _ hx)⟩
  isClosed := by
    apply (isClosed_clear hr).inter (s₂ := {u | Holds w loose u})
    simp only [Holds, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (TrigonometricField.continuous_apply _).norm continuous_const
  isBounded := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨loose, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact TrigonometricField.norm_le fun _ hx => (hu.2 _ hx).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le (h _ hx).2)

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Skyline] in
private theorem scale {u : Plain} (hu : Clear slow r u) (b : Holds w tight u)
    (h : ∀ x ∈ plain.dom, w x ∈ Icc 0 1) :
    u ∈ ns (-0.3) • box slow r w := by
  refine ⟨_, ⟨hu.smul ((ns (-0.3))⁻¹), fun x hx => ?_⟩, smul_inv_smul₀ ?_ u⟩
  · rw [TrigonometricField.smul_apply, norm_smul]
    trop [b x hx, (h x hx).1]
  rw [← norm_pos_iff]
  trop []

variable {f : Inp → Plain → Plain} {W : Inp → PlainPt → ℝ} (c : Correction f W) {p : Inp}
include c

private theorem fixed (hp : p.Good slow r) :
    Clear slow r (correct f p) ∧
    Holds (W p) tight (correct f p) ∧
    correct f p = f p (correct f p) ∧
    Tendsto (fun n => (f p)^[n] 0) atTop (𝓝 (correct f p)) := by
  have b := isBox (slow := slow) hp.rate_one (c.weight p)
  have s : Sweep slow r (fun _ => p) :=
    ⟨fun _ => rfl, .const _, .const _, fun _ _ => hp⟩
  have r0 : RigOn (f p) (box slow r (W p)) :=
    fun _ d m => c.disc s d (fun z h => (m z h).1)
  have m : MapsTo (f p) (box slow r (W p)) (ns (-0.3) • box slow r (W p)) :=
    fun _ h => scale (c.ok hp h.1) (c.push hp h.1 h.2) (c.weight p)
  have t : ‖ns (-0.3)‖ < 1 := by trop []
  obtain ⟨u, h, e, k⟩ := b.fixed r0 t (fun _ h => b.smul_subset t.le (m h))
    (fun _ h => (b.scale _).sub (m h) (m b.zero))
  rw [correct, (k _ b.zero).limUnder_eq]
  exact ⟨h.1, e ▸ c.push hp h.1 h.2, e.symm, k _ b.zero⟩

theorem bound (hp : p.Good slow r) : Holds (W p) tight (correct f p) :=
  (c.fixed hp).2.1

theorem eq (hp : p.Good slow r) : correct f p = f p (correct f p) :=
  (c.fixed hp).2.2.1

theorem built : Built (correct f) := by
  have r0 (n) : Built (fun p => (f p)^[n] 0) := by
    induction n with
    | zero => exact Build.zero
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨fun h _ => c.ok h (ih.clear h),
        fun h _ k _ m _ => c.eqn h (ih.clear h) k (ih.clear k) m (ih.like h k m),
        fun s _ _ => c.disc s (ih.disk s) (fun z h => ih.clear (s.good z h))⟩
  constructor
  · exact fun h _ => (c.fixed h).1
  · intro _ _ _ _ _ _ _ _ m m' h _ k _ e _
    exact tendsto_nhds_unique_of_eventuallyEq
      (m.crop.continuous.tendsto' _ _ rfl |>.comp (c.fixed h).2.2.2)
      (m'.crop.continuous.tendsto' _ _ rfl |>.comp (c.fixed k).2.2.2)
      (Eventually.of_forall fun n => (r0 n).like h k e)
  · exact fun s _ _ => Disc.of_tendsto (fun n => (r0 n).disk s)
      (fun z h => (c.fixed (s.good z h)).2.2.2)

end Correction

end

/-!
## Virtual small solution

This is a slow-speed solve on the whole label interval. It is
later subtracted before solving for the desired fast solution.

We evolve in conservative form. Update for `Π u + S H = 0`
with seed (join value of `g*u`) is
`u ← seed/g - S(∫ H)`, integral in time since join.
This is cheap in `Silk`; the spatial term is cheap even
weighted by `g` if `H` itself is cheap with that weight.
-/

-- Specialize to this tile for brevity (and elaboration speed).
abbrev metricP : Plain := metric
abbrev invGP : Plain := invG
abbrev strainP : Plain := strain
abbrev strideP : Plain →L[𝓒] Plain := stride
abbrev sinceP : Plain →L[𝓒] Plain := since
abbrev PiTP : Plain →L[𝓒] Plain := PiT
abbrev dtP : Plain →L[𝓒] Plain := TrigonometricField.dt

namespace Inp
variable {p : Inp} {slow : Bool} {r : ℝ} {x : PlainPt}

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Skyline] in
private theorem part_norm (c : Co Plain) : ‖c.a‖ ≤ ‖c‖ ∧ ‖c.b‖ ≤ ‖c‖ ∧ ‖c.i‖ ≤ ‖c‖ :=
  ⟨le_max_left .., le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩

section

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Skyline]

theorem Good.an (g : p.Good slow r) : ‖p.h.a‖ ≤ tight := (part_norm p.h).1.trans g.norm
theorem Good.bn (g : p.Good slow r) : ‖p.h.b‖ ≤ tight := (part_norm p.h).2.1.trans g.norm
theorem Good.inorm (g : p.Good slow r) : ‖p.h.i‖ ≤ tight := (part_norm p.h).2.2.trans g.norm

theorem Good.unit (g : p.Good slow r) : ‖1 + p.h.a‖ ≤ 1 := by trop [g.an]

end

omit [Layout] [Skyline] in
theorem invG_le : ‖invGP‖ ≤ 1 :=
  TrigonometricField.norm_le fun x hx => by
    rw [invG_apply hx, norm_algebraMap', norm_inv]
    exact inv_le_one_of_one_le₀ (MovingLoop.one_le_g _)

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Skyline] in
theorem Good.small_flux (g : p.Good slow r) {u : Plain} (hu : ‖u‖ ≤ loose) :
    ‖p.h.flux u‖ ≤ tight := by
  rw [Co.flux]
  trop [hu, g.unit, g.bn, g.inorm]

section

omit [Layout] [Skyline]

private theorem op_bound {H : Plain} (h : Silk slow H) :
    ‖strideP (sinceP H)‖ ≤ ‖H‖ :=
  h.since.norm_stride.trans (norm_since _)

/-- A weighted stride bound. -/
private theorem stride_spatial {H : Plain} (h : Silk slow H) (hx : x ∈ plain.dom) :
    ‖(strideP H) x‖ ≤ ‖metricP * H‖ / ‖MovingLoop.g (point x)‖ := by
  apply h.stride_bound hx
  intro z hz
  let y := Frame.setZ x z
  have hy : y ∈ plain.dom := Screen.setZ_mem hx z
  have n : horizNear slow (point x) (point y) := by
    unfold point y
    rw [Frame.t_setZ, Frame.z_setZ]
    exact ⟨(horizNear_self (slow := slow) hx.1.1).1, hz⟩
  rw [← n.norm_g hx.1.1, le_div_iff₀' (one_pos.trans_le (MovingLoop.one_le_g _))]
  exact le_trans (by rw [TrigonometricField.mul_apply, norm_mul, metric_apply hy, norm_algebraMap'])
    ((metricP * H : Plain).norm_apply_le y)

private theorem stride_weight {H : Plain} (h : Silk slow H) :
    ‖metricP * strideP H‖ ≤ ‖metricP * H‖ :=
  TrigonometricField.norm_le fun _ hx => by
    rw [TrigonometricField.mul_apply, norm_mul, metric_apply hx, norm_algebraMap']
    exact (le_div_iff₀' (one_pos.trans_le (MovingLoop.one_le_g _))).mp (stride_spatial h hx)

private theorem op_metric (H : Plain) :
    metricP * strideP (sinceP H) = sinceP (metricP * strideP H) := by
  rw [metric_stride, metric_stride, dz_since]

private theorem evolve {u H c : Plain}
    (e : u = invGP * c - strideP (sinceP H))
    (t : dtP c = 0) :
    lhs u H = 0 ∧ ∀ x ∈ plain.dom, Frame.t x =
      ChargingGeometry.join → (metricP * u : Plain) x = c x := by
  have d : metricP * u = c - sinceP (metricP * strideP H) := by
    rw [e, mul_sub, ← mul_assoc, metric_invG, one_mul, op_metric]
  constructor
  · have z : metricP * lhs u H = 0 := by
      rw [lhs, mul_add, ← dt_metric_mul, d, map_sub, t, dt_since, sub_add_cancel]
    calc
      lhs u H = invGP * (metricP * lhs u H) := by
        rw [← mul_assoc, mul_comm invGP metricP, metric_invG, one_mul]
      _ = 0 := by rw [z, mul_zero]
  · intro x hx ht
    rw [d, TrigonometricField.sub_apply, since_apply _ hx, ht, intervalIntegral_same, sub_zero]

end

abbrev gammaP (p : Inp) := pick (gamma p.s.b p.s.i)
abbrev seed (p : Inp) := ns (-5) • p.gammaP

private def first (p : Inp) (u : Plain) :=
  invGP * p.seed - strideP (sinceP (p.h.flux u))

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Skyline] in
private theorem holds_one {A : ℝ} {u} : Holds (fun _ => 1) A u ↔ ‖u‖ ≤ A := by
  rw [TrigonometricField.norm_le_iff]
  simp only [Holds, mul_one]

/-! ### Tiny solution (`tiny`) -/

variable [Selected] [SkylineLaw]

private theorem first_ok : Correction first (fun _ _ => 1) where
  toBuild := (Build.invG.mul (Build.gamma.smul _)).sub Build.trial.flux.since.stride
  weight _ _ _ := ⟨zero_le_one, le_refl _⟩
  push {slow r p u} g cu hu := by
    rw [holds_one] at hu ⊢
    have d := (op_bound (Build.trial.flux.ok g cu).toSilk).trans (g.small_flux hu)
    have b : ‖p.gammaP‖ ≤ 1 := (SkylineLaw.gamma_mask _ _).pick_le
    rw [first, seed]
    trop [d, b, invG_le]

/-- The virtual tiny solution. -/
def tiny (p : Inp) : Plain := correct first p

theorem tiny_build : Built tiny := first_ok.built

theorem Good.tiny_bound (g : p.Good slow r) : ‖p.tiny‖ ≤ tight :=
  holds_one.mp (first_ok.bound g)

theorem Good.tiny_eq (g : p.Good slow r) :
    p.tiny = invGP * p.seed - strideP (sinceP (p.h.flux p.tiny)) :=
  first_ok.eq g

abbrev slowV (p : Inp) := p.h.vel p.tiny

theorem slowV_build : Built slowV := tiny_build.vel

theorem Good.slowV_bound (g : p.Good slow r) : ‖p.slowV‖ ≤ tight := by
  rw [slowV, Co.vel]
  trop [g.unit, g.tiny_bound, g.bn]

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Selected] [SkylineLaw] in
private theorem seed_static (p : Inp) : dtP p.seed = 0 := by
  rw [seed, gammaP, ContinuousLinearMap.map_smul_of_tower, dt_pick, smul_zero]

theorem Good.tiny_lhs (g : p.Good slow r) : lhs p.tiny (p.h.flux p.tiny) = 0 :=
  (evolve g.tiny_eq (seed_static p)).1

theorem Good.tiny_join (g : p.Good slow r) (hx : x ∈ plain.dom)
    (z : gamma p.s.b p.s.i x.2 = 0) (t : Frame.t x = ChargingGeometry.join) : p.tiny x = 0 := by
  have e := (evolve g.tiny_eq (seed_static p)).2 x hx t
  rw [TrigonometricField.mul_apply, seed, gammaP, TrigonometricField.smul_apply,
    (SkylineLaw.gamma_mask _ _).pickable.apply hx, z, map_zero, smul_zero, metric_apply hx] at e
  have m : (algebraMap 𝓡 𝓒) (MovingLoop.g (point x)) ≠ 0 :=
    ((map_ne_zero _).mpr (MovingLoop.g_pos _).ne')
  exact (mul_eq_zero.mp e).resolve_left m

theorem Good.tiny_mass (g : p.Good slow r) {m : Fiber} {t} (ht : t ∈ hours.dom)
    (z : gamma p.s.b p.s.i m.q = 0) : fill (m.crop p.tiny) t = 0 := by
  rw [fill_crop_eq m (tiny_build.flux.ok g Clear.zero).period join_mem ht]
  · rw [fill_of_const join_mem (c := 0), smul_zero]
    intro x
    have h : (ChargingGeometry.join, x) ∈ skin.dom := ⟨join_mem, trivial⟩
    rw [m.crop_apply _ h, g.tiny_join (m.mem h) z rfl]
  · exact fun a _ x => DFunLike.congr_fun g.tiny_lhs (m.atP (a, x))

/-! ### Tiny-solution density (`slowK`) -/

private def nextFlux (p : Inp) (u : Plain) := p.slowV * (invGP * (1 + u))
private def second (p : Inp) (u : Plain) := -(metricP * strideP (sinceP (nextFlux p u)))

private theorem next_build : Build nextFlux :=
  slowV_build.mul (Build.invG.mul (Build.one.add Build.trial))

private theorem second_ok : Correction second (fun _ _ => 1) where
  toBuild := (Build.metric.mul next_build.since.stride).neg
  weight _ _ _ := ⟨zero_le_one, le_refl _⟩
  push g cu hu := by
    rw [holds_one] at hu ⊢
    rw [second, norm_neg, op_metric]
    refine (norm_since _).trans ((stride_weight (next_build.ok g cu).toSilk).trans ?_)
    rw [nextFlux, mul_left_comm, ← mul_assoc metricP, metric_invG, one_mul]
    trop [g.slowV_bound, hu]

/-- Density for the virtual solution. -/
def slowK (p : Inp) := invGP * (1 + correct second p)

theorem slowK_build : Built slowK :=
  Build.invG.mul (Build.one.add second_ok.built)

omit [Layout] [Selected] [SkylineLaw] in
private theorem unscale (p : Inp) : metricP * p.slowK = 1 + correct second p := by
  rw [slowK, ← mul_assoc, metric_invG, one_mul]

theorem Good.slowK_bound (g : p.Good slow r) :
    ‖metricP * p.slowK - 1‖ ≤ tight := by
  rw [unscale, add_sub_cancel_left]
  exact holds_one.mp (second_ok.bound g)

theorem Good.slowK_unit (g : p.Good slow r) : ‖p.slowK‖ ≤ 1 := by
  rw [slowK]
  trop [holds_one.mp (second_ok.bound g), invG_le]

theorem Good.slowK_eq (g : p.Good slow r) :
    p.slowK = invGP - strideP (sinceP (p.slowV * p.slowK)) := by
  conv => lhs; rw [slowK, second_ok.eq g, second]
  rw [← sub_eq_add_neg, mul_sub, mul_one, ← mul_assoc invGP,
    mul_comm invGP metricP, metric_invG, one_mul]
  rfl

theorem Good.slowK_lhs (g : p.Good slow r) : lhs p.slowK (p.slowV * p.slowK) = 0 :=
  (evolve (c := 1) (by rw [mul_one]; exact g.slowK_eq)
    (TrigonometricField.pd_const _ _)).1

end Inp
end HarmonicTransfer.LayerCharging.Mallet

end

end OAI.MathematicalPhysics.NavierStokes
