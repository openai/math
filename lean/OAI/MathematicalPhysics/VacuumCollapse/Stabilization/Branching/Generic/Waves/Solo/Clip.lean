module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo.Spool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Tilt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo

/-!
# Clipping for silk; certifying single packets

Cd3, Cf, Hj2, Xp2. The estimates in `Spool` have two powers: a low power, with
tiny coefficient for the difference to playback; and, for that
difference, a high power with polynomial coefficient.

These give lower regularity extending across the tip, and a higher
regularity replacement for the difference field modulo tiny error:
we clip off its inner tail by a smooth cutoff at a suitable tiny
scale. We obtain the regularity, residual and playback certificates
from `Certify` for a single packet and its variation. We also
discharge the packet tasks not involving the central polarization
choice or waveform. This includes uniform estimates (`Stamp`)
outside the primary echo.

Thus at the end both constructions are reduced purely to their optical
tasks:

* `pbh` needs a drum reading its desired target at the event.
* `mode` needs a band (drums, for the two polarizations and all the voices)
  playing according to a score. This regards the waveform in the window,
  including its first variation.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Branching.Stab SmoothBranching.Stab SmoothBranching.Stab.Laser Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Ray Branching.Wedge SmoothBranching.Wedge Cal
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
open scoped SmoothBranching.FastInstances.Normed WaveFast

sb_fix_matrix

local notation "Z" => V 4

namespace Clip
open scoped SmoothBranching.Ultra.UPar

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x : Z} {c : Z → V 3} {k : ℕ} {L : ℝ} {f : Z → F}

/-! ## Lower regularity -/

-- Flat extension (compare Port/Bell)

structure Flat (c : Z → V 3) (k : ℕ) (L : ℝ) (f : Z → F) (x : Z) : Prop where
  zero : c x = 0 → f x = 0
  off : c x ≠ 0 → ContDiffAt ℝ k f x ∧ jnorm k f x ≤ L * ‖c x‖^2

lemma flat_diff (hc : Differentiable ℝ c) (h : ∀ᶠ y in 𝓝 x, Flat c k L f y)
    (hx : c x = 0) : HasFDerivAt f (0 : Z →L[ℝ] F) x := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.trans_isBigO ?_ (hc x).isBigO_sub
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have n : ∀ᶠ y in 𝓝 x, L * ‖c y‖ ≤ ε :=
    (tendsto_const_nhds.mul (hc x).continuousAt.tendsto.norm).eventually
      (ge_mem_nhds (by simpa [hx]))
  filter_upwards [n, h] with y n a
  rw [zero_apply, h.self_of_nhds.zero hx, hx, sub_zero, sub_zero, sub_zero]
  by_cases e : c y = 0
  · simp [a.zero e, e]
  exact (norm_le_jnorm ..).trans ((a.off e).2.trans (by
    rw [sq, ← mul_assoc]; gcongr))

lemma flat_cd (hc : Differentiable ℝ c) (h : ∀ᶠ y in 𝓝 x, Flat c k L f y)
    (hx : c x = 0) : ContDiffAt ℝ k f x ∧ jnorm k f x = 0 := by
  induction k generalizing F with
  | zero =>
    have a : ∀ᶠ y in 𝓝 x, ContinuousAt f y := by
      filter_upwards [h, h.eventually_nhds] with y k n
      by_cases e : c y = 0
      · exact (flat_diff hc n e).continuousAt
      · exact (k.off e).1.continuousAt
    rw [Nat.cast_zero, contDiffAt_zero, jnorm_zero, h.self_of_nhds.zero hx, norm_zero]
    exact ⟨⟨_, a, fun _ h => ContinuousAt.continuousWithinAt h⟩, rfl⟩
  | succ k ih =>
    have a : ∀ᶠ y in 𝓝 x, Flat c k L (fderiv ℝ f) y := by
      filter_upwards [h, h.eventually_nhds] with y k n
      exact ⟨fun e => (flat_diff hc n e).fderiv, fun e =>
        ⟨(k.off e).1.fderiv_right (Nat.cast_succ _).ge, jnorm_fderiv_le.trans (k.off e).2⟩⟩
    have b : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y := by
      filter_upwards [h, h.eventually_nhds] with y k n
      apply DifferentiableAt.hasFDerivAt
      by_cases e : c y = 0
      · exact (flat_diff hc n e).differentiableAt
      · exact (k.off e).1.differentiableAt (by simp)
    obtain ⟨d, j⟩ := ih a
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt, jnorm_succ', j,
      h.self_of_nhds.zero hx, norm_zero, max_self]
    exact ⟨⟨_, b.exists_mem, d⟩, rfl⟩

def lo (θ : Turf) := θ.S * 98 / 100
def hi (θ : Turf) := θ.S + 1000

structure Tune (θ : Turf) (x : Z) (c : Z → V 3) (β : ℝ) (ε : Hy ℝ) (m : Hy MusicBox) :
    Prop where
  turf : θ.Valid
  cd : ContDiff ℝ ∞ c
  angle : β ∈ Ioc 0 1
  pos : Ev (0 < ε)
  tiny : ε ≺[poly] 1
  silent {y : Hy Z} : Near (𝓝 x) y → Ev (c y = 0) → Ev (m.f y = 0 ∧ m.diff y = 0)
  plays {y : Hy Z} : Near (𝓝 x) y → Ev (c y ≠ 0) →
    ∃ D : Hy ℝ, Scale β ‖c y‖ D ∧ Sound θ ε D m y

variable {θ : Turf} {ε D p : Hy ℝ} {β : ℝ} {m : Hy MusicBox} {y : Hy Z}

lemma scale_pos (s : Scale β p D) : Ev (0 < D) := s.range.mono fun h => h.1

lemma scale_down (s : Scale β p D) : D ≲[poly] 1 :=
  .of_le ((scale_pos s).mono le_of_lt) (s.range.mono fun h => h.2)

lemma scale_power (s : Scale β p D) {a b : ℝ} {n : ℕ} (e : b + n ≤ a) :
    D^a/D^n ≲[poly] D^b := by
  refine .of_abs_le ?_
  filter_upwards [s.range] with _ h
  rw [← Real.rpow_natCast, ← Real.rpow_sub h.1,
    abs_of_pos (Real.rpow_pos_of_pos h.1 _), abs_of_pos (Real.rpow_pos_of_pos h.1 _)]
  exact Real.rpow_le_rpow_of_exponent_ge h.1 h.2 (by linarith)

lemma f_off (ht : θ.Valid) (s : Scale β p D) (h : Sound θ ε D m y) :
    JetAt poly (lo θ) (D^2) m.f y := by
  refine (h.f _).mono ?_
  have a : (2 : ℝ) + lo θ ≤ minPower θ := by
    unfold lo minPower; upar at ht.tower
  simpa only [Real.rpow_two] using scale_power s a

namespace Tune

variable (g : Tune θ x c β ε m)
include g

lemma flat (n : Near (𝓝 x) y) : Ev (Flat c (lo θ) ε⁻¹ m.f y) := by
  by_cases e : Ev (c y = 0)
  · filter_upwards [e, g.silent n e] with _ e a using ⟨fun _ => a.1, fun h => (h e).elim⟩
  have e := ev_not.mpr e
  obtain ⟨D, s, h⟩ := g.plays n e
  have j := f_off g.turf s h
  have p : Ev (0 < ‖c y‖) := e.mono norm_pos_iff.mpr
  have b : jnorm (lo θ) m.f y ≺[poly] ε⁻¹ * ‖c y‖^2 := by
    ugrow [j.bound, s.lower, g.tiny, g.pos, p]
  filter_upwards [e, g.pos, j.cd, b.strict.lt] with _ e pos a lt
  refine ⟨fun h => (e h).elim, fun _ => ⟨a, ?_⟩⟩
  rw [abs_of_nonneg (jnorm_nonneg ..), abs_of_nonneg (by positivity)] at lt
  exact lt.le

lemma red (n : Near (𝓝 x) y) (e : Ev (c y = 0)) :
    Ev (ContDiffAt ℝ (lo θ) m.f y ∧ jnorm (lo θ) m.f y = 0) := by
  obtain ⟨s, ns, h⟩ := exists_set_of_near _ (fun _ => g.flat)
  filter_upwards [e, h, n.ev (eventually_eventually_nhds.mpr ns)] with _ e h ns
  exact flat_cd (g.cd.differentiable (by decide)) (ns.mono h) e

lemma jet (n : Near (𝓝 x) y) : JetAt poly (lo θ) 1 m.f y := by
  by_cases e : Ev (c y = 0)
  · have a := g.red n e
    exact ⟨a.mono And.left, by ugrow [a.mono And.right]⟩
  obtain ⟨D, s, h⟩ := g.plays n (ev_not.mpr e)
  exact (f_off g.turf s h).mono (by ugrow [scale_down s])

end Tune

/-! ## Higher regularity modulo tiny error -/

lemma power_iff {a b : Hy ℝ} {r : ℝ} (h : 0 < r)
    (p : Ev (0 ≤ a)) (q : Ev (0 ≤ b)) :
    a ^ r ≲[poly] b ^ r ↔ a ≲[poly] b :=
  Budget.bound_rpow_iff (Budget.poly_powers ..) (.const _) (.of_forall h) p q

lemma tiny_power {a : Hy ℝ} {r : ℝ} (h : 0 < r)
    (p : Ev (0 < a)) (t : a ≺[poly] 1) :
    a ^ r ≺[poly] 1 := by
  intro e
  exact t ((power_iff h (.of_forall zero_le_one) (p.mono le_of_lt)).mp
    (by simpa only [Real.one_rpow]))

/-- Clip at this scale in the transverse coordinates. -/
def width (θ : Turf) (β ε : ℝ) := ε ^ (β / maxPower θ)

def χ : V 3 → ℝ := (Drum.cutoff 0 zero_lt_one).choose

def gate (c : Z → V 3) (d : ℝ) (y : Z) := χ (d⁻¹ • c y)
def clipped (c : Z → V 3) (d : ℝ) (m : MusicBox) : Audio :=
  fun y => (1 - gate c d y) • m.diff y

lemma χ_ok : ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Metric.closedBall 0 1 ∧ χ =ᶠ[𝓝 0] 1 :=
  (Drum.cutoff 0 zero_lt_one).choose_spec

variable {d : Hy ℝ}

lemma gate_one (cc : Continuous c) (h : ‖c y‖ ≺ d) :
    Ev (gate c d =ᶠ[𝓝 y] 1) := by
  have a : ‖d⁻¹ • c y‖ ≺ 1 := by simp only [norm_smul]; ugrow [h]
  have n : Near (𝓝 0) (d⁻¹ • c y) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr a)
  filter_upwards [n.ev χ_ok.2.2.eventually_nhds] with _ e
  have k : ContinuousAt (fun z => d⁻¹ • c z) y := by fun_prop
  exact k.eventually e

lemma gate_zero (cc : Continuous c) (pd : Ev (0 < d)) (h : d ≺ ‖c y‖) :
    Ev (gate c d =ᶠ[𝓝 y] 0) := by
  filter_upwards [pd, h.lt] with _ p e
  have t : d⁻¹ • c y ∉ tsupport χ := by
    refine mt (fun t => χ_ok.2.1 t) ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      not_le, lt_inv_mul_iff₀ p, mul_one]
    simpa only [abs_of_pos p, abs_norm] using e
  have k : ContinuousAt (fun z => d⁻¹ • c z) y := by fun_prop
  exact k.eventually (notMem_tsupport_iff_eventuallyEq.mp t)

lemma χ_jet {z : Hy (V 3)} : AllJetAt poly 1 χ z := by
  by_cases h : Ev (z ∈ tsupport χ)
  · exact .of_compact (isCompact_closedBall 0 1)
      (fun _ _ => χ_ok.1.contDiffAt) (h.mono fun p => χ_ok.2.1 p)
  exact AllJetAt.zero.congr ((ev_not.mpr h).mono notMem_tsupport_iff_eventuallyEq.mp)

lemma scale_inv (s : Scale β p D) : 1 ≲[poly] D⁻¹ := by
  ugrow [scale_down s, scale_pos s]

lemma gate_tilt (cc : ContDiff ℝ ∞ c) (pd : Ev (0 < d))
    (n : Near (𝓝 x) y) (s : Scale β ‖c y‖ D) :
    TiltAt poly 1 (fun _ => D⁻¹) (gate c d) y := by
  have nz : Ev (∀ _ : Fin 4, D⁻¹ ≠ 0) :=
    (scale_pos s).mono fun h _ => inv_ne_zero h.ne'
  by_cases h : ‖c y‖ ≲ d
  · have a : AllJetAt poly 1 c y := .of_near cc.contDiffAt n
    have b : TiltAt poly d (fun _ => D⁻¹) c y := by
      refine .of_pd nz (fun k => (a k).cd) (poly.of_bound h) ?_
      exact fun i => .of_all ((a.pd i).mono (by ugrow [h, s.lower, scale_pos s])) fun _ => scale_inv s
    have t : TiltAt poly 1 (fun _ => D⁻¹) (fun z => d⁻¹ • c z) y :=
      (b.const_smul (.refl _)).mono (by ugrow [])
    exact t.post χ_jet
  exact (TiltAt.zero nz).congr (gate_zero cc.continuous pd h)

namespace Tune

lemma max_pos : 0 < maxPower θ := by unfold maxPower; positivity

variable (g : Tune θ x c β ε m)
include g

lemma min_pos : 0 < minPower θ := by unfold minPower; upar at g.turf.tower

lemma width_pos : Ev (0 < width θ β ε) := g.pos.mono fun h => Real.rpow_pos_of_pos h _

lemma thin : width θ β ε ≺[poly] 1 :=
  tiny_power (div_pos g.angle.1 max_pos) g.pos g.tiny

lemma cheap (s : Scale β p D) (h : width θ β ε ≲ p) :
    Boost.two ε (minPower θ) (maxPower θ) D ≲[poly] D ^ maxPower θ := by
  have e : ε ≲[poly] D ^ maxPower θ := by
    apply (power_iff (div_pos g.angle.1 (max_pos (θ := θ))) (g.pos.mono le_of_lt)
      ((scale_pos s).mono fun h => Real.rpow_nonneg h.le _)).mp
    refine (poly.of_bound (h.trans s.upper)).trans (.of_ev_eq ?_)
    filter_upwards [scale_pos s] with _ q
    rw [← Real.rpow_mul q.le, mul_div_cancel₀ _ max_pos.ne']
  have b : D ^ minPower θ ≲[poly] 1 := by
    simpa only [Real.one_rpow] using (power_iff g.min_pos
      ((scale_pos s).mono le_of_lt) (.of_forall zero_le_one)).mpr (scale_down s)
  unfold Boost.two
  ugrow [e, b]

lemma high (n : Near (𝓝 x) y) :
    JetAt poly (hi θ) 1 (clipped c (width θ β ε) m) y := by
  by_cases h : width θ β ε ≲ ‖c y‖
  · have e := (h.nz (g.width_pos.mono ne_of_gt)).mono norm_ne_zero_iff.mp
    obtain ⟨D, s, j⟩ := g.plays n e
    have a := gate_tilt g.cd g.width_pos n s
    have b : TiltAt poly (Boost.two ε (minPower θ) (maxPower θ) D)
        (fun _ => D⁻¹) m.diff y :=
      .of_jet ((scale_pos s).mono fun h => inv_ne_zero h.ne') (fun k => by
        simpa only [inv_pow, ← div_eq_mul_inv] using j.diff k)
    have q := ((TiltAt.const (c := 1) a.nz (by simp only [norm_one]; exact .rfl)).sub a).smul
      (b.mono (g.cheap s h))
    refine (q.jet (fun _ => .rfl) (scale_inv s) (hi θ)).mono ?_
    have l : (0 : ℝ) + hi θ ≤ maxPower θ := by unfold hi maxPower; push_cast; linarith
    simpa only [one_mul, inv_pow, ← div_eq_mul_inv, Real.rpow_zero] using scale_power s l
  exact JetAt.zero.congr ((gate_one g.cd.continuous h).mono fun e => e.mono fun z k => by
    simp [clipped, k])

lemma faint (n : Near (𝓝 x) y) (h : ‖c y‖ ≲ width θ β ε) :
    ‖m.diff y‖ ≺[poly] 1 := by
  by_cases e : Ev (c y = 0)
  · have b : Ev (‖m.diff y‖ = 0) := (g.silent n e).mono fun h => norm_eq_zero.mpr h.2
    ugrow [b]
  obtain ⟨D, s, j⟩ := g.plays n (ev_not.mpr e)
  have q := (j.diff 0).val
  simp only [Boost.two, pow_zero, div_one] at q
  have t : D ≺[poly] 1 := by ugrow [h, s.lower, g.thin]
  have a := tiny_power g.min_pos (scale_pos s) t
  have b := tiny_power (max_pos (θ := θ)) (scale_pos s) t
  ugrow [a, b, q, g.tiny]

lemma close (n : Near (𝓝 x) y) :
    Generic.Close (m.diff y) (clipped c (width θ β ε) m y) := by
  simp only [Generic.Close, clipped, sub_smul, one_smul, sub_sub_cancel, norm_smul]
  by_cases h : ‖c y‖ ≲ width θ β ε
  · have b : ‖gate c (width θ β ε) y‖ ≲[poly] 1 := χ_jet.val
    ugrow [g.faint n h, b]
  have z : Ev (‖gate c (width θ β ε) y‖ = 0) :=
    (gate_zero g.cd.continuous g.width_pos h).mono fun e => norm_eq_zero.mpr e.self_of_nhds
  ugrow [z]

end Tune
end Clip

/-! ## Certificates from a drum -/

variable {e : Cal.Env} {r : Rig e} {a : Route r}
open Test

lemma zone_one : r.M.cap 1 ⊆ r.zone :=
  fun x h => lt_trans (show r.M.f x < 1 from h) (by norm_num)

lemma Rig.Solid.here (g : r.Solid) {y : Hy Z} (h : Here r.M y) :
    ∃ x ∈ r.zone, Near (𝓝 x) y := by
  obtain ⟨x, n⟩ := g.std y
    (h.1.mono fun h => (show r.M.f y < 1 from h).le.trans (by norm_num)) h.2
  have k : r.M.f x ≤ 1 := (n.map g.built.smooth.continuous.continuousAt).closed isClosed_Iic
    (h.1.mono fun h => le_of_lt (show r.M.f y < 1 from h))
  exact ⟨x, k.trans_lt (by norm_num), n⟩

lemma Rig.Solid.move_here (g : r.Solid) {y : Hy Z} (h : Ev (y ∈ r.M.cap 1)) :
    ∃ k : Hy ℤ, Here r.M (y - r.f.step k) := by
  obtain ⟨k, a⟩ := g.period_shift y
  refine ⟨k, ?_, a⟩
  filter_upwards [h] with _ h
  exact lt_of_eq_of_lt ((g.step k).sub_eq y) h

lemma silent2 {f : Audio} {x k} (h : 2 ≤ k)
    (e : ContDiffAt ℝ (k : ℕ) f x ∧ jnorm k f x = 0) : j2 f x = 0 := by
  have q l (b : l.length ≤ 2) : pds l f x = 0 :=
    norm_le_zero_iff.mp ((norm_pds_le_jnorm e.1 (b.trans h)).trans_eq e.2)
  exact Prod.ext (Prod.ext (q [] (by simp)) (funext fun i => q [i] (by simp)))
    (funext fun i => funext fun j => q [i, j] (by simp))

namespace Drum

def single (d : Drum a) (u : ℂ) : Hy Single :=
  (d.q u, Ground.curry (d.audio u))

def variation (d : Drum a) (u : ℂ) : Hy (Cx Field) :=
  Cx.map (show Audio →ₗ[ℝ] Field from
    ⟨⟨Ground.curry, fun _ _ => rfl⟩, fun _ _ => rfl⟩) (d.daudio u)

variable {d : Drum a}

lemma single_field [UIdx] (u) : (d.single u).2.uncurry = d.audio u :=
  Ground.uncurry_curry (d.audio u)

lemma variation_field [UIdx] (u w) : (d.variation u w).uncurry = d.daudio u w :=
  Ground.uncurry_curry (d.daudio u w)

namespace Played

variable [Tracks] [Cusp.Engine] [Gear.Climate] (g : d.Played)
include g

lemma coord_cd : ContDiff ℝ ∞ r.τ.view.coord := by
  have e : sp ∘ Frame.unchart r.τ.frame = r.τ.view.coord := funext fun _ => sp_tx ..
  rw [← e]
  exact contDiff_sp.comp (contDiff_iff_contDiffAt.mpr fun _ =>
    Frame.cd_unchart g.studio.cd_frame.contDiffAt (g.solid.slot _))

variable [RegularityAPI] [LawAPI] [RetAPI] [Cusp.EmitAPI] [ProbeAPI]
variable {u : ℂ} {w : Option ℂ}

lemma tune (u w) {x} (hx : x ∈ r.zone) :
    Clip.Tune e.θ x r.τ.view.coord r.β d.error (d.bar u w) where
  turf := g.right.turf
  cd := g.coord_cd
  angle := g.angle
  pos := .of_forall (March.error_pos _)
  tiny := g.tiny
  silent n h :=
    (g.quiet_red u (n.open g.solid.zone_open hx) h).mono fun q => q.bar w
  plays := g.recording u w hx

lemma energy {f : Hy Field} (e : ∀ [UIdx], f.uncurry = (d.bar u w).f) :
    Energy r.τ r.M f where
  jet h := by
    obtain ⟨x, hx, n⟩ := g.solid.here h
    simp only [e]
    exact (g.tune u w hx).jet n
  red h := by
    obtain ⟨x, hx, n⟩ := g.solid.here (tip_here g.solid.built h)
    filter_upwards [(g.tune u w hx).red n (.of_forall (coord_tip g.solid.built _))] with _ j
    rw [e]
    exact le_antisymm ((jnorm_mono (precision_le _)).trans_eq j.2) (jnorm_nonneg ..)
  fades h := by
    simp only [e]
    exact g.fades u w (zone_one h.1) ((g.solid.tip _).not.mpr h.2)

lemma silk {f : Hy Field} (h : ∀ [UIdx], f.uncurry = (d.bar u w).diff) :
    Silk e.θ r.M f := by
  refine ⟨Ground.curry (Clip.clipped r.τ.view.coord (Clip.width e.θ r.β d.error) (d.bar u w)),
    fun y hy => ?_⟩
  obtain ⟨x, hx, n⟩ := g.solid.here hy
  simp only [Ground.uncurry_curry, h]
  exact ⟨(g.tune u w hx).high n, (g.tune u w hx).close n⟩

lemma residual (u w) {y : Hy Z} (hy : Here r.M y) :
    Generic.Close ((d.bar u w).res y) 0 := by
  obtain ⟨x, hx, n⟩ := g.solid.here hy
  simp only [Generic.Close, sub_zero]
  by_cases p : Ev (r.τ.view.coord y ≠ 0)
  · obtain ⟨_, _, h⟩ := (g.tune u w hx).plays n p
    exact h.res
  have p := not_not.mp (mt ev_not.mpr p)
  have j (w) := ((g.tune u w hx).red n p).mono (silent2 (two_le g.right.turf))
  have b : Ev (‖(d.bar u w).res y‖ = 0) := by
    filter_upwards [j w, j none] with _ a b using norm_eq_zero.mpr (res_zero a b)
  ugrow [b]

theorem clear (u) : Clear r.τ r.M (d.single u) where
  size := g.size u
  page := ⟨_, g.cost_pos, .of_forall (fun h => g.box (g.support u (subset_closure h)))⟩
  energy := g.energy (u := u) (w := none) (single_field u)
  echo := by
    filter_upwards [g.echo_audio u] with _ p x _
    rw [single_field]
    simpa only [Flare.Rig_step_one] using p 1 x
  silk := g.silk (u := u) (w := none) (by
    intro
    exact congrArg (· - d.tape u) (single_field u))
  tiny h := by
    simp only [Test.residual, single_field]
    exact g.residual u none h

theorem shade (u) : Shade r.τ r.M (d.single u) d.v (d.variation u) where
  energy w := g.energy (u := u) (w := some w) (variation_field u w)
  twist := by
    filter_upwards [g.echo_daudio u] with _ p x _ w
    simp only [variation_field]
    simpa only [Flare.Rig_step_one, turn, zpow_one] using p 1 w x
  silk w := g.silk (u := u) (w := some w) (by
    intro
    exact congrArg (· - d.dtape u w) (variation_field u w))
  tiny w _ h := by
    simp only [dresidual, Test.residual, single_field, variation_field]
    exact g.residual u (some w) h

lemma red (u w) {y : Hy Z} (hy : Ev (y ∈ r.M.cap 1))
    (h : Ev (sp y = (r.s.site.shell.red (y 0)).1)) :
    JetAt poly (Clip.lo e.θ) 0 (d.bar u w).f y := by
  obtain ⟨k, q⟩ := g.solid.move_here hy
  have p : Ev (r.τ.view.coord (y - r.f.step k) = 0) := by
    filter_upwards [h] with _ h
    rw [g.solid.coord_sub]
    exact (g.solid.red _).mpr h
  obtain ⟨x, hx, n⟩ := g.solid.here q
  have j (w) : JetAt poly (Clip.lo e.θ) 0 (d.bar u w).f (y - r.f.step k) := by
    have t := (g.tune u w hx).red n p
    exact ⟨t.mono And.left, by ugrow [t.mono And.right]⟩
  cases w with
  | none => exact Rig.Solid.jet_of_period _ ((g.echo_audio u).mono fun a => a k) (j _)
  | some w =>
    have s (w : ℂ) (t : Hy ℝ) := (j w).const_smul (.refl t)
    simp only [sub_eq_neg_add, mul_zero] at s
    let v : Hy ℂ := d.turn w k
    refine (JetAt.comp_add_left (-r.f.step k)
      ((s (pole false) v.re).sub (s (pole true) v.im))).congr ?_
    filter_upwards [g.echo_daudio u] with _ a
    refine .of_forall fun z => ?_
    have b := a k w (-r.f.step k + z)
    rw [neg_add_cancel_comm, pole_span _ (d.turn w k)] at b
    exact b

open Packet
variable {b : ℝ}

lemma flat (u w) :
    Ev (∀ y ∈ r.M.cap 1, sp y = (r.s.site.shell.red (y 0)).1 →
      jnorm (precision e.θ) (d.bar u w).f y = 0) := by
  rw [ev_forall]
  intro y
  rw [ev_imp]
  intro h
  rw [ev_imp]
  intro p
  have t := ((g.red u w h p).of_le (.of_forall (precision_le _))).bound
  exact not_not.mp fun e =>
    (t.nz (ev_not.mpr e)).exists.choose_spec rfl

theorem good (u) (hb : a.belt ≤ b) :
    Packet.Good r.s r.M r.pose r.deploy b (d.single u) where
  size := g.size u
  page := .of_forall (fun h => g.boxlet_page (g.support u (subset_closure h)))
  stamp := {
    jet h _ := by
      obtain ⟨k, q⟩ := g.solid.move_here h
      refine Rig.Solid.jet_of_period _ ?_
        (((g.clear u).energy.jet q).of_le (.of_forall (precision_le _)))
      simp only [single_field]
      exact (g.echo_audio u).mono fun p => p _
    red := by simp only [single_field]; exact g.flat u none
    support := by
      filter_upwards [(g.ray false).support] with _ h y m n s
      rw [single_field, audio]
      exact ((g.route.footprint hb h y m n s).mono fun _ k =>
        (congrArg (fanout (listen u)) k).trans (map_zero _))
  }

theorem stamp (u w) (hb : a.belt ≤ b) :
    StampOn r.s r.M (r.f.tree b) (fun (t : Hy ℝ) => t ≲ 1) (d.variation u w) where
  jet h t := (((g.shade u).energy w).jet ⟨h, t⟩).of_le (.of_forall (precision_le _))
  red := by simp only [variation_field]; exact g.flat u (some w)
  support := by
    filter_upwards [g.tagged.support] with _ h y m n s
    rw [variation_field]
    exact ((g.route.footprint hb (h w) y m n s).mono fun _ k =>
      (congrArg (fanout (listen u)) k).trans (map_zero _))

end Played

/-! ## Assembling them -/

lemma single_re [UIdx] :
    (d.single 1).2.uncurry = CVec.reV ∘ d.f := by
  rw [single_field]
  funext x i
  exact congrArg Complex.re (one_mul _)

lemma variation_re [UIdx] (w) :
    (d.variation 1 w).uncurry = CVec.reV ∘ d.df w := by
  rw [variation_field]
  funext x i
  exact congrArg Complex.re (one_mul _)

open Packet Packet.PBH

def side (col b : Bool) : ℂ :=
  if b then (if col then Complex.I else -Complex.I) else 1

def halves (d : Drum a) (col b : Bool) : Hy Single := d.single (side col b)

lemma single_im [UIdx] (col : Bool) :
    ((d.halves col true).2).uncurry =
      if col then -(CVec.imV ∘ d.f) else CVec.imV ∘ d.f := by
  rw [halves, single_field]
  funext x i
  change (side col true * d.f x i).re = _
  cases col <;> simp [side, CVec.imV]

def polarity (col : Bool) : Ten ℂ →L[ℝ] Ten ℂ :=
  if col then fanout Complex.conjCLE.toContinuousLinearMap else ContinuousLinearMap.id ℝ _

lemma polarity_up (k : Ten ℝ) (col) : polarity col (up k) = up k := by
  cases col
  · rfl
  · exact funext fun i => Complex.conj_ofReal (k i)

lemma channel [UIdx] (φ : Z → ℝ) (col) :
    PBH.solo φ col (d.halves col) = polarity col ∘ Focus.demod φ d.f := by
  funext x i
  have e : (d.halves col false).2.uncurry = CVec.reV ∘ d.f := single_re
  rw [PBH.solo, e, single_im]
  cases col with
  | false =>
    change _ * ((d.f x i).re + Complex.I * (d.f x i).im) = _
    rw [mul_comm Complex.I, Complex.re_add_im]
    rfl
  | true =>
    change Distr.osc (K * -φ x) * ((d.f x i).re + Complex.I * ↑(-(d.f x i).im)) =
      starRingEnd ℂ (Focus.untone (φ x) * _)
    rw [map_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · simp [Distr.osc, Focus.untone, ← Complex.exp_conj]
    · apply Complex.ext <;> simp

def Reads (d : Drum a) (k : Ten ℝ) : Prop :=
  Near (𝓝 (up k)) (Focus.demod r.φ d.f r.pose.e)

lemma leading {k} (h : d.Reads k) (col) :
    Stack.leading (PBH.solo r.φ col (d.halves col)) r.pose.e k := by
  simp only [channel, Stack.leading, ← dist_eq_norm, ← near_nhds_iff]
  simpa only [polarity_up] using! h.map (polarity col).continuous.continuousAt

end Drum

open Packet
variable {U V' : Set Z} {b : ℝ}

/-- Window impressions on a requested set (usually closure of U). -/
structure View (a : Route r) (b : ℝ) (S : Set Z) : Prop where
  width : a.belt ≤ b
  zone : S ⊆ r.zone
  see : ∀ x ∈ S, a.seen x

section
open SmoothBranching.Ultra.Extensions

variable [Tracks] [Cusp.Engine] [Gear.Climate] {d : Drum a}

lemma Drum.OK.toWave (h : d.OK) (q : View a b U) :
    Base r.s r.M b r.pose r.deploy U d.f :=
  (h.ray false).base h.route.toValid q.width q.zone q.see

theorem Drum.Played.pbh [RegularityAPI] [LawAPI] [RetAPI] [Cusp.EmitAPI] [ProbeAPI]
    (h : d.Played) (q : View a b (closure U ∪ V')) (u : IsCompact (closure U))
    {k} (l : d.Reads k) {t : Target} (tgt : t.Hit r.s.site.shell r.pose k) (col) :
    PBHReady r.s r.M b r.pose r.deploy t col U V' (d.halves col) k d.f where
  lock := {
    hit := tgt
    limit := leading l col
    good _ := h.good _ q.width
    regular x hx := by
      obtain ⟨y, hy, n⟩ := u.exists_near (x := x) (hx.mono fun h => subset_closure h)
      obtain ⟨W, e, a⟩ := (h.toWave q).demod y (.inl hy)
      simp only [channel]
      exact (a _ (n.mem e)).map _
  }
  clear _ := h.clear _
  base := h.toWave q
  re := .of_forall single_re
  im := .of_forall (single_im col)

end

structure Band {e : Cal.Env} {r : Rig e} (_a : Route r) (c : Choir) where
  target : Fin 2 → ScreenC
  face : Fin 2 → Face
  silence : Fin 2 → Accent
  tag : Fin 2 → Fin c.n → Accent

namespace Band

variable {c : Choir} (p : Band a c)

def bed (i) := Drum.put a c.r (p.target i) (p.face i) mute (p.silence i)

def row (i j) := Drum.put a c.r (p.target i) (p.face i) (c.voice j) (p.tag i j)

def kit (g : Carrier) : DuoSet c where
  carrier := g
  single i := (p.bed i).single 1
  variation i j := (p.row i j).variation 1

structure Plays [Tracks] [Cusp.Engine] [Gear.Climate] : Prop where
  bed (i) : (p.bed i).OK
  row (i j) : (p.row i j).OK

theorem launch [Stage] [Tracks] [Cusp.Engine] [Gear.Climate]
    [RegularityAPI] [TailAdapterAPI] [RetAPI] [Focus.FadesAPI] [StateAPI]
    (g : r.SetUp) (t : a.Valid) (h : Music r.s r.M c)
    (x : Fin 2 → ScreenC) : ∃ p : Band a c, p.Plays ∧ p.target = x := by
  choose H k using fun i => Drum.launch_music g t h (x i)
  choose e E using fun i => (k i).1
  choose b B using fun i => (k i).2
  exact ⟨⟨x, H, e, b⟩, ⟨E, B⟩, rfl⟩

abbrev wave (i : Fin 2) : Hy Wave := (p.face i).f

abbrev part (i : Fin 2) (j : Fin c.n) : Hy (Cx Wave) := (p.tag i j).df

variable [Tracks]

/-- Carrier obligations for a mode band. -/
structure Score (g : Carrier) (U : Set Z) (fr : Fin 2 → Z) : Prop where
  active : ∀ x ∈ U, g.Active x
  muted : ∀ x ∈ U, x ∉ r.f.tree a.belt → g.Muted x
  phase : ∀ x ∈ U, g.phase (0, x) = r.φ x
  send : ∃ T, Stretch T ∧ g.B = send T (c.symbol r.center (grad r.ink r.center))
  flash : g.Flash c.r r.s.I (c.metric r.τ) r.pose.e fr
  reads (i) : Ev (∀ x ∈ U,
    DifferentiableAt ℝ (g.wave c.r i) (0, x) ∧
    p.wave i x = g.wave c.r i (0, x) ∧
    ∑ j, p.part i j 1 x = K ^ c.r • fderiv ℝ (g.wave c.r i) (0, x) (1, 0))

variable {p} {g : Carrier} {fr : Fin 2 → Z}

lemma Score.hear (h : p.Score g U fr) (i) :
    Ev (∀ x ∈ U,
      ((p.bed i).single 1).2.uncurry x = g.signal c.r i (0, x) ∧
      ∑ j, ((p.row i j).variation 1 1).uncurry x =
        K ^ c.r • fderiv ℝ (g.signal c.r i) (0, x) (1, 0)) := by
  let R : Ten ℂ →L[ℝ] Ten ℝ := fanout Complex.reCLM
  filter_upwards [h.reads i] with _ k x hx
  obtain ⟨d, u, v⟩ := k x hx
  simp only [Drum.single_re, Drum.variation_re, ← Carrier.real_wave]
  refine ⟨congrArg R u, ?_⟩
  change ∑ j, R (p.part i j 1 x) =
    K ^ c.r • fderiv ℝ (R ∘ g.wave c.r i) (0, x) (1, 0)
  rw [← map_sum, v, map_smul, (R.hasFDerivAt.comp _ d.hasFDerivAt).fderiv]
  rfl

variable [Cusp.Engine] [Gear.Climate] [RegularityAPI] [LawAPI]
  [RetAPI] [Cusp.EmitAPI] [ProbeAPI] [StationAPI] [MoldAPI] [Cusp.AlignAPI] [Cusp.LocatorAPI]

theorem Plays.mode (h : p.Plays) (q : View a b (closure U)) (s : p.Score g U fr) :
    ModeReady r.s r.M b r.pose r.deploy c U fr (p.kit g) p.wave p.part where
  manifests := {
    good i := (h.bed i).played.good 1 q.width
    exit i := ((h.bed i).ray false).exit (h.bed i).route.toValid
      (.of_forall Drum.single_re) q.width
    backs i := ⟨fun j w => (h.row i j).played.stamp 1 w q.width, s.hear i⟩
    tag := by rw [← (h.bed 0).solid.center_eq]; exact s.send
    active := s.active
    phase := s.phase
    muted x hx e := s.muted x hx (fun k => e (r.f.tree_mono q.width k))
    flash := s.flash
  }
  clear i := (h.bed i).played.clear 1
  shade i j := (h.row i j).played.shade 1
  base i := (h.bed i).toWave q
  tag i j := (h.row i j).tagged.tag (h.row i j).route.toValid _ rfl
    q.width (fun _ => rfl) q.zone q.see
  re i := .of_forall Drum.single_re
  dre i j := .of_forall Drum.variation_re
  agrees i := (s.reads i).mono fun k x hx => (k x hx).2

end Band

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Solo
