module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Triangle
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Scheduling
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
public import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.Param

/-!
# The two geodesic regimes

Paper II A4.2 and A4.10. We construct Riccati gauges for the
Jacobi system:

* High speed. Use total length L, corrected rate `μ + kick/P`.
  Spatial oscillation of the kick along a geodesic then provides
  precisely the discrepancy of the Jacobi coefficient.
* Low speed. Use the actual metric and rate m. Once the speed
  is low in local units, it stays low (moving outwards), by the
  first integral that P times metric stays nearly constant, or a
  variant for inexact geodesics.

Both apply also to the approximate paths needed for stability at
intermediate speeds.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.ChargingGeometry
open Analysis.AsymptoticField MovingLoop Set Filter
open scoped Topology FastNormed

section
variable [Scale] {s t : 𝓡}

lemma norm_time (ht : t ∈ Icc start 1) : ‖t‖ ≤ 1 :=
  (norm_mono (start_pos.le.trans ht.1) ht.2).trans_eq norm_one

/-! ## Strip differentiations -/

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

abbrev dt (f : 𝓡 × 𝓡 → Y) := dirDerivWithin univ (1, 0) f
abbrev dx (f : 𝓡 × 𝓡 → Y) := dirDerivWithin univ (0, 1) f

variable {Y₀ : ℕ → Type} [Model Y Y₀]
variable {I : Set 𝓡} {u : 𝓡} {x : 𝓡 → 𝓡} {f : 𝓡 × 𝓡 → Y}

lemma deriv_path (hf : RegularAt f (t, x t)) (hx : HasDerivWithinAt x u I t) :
    HasDerivWithinAt (fun r => f (r, x r)) (dt f (t, x t) + u • dx f (t, x t)) I t := by
  have d := hf.onPath hx
  rwa [dirDerivWithin_plane, one_smul] at d

end

variable [MovingLoop]

lemma deriv_len (t) : HasDerivAt len (mu t * len t) t := by
  rw [mu, div_mul_cancel₀ _ (len_pos t).ne']
  exact hasDerivAt_dirDerivWithin regular_len.atPoint.diff

/-! ## The kick and its spatial derivative -/

/-- High-speed corrector. The spatial derivative is exactly the
fluctuation of the Jacobi coefficient around L''/L. -/
@[expose] def kick (p : 𝓡 × 𝓡) : 𝓡 := dt accel p + mu p.1 * accel p

lemma regular_kick : Regular kick :=
  (regular_accel.cd uniqueDiffOn_univ _).add
    ((regular_mu.after RegularOn.id.fst).mul regular_accel)

private lemma dirDerivWithin_kick (v : 𝓡 × 𝓡) (p) :
    dirDerivWithin univ v kick p = dirDerivWithin univ v (dt accel) p +
      (dirDerivWithin univ v.1 mu p.1 * accel p + mu p.1 * dirDerivWithin univ v accel p) := by
  have ha : RegularAt accel p := regular_accel.atPoint
  change dirDerivWithin univ v (fun q => dt accel q + cdVia mu q.1 * accel q) p = _
  unfold dt
  chain_cd [ha.cd (1, 0), ha]
  · exact regular_mu.atPoint
  · rfl

lemma dx_kick (p) :
    dx kick p = g p * (jacobi p - (dirDerivWithin univ 1 mu p.1 + mu p.1 ^ 2)) := by
  have ht : dt (dx accel) p =
      g p * m p * (m p - mu p.1) + g p * (dt m p - dirDerivWithin univ 1 mu p.1) := by
    unfold dt dx
    rw [show dirDerivWithin univ (0, 1) accel = fun p => g p *
      (m p - cdVia mu p.1) from funext dirDerivWithin_accel]
    chain_cd [(regular_g.atPoint : RegularAt g p), (regular_m.atPoint : RegularAt m p)]
    · exact regular_mu.atPoint
    · rw [← dirDerivWithin_g_eq]
  unfold dt dx at *
  rw [dirDerivWithin_kick]
  simp only [dt, dirDerivWithin_zero_dir]
  rw [regular_accel.atPoint.dirDerivWithin_comm, ht, dirDerivWithin_accel]
  unfold jacobi
  ring

/-! ## Pauses -/

/-- Stationary metric near t. -/
@[expose] def Paused (t : 𝓡) : Prop := ∀ᶠ u in 𝓝 t, ∀ x, m (u, x) = 0

namespace Paused

variable {t : 𝓡}

lemma near (hp : Paused t) : ∀ᶠ u in 𝓝 t, Paused u :=
  eventually_eventually_nhds.mpr hp

lemma zero (hp : Paused t) (x) : m (t, x) = 0 :=
  (mem_of_mem_nhds hp) x

lemma dt_zero {f : 𝓡 × 𝓡 → 𝓡} (hp : Paused t)
    (hf : ∀ {u}, Paused u → ∀ x, f (u, x) = 0) (x) :
    dt f (t, x) = 0 := by
  have he : f =ᶠ[𝓝 (t, x)] fun _ => 0 :=
    (continuous_fst.continuousAt.eventually hp.near).mono fun _ hu => hf hu _
  rw [dt, dirDerivWithin_congr_near he, dirDerivWithin_const]

lemma b_zero (hp : Paused t) (x) : jacobi (t, x) = 0 := by
  change dt m _ + _ = _
  rw [dt_zero hp zero, hp.zero]
  simp

lemma mu_zero (hp : Paused t) : mu t = 0 := mu_zero_of hp.zero

lemma accel_zero (hp : Paused t) (x) : accel (t, x) = 0 := accel_zero_of hp.zero x

lemma kick_zero (hp : Paused t) (x) : kick (t, x) = 0 := by
  rw [kick, hp.dt_zero accel_zero, hp.accel_zero, mul_zero, add_zero]

end Paused

/-! ## Norm bounds -/

@[expose] def Ceiling (G : ℝ) : Prop := ∀ p, ‖g p‖ ≤ G

namespace Ceiling
variable {G : ℝ}

lemma one (c : Ceiling G) : 1 ≤ G := (one_le_g 0).trans (c 0)
lemma nonneg (c : Ceiling G) : 0 ≤ G := le_trans zero_le_one c.one

lemma len_le (c : Ceiling G) (t) : ‖len t‖ ≤ G := by
  simpa [len, arc] using norm_intervalIntegral_le (a := 0) (b := 1)
    (regular_g.ni.after ((NearlyInternalOn.const t).prod NearlyInternalOn.id)) (fun _ _ => c _)

end Ceiling

section

variable [Selected] [Timed]
open Timed

variable {V : 𝓡}

lemma paused_of (h : schedule.Pause t) : Paused t := by
  obtain ⟨_, _, hd, hn⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr hd, eventually_eventually_nhds.mpr hn]
    with u du nu using pause ⟨du, nu⟩

lemma paused_switch (v : grid.Safe V) : Paused (schedule.switch V) :=
  paused_of (schedule.switch_paused v)

lemma paused_calm (ht : calm ≤ t) : Paused t :=
  paused_of ⟨_, _, schedule.hold_calm_of_le ht⟩

/-! ## Estimates on coefficients -/

lemma kick_bound (p) : h p.1 ^ 2 * kick p ≼ₚ 1 := by
  unfold kick
  ctrop [mu_bound p.1, accel_bound p, accel_t p]

lemma kick_t (p) : h p.1 ^ 3 * dt kick p ≼ₚ 1 := by
  have hatt : h p.1 ^ 3 * dt (dt accel) p ≼ₚ 1 := accel_tt p
  rw [dt, dirDerivWithin_kick]
  ctrop [hatt, mu_bound p.1, mu_t p.1, accel_bound p, accel_t p]

lemma norm_mu (t) : ‖mu t‖ ≤ 1 := by
  ctrop (mode := fine) [mu_bound t, norm_h t]

lemma norm_accel (p) : ‖accel p‖ ≤ 1 := by
  ctrop (mode := fine) [accel_bound p, norm_h p.1]

lemma norm_kick (p) : ‖kick p‖ ≤ 1 := by
  ctrop (mode := fine) [kick_bound p, norm_h p.1]

lemma norm_defect (p) : ‖jacobi p - (dirDerivWithin univ 1 mu p.1 + mu p.1 ^ 2)‖ ≤ 1 := by
  ctrop (mode := fine) [b_bound p, norm_h p.1, mu_t p.1, norm_mu p.1]

/-! ## Growth and total length -/

lemma len_unit (ht : join ≤ t) : len t ≼ₚ 1 ∧ 1 ≼ₚ len t := by
  have hd := (schedule.disk_pause ht).eq_of_nhds
  exact ⟨by simpa only [hd, cexp_zero] using len_le t,
    by simpa only [hd, cexp_zero] using len_ge t⟩

lemma len_one (t) : 1 ≼ₚ len t := by
  have he := cexp_le_cexp (exp_ok_of_arch (schedule.disk_arch t)) (schedule.disk_ok.mem t).1
  rw [cexp_zero] at he
  ctrop [he, len_ge t]

lemma len_anti (h : t ≤ s) : len s ≼ₚ len t := by
  have he := cexp_le_cexp (exp_ok_of_arch (schedule.disk_arch t)) (schedule.disk_anti h)
  ctrop [he, len_le s, len_ge t]

lemma Outward.len (o : Outward s t) : len s ≼ₚ len t := by
  rcases o with ⟨_, h, _⟩ | ⟨h, _, _⟩
  · exact len_anti h
  · ctrop [(len_unit h).1, len_one t]

lemma Outward.grow_len (o : Outward s t) : Growing s t MovingLoop.len :=
  fun _ hv _ hu => ((o.first hv).tail hu).len

lemma Outward.grow_g (o : Outward s t) (x) : g (s, x) ≼ₚ g (t, x) := by
  rcases o with ⟨_, h, r⟩ | ⟨l, h, _⟩
  · exact g_expand h r _
  · exact g_neck h l _

end

/-! ## Path velocity control -/

structure Path (I : Set 𝓡) (x P : 𝓡 → 𝓡) : Prop where
  x_ni : NearlyInternalOn x I
  P_ni : NearlyInternalOn P I
  vel : ∀ t ∈ I, HasDerivWithinAt x (P t / g (t, x t)) I t
  acc : ∀ t ∈ I, HasDerivWithinAt P (- m (t, x t) * P t) I t

variable {I : Set 𝓡} {x P : 𝓡 → 𝓡}

lemma Path.mono (p : Path I x P) {J} (h : J ⊆ I) : Path J x P where
  x_ni := p.x_ni.mono h
  P_ni := p.P_ni.mono h
  vel t ht := (p.vel t (h ht)).mono h
  acc t ht := (p.acc t (h ht)).mono h

lemma Path.near (p : Path I x P) : NearPath I x P where
  x_ni := p.x_ni
  P_ni := p.P_ni
  deriv t ht := by
    refine ⟨_, _, p.vel t ht, p.acc t ht, ?_⟩
    rw [mul_div_cancel₀ _ (g_pos _).ne', sub_self, neg_mul, neg_add_cancel]
    constructor <;> trop

/-- Corrected momentum. -/
abbrev momentum (x P : 𝓡 → 𝓡) (t : 𝓡) := len t * (P t + accel (t, x t))

lemma NearPath.momentum_ni (p : NearPath I x P) : NearlyInternalOn (momentum x P) I :=
  (regular_len.ni.mono (subset_univ _)).mul
    (p.P_ni.add (regular_accel.ni.after (NearlyInternalOn.id.prod p.x_ni)))

private lemma momentum_deriv_eq {u v : 𝓡}
    (hx : HasDerivWithinAt x u I t) (hv : HasDerivWithinAt P v I t) :
    HasDerivWithinAt (momentum x P)
      (len t * (kick (t, x t) +
        ((v + m (t, x t) * P t) + (g (t, x t) * u - P t) * (m (t, x t) - mu t)))) I t := by
  have ha := deriv_path regular_accel.atPoint hx
  rw [dx, dirDerivWithin_accel, smul_eq_mul] at ha
  refine ((deriv_len t).hasDerivWithinAt.mul (hv.add ha)).congr_deriv ?_
  unfold kick
  dsimp
  ring

lemma Path.momentum_deriv (p : Path I x P) (t) (ht : t ∈ I) :
    HasDerivWithinAt (momentum x P) (len t * kick (t, x t)) I t := by
  simpa only [neg_mul, neg_add_cancel, mul_div_cancel₀ _ (g_pos _).ne',
    sub_self, zero_mul, add_zero] using momentum_deriv_eq (p.vel t ht) (p.acc t ht)

variable [Selected] [Timed]

/-- A priori control for geodesics without any restriction on speed. -/
lemma Path.bound (p : Path (uIcc s t) x P) (hs : s ∈ Icc start 1) (ht : t ∈ Icc start 1)
    {G : ℝ} (hg : Ceiling G) :
    ‖P t‖ ≤ G * max 1 ‖P s‖ ∧ ‖x t - x s‖ ≤ G * max 1 ‖P s‖ := by
  have k := norm_time hs
  have b (r) (hr : r ∈ uIcc s t) : ‖P r‖ ≤ G * max 1 ‖P s‖ := by
    have l := norm_time (ordConnected_Icc.uIcc_subset hs ht hr)
    have q := p.mono (uIcc_subset_uIcc_left hr)
    have e := q.near.momentum_ni.norm_sub_le' q.momentum_deriv
      (A := G) (fun u _ => by trop [hg.len_le u, norm_kick (u, x u)])
    unfold momentum at e
    trop [e, k, l, hg.one, hg.len_le s, one_le_len r, norm_accel (s, x s), norm_accel (r, x r)]
  have v := p.x_ni.norm_sub_le' p.vel
    (A := G * max 1 ‖P s‖) (fun u hu => by trop [b u hu, one_le_g (u, x u), hg.one])
  exact ⟨b t right_mem_uIcc, by trop [v, k, norm_time ht, hg.one]⟩

private lemma NearPath.momentum_deriv (p : NearPath I x P) (t) (ht : t ∈ I) :
    ∃ e, HasDerivWithinAt (momentum x P) (len t * (kick (t, x t) + e)) I t ∧
      ‖e‖ < max 1 ‖P t‖ := by
  obtain ⟨_, _, hx, hv, b⟩ := p.deriv t ht
  exact ⟨_, momentum_deriv_eq hx hv, by trop [b.1, b.2, (jet_m (t, x t)).norm, norm_mu t]⟩

end

variable [Scale]

private lemma Duration.drift {c f : 𝓡 → 𝓡} {s t M : 𝓡}
    (r : Duration (uIcc s t) c) (nf : NearlyInternalOn f (uIcc s t)) (init : f s ≼ₚ M)
    (d : ∀ u ∈ uIcc s t, ∃ v, HasDerivWithinAt f v (uIcc s t) u ∧
      c u * v ≺ₚ max |f u| |M|) :
    f t - f s ≺ₚ M := by
  have step (L : 𝓡) (hl : M ≼ₚ L) (boot : ∀ u ∈ uIcc s t, f u ≼ₚ L)
      (u) (hu : u ∈ uIcc s t) : f u - f s ≺ₚ L := by
    apply r.tiny nf (uIcc_subset_uIcc_left hu)
    intro x hx
    have h := uIcc_subset_uIcc_left hu hx
    obtain ⟨_, dv, kv⟩ := d x h
    exact ⟨_, dv, by ctrop [kv, boot x h, hl]⟩
  refine step _ (by ctrop) (absorb nf M ?_) t right_mem_uIcc
  intro L hl boot u hu
  ctrop [step L (by ctrop [hl]) boot u hu, hl, init]

/-! ## High speed -/

variable [MovingLoop]

/-- High-speed regime (pointwise condition, also used with a model
speed). Allow a larger duration `d` if speed compensates. -/
structure High (t d w : 𝓡) : Prop where
  norm_ge : 1 ≤ ‖w‖
  long : h t ≼ₚ d
  fast : d ^ 2 ≺ₚ h t ^ 3 * w ∨ Paused t

/-- Corrected rate. In differentiating along a high-speed path,
the spatial derivative of the correction contributes
`dx kick / g = jacobi - (μ' + μ²)`, up to a small error;
see `riccati` for the resulting cancellation. -/
@[expose] def slope (x P : 𝓡 → 𝓡) (t : 𝓡) : 𝓡 :=
  mu t + kick (t, x t) / P t

namespace High
variable {t d w : 𝓡}

lemma nz (hi : High t d w) : w ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le hi.norm_ge)

lemma mono (hi : High t d w) {z} (h : w ≼ₚ z) : High t d z where
  norm_ge := by ctrop (mode := fine) [hi.norm_ge, h]
  long := hi.long
  fast := hi.fast.imp (fun k => by ctrop [k, h]) id

lemma of_fast (f : 1 ≺ₚ h t * w) : High t (h t) w where
  norm_ge := by ctrop (mode := fine) [f, norm_h t]
  long := by ctrop
  fast := Or.inl (by ctrop [f])

variable [Selected] [Timed]

lemma accel_small (hi : High t d w) (x) : accel (t, x) ≺ₚ w := by
  rcases hi.fast with k | p
  · ctrop [k, hi.long, Timed.accel_bound (t, x)]
  · rw [p.accel_zero]; ctrop [hi.nz]

private lemma stronger (hi : High t d w) (x) :
    d ^ 2 * kick (t, x) ≺ₚ h t * w ∧ d ^ 2 * dt kick (t, x) ≺ₚ w := by
  rcases hi.fast with k | p
  · constructor
    · ctrop [k, kick_bound (t, x)]
    · ctrop [k, kick_t (t, x)]
  · rw [p.kick_zero, p.dt_zero Paused.kick_zero]
    constructor <;> ctrop [hi.nz, h_pos t]

lemma kick_small (hi : High t d w) (x) : d * kick (t, x) ≺ₚ w := by
  ctrop [(hi.stronger x).1, hi.long]

end High

omit [MovingLoop] in
private lemma riccati {u v P g F Ft μ μ' b : 𝓡} (hp : P ≠ 0) :
    μ' + ((Ft + u * (g * (b - (μ' + μ ^ 2)))) * P - F * v) / P ^ 2 + (μ + F / P) ^ 2 - b
      = (Ft + (g * u - P) * (b - (μ' + μ ^ 2)) + (2 * μ - v / P + F / P) * F) / P := by
  field_simp
  ring

lemma Paused.zero_slope {t} (p : Paused t) (x P) : slope x P t = 0 := by
  rw [slope, p.mu_zero, p.kick_zero, zero_div, add_zero]

variable [Selected] [Timed]
variable {I : Set 𝓡} {s t : 𝓡} {c x P : 𝓡 → 𝓡}

/-- Near-conservation of action L P, at scale M. As long as M/L
is high, the correction and drift are both small at that scale. -/
lemma NearPath.action {M : 𝓡} (p : NearPath (uIcc s t) x P) (r : Duration (uIcc s t) c)
    (high : ∀ u ∈ uIcc s t, High u (c u) (M / len u)) (init : len s * P s ≼ₚ M) :
    len t * P t - len s * P s ≺ₚ M := by
  have close (u) (hu : u ∈ uIcc s t) : len u * accel (u, x u) ≺ₚ M := by
    ctrop [(high u hu).accel_small (x u)]
  have d : momentum x P t - momentum x P s ≺ₚ M := by
    apply r.drift p.momentum_ni (by rw [momentum, mul_add]; ctrop [init, close s left_mem_uIcc])
    intro u hu
    have hi := high u hu
    obtain ⟨e, dv, ne⟩ := p.momentum_deriv u hu
    refine ⟨_, dv, ?_⟩
    have err : c u * e ≺ₚ max |P u| |M / len u| := by
      ctrop (mode := fine) [ne, hi.norm_ge, r.unit u hu]
    ctrop [err, hi.kick_small (x u), hi.accel_small (x u)]
  rw [momentum, momentum, mul_add, mul_add, add_sub_add_comm] at d
  ctrop [d, close s left_mem_uIcc, close t right_mem_uIcc]

lemma NearPath.high_gauge (p : NearPath I x P) (r : Duration I c)
    (hi : ∀ t ∈ I, High t (c t) (P t)) :
    Gauge I c x (slope x P) len where
  duration := r
  niK := (regular_mu.ni.mono (subset_univ _)).add
    ((regular_kick.ni.after (NearlyInternalOn.id.prod p.x_ni)).div p.P_ni (fun _ ht => (hi _ ht).nz))
  niE := regular_len.ni.mono (subset_univ _)
  nz t _ := (len_pos t).ne'
  normK t ht := by
    unfold slope
    trop [(hi t ht).norm_ge, norm_kick (t, x t), norm_mu t]
  approx t ht := by
    have hi := hi t ht
    obtain ⟨u, v, hx, hp, e₁, e₂⟩ := p.deriv t ht
    have dk := deriv_path regular_kick.atPoint hx
    rw [smul_eq_mul, dx_kick] at dk
    have dm := hasDerivAt_dirDerivWithin (t := t) regular_mu.atPoint.diff
    refine ⟨_, _, dm.hasDerivWithinAt.add (dk.div hp hi.nz),
      (deriv_len t).hasDerivWithinAt, ?_, ?_⟩
    · rw [slope, riccati hi.nz]
      have travel :
          c t ^ 2 * ((g (t, x t) * u - P t) *
            (jacobi (t, x t) - (dirDerivWithin univ 1 mu t + mu t ^ 2))) ≺ₚ P t := by
        ctrop (mode := fine) [e₁, hi.norm_ge, r.unit t ht, norm_defect (t, x t)]
      have slip : h t * (v + m (t, x t) * P t) ≺ₚ P t := by
        ctrop (mode := fine) [norm_h t, e₂, hi.norm_ge]
      have coeff : h t * (2 * mu t - v / P t + kick (t, x t) / P t) ≼ₚ 1 := by
        ctrop [slip, Timed.m_bound (t, x t), Timed.mu_bound t, hi.long, hi.kick_small (x t)]
      ctrop [coeff, travel, hi.stronger (x t)]
    · rw [slope, add_mul, sub_add_eq_sub_sub, sub_self]
      ctrop [hi.kick_small (x t), len_pos t]

/-! ## Low speed -/

abbrev metric (x : 𝓡 → 𝓡) (t : 𝓡) := g (t, x t)
abbrev strain (x : 𝓡 → 𝓡) (t : 𝓡) := m (t, x t)

structure Low (s t : 𝓡) (x P : 𝓡 → 𝓡) : Prop where
  path : NearPath (uIcc s t) x P
  out : Outward s t
  slow : ∀ u ∈ uIcc s t, h u * P u ≺ₚ 1

omit [Selected] [Timed] in
lemma deriv_metric {u : 𝓡} (hx : HasDerivWithinAt x u I t) :
    HasDerivWithinAt (metric x) (strain x t * metric x t + u * dx g (t, x t)) I t := by
  have d := deriv_path regular_g.atPoint hx
  rwa [dt, dirDerivWithin_g_eq, mul_comm (g _)] at d

namespace Low

section

omit [Selected] [Timed]

lemma first (l : Low s t x P) {u} (hu : u ∈ uIcc s t) : Low s u x P :=
  ⟨l.path.mono (uIcc_subset_uIcc_left hu), l.out.first hu,
    fun _ hv => l.slow _ (uIcc_subset_uIcc_left hu hv)⟩

lemma tail (l : Low s t x P) {u} (hu : u ∈ uIcc s t) : Low u t x P :=
  ⟨l.path.mono (uIcc_subset_uIcc_right hu), l.out.tail hu,
    fun _ hv => l.slow _ (uIcc_subset_uIcc_right hu hv)⟩

private lemma speed (l : Low s t x P) (u) (hu : u ∈ uIcc s t) :
    ∃ a b, HasDerivWithinAt x a (uIcc s t) u ∧ HasDerivWithinAt P b (uIcc s t) u ∧
      h u * metric x u * a ≺ₚ 1 ∧ ‖b + strain x u * P u‖ < 1 := by
  obtain ⟨a, b, hx, hp, e, f⟩ := l.path.deriv u hu
  have pn : ‖P u‖ ≤ 1 := by ctrop (mode := fine) [l.slow u hu, norm_h u]
  have k : h u * (metric x u * a - P u) ≺ₚ 1 := by
    ctrop (mode := fine) [pn, e, norm_h u]
  exact ⟨a, b, hx, hp, by ctrop [k, l.slow u hu], f.trans_le (max_le le_rfl pn)⟩

end

/-- Can freeze the label in the initial metric. -/
lemma freeze (l : Low s t x P) :
    g (s, x t) - metric x s ≺ₚ metric x s := by
  apply l.out.duration.drift
    (regular_g.ni.after ((NearlyInternalOn.const s).prod l.path.x_ni)) (by ctrop)
  intro u hu
  obtain ⟨_, _, hx, _, k, _⟩ := l.speed u hu
  refine ⟨_, (hasDerivAt_dirDerivWithin_right (p := (s, x u))
    regular_g.atPoint.diff).scomp_hasDerivWithinAt u hx, ?_⟩
  ctrop [k, (l.out.first hu).grow_g (x u), Timed.g_s (s, x u), g_pos (s, x u)]

private lemma grow (l : Low s t x P) : Growing s t (metric x) := by
  intro v hv u hu
  have w := (l.first hv).tail hu
  ctrop [w.freeze, w.out.grow_g (x v)]

omit [Selected] [Timed] in
private lemma ni (l : Low s t x P) : NearlyInternalOn (metric x) (uIcc s t) :=
  regular_g.ni.after (NearlyInternalOn.id.prod l.path.x_ni)

omit [Selected] [Timed] in
private lemma transport {a b : 𝓡} (hx : HasDerivWithinAt x a I t) (hp : HasDerivWithinAt P b I t) :
    HasDerivWithinAt (fun u => metric x u * P u)
      (metric x t * (b + strain x t * P t) + a * dx g (t, x t) * P t) I t := by
  refine ((deriv_metric hx).mul hp).congr_deriv ?_
  ring

/-- First integral in the low-speed regime. -/
lemma carried (l : Low s t x P) (p : Path (uIcc s t) x P) (hs : P s ≠ 0) :
    metric x t * P t - metric x s * P s ≺ₚ metric x s * P s := by
  apply l.out.duration.drift (l.ni.mul p.P_ni) (by ctrop)
  intro u hu
  refine ⟨_, transport (p.vel u hu) (p.acc u hu), ?_⟩
  rw [strain, neg_mul, neg_add_cancel]
  ctrop [l.slow u hu, Timed.g_s (u, x u), hs, g_pos (s, x s)]

/-- Also for inexact paths, analogous transport estimate
at any unit-norm threshold for the locally scaled speed. -/
private lemma improve (l : Low s t x P) {D : 𝓡} (nd : ‖D‖ = 1)
    (hs : h s * P s ≺ₚ D) :
    h t * P t ≺ₚ D := by
  have w (u) (hu : u ∈ uIcc s t) : metric x u / h u ≼ₚ metric x t / h t := by
    ctrop [l.grow t right_mem_uIcc u hu, l.out.shrinks t right_mem_uIcc u hu, h_pos t]
  have init : metric x s * P s ≺ₚ D * (metric x t / h t) := by
    ctrop [hs, w s left_mem_uIcc, g_pos (s, x s), h_pos s]
  have d : metric x t * P t - metric x s * P s ≺ₚ D * (metric x t / h t) := by
    apply l.out.duration.drift (l.ni.mul l.path.P_ni) (by ctrop [init])
    intro u hu
    obtain ⟨_, b, hx, hp, k, e⟩ := l.speed u hu
    refine ⟨_, transport hx hp, ?_⟩
    have q : h u ^ 2 * (b + strain x u * P u) ≺ₚ D := by
      ctrop (mode := fine) [e, norm_h u, nd]
    ctrop [q, w u hu, k, Timed.g_s (u, x u), g_pos (u, x u), h_pos u]
  ctrop [d, init]

end Low

/-- Low speed propagates. -/
lemma NearPath.low (p : NearPath (uIcc s t) x P) (o : Outward s t)
    (hs : h s * P s ≺ₚ 1) :
    Low s t x P := by
  refine ⟨p, o, ?_⟩
  intro u hu
  -- Bootstrap up to a threshold D between the initial value and one.
  obtain ⟨D, dp, dl, du, dn⟩ :
      ∃ D : 𝓡, 0 < D ∧ h s * P s ≺ₚ D ∧ D ≺ₚ 1 ∧ ‖D‖ = 1 := by
    refine ⟨csqrt (max budget |h s * P s|), ?_, ?_, ?_, ?_⟩
    · ctrop [budget_pos]
    · ctrop [budget_pos, hs, budget_small]
    · ctrop [budget_pos, hs, budget_small]
    · ctrop (mode := fine) [budget_pos, hs, norm_budget, csqrt_nonneg (max budget |h s * P s|)]
  suffices |h u * P u| < D by ctrop [this, du]
  by_contra! hb
  obtain ⟨r, hr, e, hrd⟩ := ((o.duration.ni.mul p.P_ni).abs.mono (uIcc_subset_uIcc_left hu)).hit
    (by ctrop [dl, dp]) hb
  have hr' := uIcc_subset_uIcc_left hu hr
  have l : Low s r x P :=
    ⟨p.mono (uIcc_subset_uIcc_left hr'), o.first hr',
      fun v hv => by ctrop [hrd v hv, du]⟩
  have k := l.improve dn dl
  ctrop (mode := polylog) [k, e]

lemma Low.forward (l : Low s t x P) :
    Forward s t h x (strain x) (metric x) where
  duration := l.out.duration
  niK := regular_m.ni.after (NearlyInternalOn.id.prod l.path.x_ni)
  niE := l.ni
  nz _ _ := (g_pos _).ne'
  normK _ _ := (jet_m _).norm
  approx u hu := by
    obtain ⟨a, _, hx, _, k, _⟩ := l.speed u hu
    refine ⟨_, _, deriv_path regular_m.atPoint hx, deriv_metric hx, ?_, ?_⟩
    · change h u ^ 2 * (dt m _ + a * dx m _ + m _ ^ 2 - (dt m _ + m _ ^ 2)) ≺ₚ 1
      rw [add_sub_add_right_eq_sub, add_sub_cancel_left]
      ctrop [k, Timed.m_s (u, x u), g_pos (u, x u)]
    · rw [add_sub_cancel_left]
      ctrop [k, Timed.g_s (u, x u), g_pos (u, x u)]
  shrinks := l.out.shrinks
  growing := l.grow

end HarmonicTransfer.ChargingGeometry

end

end OAI.MathematicalPhysics.NavierStokes
