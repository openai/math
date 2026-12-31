module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.CornerAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Corner.Profile

/-!
# Corner tests on a box

Choose a small real box around each seed note in phase space and a still smaller
amplitude window. The response in mixed coordinates points outwards on that box.
Moreover:
* At an ordinary corner we have the strict deficit and strict concavity needed
  for cyclic recurrence. The axial speed also gives an incidence of definite sign
  on axial faces (for the fares).
* At an aperture, vanishing of the augmented response (sharpness) implies
  coinciding with the aperture seed in the limit.

Then at such sharp apertures we show:
* Twist degenerates at most polynomially, by the eigenvector condition
  from the trimming equations.
* All possible matches are confined near the tuned position, by
  strict convexity in the probe direction.

We then handle fare addition. See Nd–e.

Ordinary step: on axial faces there's a uniform strict sign for the
logarithmic cost at a corner, on the natural ε scale. It's governed by
the derivative of the limiting profile; the accompanying leg cost is
lower order.

This sign acquires a large margin after summation (long songs). Hence
on the sync faces the fare, even with arbitrary terminal correction in
the budget, points outward.

The weak version without strict sign is useful inside the sync interval
too: to leading order, all partial fares on a tuned cycle must vanish
separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Corner

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Code Set Filter Ultra
open Hb hiding Phase
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section Corners

section Models

namespace Model

variable {d : ℝ} {f : Hy (Pos → ℝ)} {g : Pos → ℝ} (m : Model f g (slope d))
  {x y : Hy Pos} {p q : Pos}
include m

lemma jet_dx (hx : Near (𝓝 p) x) : NearJet 4 (dx f) (dx g) x p :=
  NearJet.pi hx fun _ =>
    ((m.localJet hx).fderiv_right (by decide)).clm_apply (.fixed hx)

lemma jet_dw (hx : Near (𝓝 p) x) : NearJet 4 (dw f) (dw g) x p :=
  ((m.localJet hx).fderiv_right (by decide)).clm_apply (.fixed hx)

lemma twist_at (hx : Near (𝓝 p) x) : Near (𝓝 (twist g p)) (twist f x) :=
  near_comp ((m.jet_dx hx).near_fderiv (by decide)) (Near.const _)

lemma curvature (hx : Near (𝓝 p) x) {v : Hy Pos} {u : Pos} (hv : Near (𝓝 u) v) :
    Near (𝓝 (second g p u u)) (second f x v v) :=
  ((((m.localJet hx).fderiv_right (m := 4) (by decide)).near_fderiv
    (by decide)).clm_apply hv).clm_apply hv

def loss (f : Pos → ℝ) (x y : Pos) := f x + fderiv ℝ f x (y - x) - f y

lemma loss_at (hx : Near (𝓝 p) x) (hy : Near (𝓝 q) y) :
    Near (𝓝 (loss g p q)) (loss f x y) :=
  ((m.localJet hx).near.add
    (((m.localJet hx).near_fderiv (by decide)).clm_apply (hy.sub hx))).sub
    (m.localJet hy).near

lemma stationary (hd : d ≠ 0) (h : Near (𝓝 0) (dx f x)) :
    ∃ p, Near (𝓝 p) x ∧ dx g p = 0 := by
  rcases tail_or_near x with he|⟨p,hp⟩
  · have h₀ := (m.tail he).clm_apply (Near.const (0, Pi.single 0 1))
    have eq := h₀.unique (h.apply 0)
    change (-d) * (Pi.single 0 1 : V 2) 0 = 0 at eq
    simp [hd] at eq
  · exact ⟨p, hp, (m.jet_dx hp).near.unique h⟩

lemma fee_bound (x : Hy Pos) : dw f x ≲ 1 := by
  rcases tail_or_near x with he|⟨p,hp⟩
  · unfold dw; ugrow [bound_of_limit ((m.tail he).clm_apply (Near.const (1,0)))]
  · ugrow [bound_of_limit (m.jet_dw hp).near]

end Model

variable {E : Type} [NormedAddCommGroup E] {x : Hy E} {p : E}

lemma near_box {b : Hy ℝ} (h : Near (𝓝 0) b) (hx : Ev (‖x - p‖ ≤ b)) :
    Near (𝓝 p) x :=
  (Near.const p).trans_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (hx.mono fun hj => (dist_comm _ _).trans_le ((dist_eq_norm ..).trans_le hj)) h)

lemma near_zero {b : Hy ℝ} (h : b ≺ 1) : Near (𝓝 0) b :=
  at_zero.mpr (by ugrow [h])

lemma limit_box [ProperSpace E] {r : ℝ} (hx : Ev (‖x - p‖ ≤ r)) :
    ∃ q, Near (𝓝 q) x ∧ ‖q - p‖ ≤ r := by
  obtain ⟨q,hq⟩ := exists_near_of_norm_le
    (hx.mono fun h => (norm_le_norm_sub_add _ _).trans (add_le_add_left h _))
  exact ⟨q,hq,(hq.sub (Near.const p)).norm.le (Near.const _) hx⟩

lemma limit_unit [ProperSpace E] (hx : Ev (‖x‖ = 1)) :
    ∃ q, Near (𝓝 q) x ∧ ‖q‖ = 1 ∧ q ≠ 0 := by
  obtain ⟨q,hq⟩ := exists_near_of_norm_le (hx.mono fun h => h.le)
  have he := hq.norm.eq_of_const hx
  exact ⟨q, hq, he, norm_ne_zero_iff.mp (he ▸ one_ne_zero)⟩

end Models

/-! ## The boxes -/

variable (R : Profile.Long)

def mistune (k : Seed) (f : Pos → ℝ) (p : Pos) : V 2 →L[ℝ] V 2 :=
  ContinuousLinearMap.id ℝ _ - k.mix.comp (twist f p)

/-- Specifications at the limiting ordinary profile, for this dial value. -/
structure Plain (k : Seed) (δ : ℝ) (f : Pos → ℝ) (p : Pos) : Prop where
  tip : ‖k.mix (dx f p) - (p.2 - k.ordinary)‖ < k.σ
  mix : ‖mistune k f p‖ < 1/1000
  bend : ∀ q, ‖q - p‖ ≤ δ → ∀ v, ‖v‖ = 1 → second f q v v < -δ
  far : ∀ q, δ ≤ ‖q - p‖ → dx f q = 0 → 20 * k.h < Model.loss f p q

/-- Specifications all over the box. -/
structure Layout (k : Seed) (δ : ℝ) : Prop where
  seed : k.Good
  ordinary : k.ordinary = R.best
  aperture : k.aperture = R.fold
  β : k.β = beta R
  radius : 0 < δ
  plain : ∀ a, |a - k.β| ≤ k.τ → ∀ p, ‖p - seat R‖ ≤ k.σ → Plain k δ (ramp R a 1) p
  aim : ∀ y, ‖y - center R‖ ≤ k.τ →
    ‖k.pre (target R y) - (y - center R)‖ ≤ (1/2) * ‖y - center R‖

section

variable {d : ℝ} {f : Hy (Pos → ℝ)} {g : Pos → ℝ} {x : Hy Pos} {p : Pos}
  (m : Model f g (slope d)) (hx : Near (𝓝 p) x)
include m hx

lemma near_twist_err {l : V 2 →L[ℝ] V 2} :
    Near (𝓝 (ContinuousLinearMap.id ℝ _ - l.comp (twist g p)))
      (ContinuousLinearMap.id ℝ _ - l.comp (twist f x)) :=
  (Near.const _).sub (Model.near_comp (Near.const l) (m.twist_at hx))

variable {k : Seed} {δ : ℝ}

lemma Plain.mix_box (h : Plain k δ g p) : Ev (‖mistune k f x‖ < 1/1000) :=
  (near_twist_err m hx).norm.ev_lt (Near.const _) h.mix

lemma Plain.bend_box (h : Plain k δ g p) :
    Ev (∀ q, ‖q - x‖ ≤ δ → ∀ v, ‖v‖ = 1 → second f q v v < -δ) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  obtain ⟨z,hz⟩ := exists_near_of_norm_le hy
  have hq : Near (𝓝 (z + p)) y :=
    (hz.add hx).congr (.of_forall (sub_add_cancel ..))
  obtain ⟨u,hu,h1,-⟩ := limit_unit hv
  exact (m.curvature hq hu).ev_lt (Near.const _)
    (h.bend _ ((hq.sub hx).norm.le (Near.const δ) hy) _ h1)

end

def inv : V 2 →L[ℝ] V 2 := (twist (ordinary R) (seat R)).inverse

def seed (s : ℝ) : Seed :=
  ⟨R.best, R.fold, beta R, s, s ^ 2, s, 10 + 2 * (‖R.best‖ + ‖R.fold‖),
    inv R, (jac R).inverse⟩

lemma seed_good {s : ℝ} (hs : 0 < s) (hs₁ : s < 1/4) (hs₂ : s ^ 2 < beta R) :
    (seed R s).Good := by
  have h : s ^ 2 < s / 4 := by linarith only [mul_lt_mul_of_pos_left hs₁ hs]
  unfold seed
  refine ⟨hs, pow_pos hs _, h, hs₂, hs, hs₁.trans (by norm_num),
    ?_, ?_, ?_, (seat_inv R).inverse.injective, (jac_inv R).inverse.injective⟩ <;>
    dsimp only <;> linarith only [hs, hs₁, h, norm_nonneg R.best, norm_nonneg R.fold]

lemma aim_bound :
    ∀ᶠ y in 𝓝 (center R), ‖(jac R).inverse (target R y) - (y - center R)‖ ≤
      (1/2) * ‖y - center R‖ := by
  have d := ((jac R).inverse.hasFDerivAt.comp (center R)
    (diff_target R).hasFDerivAt).isLittleO
  refine (d.bound (show (0:ℝ) < 1/2 by norm_num)).mono fun y hy => ?_
  simp only [Function.comp_apply, target_center, map_zero, sub_zero,
    ContinuousLinearMap.comp_apply] at hy
  rwa [← jac, (jac_inv R).inverse_apply_eq.mpr (rfl : _ = jac R (y - center R))] at hy

lemma law (v) : inv R (twist (ordinary R) (seat R) v) = v :=
  (seat_inv R).inverse_apply_eq.mpr rfl

lemma tip_bound :
    ∀ᶠ x in 𝓝 (seat R), ‖inv R (dx (ordinary R) x) - (x.2 - R.best)‖ ≤
      (1/2) * ‖x - seat R‖ := by
  have d := ((inv R).hasFDerivAt.comp (seat R)
    (diff_dx (cd₂ R (beta R) 1 (seat R))).hasFDerivAt).isLittleO
  refine (d.bound (show (0:ℝ) < 1/2 by norm_num)).mono fun x hx => ?_
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply] at hx
  have c : fderiv ℝ (dx (ordinary R)) (seat R) (1, 0) = 0 := ramp_column R ..
  rw [seat_dx, map_zero, sub_zero, dx_split, c, smul_zero, zero_add, law] at hx
  exact hx

lemma tip_with_amp (x) (a : ℝ) :
    ‖inv R (dx (ramp R a 1) x) - (x.2 - R.best)‖ ≤
      |a - beta R| * ‖inv R (dx (ramp R 1 0) x)‖ +
      ‖inv R (dx (ordinary R) x) - (x.2 - R.best)‖ := by
  have hh := dist_triangle (inv R (dx (ramp R a 1) x)) (inv R (dx (ordinary R) x)) (x.2 - R.best)
  simp only [dist_eq_norm] at hh
  apply hh.trans
  have h : dx (ramp R a 1) x - dx (ordinary R) x =
      (a - beta R) • dx (ramp R 1 0) x := by
    ext; rw [Pi.sub_apply, Pi.smul_apply, dx_ramp, dx_ramp, dx_ramp, smul_eq_mul]; ring
  rw [← map_sub, h, map_smul, norm_smul, Real.norm_eq_abs]

/-- Uniform negative second derivative, before choosing the box. -/
def Firm (δ : ℝ) : Prop :=
  ∀ a, |a - beta R| ≤ δ → ∀ p, ‖p - seat R‖ ≤ 2*δ →
    ∀ v, ‖v‖ = 1 → second (ramp R a 1) p v v < -δ

section
variable [Profile.PotentialTheory]

lemma firm : ∃ δ : ℝ, 0 < δ ∧ Firm R δ := by
  obtain ⟨s, hs⟩ := exists_near (𝓝[>] (0:ℝ))
  have h := hs.of_within
  suffices hc : Ev (Firm R s) by
    obtain ⟨i,hi⟩ := (hs.mem_of_within.and hc).exists_point
    exact ⟨_,hi⟩
  refine ev_forall.mpr fun a => ev_imp.mpr fun ha =>
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    ev_forall.mpr fun v => ev_imp.mpr fun hv => ?_
  have m := model_ramp R (near_box h ha) 1
  have nx := near_box (by simpa using (Near.const 2).mul h) hx
  obtain ⟨u,hu,-,hn⟩ := limit_unit hv
  exact (m.curvature nx hu).ev_lt h.neg (by rw [neg_zero]; exact seat_second R u hn)

variable {s : Hy ℝ} (h : Near (𝓝 0) s) (hp : Ev (0 < s))
  {a : Hy ℝ} (ha : Ev (|a - beta R| ≤ s ^ 2))
  {x : Hy Pos} (hx : Ev (‖x - seat R‖ ≤ s))
include h hp ha hx

lemma ev_tip :
    Ev (‖inv R (dx (ramp R a 1) x) - (x.2 - R.best)‖ < s) := by
  have nx := near_box h hx
  have dxs := ((model_ramp R (Near.const 1) 0).jet_dx nx).near
  have bd := (h.mul ((Near.const (inv R)).clm_apply dxs).norm).ev_lt (Near.const (1/2))
    (by norm_num)
  filter_upwards [hp,ha,hx,nx.ev (tip_bound R), bd] with _ hs ha hx ht hn
  refine (tip_with_amp R ..).trans_lt ((add_le_add
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) ht).trans_lt ?_)
  linarith only [hx, mul_lt_mul_of_pos_left hn hs]

lemma ev_plain {δ : ℝ} (hd : 0 < δ) (c : Firm R δ) :
    Ev (Plain (seed R s) δ (ramp R a 1) x) := by
  have h2 : Near (𝓝 0) (s ^ 2) := by simpa using h.pow 2
  have nx := near_box h hx
  have m := model_ramp R (near_box h2 ha) 1
  have far : Ev (∀ y, δ ≤ ‖y - x‖ → dx (ramp R a 1) y = 0 →
      20 * s < Model.loss (ramp R a 1) x y) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hz => ?_
    obtain ⟨q,nq,hq⟩ := m.stationary one_ne_zero ((Near.const _).congr
      (hz.mono fun h => h.symm))
    have he := norm_pos_iff.mp (hd.trans_le ((Near.const δ).le (nq.sub nx).norm hy))
    apply ((Near.const 20).mul h).ev_lt (m.loss_at nx nq)
    rw [Model.loss, seat_d, zero_apply, add_zero, mul_zero]
    exact sub_pos.mpr (seat_gt R (sub_ne_zero.mp he) hq)
  have exact_mix : ContinuousLinearMap.id ℝ _ -
      (inv R).comp (twist (ordinary R) (seat R)) = 0 := by
    apply sub_eq_zero.mpr
    exact ContinuousLinearMap.ext fun v => (law R v).symm
  have mix := (near_twist_err (l := inv R) m nx).norm.ev_lt (Near.const (1/1000))
    (by rw [exact_mix, norm_zero]; norm_num)
  filter_upwards [ev_tip R h hp ha hx, mix, far, hx, ha,
    h.ev_lt (Near.const δ) hd, h2.ev_lt (Near.const δ) hd]
    with _ ht hm hf hx ha hs hs₂
  refine ⟨ht, hm, fun q hq => c _ (ha.trans hs₂.le) _ ?_, hf⟩
  rw [two_mul, ← dist_eq_norm]
  exact (dist_triangle q x _).trans (add_le_add
    ((dist_eq_norm ..).trans_le hq) ((dist_eq_norm ..).trans_le (hx.trans hs.le)))

end

theorem plan_boxes [Profile.PotentialTheory] : ∃ k δ, Layout R k δ := by
  obtain ⟨δ, hd, c⟩ := firm R
  obtain ⟨s, hs⟩ := exists_near (𝓝[>] (0:ℝ))
  have hp : Ev (0 < s) := hs.mem_of_within
  have h := hs.of_within
  have h2 : Near (𝓝 0) (s ^ 2) := by simpa using h.pow 2
  have pl : Ev (∀ a, |a - beta R| ≤ s ^ 2 → ∀ x, ‖x - seat R‖ ≤ s →
      Plain (seed R s) δ (ramp R a 1) x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ha =>
      ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_plain R h hp ha hx hd c
  have aim : Ev (∀ y, ‖y - center R‖ ≤ s ^ 2 →
      ‖(jac R).inverse (target R y) - (y - center R)‖ ≤ (1/2) * ‖y - center R‖) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hy => (near_box h2 hy).ev (aim_bound R)
  apply ev_const.mp
  filter_upwards [hp, h.ev_lt (Near.const (1/4)) (by norm_num),
    h2.ev_lt (Near.const _) (beta_pos R), pl, aim] with _ hp h₁ h₂ pl aim
  exact ⟨_, _, seed_good R hp h₁ h₂, rfl, rfl, rfl, hd, pl, aim⟩

/-! ## At a corner -/

/-- Background data from an inception in the box. -/
structure Ready (k : Seed) (δ : ℝ) (X : Hy Strings) : Prop where
  layout : Layout R k δ
  good : Ev X.Good
  seed : Ev (X.k = k)
  small : X.ε ≺ 1
  cd : Ev (∀ t p, ContDiffAt ℝ 6 (X.T t) p)
  profile {t : Hy Tick} {a d : ℝ} : Ev (X.s.Corner t) →
    Near (𝓝 a) (X.amp t) → Ev (X.s.bend t = Pi.single 1 d) →
    Model (X.G t) (ramp R a d) (slope d)

structure View (k : Seed) (δ : ℝ) (X : Hy Strings) (t : Hy Tick) (p : Pos) (a d : ℝ) :
    Prop extends Ready R k δ X where
  note : Near (𝓝 p) (X.note t)
  m : Model (X.G t) (ramp R a d) (slope d)

structure Note (k : Seed) (δ : ℝ) (X : Hy Strings) (t : Hy Tick) (p : Pos) (a : ℝ) :
    Prop extends View R k δ X t p a 1 where
  spot : Ev (X.s.Spot t)
  box : ‖p - seat R‖ ≤ k.σ
  size : |a - k.β| ≤ k.τ

def pad (X : Strings) (t : Tick) (x : Socket) : Pad :=
  ((X.note t).2, (X.note t).1, X.amp t, X.k.τ * X.tilt x)

structure Aim (k : Seed) (δ : ℝ) (X : Hy Strings) (t : Hy Tick) (x : Hy Socket) (y : Pad) :
    Prop extends View R k δ X t (pos y) y.2.2.1 2 where
  corner : Ev (X.s.Corner t)
  socket : Ev (X.s.socket t = some x)
  box : ‖y - center R‖ ≤ k.τ
  terms : Near (𝓝 y) (pad X t x)

variable {R} {k : Seed} {δ : ℝ}

lemma cube_est {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) {v : E} (hv : ‖v‖ ≤ 1) : ‖r • v‖ ≤ r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le hv

def keys (X : Strings) (t : Tick) (x : Socket) : Pad :=
  (X.tip t, X.wing x, X.knob x, X.tilt x)

section
variable {X : Strings} {t : Tick} {x : Socket}

lemma keys_bound (h : X.Good) : ‖keys X t x‖ ≤ 1 :=
  max_le (h.tip_bound _) (max_le (Key.bound _ h.dial)
    (max_le (Key.bound _ h.dial) (Key.bound _ h.dial)))

lemma pad_eq (l : Layout R X.k δ) (h : X.Good) (ht : X.s.Corner t)
    (hx : X.s.socket t = some x) :
    pad X t x - center R = X.k.τ • keys X t x := by
  have hl : X.s.lever t = some x := by
    have hk := ht.post.socket_mem hx
    obtain ⟨_, rfl⟩ := X.s.socket_eq_some hx
    exact h.score.lever_aperture hk _
  rw [pad, X.note_socket ht hx, X.amp_lever hl, center, ← l.aperture, ← l.β]
  simp only [Prod.mk_sub_mk, add_sub_cancel_left, sub_zero]
  rfl

end

variable {X : Hy Strings} {t : Hy Tick} {x : Hy Socket}
    {a d : ℝ} {p : Pos} {y : Pad}

namespace Ready

variable (h : Ready R k δ X)
include h

lemma same : Ev (Layout R X.k δ) :=
  h.seed.mono fun e => e.symm ▸ h.layout

lemma spot (ht : Ev (X.s.Spot t)) :
    ∃ p a, Note R k δ X t p a := by
  have box : Ev (‖X.note t - seat R‖ ≤ k.σ) := by
    filter_upwards [ht, h.good, h.seed, h.same] with _ ht g e l
    rw [X.note_spot ht, seat, ← l.ordinary, Prod.mk_sub_mk, add_sub_cancel_left,
      sub_zero, ← e]
    exact max_le (cube_est g.seed.σ_pos (g.pedal_bound t)) (cube_est g.seed.σ_pos (g.tip_bound t))
  have amp : Ev (‖X.amp t - k.β‖ ≤ k.τ) := by
    filter_upwards [h.good, h.seed] with _ g e
    rw [← e]; exact X.s.amp_close _ g.seed.τ_pos.le g.dial t
  obtain ⟨p,np,hp⟩ := limit_box box
  obtain ⟨a,na,ha⟩ := limit_box amp
  refine ⟨p,a,⟨h,np,h.profile ht.left na ?_⟩,ht,hp,ha⟩
  exact ht.mono fun hc => by rw [Score.bend, hc.2]; rfl

lemma socket (ht : Ev (X.s.Corner t)) (hx : Ev (X.s.socket t = some x)) :
    ∃ y, Aim R k δ X t x y := by
  have box : Ev (‖pad X t x - center R‖ ≤ k.τ) := by
    filter_upwards [h.same,h.good,ht,hx,h.seed] with _ l g ht hx e
    rw [pad_eq l g ht hx, ← e]
    exact cube_est g.seed.τ_pos (keys_bound g)
  obtain ⟨y,ny,hy⟩ := limit_box box
  refine ⟨y, ⟨h, ny.snd.fst.prodMk ny.fst, h.profile ht ny.snd.snd.fst ?_⟩, ht,hx,hy,ny⟩
  exact hx.mono fun he => by rw [Score.bend, he]; rfl

lemma cases (ht : Ev (X.s.Corner t)) :
    (∃ p a, Note R k δ X t p a) ∨ (∃ x y, Aim R k δ X t x y) := by
  have : Ev (X.s.socket t = none ∨ ∃ x, X.s.socket t = some x) :=
    .of_forall (by intro; cases X.s.socket t <;> simp)
  rcases ev_or.mp this with e|e
  · exact .inl (h.spot (ht.and e))
  · obtain ⟨x,hx⟩ := ev_exists.mp e
    exact .inr ⟨x,h.socket ht hx⟩

lemma view (ht : Ev (X.s.Corner t)) : ∃ p a d, View R k δ X t p a d := by
  rcases h.cases ht with ⟨_,_,v⟩|⟨_,_,v⟩ <;> exact ⟨_,_,_,v.toView⟩

lemma pos : Ev (0 < X.ε) := h.good.mono fun g => g.ε_pos

lemma limit : Near (𝓝 0) X.ε := near_zero h.small

lemma cd₂ (t : Hy Tick) : Ev (∀ q, ContDiffAt ℝ 2 (X.T t) q) :=
  h.cd.mono fun g q => (g t q).of_le (by decide)

lemma rule (q : Hy Pos) : Ev (dw (X.T t) q = 1 + X.ε * dw (X.G t) q) := by
  filter_upwards [h.cd, h.pos] with _ g he
  exact dw_delay ((g t q).differentiableAt (by decide)) he.ne'

end Ready

lemma w_delay {T : Pos → ℝ} {ε : ℝ} {p} (h : ∀ q, ContDiffAt ℝ 2 T q) (he : 0 < ε) :
    fderiv ℝ (dw T) p = ε • fderiv ℝ (dw (delay T ε)) p := by
  have eq : dw T = fun q => 1 + ε • dw (delay T ε) q :=
    funext fun q => dw_delay ((h q).differentiableAt (by decide)) he.ne'
  have d := (cd_dw (cd_delay (h p) ε) (m := 1) (by decide)).differentiableAt (by decide)
  rw [eq]
  exact ((d.hasFDerivAt.const_smul ε).const_add 1).fderiv

namespace View

variable (h : View R k δ X t p a d)
include h

lemma shift : Ev (|(X.after t).1 - (X.note t).1| ≤ X.k.σ / 10) := by
  have hs := h.limit.mul (h.m.localJet h.note).near
  rw [zero_mul] at hs
  replace hs := hs.norm.ev_lt (Near.const (k.σ / 10)) (by
    rw [norm_zero]; exact div_pos h.layout.seed.σ_pos (by norm_num))
  filter_upwards [hs,h.pos,h.seed] with _ hs he e
  change |X.T t _ - _| ≤ _
  rw [delay_eq (X.T t) he.ne', add_sub_cancel_left, e]
  exact hs.le

lemma near_speed (q : Hy Pos) : Near (𝓝 1) (dw (X.T t) q) := by
  have hb : X.ε * dw (X.G t) q ≺ 1 := by ugrow [h.small, h.m.fee_bound q]
  simpa using ((Near.const 1).add (near_zero hb)).congr
    ((h.rule (t := t) q).mono fun e => e.symm)

lemma speed (q : Hy Pos) : Ev (dw (X.T t) q ∈ Icc (1/2) 2) :=
  (h.near_speed q).mem (Icc_mem_nhds (by norm_num) (by norm_num))

lemma wx : Ev (‖fderiv ℝ (dx (X.T t)) (X.note t)‖ ≤ 1) := by
  have nd := h.limit.smul ((h.m.jet_dx h.note).near_fderiv (by decide))
  filter_upwards [nd.norm.ev_lt (Near.const 1) (by simp), h.cd₂ t, h.pos] with _ hb g he
  rw [d_dx_delay (g _) he.ne']
  exact hb.le

lemma ww : Ev (‖fderiv ℝ (dw (X.T t)) (X.note t)‖ ≤ 1) := by
  have nd := h.limit.smul ((h.m.jet_dw h.note).near_fderiv (by decide))
  filter_upwards [nd.norm.ev_lt (Near.const 1) (by simp), h.cd₂ t, h.pos] with _ hb g he
  rw [w_delay g he]
  exact hb.le

variable {η θ : Hy (V 2)}

lemma miss (q : Hy Pos) (hi : Ev (‖η‖ ≤ X.ε ^ 100)) (ho : Ev (‖θ‖ ≤ X.ε ^ 100)) :
    ‖X.ε⁻¹ • mismatch (X.T t) q η θ - dx (X.G t) q‖ ≲ X.ε ^ 99 := by
  have e : Ev (X.ε⁻¹ • mismatch (X.T t) q η θ - dx (X.G t) q =
      X.ε⁻¹ • (dw (X.T t) q • η - θ)) := by
    filter_upwards [h.cd,h.pos] with _ g he
    rw [mismatch_delay ((g _ _).differentiableAt (by decide)) he.ne', ← Strings.G,
      add_sub_cancel_left]
  vgrow [hi, ho, e, h.pos, bound_of_limit (h.near_speed q)]

lemma err (hi : Ev (‖η‖ ≤ X.ε ^ 100)) (ho : Ev (‖θ‖ ≤ X.ε ^ 100)) :
    Near (𝓝 (dx (ramp R a d) p)) (X.err t η θ) := by
  apply (h.m.jet_dx h.note).near.trans_dist
  simp only [dist_eq_norm', Strings.err]
  exact near_zero (by ugrow [h.miss (X.note t) hi ho, h.small])

variable {q : Hy Pos}

lemma still (hs : Ev (X.Still t q)) : ‖dx (X.G t) q‖ ≲ X.ε ^ 99 := by
  obtain ⟨η,hη⟩ := ev_exists.mp hs
  obtain ⟨θ,hθ⟩ := ev_exists.mp hη
  have e : Ev (‖dx (X.G t) q‖ = ‖X.ε⁻¹ • mismatch (X.T t) q η θ - dx (X.G t) q‖) :=
    hθ.right.right.mono fun eq => by rw [eq, smul_zero, zero_sub, norm_neg]
  ugrow [e,h.miss q hθ.left hθ.right.left]

lemma still_zero (hs : Ev (X.Still t q)) : Near (𝓝 0) (dx (X.G t) q) :=
  at_zero.mpr (by ugrow [h.still hs,h.small])

end View

lemma unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
    ∃ w : E, ‖w‖ = 1 ∧ v = ‖v‖ • w :=
  ⟨_, norm_smul_inv_norm (𝕜 := ℝ) hv, (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _).symm⟩

lemma scale (L : Pos →L[ℝ] Pos →L[ℝ] ℝ) {c : ℝ}
    (h : ∀ v, ‖v‖ = 1 → L v v < -c) (v : Pos) :
    L v v ≤ -c * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨w, hw, e⟩ := unit hv
  calc
    _ = L w w * ‖v‖ ^ 2 := by
      conv_lhs => rw [e, map_smul, map_smul, smul_apply]
      simp only [smul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h _ hw).le (sq_nonneg _)

namespace Note

variable (h : Note R k δ X t p a)
include h

lemma plain : Plain k δ (ramp R a 1) p :=
  h.layout.plain a h.size p h.box

lemma feel (B : Hy ℝ) : FeelCorner X t B := by
  refine ⟨?_, ?_, _, _, h.layout.radius, h.layout.radius, ?_, ?_⟩
  · intro x hx
    obtain ⟨q,nq⟩ := limit_of_bound hx
    ugrow [bound_of_limit (h.m.localJet nq).jnorm]
  · filter_upwards [h.plain.mix_box h.m h.note, h.seed] with _ hb e
    rw [e]
    exact hb.le
  · exact (h.plain.bend_box h.m h.note).mono fun hb _ hq => scale _ (hb _ hq)
  intro x hx
  obtain ⟨q,nq,hq⟩ := h.m.stationary one_ne_zero (h.still_zero hx.right)
  refine ⟨bound_of_limit nq, ev_imp.mpr fun far => ?_⟩
  have lt := (Near.const _).ev_lt (h.m.loss_at h.note nq)
    (h.plain.far q ((Near.const δ).le (nq.sub h.note).norm far) hq)
  filter_upwards [lt,h.seed] with _ lt e
  rw [e]; exact lt

end Note

/-! ## Face signs -/

lemma out {x y c : ℝ} (h : |y - c*x| ≤ c) : Out x y := by
  intro hx
  rcases (abs_eq zero_le_one).mp hx with rfl|rfl
  · linarith [(abs_le.mp h).1]
  · linarith [(abs_le.mp h).2]

section
variable {X : Strings} {t : Tick} {η θ : V 2}

lemma spot_signs (ht : X.s.Spot t)
    (h : ‖X.k.mix (X.err t η θ) - ((X.note t).2 - X.k.ordinary)‖ ≤ X.k.σ) :
    X.Signs t (X.test t η θ) := by
  rw [X.note_spot ht, add_sub_cancel_left] at h
  rw [X.test_spot ht]
  refine ⟨fun i => out (c := X.k.σ) ((norm_le_pi_norm _ i).trans h), ?_⟩
  simp [ht.2]

lemma socket_signs {x} (hx : X.s.socket t = some x) (z : Pad)
    (h : ‖z - X.k.τ • keys X t x‖ ≤ X.k.τ) :
    X.Signs t z := by
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def] at h
  simp only [max_le_iff] at h
  refine ⟨fun i => out (c := X.k.τ) ((norm_le_pi_norm _ i).trans h.1), ?_⟩
  intro y hy
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  exact ⟨out h.2.1, out h.2.2.1, out h.2.2.2⟩

end

variable {η θ : Hy (V 2)}

lemma Note.signs (h : Note R k δ X t p a)
    (hi : Ev (‖η‖ ≤ X.ε ^ 100)) (ho : Ev (‖θ‖ ≤ X.ε ^ 100)) :
    Ev (X.Signs t (X.test t η θ)) := by
  have lt := (((Near.const k.mix).clm_apply (h.err hi ho)).sub
    (h.note.snd.sub (Near.const k.ordinary))).norm.ev_lt (Near.const _) h.plain.tip
  filter_upwards [h.spot,lt,h.seed] with _ ht lt e
  apply spot_signs ht
  rw [e]; exact lt.le

lemma near_dot {u v : Hy (V 2)} {r s : V 2}
    (hu : Near (𝓝 r) u) (hv : Near (𝓝 s) v) :
    Near (𝓝 (r ⬝ᵥ s)) (u ⬝ᵥ v) :=
  ((Near.const (dotProductB (n := Fin 2))).clm_apply hu).clm_apply hv

namespace Aim

variable (h : Aim R k δ X t x y)
include h

lemma direction : Near (𝓝 (arrow y.2.2.2)) (X.probe x) := by
  refine near_pi.mpr fun i => ?_
  fin_cases i
  · exact Near.const _
  exact h.terms.snd.snd.snd

lemma trim : Near (𝓝 (target R y).2) (X.trim t x) := by
  have cd := Corner.cd₂ R y.2.2.1 2 (pos y)
  dsimp only [target, response, dw]
  rw [probe_d cd, dx_probe cd]
  refine Near.prodMk (near_dot h.direction
    (((h.m.jet_dx h.note).near_fderiv (by decide)).clm_apply (Near.const _))) ?_
  simpa using ((h.m.twist_at h.note).clm_apply h.direction).add
    ((h.limit.pow 2).smul h.direction)

lemma signs (hi : Ev (‖η‖ ≤ X.ε ^ 100)) (ho : Ev (‖θ‖ ≤ X.ε ^ 100)) :
    Ev (X.Signs t (X.test t η θ)) := by
  have half : (1/2) * ‖y - center R‖ < k.τ := by
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_div_of_nonneg_right h.box (by norm_num)).trans_lt (half_lt_self h.layout.seed.τ_pos)
  have n : Near (𝓝 (target R y)) (X.err t η θ, X.trim t x) := (h.err hi ho).prodMk h.trim
  have lt := (((Near.const k.pre).clm_apply n).sub (h.terms.sub (Near.const _))).norm.ev_lt
    (Near.const _) ((h.layout.aim _ h.box).trans_lt half)
  filter_upwards [h.socket,h.same,h.good,h.corner,lt,h.seed] with _ hx l g ht lt e
  apply socket_signs hx
  rw [← pad_eq l g ht hx, Strings.test, hx, e]
  exact lt.le

/-- At sharp solutions we return exactly to the seeded aperture in the limit. -/
lemma eq_center (hs : Ev (X.Sharp t)) : y = center R := by
  have hz : target R y = 0 :=
    Prod.ext ((h.m.jet_dx h.note).near.unique (h.still_zero hs.left))
      (h.trim.eq_of_const (by
        filter_upwards [hs,h.socket] with _ hs hx using hs.2 x hx))
  have b := h.layout.aim _ h.box
  rw [hz,map_zero,zero_sub,norm_neg] at b
  rw [div_mul_eq_mul_div, one_mul] at b
  by_contra hn
  exact (half_lt_self (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).not_ge b

end Aim

/-! ## Quantitative twist

At sharp apertures the limiting twist matrix has a simple kernel along
the limit probe. Trimming gives a small *negative* eigenvalue in the actual
player, with actual probe as eigenvector. This prevents determinant loss
past the indicated scale. The ordinary case uses strict negativity.
-/

section

def TwistOK (X : Strings) (t : Tick) : Prop :=
  ∀ v, X.ε ^ 4 * ‖v‖ ≤ ‖twist (X.T t) (X.note t) v‖

lemma bad_twist {L H : V 2 →L[ℝ] V 2} {ε : ℝ}
    (he : 0 < ε) (h : H = ε • L) (hb : ¬∀ v, ε ^ 4 * ‖v‖ ≤ ‖H v‖) :
    ∃ w, ‖w‖ = 1 ∧ ‖L w‖ ≤ ε ^ 3 := by
  push Not at hb
  obtain ⟨v,hv⟩ := hb
  have hn : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨w,hw,e⟩ := unit hn
  refine ⟨w,hw,le_of_mul_le_mul_left ?_ (mul_pos he (norm_pos_iff.mpr hn))⟩
  calc
    _ = ‖H (‖v‖ • w)‖ := by
      rw [h, smul_apply, norm_smul, map_smul, norm_smul, norm_norm,
        Real.norm_of_nonneg he.le, mul_assoc]
    _ ≤ _ := by rw [← e]; exact hv.le.trans (le_of_eq (by ring))

lemma View.force (h : View R k δ X t p a d)
    (hh : ∀ {w : Hy (V 2)} {v : V 2}, Near (𝓝 v) w → ‖v‖ = 1 →
      twist (ramp R a d) p v = 0 → ‖twist (X.G t) (X.note t) w‖ ≲ X.ε ^ 3 → False) :
    Ev (TwistOK X t) := by
  by_contra hn
  have hb : Ev (∃ w, ‖w‖ = 1 ∧ ‖twist (X.G t) (X.note t) w‖ ≤ X.ε ^ 3) := by
    filter_upwards [h.pos,h.cd₂ t,ev_not.mpr hn] with _ he c bad
    exact bad_twist he (twist_delay (c _) he.ne') bad
  obtain ⟨w,hw⟩ := ev_exists.mp hb
  obtain ⟨v,nv,hv,-⟩ := limit_unit hw.left
  refine hh nv hv ?_ (by ugrow [hw.right])
  exact ((h.m.twist_at h.note).clm_apply nv).unique (at_zero.mpr (by ugrow [hw.right,h.small]))

lemma Note.twists (h : Note R k δ X t p a) : Ev (TwistOK X t) := by
  apply h.toView.force
  intro w v _ hv hz _
  have lt := h.plain.bend p (by simpa using h.layout.radius.le)
    (0,v) (by simp [Prod.norm_def,hv])
  rw [← dx_dot_d (cd₂ R a 1 p)] at lt
  change v ⬝ᵥ twist _ _ v < _ at lt
  rw [hz,dotProduct_zero] at lt
  exact lt.not_ge (neg_nonpos.mpr h.layout.radius.le)

/-- The exact eigenvector conditions at an aperture. -/
def Critical (f : Pos → ℝ) (p : Pos) (v : V 2) (ε : ℝ) :=
  v ⬝ᵥ fderiv ℝ (dx f) p (1,0) = 0 ∧ twist f p v = -(ε ^ 2 • v)

lemma Aim.critical (h : Aim R k δ X t x y) (hs : Ev (X.Sharp t)) :
    Ev (Critical (X.G t) (X.note t) (X.probe x) X.ε) := by
  filter_upwards [h.socket,hs] with _ hx hs
  have he := hs.2 x hx
  exact ⟨congrArg Prod.fst he, eq_neg_of_add_eq_zero_left (congrArg Prod.snd he)⟩

lemma Ready.cdG (h : Ready R k δ X) (t : Hy Tick) :
    Ev (∀ p, ContDiffAt ℝ 2 (X.G t) p) :=
  (h.cd₂ t).mono fun c p => cd_delay (c p) _

lemma dot_bound (u v : Hy (V 2)) : u ⬝ᵥ v ≲ ‖u‖ * ‖v‖ := by
  have hh : ‖dotProductB u v‖ ≲ ‖u‖ * ‖v‖ := by vgrow []
  change dotProductB u v ≲ _
  ugrow [hh]

lemma Aim.twists (h : Aim R k δ X t x y) (hs : Ev (X.Sharp t)) :
    Ev (TwistOK X t) := by
  obtain rfl := h.eq_center hs
  apply h.toView.force
  intro w v nv hv hz hb
  have he : Ev (X.probe x ⬝ᵥ twist (X.G t) (X.note t) w =
      -(X.ε ^ 2 * (X.probe x ⬝ᵥ w))) := by
    filter_upwards [h.cdG t, h.critical hs] with _ c hc
    rw [twist_symm (c _), hc.2, dotProduct_neg, dotProduct_smul, dotProduct_comm w]
    rfl
  have ht : X.probe x ⬝ᵥ w ≺ 1 := by
    ugrow [dot_bound (X.probe x) (twist (X.G t) (X.note t) w), bound_of_limit h.direction,
      he, hb, h.pos, h.small]
  have ho : arrow 0 ⬝ᵥ v = 0 := (near_dot h.direction nv).unique (near_zero ht)
  rw [fold_kernel R v hz ho, norm_zero] at hv
  exact zero_ne_one hv

end

/-! ## Aperture necessity -/

/-- Second order mean value formula. -/
lemma second_mv {f g k : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (k t) t)
    {r : ℝ} (hr : 0 < r) :
    ∃ s ∈ Ioo (0 : ℝ) r, r ^ 2 * k s = 2 * (f r - (f 0 + r * g 0)) := by
  let u := fun t => f t + (r - t) * g t
  let v := fun t => (r - t)^2
  have hu : ∀ t, HasDerivAt u ((r - t) * k t) t := fun t => by
    simpa using! (hf t).add (((hasDerivAt_id' t).const_sub r).mul (hg t))
  have hv : ∀ t, HasDerivAt v (-(2 * (r - t))) t := fun t => by
    simpa using! ((hasDerivAt_id' t).const_sub r).pow 2
  obtain ⟨s,hs,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope u _ hr
    (fun t _ => (hu t).continuousAt.continuousWithinAt) (fun t _ => hu t) v _
    (fun t _ => (hv t).continuousAt.continuousWithinAt) (fun t _ => hv t)
  refine ⟨s, hs, mul_left_cancel₀ (sub_pos.mpr hs.2).ne' ?_⟩
  dsimp [u,v] at e
  linear_combination -e

lemma second_line {f : Pos → ℝ} (c : ∀ q, ContDiffAt ℝ 2 f q)
    (p v : Pos) {r : ℝ} (hr : 0 < r) :
    ∃ s ∈ Ioo (0 : ℝ) r, r ^ 2 * second f (p + s • v) v v =
      2 * (f (p + r • v) - (f p + r * fderiv ℝ f p v)) := by
  let line := fun s : ℝ => p + s • v
  have hl : ∀ s, HasDerivAt line v s := fun s => by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const v).const_add p
  let g := fun q => fderiv ℝ f q v
  have dg (q) : DifferentiableAt ℝ g q :=
    ((c q).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
      |>.clm_apply (differentiableAt_const v)
  have hf (s) : HasDerivAt (f ∘ line) ((g ∘ line) s) s :=
    ((c _).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ (hl s)
  have hg (s) : HasDerivAt (g ∘ line) (second f (line s) v v) s := by
    rw [← second_dir (c _)]
    exact (dg _).hasFDerivAt.comp_hasDerivAt _ (hl s)
  simpa only [g, line, Function.comp_apply, zero_smul, add_zero]
    using second_mv hf hg hr

/-- Two points converging to the same strict minimum in the limit.
The probe value is extremely small at both, and slope O(ε²) at the first;
then they're within O(ε²). -/
lemma confine {x z : Hy Pos} (hx : Near (𝓝 p) x) (hz : Near (𝓝 p) z)
    {f : Hy (Pos → ℝ)} {b : Hy ℝ} (c : Ev (∀ q, ContDiffAt ℝ 2 f q))
    (strict : ∀ (q v : Hy Pos), Near (𝓝 p) q → Ev (‖v‖ = 1) → 1 ≲ second f q v v)
    (fx : f x ≲ b^2) (fz : f z ≲ b^2)
    (slope : ∀ (v : Hy Pos), Ev (‖v‖ = 1) → fderiv ℝ f x v ≲ b) :
    ‖z - x‖ ≲ b := by
  let r : Hy ℝ := ‖z - x‖
  change r ≲ b
  by_cases hr : Ev (0 < r)
  swap
  · ugrow [hr, show Ev (0 ≤ r) from .of_forall (norm_nonneg _)]
  obtain ⟨v,hv⟩ := ev_exists.mp (hr.mono fun h => unit (norm_pos_iff.mp h))
  have eq : Ev (x + r • v = z) :=
    hv.right.mono fun h => by dsimp [r]; rw [← h, add_sub_cancel]
  obtain ⟨s,hs⟩ := ev_exists.mp ((c.and hr).mono fun h => second_line h.1 x v h.2)
  have he : Ev (r ^ 2 * second f (x + s • v) v v =
      2 * (f z - (f x + r * fderiv ℝ f x v))) := by
    filter_upwards [hs.right, eq] with _ e eq
    rwa [eq] at e
  have rz : r ≺ 1 := by
    unfold r; exact at_zero.mp (by simpa using hz.sub hx)
  have bs := strict (x + s • v) v (by
    have h : ‖s • v‖ ≺ 1 := by vgrow [hs.left.left, hs.left.right, hv.left, rz]
    simpa using hx.add (at_zero.mpr h)) hv.left
  ugrow [bs, he, slope v hv.left, fx, fz]

lemma lower {b : Hy ℝ} {u : ℝ} (n : Near (𝓝 u) b) (hu : 0 < u) : 1 ≲ b := by
  ugrow [(Near.const (u/2)).ev_lt n (half_lt_self hu),hu]

namespace Aim

abbrev signal (X : Strings) (t : Tick) (x : Socket) : Pos → ℝ :=
  probe (X.G t) (X.probe x)

variable (h : Aim R k δ X t x (center R))
include h

lemma smooth : Ev (∀ q, ContDiffAt ℝ 2 (signal X t x) q) :=
  h.cd.mono fun c q =>
    (dotProductB (X.probe x)).contDiff.contDiffAt.comp _
      (cd_dx (cd_delay (c t q) _) (by decide))

lemma strict (q v : Hy Pos) (n : Near (𝓝 (fold R)) q) (hv : Ev (‖v‖ = 1)) :
    1 ≲ second (signal X t x) q v v := by
  obtain ⟨u,nu,-,hn⟩ := limit_unit hv
  have j : NearJet 4 (signal X t x) (probe (aperture R) (arrow 0)) q (fold R) :=
    (NearJet.const ((Near.const (dotProductB (n := Fin 2))).clm_apply h.direction) n).clm_apply
      (h.m.jet_dx n)
  exact lower ((((j.fderiv_right (m := 3) (by decide)).near_fderiv (by decide)).clm_apply
    nu).clm_apply nu) (probe_second R u hn)

lemma val_bound {q : Hy Pos} (hs : Ev (X.Still t q)) :
    signal X t x q ≲ (X.ε ^ 2) ^ 2 := by
  unfold signal probe
  ugrow [dot_bound (X.probe x) (dx (X.G t) q), bound_of_limit h.direction,
    h.still hs, h.small]

lemma slope_bound (hs : Ev (X.Sharp t)) (v : Hy Pos) (hv : Ev (‖v‖ = 1)) :
    fderiv ℝ (signal X t x) (X.note t) v ≲ X.ε ^ 2 := by
  have e : Ev (fderiv ℝ (signal X t x) (X.note t) v =
      -(X.ε ^ 2 * (X.probe x ⬝ᵥ v.2))) := by
    filter_upwards [h.cdG t, h.critical hs] with _ c hc
    rw [dx_formula, signal, dw, probe_d (c _), hc.1, mul_zero, zero_add, dx_probe (c _),
      hc.2, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  have bv : ‖v.2‖ ≲ 1 := by vgrow [hv]
  ugrow [e, dot_bound (X.probe x) v.2, bound_of_limit h.direction, bv]

lemma necessary (hs : Ev (X.Sharp t)) {z : Hy Pos} (hz : Ev (X.Still t z)) :
    Ev (dist z (X.note t) ≤ X.height / 10 ∧
      dist (step (X.T t) z) (X.after t) ≤ X.height / 10) := by
  obtain ⟨q,nq,hq⟩ := h.m.stationary (by norm_num) (h.still_zero hz)
  obtain rfl := aperture_unique R hq
  have near : ‖z - X.note t‖ ≺ X.ε := by
    have b := confine h.note nq h.smooth h.strict (h.val_bound hs.left)
      (h.val_bound hz) (h.slope_bound hs)
    ugrow [b,h.small,h.pos]
  have post : ‖step (X.T t) z - X.after t‖ ≺ X.ε := by
    have e : Ev (step (X.T t) z - X.after t = (z - X.note t) +
        (X.ε * (X.G t z - X.G t (X.note t)), 0)) := by
      filter_upwards [h.pos] with _ he
      apply Prod.ext
      · change X.T t z - X.T t (X.note t) = z.1 - (X.note t).1 + _
        rw [delay_eq (X.T t) he.ne' z, delay_eq (X.T t) he.ne' (X.note t), Strings.G]
        ring
      · rw [Prod.snd_add, add_zero]; rfl
    have b : (X.G t z - X.G t (X.note t)) ≺ 1 :=
      near_zero_iff.mp (by simpa [pos, center, fold] using
        (h.m.localJet nq).near.sub (h.m.localJet h.note).near)
    vgrow [near,b,e,h.pos]
  have hh : Ev (X.height = k.h * X.ε) := h.seed.mono fun e => by rw [Strings.height,e]
  simp only [dist_eq_norm]
  ugrow [hh,near,post,h.pos,h.layout.seed.h_pos]

end Aim

lemma combine {p q r s t u v w z : Hy Prop}
    (f : ∀ [UIdx], p → q → r → s → t → u → v → w → z) :
    Ev p → Ev q → Ev r → Ev s → Ev t → Ev u → Ev v → Ev w → Ev z := by
  intro a b c d e g h i
  filter_upwards [a,b,c,d,e,g,h,i] using @f

namespace Ready

variable (h : Ready R k δ X)
include h

lemma shift : Ev (∀ t, X.s.Corner t → |(X.after t).1 - (X.note t).1| ≤ X.k.σ / 10) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  obtain ⟨_,_,_,v⟩ := h.view ht
  exact v.shift

lemma checks (B J : Hy ℝ)
    (total : Ev (∀ r c, r ∈ X.s.rows → |c| ≤ J → Out (X.sync r) (X.total r + c))) :
    Ev (X.Checks B J) := by
  refine combine (fun [_] => @Strings.Checks.mk X B J) h.shift ?_ ?_ ?_ ?_ total ?_ ?_
  · refine ev_forall.mpr fun t => ev_forall.mpr fun z => ev_imp.mpr fun ht => ev_imp.mpr fun _ => ?_
    obtain ⟨_,_,_,v⟩ := h.view ht
    exact v.speed z
  · refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨_,_,_,v⟩ := h.view ht
    exact v.wx
  · refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨_,_,_,v⟩ := h.view ht
    exact v.ww
  · refine ev_forall.mpr fun t => ev_forall.mpr fun η => ev_forall.mpr fun θ =>
      ev_imp.mpr fun ht => ev_imp.mpr fun hi => ev_imp.mpr fun ho => ?_
    rcases h.cases ht with ⟨_,_,n⟩|⟨_,_,m⟩
    · exact n.signs hi ho
    · exact m.signs hi ho
  · refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_imp.mpr fun hs => ?_
    rcases h.cases ht with ⟨_,_,n⟩|⟨_,_,m⟩
    · exact n.twists
    · exact m.twists hs
  · refine ev_forall.mpr fun t => ev_forall.mpr fun x => ev_forall.mpr fun z =>
      ev_imp.mpr fun ht => ev_imp.mpr fun hx => ev_imp.mpr fun hs =>
      ev_imp.mpr fun _ => ev_imp.mpr fun hz => ?_
    obtain ⟨_,m⟩ := h.socket ht hx
    obtain rfl := m.eq_center hs
    exact m.necessary hs hz

end Ready

end Corners

/-! ## Fare addition -/

def exceptions (X : Strings) : Finset ℤ :=
  X.s.c.sockets.image fun x => X.s.switch x 0

def load (X : Strings) : ℝ := X.s.N * X.ε + X.s.c.sockets.card

def Charge (c s e w : ℝ) : Prop :=
  |e| = 1 ∧ 0 ≤ e * s ∧ (w = 0 ∨ (|s| = 1 ∧ w = c))

/-- Shortfall per step, with per-exception allowance. -/
def Paid (X : Strings) (c q : ℝ) : Prop :=
  ∀ t, X.s.Step t → X.s.Here t →
    ∀ e w, Charge c (X.sync t.row) e w →
      w * X.ε - e * X.fee t ≤ q * X.ε + if t.i ∈ exceptions X then q else 0

structure Segment (X : Strings) (r : Row) (l u : ℤ) : Prop where
  nonneg : 0 ≤ u - l
  size : u - l ≤ X.s.N
  at_step : ∀ i ∈ Ico l u, X.s.Step ⟨r,i⟩ ∧ X.s.Here ⟨r,i⟩

def Totals (X : Strings) (c b : ℝ) : Prop :=
  ∀ r l u, Segment X r l u →
    ∀ e w, Charge c (X.sync r) e w →
      ((u-l : ℤ) : ℝ) * (w * X.ε) - e * X.fare r l u ≤ b

section
variable {X : Strings} {c q b : ℝ}

lemma totals (h : Paid X c q) (hp : 0 < X.ε) (hq : 0 ≤ q)
    (hb : q * load X ≤ b) : Totals X c b := by
  intro r l u seg e w he
  let s := Finset.Ico l u
  have card : (s.card : ℝ) = ((u-l : ℤ) : ℝ) := by
    rw [Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg seg.nonneg]
  calc
    _ = ∑ i ∈ s, (w * X.ε - e * X.fee ⟨r,i⟩) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul, card]
      rfl
    _ ≤ ∑ i ∈ s, (q * X.ε + if i ∈ exceptions X then q else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi := seg.at_step i (Finset.mem_Ico.mp hi)
      exact h _ hi.1 hi.2 e w he
    _ ≤ b := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, card]
      have bound : (s.filter (· ∈ exceptions X)).card ≤ X.s.c.sockets.card :=
        (Finset.card_le_card (show _ ⊆ exceptions X from
          fun _ hi => (Finset.mem_filter.mp hi).2)).trans Finset.card_image_le
      refine le_trans (add_le_add
        (mul_le_mul_of_nonneg_right (Int.cast_le.mpr seg.size) (mul_nonneg hq hp.le))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) hq)) ?_
      refine (le_of_eq ?_).trans hb
      unfold load
      ring

lemma cycle {j : Node} (hj : j ∈ X.s.c.nodes) {l u : ℤ}
    (hl : 0 ≤ l) (h : l ≤ u) (hu : u ≤ X.s.N) : Segment X (.cy j) l u :=
  ⟨sub_nonneg.mpr h, by omega, fun _ hi => ⟨hj,hl.trans hi.1,hi.2.trans_le hu⟩⟩

lemma partial_fare {j : Node} (hj : j ∈ X.s.c.nodes) (ht : X.InTune j)
    (h : Totals X c b) {i : ℤ} (hi : i ∈ Icc 0 X.s.N) :
    |X.fare (.cy j) 0 i| ≤ b := by
  obtain ⟨e, he, hs⟩ : ∃ e : ℝ, |e| = 1 ∧ 0 ≤ e * X.sync (.cy j) := by
    rcases le_total 0 (X.sync (.cy j)) with h|h
    · exact ⟨1,by simp, by simpa⟩
    · exact ⟨-1,by simp, by simpa⟩
  have hc : Charge c (X.sync (.cy j)) e 0 := ⟨he,hs,.inl rfl⟩
  have h₁ := h _ _ _ (cycle hj le_rfl hi.1 hi.2) _ _ hc
  have h₂ := h _ _ _ (cycle hj hi.1 hi.2 le_rfl) _ _ hc
  simp only [zero_mul,mul_zero,zero_sub] at h₁ h₂
  have sum := (X.fare_add (.cy j) hi.1 hi.2).trans ht.total
  rw [← one_mul |X.fare _ _ _|, ← he, ← abs_mul, abs_le]
  constructor <;> linarith only [h₁, h₂, congrArg (e * ·) sum]

structure Coarse (X : Strings) (K : ℝ) : Prop where
  fee {t} : X.s.Leg t → |X.fee t| ≤ K
  bend (t) : |Real.log (X.bend t)| ≤ K

variable {K : ℝ}

lemma arm_bound (k : Coarse X K) (hk : 0 ≤ K) {r : Row} {l u : ℤ}
    (h : l ≤ u) (d : u ≤ l + 1)
    (g : l < u → X.s.Leg ⟨r,l⟩) : |X.fare r l u| ≤ K := by
  rcases h.eq_or_lt with rfl|hl
  · simpa
  have : u = l+1 := by omega
  rw [this, X.fare_next]
  exact k.fee (g hl)

lemma row_length (h : X.s.Good) : X.s.n ≤ X.s.N :=
  le_mul_of_one_le_left h.n_pos.le ((by decide : (1:ℤ) ≤ 16).trans h.size)

lemma segment (h : X.s.Good) (k : Coarse X K) (hk : 0 ≤ K)
    {r : Row} (hr : r ∈ X.s.rows) :
    ∃ l u : ℤ, Segment X r l u ∧ X.s.n ≤ u - l ∧
      |X.total r - X.fare r l u| ≤ 3 * K := by
  cases r with
  | cy j =>
    refine ⟨0, X.s.N, cycle ((X.s.cy_mem_rows).mp hr) le_rfl h.N_pos.le le_rfl,
      by rw [sub_zero]; exact row_length h, ?_⟩
    rw [Strings.total, sub_self, abs_zero]; positivity
  | path p z =>
    obtain ⟨hp, rfl⟩ := (X.s.path_mem_rows).mp hr
    have hl := X.s.left_le_lo p 0
    have hm := (h.lo_lt_hi p 0).le
    have hr := X.s.hi_le_right p 0
    have len : X.s.hi p 0 - X.s.lo p 0 = X.s.n := add_sub_cancel_left _ _
    refine ⟨X.s.lo p 0, X.s.hi p 0, ⟨sub_nonneg.mpr hm, len.trans_le (row_length h), ?_⟩,
      len.ge, ?_⟩
    · intro i hi
      have st : X.s.Step ⟨.path p 0,i⟩ := ⟨hp,hi⟩
      exact ⟨st,(h.here_path st.start.post).mpr rfl⟩
    · rw [Strings.total, ← X.fare_add _ (hl.trans hm) hr, ← X.fare_add _ hl hm,
          add_sub_right_comm, add_sub_right_comm _ (X.fare _ (X.s.hi p 0) _),
          add_sub_cancel_right]
      rw [show 3 * K = K + K + K by ring]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        (arm_bound k hk hl ?_ (fun h => ⟨hp,le_rfl,h.trans_le (hm.trans hr)⟩))
        (arm_bound k hk hr ?_ (fun h => ⟨hp,hl.trans hm,h⟩)))) (k.bend _))
      · unfold Score.left; split <;> omega
      · unfold Score.right; split <;> omega

lemma fare_out (h : X.s.Good) (k : Coarse X K) (hk : 0 ≤ K)
    (tot : Totals X c b) (hc : 0 < c) (he : 0 < X.ε)
    {J : ℝ} (long : 3 * K + J + b ≤ c * (X.s.n * X.ε))
    (r : Row) (z : ℝ) (hr : r ∈ X.s.rows) (hz : |z| ≤ J) :
    Out (X.sync r) (X.total r + z) := by
  intro hs
  obtain ⟨l,u,s,hu,hk⟩ := segment h k hk hr
  have ineq := tot r l u s (X.sync r) c ⟨hs, mul_self_nonneg _, .inr ⟨hs,rfl⟩⟩
  have diff : -(3 * K + J) ≤ X.sync r * ((X.total r - X.fare r l u) + z) := by
    refine (abs_le.mp ?_).1
    rw [abs_mul, hs, one_mul]
    exact (abs_add_le _ _).trans (add_le_add hk hz)
  have lower := mul_le_mul_of_nonneg_right (Int.cast_le.mpr hu) (mul_pos hc he).le
  linarith only [ineq,diff,lower,long]

end

lemma not_exception {X : Strings} {t : Tick} (h : X.Good)
    (ht : X.s.Corner t) (hh : X.s.Here t) (hi : t.i ∉ exceptions X) :
    X.s.Spot t ∧ (X.note t).1 = X.k.σ * -X.sync t.row := by
  have hl : X.s.lever t = none := by
    cases hl : X.s.lever t with
    | none => rfl
    | some x =>
      obtain ⟨hx,z,eq⟩ := Score.hasLever_of_eq hl
      have hp := h.score.period_fork hx z
      rw [← eq, Score.period_place, h.score.period_zero.mpr hh] at hp
      subst z
      exact (hi (Finset.mem_image.mpr ⟨x,hx,congrArg Tick.i eq.symm⟩)).elim
  rcases ht.cases with s|⟨x,hx,z,rfl⟩
  · refine ⟨s, ?_⟩
    rw [X.note_spot s, Strings.pedal, hl, h.score.rep_of_here hh]
  · rw [h.score.lever_aperture hx] at hl
    contradiction

/-! ## Strict sign of the limiting cost -/

def Flush (R : Profile.Long) (k : Seed) (c : ℝ) : Prop :=
  ∀ a, |a - k.β| ≤ k.τ → ∀ p, ‖p - seat R‖ ≤ k.σ →
    |p.1| = k.σ → c ≤ |dw (ramp R a 1) p|

variable {R : Profile.Long} {k : Seed} {δ c : ℝ}

lemma amp_pos (h : k.Good) {a} (ha : |a - k.β| ≤ k.τ) : 0 < a := by
  linarith only [h.β_pos,(abs_le.mp ha).1]

lemma flush [Profile.PotentialTheory] (R : Profile.Long) (h : k.Good) :
    ∃ c, 0 < c ∧ Flush R k c := by
  obtain ⟨c,hc⟩ := exists_near (𝓝[>] (0:ℝ))
  have : Ev (Flush R k c) := by
    refine ev_forall.mpr fun r => ev_imp.mpr fun hr =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun e => ?_
    change Ev (‖r - k.β‖ ≤ k.τ) at hr
    obtain ⟨a, na, ha⟩ := limit_box hr
    obtain ⟨p, np, _⟩ := limit_box hx
    have nz : p.1 ≠ 0 :=
      norm_ne_zero_iff.mp ((np.fst.norm.eq_of_const e).symm ▸ h.σ_pos.ne')
    have neg := ramp_sign R (amp_pos h ha) 1 p nz
    exact (hc.of_within.ev_lt ((model_ramp R na 1).jet_dw np).near.norm
      (norm_pos_iff.mpr (right_ne_zero_of_mul neg.ne))).mono fun j => j.le
  obtain ⟨_, hz⟩ := (hc.mem_of_within.and this).exists_point
  exact ⟨_,hz⟩

lemma favorable (h : k.Good) (f : Flush R k c)
    {a p} (ha : |a - k.β| ≤ k.τ) (hp : ‖p - seat R‖ ≤ k.σ)
    {s e w} (hc : Charge c s e w) (he : p.1 = k.σ * -s) :
    w ≤ e * dw (ramp R a 1) p := by
  have g : 0 ≤ e * dw (ramp R a 1) p := by
    by_cases hz : p.1 = 0
    · obtain ⟨u,v⟩ := p
      change u = 0 at hz
      rw [hz, ramp_center,mul_zero]
    have np : e * p.1 ≤ 0 := by
      rw [he]
      have := mul_nonneg h.σ_pos.le hc.2.1
      linarith only [this]
    have neg := ramp_sign R (amp_pos h ha) 1 p hz
    refine nonneg_of_mul_nonneg_left ?_ (sq_pos_of_ne_zero hz)
    convert mul_nonneg_of_nonpos_of_nonpos np neg.le using 1
    ring
  rcases hc.2.2 with rfl|⟨hs,rfl⟩
  · exact g
  rw [← abs_of_nonneg g, abs_mul, hc.1, one_mul]
  apply f _ ha _ hp
  rw [he, abs_mul, abs_neg, hs, mul_one, abs_of_pos h.σ_pos]

lemma log_limit {x b : Hy ℝ} {u : ℝ} (hx : Near (𝓝 1) x)
    (h : Near (𝓝 u) ((x - 1)/b)) : Near (𝓝 u) (Real.log x / b) := by
  have hd := hx.map_nhds (continuousAt_dslope_same.mpr
    (Real.differentiableAt_log one_ne_zero))
  rw [dslope_same, Real.deriv_log, inv_one] at hd
  have hn := h.mul hd
  rw [mul_one] at hn
  refine hn.congr (.of_forall ?_)
  intro
  rw [div_mul_eq_mul_div, ← smul_eq_mul, sub_smul_dslope, Real.log_one, sub_zero]

lemma view_limit {X : Hy Strings} {t : Hy Tick} {p a d}
    (v : View R k δ X t p a d) (leg : X.stretch t - 1 ≺ X.ε) :
    Near (𝓝 (dw (ramp R a d) p)) (X.fee t / X.ε) := by
  have bend : Near (𝓝 (dw (ramp R a d) p)) (Real.log (X.bend t) / X.ε) := by
    refine log_limit (v.near_speed _) ((v.m.jet_dw v.note).near.congr ?_)
    filter_upwards [v.rule (t := t) (X.note t),v.pos] with _ e hp
    rw [Strings.bend,e,add_sub_cancel_left, mul_div_cancel_left₀ _ hp.ne']
  have flat : Near (𝓝 0) (X.stretch t - 1) :=
    near_zero_iff.mpr (by ugrow [leg,v.small])
  have stretch : Near (𝓝 0) (Real.log (X.stretch t) / X.ε) :=
    log_limit (by simpa using flat.add (Near.const 1)) (near_zero_iff.mpr (by ugrow [leg]))
  simp only [Strings.fee, add_div]
  simpa only [add_zero] using bend.add stretch

lemma charge_limit {s e w : Hy ℝ} {s₀} (hs : Near (𝓝 s₀) s)
    (hc : Ev (Charge c s e w)) :
    ∃ e₀ w₀, Near (𝓝 e₀) e ∧ Near (𝓝 w₀) w ∧ Charge c s₀ e₀ w₀ := by
  obtain ⟨e₀,ne,h1,-⟩ := limit_unit (x := e) hc.left
  have h0 : 0 ≤ e₀ * s₀ := (Near.const 0).le (ne.mul hs) hc.right.left
  rcases ev_or.mp hc.right.right with eq|eq
  · exact ⟨_, _, ne, (Near.const _).congr (eq.mono fun h => h.symm), h1,h0,.inl rfl⟩
  · exact ⟨_, _, ne, (Near.const _).congr (eq.right.mono fun h => h.symm), h1,h0,
      .inr ⟨hs.norm.eq_of_const eq.left, rfl⟩⟩

lemma step_paid {X : Hy Strings} (h : Ready R k δ X)
    (leg : ∀ t : Hy Tick, Ev (X.s.Step t) → X.stretch t - 1 ≺ X.ε)
    (f : Flush R k c) {q : ℝ} (hq : 0 < q) :
    Ev (Paid X c q) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ev_imp.mpr fun hh =>
    ev_forall.mpr fun e => ev_forall.mpr fun w => ev_imp.mpr fun hc => ?_
  obtain ⟨s,ns⟩ := exists_near_of_norm_le (x := X.sync t.row)
    (h.good.mono fun g => Key.bound _ g.dial)
  obtain ⟨e₀,w₀,ne,nw,ch⟩ := charge_limit ns hc
  have corner := ht.mono fun ht => ht.start
  by_cases hi : Ev (t.i ∈ exceptions X)
  · obtain ⟨_,_,_,v⟩ := h.view corner
    have lim := (nw.sub (ne.mul (view_limit v (leg t ht)))).mul h.limit
    filter_upwards [hi,h.pos,lim.ev_lt (Near.const q) (by simpa)] with _ hi hp hb
    rw [ite_eq_left hi]
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hp.ne'] at hb
    exact hb.le.trans (le_add_of_nonneg_left (mul_pos hq hp).le)
  have spot : Ev (X.s.Spot t ∧ (X.note t).1 = k.σ * -X.sync t.row) := by
    filter_upwards [ev_not.mpr hi, h.good, corner, hh, h.seed] with _ hi g ht hh hk
    rw [← hk]
    exact not_exception g ht hh hi
  obtain ⟨p,a,n⟩ := h.spot spot.left
  have rate := ne.mul (view_limit n.toView (leg t ht))
  have fav := favorable h.layout.seed f n.size n.box ch
    (n.note.fst.eq_of_eq ((Near.const _).mul ns.neg) spot.right)
  have lim := (nw.sub rate).ev_lt (Near.const q) ((sub_nonpos.mpr fav).trans_lt hq)
  filter_upwards [ev_not.mpr hi,h.pos,lim] with _ hi hp hb
  rw [ite_eq_right hi, add_zero]
  have b := mul_le_mul_of_nonneg_right hb.le hp.le
  rwa [sub_mul,mul_assoc,div_mul_cancel₀ _ hp.ne'] at b

/-! ## Application to an act -/

structure Run (R : Profile.Long) (k : Seed) (δ c M : ℝ) (a : Hy Act) : Prop
    extends Ready R k δ a.X where
  f : Flush R k c
  cp : 0 < c
  mp : 1 ≤ M
  tempo : Tempo a.s
  style : Player.Style a.p a.s M a.g
  basic : Ev a.Basic

variable {M : ℝ} {a : Hy Act} {t : Hy Tick}

namespace Run
open Ultra.Extensions

variable (h : Run R k δ c M a)
include h

lemma log_bend (t : Hy Tick) : Near (𝓝 0) (Real.log (a.X.bend t)) := by
  have n : Near (𝓝 1) (a.X.bend t) := by
    by_cases ht : Ev (a.X.s.Corner t)
    · obtain ⟨_,_,_,v⟩ := h.view ht
      exact v.near_speed _
    · exact (Near.const _).congr (by
        filter_upwards [ev_not.mpr ht,h.good] with _ ht g using (g.bend_gate ht).symm)
  simpa using n.map_nhds (Real.continuousAt_log one_ne_zero)

lemma leg_close (ht : Ev (a.s.Leg t)) :
    a.X.stretch t - a.p.gain t ≺ a.X.ε := by
  have b : Ev (|a.X.stretch t - a.p.gain t| ≤ a.X.ε ^ 100) := by
    filter_upwards [ht,h.basic,h.shift] with _ ht g hs
    exact (g.quiet' ht ((g.chord_lt (hs t)).trans g.R_small).le).lu_close
  ugrow [b,h.small,h.pos]

lemma step_close (t : Hy Tick) (ht : Ev (a.X.s.Step t)) :
    a.X.stretch t - 1 ≺ a.X.ε := by
  have hg : a.p.gain t - 1 ≺ a.X.ε := h.style.step_gain ht
  have e : Ev (a.X.stretch t - 1 = (a.X.stretch t - a.p.gain t) + (a.p.gain t - 1)) :=
    .of_forall (by intro; ring)
  ugrow [e,hg,h.leg_close (ht.mono fun hb => hb.leg)]

lemma coarse : Ev (Coarse a.X M) := by
  have mp := zero_lt_one.trans_le h.mp
  have b : Ev (∀ t, |Real.log (a.X.bend t)| ≤ M) :=
    ev_forall.mpr fun t => ((h.log_bend t).norm.ev_lt (Near.const _) (by simpa)).mono fun ht => ht.le
  have f : Ev (∀ t, a.s.Leg t → |a.X.fee t| ≤ M) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨r,hr,n⟩ := isCompact_Icc.exists_near (ht.mp (h.style.gain.all t))
    have ns : Near (𝓝 r) (a.X.stretch t) := by
      simpa using (near_zero_iff.mpr ((h.leg_close ht).trans h.small)).add n
    have hp : 0 < r := (inv_pos.mpr mp).trans_le hr.1
    have nf : Near (𝓝 (Real.log r)) (a.X.fee t) := by
      simpa [Strings.fee] using (h.log_bend t).add (ns.map_nhds (Real.continuousAt_log hp.ne'))
    refine (nf.norm.ev_lt (Near.const M) ?_).mono (fun hb => hb.le)
    have lo := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at lo
    have ri : r⁻¹ ≤ M := (inv_le_comm₀ hp mp).mpr hr.1
    apply abs_lt.mpr
    constructor
    · linarith only [ri,lo]
    · linarith only [Real.log_le_sub_one_of_pos hp,hr.2]
  filter_upwards [f,b] with _ f b using ⟨fun {t} => f t, b⟩

lemma bounds : load a.X ≲ 1 := by
  obtain ⟨n,hn⟩ := std_zero_iff.mp (h.tempo.plan.map fun s => (s.c.sockets.card : ℝ))
  change (a.s.N : ℝ) * a.s.ε + a.s.c.sockets.card ≲ 1
  ugrow [h.tempo.N_size,hn]

lemma total {b} (hb : 0 < b) : Ev (Totals a.X c b) := by
  obtain ⟨L,hp,hl⟩ := h.bounds
  simp only [abs_one,mul_one] at hl
  have hq := div_pos hb hp
  filter_upwards [h.pos, step_paid h.toReady h.step_close h.f hq,hl] with _ he h hl
  apply totals h he hq.le
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hl) hq.le).trans
    (div_mul_cancel₀ _ hp.ne').le

lemma feel (j : Hy Node) (hj : Ev (j ∈ a.s.c.nodes)) (ht : Ev (a.X.InTune j)) :
    FeelCycle a.X j a.s.box := by
  constructor
  · intro i hi
    refine little_one_iff.mp (fun b hb => ?_)
    filter_upwards [h.total hb,hj,ht,hi] with _ h hj ht hi
    rw [abs_one,mul_one]
    exact partial_fare (X := a.X) hj ht h hi
  · intro i
    obtain ⟨_,_,n⟩ := h.spot (t := cy j i) (hj.mono fun hj => a.X.s.spot_cy.mpr hj)
    exact n.feel _

lemma fine (long : Ev (3 * M + a.budget + 1 ≤ c * (a.X.s.n * a.X.ε))) :
    Ev a.Fine := by
  have ht : Ev (a.X.Checks a.s.box a.budget) := by
    apply h.checks
    filter_upwards [h.coarse,h.total zero_lt_one,h.good,long] with _ k t g long
    exact fare_out g.score k (zero_le_one.trans h.mp) t h.cp g.ε_pos long
  filter_upwards [h.basic,ht] with _ g c using ⟨g,c⟩

end Run

public theorem makeCornerAPI [Profile.PotentialTheory] : CornerAPI where
  design R M hM := by
    obtain ⟨k,δ,l⟩ := plan_boxes R
    obtain ⟨c,hc,hf⟩ := flush R l.seed
    let B := 3 * M + 2 * (M + 10) + 1
    refine ⟨k,l.seed,B / c + 1, ?_⟩
    intro a g gs hm hk ha τ st
    have h : Run R k δ c M a :=
      ⟨⟨l, g.mono fun b => b.good, hk, τ.ε_small, g.mono fun b => b.cd_jump,
        fun ht => jump_model R g gs τ st ht⟩, hf, hc, hM, τ, st, g⟩
    refine ⟨h.fine ?_, h.feel⟩
    have ge := (Near.const (-1)).ev_lt (near_zero_iff.mpr τ.count) (by norm_num)
    filter_upwards [ha,ge,hm] with _ ha ge hm
    rw [Act.budget, hm]
    exact (div_le_iff₀' hc).mp (show B / c ≤ (a.s.n : ℝ) * a.s.ε by linarith only [ha,ge])

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Strong.Corner.makeCornerAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Corner
