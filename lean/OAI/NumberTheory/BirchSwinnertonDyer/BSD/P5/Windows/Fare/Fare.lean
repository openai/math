module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Tariff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ExpDecay


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Fare
noncomputable section
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Real

@[expose] public section

structure Point where
  T : ℝ
  N : ℝ
  p : Loft
  z : ℂ
  t : ℝ
  hor : 1 ≤ T
  deg : 0 ≤ N
  prec : 0 ≤ t

namespace Point
variable (x : Point)

def u : ℝ := x.T + x.N + addenda x.p x.z

def lam (P : Growth) : ℝ :=
  2 + x.t + 2*x.T * max (-x.z.re) 0 + P x.u

def base (P : Growth) : ℝ :=
  headwind x.T x.z + P x.u

/-- Region possibly requiring the sharper block estimate. -/
structure Visit (E : ℝ) (J : Growth) : Prop where
  ground : x.p = .ground
  sun : Sun x.T x.z
  small : x.N + x.t ≤ E * x.T
  logs : addenda x.p x.z ≤ x.T
  disk : ‖x.z‖ ≤ J x.T

lemma T_nonneg : 0 ≤ x.T := zero_le_one.trans x.hor

lemma ink : 0 ≤ addenda x.p x.z := add_nonneg (ell_nonneg _) (ell_nonneg _)

lemma lam_nonneg (P : Growth) : 0 ≤ x.lam P := by
  have := x.T_nonneg
  have := x.prec
  unfold lam
  positivity

lemma base_le (P : Growth) : x.base P ≤ -x.t - 1 + x.lam P := by
  have ht := x.T_nonneg
  suffices headwind x.T x.z ≤ 2*x.T * max (-x.z.re) 0 by
    unfold base lam
    linarith
  unfold headwind
  exact max_le
    (calc
      _ = 0.08*x.T * -x.z.re := by ring
      _ ≤ 0.08*x.T * max (-x.z.re) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (le_max_right ..))
    (by rw [neg_mul, ← mul_neg]; gcongr; exact le_max_left ..)

end Point

structure Rate where
  R : ℝ
  ε : ℝ
  a : ℝ
  posR : 0 < R
  posε : 0 < ε
  posa : 0 < a

namespace Rate

def L (s : Rate) : ℝ := s.a + 2*s.ε + 7

lemma L_pos (s : Rate) : 0 < s.L :=
  add_pos (add_pos s.posa (mul_pos (by norm_num) s.posε)) (by norm_num)

def tol (s : Rate) (x : Point) : ℝ := exp (-s.L * x.u)

def bill (s : Rate) (P : Growth) (x : Point) : ℝ :=
  2 * s.tol x + exp (s.R*(x.T + ell x.N) - 5*s.ε*x.N) *
    (1 + 2*x.p.M + 12*x.lam P) * (1 + x.lam P)

structure Reach (s : Rate) (P : Growth) (d : Tariff) (E : ℝ) (J : Growth) (x : Point) :
    Prop where
  plane : s.bill P x ≤ d.plane x.T x.N x.p x.z x.t
  floor : 2 * s.tol x ≤ d.lit s.a x.T x.N x.z x.t
  lit : d.Sunny x.T x.p x.z →
    s.bill P x ≤ d.lit s.a x.T x.N x.z x.t ∨ x.base P ≤ -x.t ∨ x.Visit E J

end Rate
end

namespace Rate
variable (s : Rate) (P : Growth)

private def c : ℝ := s.R + 3*s.ε + 1

private lemma posc : 0 < s.c := by
  unfold c; linarith [s.posR, s.posε]

private def tariff (Q : Growth) : Tariff :=
  ⟨s.c, s.posc, s.ε, s.posε, Q⟩

private lemma two_exp {x y : ℝ} (h : x + 1 ≤ y) : 2 * exp x ≤ exp y :=
  calc
    _ ≤ exp x * exp 1 := by rw [mul_comm]; gcongr; linarith [add_one_le_exp (1 : ℝ)]
    _ ≤ _ := by rwa [← exp_add, exp_le_exp]

private lemma tol_le (x : Point) :
    2 * s.tol x ≤ exp (-s.a*x.T - 2*s.ε*x.N - 6*addenda x.p x.z) := by
  apply two_exp
  have hr : x.T ≤ x.u := by unfold Point.u; linarith [x.deg, x.ink]
  have hn : x.N ≤ x.u := by unfold Point.u; linarith [x.T_nonneg, x.ink]
  have hk := mul_le_mul_of_nonneg_left hr s.posa.le
  have hj := mul_le_mul_of_nonneg_left hn s.posε.le
  unfold L
  have : x.u = x.T + x.N + addenda x.p x.z := rfl
  linarith [x.hor, x.deg, x.ink]

private abbrev large := Filter.comap Point.T Filter.atTop

private lemma allowance (Q : Growth) {b : ℝ} (hb : 0 < b)
    {v : Point → ℝ} (hv : ∀ x, x.T ≤ v x) :
    ∀ᶠ x in large, Q (v x) ≤ exp (b * v x) :=
  (show Tendsto v large atTop from tendsto_atTop_mono hv tendsto_comap).eventually
    (Q.eventually_le_exp_mul hb)

private lemma lam_fit {Q : Growth} (hQ : ∀ r, 0 ≤ r → P (2*r) ≤ Q r) :
    ∀ᶠ x in large, ∀ m : ℝ, 0 ≤ m →
      1 + 2*m + 12*x.lam P ≤
        exp (s.ε * (x.T+x.N)) * (m + (s.tariff Q).G x.p x.z + x.t) := by
  filter_upwards [allowance (Growth.const 25 + Growth.const 24*Growth.id +
      Growth.const 12*P.comp (2*Growth.id))
    s.posε (fun x => le_add_of_nonneg_right x.deg)] with x hx m hm
  have hu := add_nonneg x.T_nonneg x.deg
  simp [max_eq_right hu] at hx
  have hs : P x.u ≤ P (2*(x.T+x.N)) + Q (addenda x.p x.z) := by
    rcases le_total (addenda x.p x.z) (x.T+x.N) with h|h
    · refine le_add_of_le_of_nonneg (P.mono ?_) (Q.nonneg _)
      unfold Point.u
      linarith only [h]
    · rw [add_comm]
      refine le_add_of_le_of_nonneg ((P.mono ?_).trans (hQ _ x.ink)) (P.nonneg _)
      unfold Point.u
      linarith only [h]
  set b := exp (s.ε * (x.T+x.N))
  have hp := P.nonneg (2*(x.T+x.N))
  have hbig : 12 ≤ b := by linarith only [hx, hu, hp]
  have hg : 24*x.T ≤ b := by linarith only [hx, x.deg, hp]
  unfold Point.lam Tariff.G
  change _ ≤ b * (m + (1 + _ + Q (addenda x.p x.z)) + x.t)
  linarith only [hs, hx, hu, mul_le_mul_of_nonneg_right hbig x.prec,
    mul_le_mul_of_nonneg_right hbig hm, hm,
    mul_le_mul_of_nonneg_right hbig (Q.nonneg (addenda x.p x.z)),
    mul_le_mul_of_nonneg_right hg (le_max_right (-x.z.re) 0)]

private lemma ell_fee :
    ∀ᶠ x in large, s.R * ell x.N ≤ s.ε * (x.T+x.N) := by
  filter_upwards [allowance (1 + Growth.id) (div_pos s.posε s.posR)
    (fun x => le_add_of_nonneg_right x.deg)] with x hx
  rw [mul_comm, ← le_div_iff₀ s.posR, mul_div_right_comm, ← exp_le_exp, exp_ell,
    abs_of_nonneg x.deg]
  refine le_trans ?_ hx
  simpa [max_eq_right (add_nonneg x.T_nonneg x.deg)] using
    add_le_add_right (le_add_of_nonneg_left (a := x.N) x.T_nonneg) 1

private lemma G_one (x : Point) (d : Tariff) : 1 ≤ d.G x.p x.z + x.t := by
  unfold Tariff.G
  linarith [le_max_right (-x.z.re) 0, d.P.nonneg (addenda x.p x.z), x.prec]

private lemma two_part {a b e X Y : ℝ} {T : ℝ} (hT : 1 ≤ T)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (ha : a ≤ exp e)
    (hb : b ≤ exp e * X * Y) :
    a + b ≤ exp (e+T) * X * Y := by
  have mx := zero_le_one.trans hX
  have my := zero_le_one.trans hY
  calc
    _ ≤ exp e * X * Y + exp e * X * Y := add_le_add
      (ha.trans ((le_mul_of_one_le_right (exp_pos e).le hX).trans
        (le_mul_of_one_le_right (by positivity) hY))) hb
    _ = 2 * exp e * X * Y := by ring
    _ ≤ _ := by gcongr; exact two_exp (by linarith)

private def strong (Q : Growth) (x : Point) : ℝ :=
  let g := (s.tariff Q).G x.p x.z
  exp (s.c*x.T - 2*s.ε*x.N) * (x.p.M + g + x.t) * (g + x.t)

/-- Bill covered on the plane, with exponential margin in N. -/
private lemma bill_le_strong {Q : Growth} (hQ : ∀ r, 0 ≤ r → P (2*r) ≤ Q r) :
    ∀ᶠ x in large, s.bill P x ≤ s.strong Q x := by
  filter_upwards [s.lam_fit P hQ, s.ell_fee] with x flam fell
  let g := (s.tariff Q).G x.p x.z
  have gm : 1 ≤ g + x.t := G_one x _
  have fm : 1 ≤ x.p.M + g + x.t := by linarith only [gm, x.p.nonneg]
  have gp := zero_le_one.trans gm
  have fp := zero_le_one.trans fm
  dsimp only [bill, strong]
  rw [show s.c*x.T - 2*s.ε*x.N = ((s.R + 3*s.ε)*x.T - 2*s.ε*x.N) + x.T by unfold c; ring]
  apply two_part x.hor fm gm
  · exact (s.tol_le x).trans (exp_le_exp.mpr (by
      linarith only [mul_nonneg s.posa.le x.T_nonneg, x.ink,
        mul_nonneg s.posR.le x.T_nonneg, mul_nonneg s.posε.le x.T_nonneg]))
  let v := s.R * (x.T + ell x.N) - 5 * s.ε * x.N
  let w := s.ε * (x.T+x.N)
  have lp := x.lam_nonneg P
  calc
    _ ≤ exp v * (exp w * (x.p.M + g + x.t)) * (exp w * (g + x.t)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (flam _ x.p.nonneg) (exp_pos _).le)
        (by simpa [w, g] using (show 1 + x.lam P ≤ _ from le_trans (by linarith only [lp])
          (flam 0 le_rfl))) (by positivity) (by positivity)
    _ = exp (v+w+w) * (x.p.M + g + x.t) * (g + x.t) := by
      rw [exp_add, exp_add]; ring
    _ ≤ _ := by gcongr; dsimp only [v, w]; linarith only [fell]

/-- On the right, absorb the G factors into the exponent. -/
private lemma bright_est (Q : Growth) :
    ∀ᶠ x in large, 0 ≤ x.z.re →
      s.strong Q x ≤ exp (s.c*x.T - 2*s.ε*x.N + 2*(x.T + addenda x.p x.z + x.t/16) + 1) := by
  let v (x : Point) := x.T + addenda x.p x.z + x.t/16
  filter_upwards [allowance (1 + Q + Growth.const 16 * Growth.id) zero_lt_one
    (v := v) (fun x => by dsimp only [v]; linarith [x.ink, x.prec])] with x hx hre
  have hs : addenda x.p x.z ≤ v x := by dsimp only [v]; linarith [x.T_nonneg, x.prec]
  let g := (s.tariff Q).G x.p x.z
  have hg : g + x.t ≤ exp (v x) := by
    rw [one_mul] at hx
    refine le_trans ?_ hx
    simp only [Growth.add_apply, Growth.one_apply, Growth.mul_apply, Growth.const_apply,
      Growth.id_apply, max_eq_right (x.ink.trans hs), abs_of_nonneg (show (0:ℝ) ≤ 16 by norm_num),
      g, Tariff.G, max_eq_right (neg_nonpos.mpr hre), add_zero]
    exact add_le_add (add_le_add le_rfl (Q.mono hs)) (by
      dsimp only [v]; linarith only [x.T_nonneg, x.ink])
  have hm : x.p.M ≤ exp (v x) :=
    calc
      _ ≤ exp (ell x.p.M) := by rw [exp_ell, abs_of_nonneg x.p.nonneg]; linarith
      _ ≤ _ := exp_le_exp.mpr (le_trans (le_add_of_nonneg_right (ell_nonneg _)) hs)
  have hu : x.p.M + g + x.t ≤ exp (v x + 1) :=
    le_trans (by linarith only [hm, hg]) (two_exp (x := v x) le_rfl)
  have : 0 ≤ g + x.t := zero_le_one.trans (G_one x _)
  unfold strong
  calc
    _ ≤ exp (s.c*x.T - 2*s.ε*x.N) * exp (v x+1) * exp (v x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu (exp_pos _).le) hg this (by positivity)
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; dsimp only [v]; ring

private def m := min s.ε (1/8)

private lemma mpos : 0 < s.m := lt_min s.posε (by norm_num)

/-- If the bill jeopardizes the lit estimate on the right,
neither N nor t can be too large. Crucially, C chosen independently
of Q, which in turn can be chosen large in terms of C. -/
private lemma clock {C : ℝ} (hC : s.a + s.c + 10 ≤ s.m * C) (Q : Growth) :
    ∀ᶠ x in large, 0 ≤ x.z.re →
      (s.tariff Q).lit s.a x.T x.N x.z x.t ≤ s.strong Q x →
      x.N + x.t ≤ C * (x.T + addenda x.p x.z) := by
  filter_upwards [s.bright_est Q] with x hx hre fail
  have h := fail.trans (hx hre)
  unfold Tariff.lit at h
  rw [exp_le_exp] at h
  dsimp only [tariff] at h
  apply le_of_mul_le_mul_left _ s.mpos
  rw [← mul_assoc s.m C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (add_nonneg x.T_nonneg x.ink))
  have h₁ : s.m * x.N ≤ s.ε * x.N := mul_le_mul_of_nonneg_right (min_le_left ..) x.deg
  have h₂ : s.m * x.t ≤ 1/8 * x.t := mul_le_mul_of_nonneg_right (min_le_right ..) x.prec
  have hz : ell ‖x.z‖ ≤ addenda x.p x.z := le_add_of_nonneg_left (ell_nonneg _)
  linarith only [h, h₁, h₂, hz, x.ink, x.hor, mul_nonneg s.posa.le x.ink,
    mul_nonneg s.posc.le x.ink]

private lemma reach_re {C : ℝ} {Q : Growth}
    (hQ : ∀ r, 0 ≤ r → C*r + P ((1+C)*r) ≤ Q r)
    (x : Point) (hT : 20 ≤ x.T) (hre : 0 ≤ x.z.re) (h : -x.t < x.base P)
    (hk : x.N + x.t ≤ C * (x.T + addenda x.p x.z)) :
    x.z.re < Q (x.T + addenda x.p x.z) := by
  have hw : headwind x.T x.z ≤ -x.z.re := by
    rw [headwind, show -x.z.re = -1 * x.z.re by ring]
    exact max_le (mul_le_mul_of_nonneg_right (by linarith only [hT]) hre)
      (mul_le_mul_of_nonneg_right (by linarith only [hT]) hre)
  have ht : x.u ≤ (1+C) * (x.T + addenda x.p x.z) := by
    unfold Point.u
    linarith only [hk, x.prec]
  apply lt_of_lt_of_le _ (hQ _ (add_nonneg x.T_nonneg x.ink))
  unfold Point.base at h
  linarith only [h, hw, P.mono ht, hk, x.deg]

private def chart (Q : Growth) : Growth :=
  2 * Q.comp (2 * Growth.id)

private lemma visit {C : ℝ} (hC : 0 ≤ C) (Q : Growth) :
    ∀ᶠ x in large, x.p = .ground → Sun x.T x.z →
      x.N + x.t ≤ C * (x.T + addenda x.p x.z) →
      x.z.re < Q (x.T + addenda x.p x.z) → x.Visit (2*C) (chart Q) := by
  filter_upwards [allowance (1 + 2*Q) (show (0:ℝ) < 1/2 by norm_num)
    (fun x => le_add_of_nonneg_right x.ink)] with x hx hg hs hk hl
  have hr : 0 ≤ x.z.re := (abs_nonneg _).trans hs.2
  have hz : ‖x.z‖ ≤ 2*Q (x.T + addenda x.p x.z) :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [abs_of_nonneg hr]; linarith [hs.2])
  have hlog : exp (addenda x.p x.z) = 1 + ‖x.z‖ := by
    rw [hg, addenda, Loft.M_ground, ell_zero, zero_add, exp_ell, abs_norm]
  simp only [Growth.add_apply, Growth.mul_apply, Growth.one_apply, Growth.two_apply] at hx
  have hh := exp_le_exp.mp (hlog.le.trans ((add_le_add le_rfl hz).trans hx))
  have he : addenda x.p x.z ≤ x.T := by linarith only [hh]
  refine ⟨hg, hs, hk.trans ?_, he, hz.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left he hC]
  · simp only [chart, Growth.mul_apply, Growth.comp_apply, Growth.two_apply, Growth.id_apply,
      max_eq_right x.T_nonneg]
    exact mul_le_mul_of_nonneg_left (Q.mono (by linarith only [he])) (by norm_num)

private lemma choose :
    ∃ C ≥ 1, s.a + s.c + 10 ≤ s.m * C ∧
      ∃ Q : Growth, (∀ r, 0 ≤ r → P (2*r) ≤ Q r) ∧
        (∀ r, 0 ≤ r → C*r + P ((1+C)*r) ≤ Q r) := by
  let C := max 1 ((s.a+s.c+10)/s.m)
  have hc : 1 ≤ C := le_max_left ..
  have hn := zero_le_one.trans hc
  refine ⟨C, hc, (div_le_iff₀' s.mpos).mp (le_max_right ..),
    Growth.const C * Growth.id + P.comp ((1 + Growth.const C) * Growth.id), ?_, ?_⟩
  · intro r hr
    simp only [Growth.add_apply, Growth.mul_apply, Growth.comp_apply, Growth.const_apply,
      Growth.id_apply, Growth.one_apply, max_eq_right hr, abs_of_nonneg hn]
    refine le_trans (P.mono ?_) (le_add_of_nonneg_left (mul_nonneg hn hr))
    exact mul_le_mul_of_nonneg_right (by linarith) hr
  · intro r hr
    simp [max_eq_right hr, abs_of_nonneg hn]

/-- Choose a tariff (including the rightward margin). Once T is large
enough, the bill fits the plane estimate. It fits the lit estimate
except possibly in the cases that the base log radius already suffices, or
that we are in a small region for an extra estimate. -/
public theorem reach :
    ∃ d : Tariff, ∃ E ≥ 1, ∃ J : Growth, ∃ t₀, ∀ x : Point, t₀ ≤ x.T → s.Reach P d E J x := by
  obtain ⟨C, hC, hc, Q, hQ, hQ'⟩ := s.choose P
  refine ⟨s.tariff Q, 2*C, by linarith only [hC], chart Q, ?_⟩
  suffices ∀ᶠ x in large, s.Reach P (s.tariff Q) (2*C) (chart Q) x by
    obtain ⟨t, ht⟩ := eventually_atTop.mp (eventually_comap.mp this)
    exact ⟨t, fun x hx => ht _ hx x rfl⟩
  have ht : ∀ᶠ x in large, 20 ≤ x.T :=
    (show Tendsto Point.T large atTop from tendsto_comap).eventually (eventually_ge_atTop _)
  filter_upwards [ht, s.bill_le_strong P hQ, s.clock hc Q,
    visit (zero_le_one.trans hC) Q] with x hx bill clock visit
  have fee := mul_nonneg s.posε.le x.deg
  constructor
  · apply bill.trans
    have hp := zero_le_one.trans (G_one x (s.tariff Q))
    have hp' : 0 ≤ x.p.M + (s.tariff Q).G x.p x.z + x.t := by
      rw [add_assoc]; exact add_nonneg x.p.nonneg hp
    dsimp only [Tariff.plane, strong]
    gcongr exp ?_ * _ * _
    dsimp only [tariff]
    linarith only [fee]
  · refine (s.tol_le x).trans (exp_le_exp.mpr ?_)
    dsimp only [tariff, addenda]
    linarith only [x.prec, fee, ell_nonneg x.p.M]
  · intro light
    apply or_iff_not_imp_left.mpr
    intro fail
    apply or_iff_not_imp_left.mpr
    intro short
    have hre : 0 ≤ x.z.re := light.elim
      (fun h => (Q.nonneg _).trans h)
      (fun h => (abs_nonneg _).trans h.2.2)
    have hk := clock hre ((lt_of_not_ge fail).le.trans bill)
    have h := reach_re P hQ' x hx hre (lt_of_not_ge short) hk
    obtain ⟨hg, hs⟩ := light.resolve_left h.not_ge
    exact visit hg hs hk h

/-- In the region of an extra estimate. The rectangle sees no positive
depth (given the gap). For a finite sum of at most exp(BT) blocks there,
the sharp estimate with precision A pays at log radius −t−1. -/
public theorem square {E B δ : ℝ} (hE : 1 ≤ E) (J : Growth)
    (hB : 0 < B) (hδ : 0 < δ) :
    ∃ A > 0, ∃ t₀, ∀ x : Point, t₀ ≤ x.T → x.Visit E J →
      12 * x.lam P ≤ exp (2*x.T) ∧
      -δ*x.T*‖x.z‖ + B*x.T ≤ -x.t-1 ∧
      exp (-A*x.T + B*x.T) ≤ s.tol x := by
  have hn := zero_le_one.trans hE
  have hx : 0 ≤ E+2 := by positivity
  let Q := Growth.const 12 *
    (2 + Growth.const E * Growth.id + P.comp (Growth.const (E+2) * Growth.id))
  obtain ⟨t₁, h₁⟩ := eventually_atTop.mp (Q.eventually_le_exp_mul (show (0:ℝ) < 2 by norm_num))
  have hp := s.L_pos
  refine ⟨B + s.L * (E+2), by positivity, max t₁ ((E+B+1)/δ * 2), ?_⟩
  intro x ht h
  have hu : x.u ≤ (E+2) * x.T := by
    unfold Point.u
    linarith only [h.small, h.logs, x.prec]
  have hk : x.t ≤ E*x.T := by linarith only [h.small, x.deg]
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (h₁ _ (le_trans (le_max_left ..) ht))
    have hz := neg_nonpos.mpr ((abs_nonneg _).trans h.sun.2)
    simp [Q, max_eq_right x.T_nonneg, abs_of_nonneg hn, abs_of_nonneg hx,
      Point.lam, max_eq_right hz]
    linarith only [P.mono hu, hk]
  · have h₂ : (E+B+1)/δ * 2 ≤ x.T := le_trans (le_max_right ..) ht
    have h₃ : (E+B+1)/δ ≤ ‖x.z‖ :=
      le_trans (by linarith only [h₂]) (h.sun.1.trans (Complex.re_le_norm _))
    rw [div_le_iff₀ hδ] at h₃
    linarith only [mul_le_mul_of_nonneg_right h₃ x.T_nonneg, hk, x.hor]
  · exact exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hu hp.le])

end Rate
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Fare
