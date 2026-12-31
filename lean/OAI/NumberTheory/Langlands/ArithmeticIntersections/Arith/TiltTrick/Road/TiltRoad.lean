module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Prism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick.TiltLayer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
public import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Local tilt via an infinite road of places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick

open scoped Ac

variable {R : Arith}

structure Road (R : Arith) where
  v : ℕ → R.Place
  cop : Pairwise fun i j => (v i).Coprime (v j)
  spec : (i : ℕ) → Specialization (v i)
  good : ∀ i, (spec i).Good

attribute [instance] Road.good

namespace Road

open Filter Place
open scoped Topology

variable (r : Road R) (A : R.Bundle)

theorem small_excess_rat [Excess R] (a b : ℕ → ℝ)
    {X Y : A.Cut} (hx : A.Rational X) (hy : A.Rational Y) :
    Tendsto (fun i => (r.v i).weight * (r.spec i).excess (a i) (b i) A X Y) atTop (𝓝 0) :=
  (summable_of_sum_le
    (fun i => mul_nonneg (r.v i).weight_pos.le ((r.spec i).excess_nonneg ..))
    (fun t => sum_weight_mul_excess_le r.cop r.spec t a b hx hy)).tendsto_atTop_zero

variable [Full R]

theorem small_excess [Excess R] (c : ℝ) (a b : ℕ → ℝ)
    (h : ∀ i, (r.v i).weight * width (a i) (b i) = c)
    (X Y : A.Cut) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, (r.v i).weight * (r.spec i).excess (a i) (b i) A X Y ≤ ε := by
  obtain ⟨δ,δp,k⟩ : ∃ δ : ℝ, 0 < δ ∧ c * δ ≤ ε / 2 :=
    ⟨_, div_pos (half_pos he) (show 0 < |c| + 1 by positivity), by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
      gcongr
      linarith [le_abs_self c]⟩
  have cp : 0 ≤ c := (h 0) ▸ (mul_nonneg (r.v 0).weight_pos.le (le_max_right ..))
  obtain ⟨x,hx,dx⟩ := A.dense.exists_dist_lt X (half_pos δp)
  obtain ⟨y,hy,dy⟩ := A.dense.exists_dist_lt Y (half_pos δp)
  filter_upwards [(r.small_excess_rat A a b hx hy).eventually
    (ge_mem_nhds (half_pos he))] with i hi
  refine le_trans (mul_le_mul_of_nonneg_left ((r.spec i).excess_le _ _ A X x Y y)
    (r.v i).weight_pos.le) ?_
  rw [mul_add, ← mul_assoc _ (width ..), h]
  exact (add_le_add hi ((mul_le_mul_of_nonneg_left
    ((add_le_add dx.le dy.le).trans_eq (add_halves δ)) cp).trans k)).trans_eq (add_halves ε)

def rate (θ : ℝ) (i : ℕ) : ℝ := θ / (r.v i).weight

omit [Full R] in
theorem rate_pos {θ : ℝ} (hp : 0 < θ) (i) : 0 < r.rate θ i :=
  div_pos hp (r.v i).weight_pos

omit [Full R] in
theorem weight_rate (θ : ℝ) (i) : (r.v i).weight * r.rate θ i = θ :=
  mul_div_cancel₀ _ (r.v i).weight_pos.ne'

def light (F : Score A.Cut) (θ : ℝ) (i : ℕ) : (r.v i).Lat A :=
  ((r.spec i).prism A).send (F.scale (r.rate θ i))

def band (F : Score A.Cut) (θ a t : ℝ) (i : ℕ) (Y : A.Cut) : ℝ :=
  (r.v i).weight * rk (((r.spec i).prism A).strip (r.rate θ i * a) (r.rate θ i * t) Y ⊓
    r.light A F θ i)

private theorem gap_strip (i : ℕ) {a b : ℝ} (h : a ≤ b) (X Y : A.Cut) :
    rk (((r.spec i).prism A).strip a b X ⊓ ((r.spec i).prism A).strip a b Y) -
      rk (shift (0 : (r.v i).Lat A) a) =
    (b-a) * rk (X ⊓ Y) + (r.spec i).excess a b A X Y := by
  rw [(r.spec i).strip_prism A h, (r.spec i).strip_prism A h, Specialization.strip,
    Specialization.strip, ← grow_inf, rank_grow, min_eq_left h, rk_shift,
    Lat.rank_zero, Specialization.excess, width, max_eq_left (sub_nonneg.mpr h), Lat.mass]
  rw [show R.rank (Sb.obj (X ⊓ Y)) = rk (X ⊓ Y) by rfl]
  ring

variable {F : Score A.Cut} {a b θ : ℝ}

theorem sends (h : F.Bounded) (θ : ℝ) (i : ℕ) :
    ((r.spec i).prism A).Sends (F.scale (r.rate θ i)) (r.light A F θ i) :=
  Prism.sends_bounded _ (h.scale _)

variable (h : F.InRange a b) (hp : 0 < θ)
include h hp

private theorem band_est [Excess R] (Y : A.Cut) {s t : ℝ} (hs : a ≤ s)
    (hst : s ≤ t) {ε : ℝ} (he : 0 < ε) : ∀ᶠ i in atTop,
    let d := r.band A F θ a t i Y - r.band A F θ a s i Y
    (t-s) * (θ * rk (Y ⊓ F.ge t)) - ε ≤ d ∧
    d ≤ (t-s) * (θ * rk (Y ⊓ F.ge s)) + ε := by
  have k i : r.rate θ i * s ≤ r.rate θ i * t :=
    mul_le_mul_of_nonneg_left hst (r.rate_pos hp i).le
  have w i : (r.v i).weight * width (r.rate θ i * s) (r.rate θ i * t) =
      θ * (t-s) := by
    rw [width, max_eq_left (sub_nonneg.mpr (k i)), ← mul_sub, ← mul_assoc, weight_rate]
  filter_upwards [r.small_excess A _ _ _ w Y (F.ge s) he] with i hi
  have hx := r.sends A h.bounded θ i
  have kp := r.rate_pos hp i
  have l := (hx.bounds (h.scale kp.le)).1
  have e := layer_band hx l (mul_le_mul_of_nonneg_left hs kp.le) (k i) Y
  dsimp only at e
  rw [gap_strip _ _ _ (k i), Prism.ge_scale_pos _ kp, Prism.ge_scale_pos _ kp,
    mul_div_cancel_left₀ _ kp.ne', mul_div_cancel_left₀ _ kp.ne'] at e
  dsimp only [band]
  rw [← mul_sub]
  constructor
  · refine (sub_le_self _ he.le).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left e.1 (r.v i).weight_pos.le))
    rw [← mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, weight_rate]
    exact le_of_eq (by ring)
  · refine le_trans (mul_le_mul_of_nonneg_left e.2 (r.v i).weight_pos.le) ?_
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) hi
    rw [← mul_sub, ← mul_assoc, ← mul_assoc, weight_rate]
    ring

variable (ha : a ≤ 0) (hb : 0 ≤ b)
include ha hb

private theorem band_lim [Excess R] (Y : A.Cut) :
    Tendsto (fun i => r.band A F θ a b i Y - r.band A F θ a a i Y) atTop
      (𝓝 (θ * (F.pair (.ind Y) - a * rk Y))) := by
  rw [pair_layer h ha hb, add_sub_cancel_left, ← intervalIntegral.integral_const_mul]
  refine layer_lim _ ?_ (fun i t => r.band A F θ a t i Y) (ha.trans hb)
    (fun _ _ hs hst _ _ he => r.band_est A h hp Y hs hst he)
  exact fun _ _ k => mul_le_mul_of_nonneg_left
    (rk_mono (inf_le_inf le_rfl (F.ge_antitone k))) hp.le

def error (F : Score A.Cut) (θ a b : ℝ) (i : ℕ) (Y : A.Cut) : ℝ :=
  (r.band A F θ a b i Y - r.band A F θ a a i Y) - θ * (F.pair (.ind Y) - a * rk Y)

theorem error_lim [Excess R] (Y : A.Cut) :
    Tendsto (fun i => r.error A F θ a b i Y) atTop (𝓝 0) := by
  simpa only [error, sub_self] using
    (r.band_lim A h hp ha hb Y).sub_const (θ * (F.pair (.ind Y) - a * rk Y))

omit ha hb in
private theorem band_self (i : ℕ) (Y : A.Cut) :
    r.band A F θ a a i Y = (r.v i).weight * (A.rank * (r.rate θ i * a)) := by
  have l := ((r.sends A h.bounded θ i).bounds (h.scale (r.rate_pos hp i).le)).1
  rw [band, Prism.strip_le_case _ le_rfl, inf_eq_left.mpr l, rk_shift, Lat.rank_zero,
    Lat.mass, zero_add]

private theorem band_gap (X Y : A.Cut) (i : ℕ) :
    (r.band A F θ a b i X - r.band A F θ a a i X) -
    (r.band A F θ a b i Y - r.band A F θ a a i Y) ≤ θ * (b-a) * gap X Y := by
  rw [band_self _ _ h hp, band_self _ _ h hp, sub_sub_sub_cancel_right, band, band, ← mul_sub]
  have k := mul_le_mul_of_nonneg_left (ha.trans hb) (r.rate_pos hp i).le
  apply (mul_le_mul_of_nonneg_left (layer_gap _ k _ _ _) (r.v i).weight_pos.le).trans
  rw [← mul_sub, ← mul_assoc, ← mul_assoc, weight_rate]

theorem error_lip [Excess R] (i : ℕ) (X Y : A.Cut) :
    r.error A F θ a b i X - r.error A F θ a b i Y ≤ θ * (b-a) * rdist X Y := by
  rw [error, error, rdist, mul_add, sub_sub_sub_comm, sub_eq_add_neg _ (_ - _), neg_sub]
  exact add_le_add (r.band_gap A h hp ha hb X Y i)
    (le_of_tendsto' ((r.band_lim A h hp ha hb Y).sub (r.band_lim A h hp ha hb X))
      (r.band_gap A h hp ha hb Y X))

theorem d_light (i : ℕ) (Y : A.Cut) :
    (r.light A F θ i).form.d Y =
      A.d Y + ↑(θ * F.pair (.ind Y) + r.error A F θ a b i Y) := by
  have kp := (r.rate_pos hp i).le
  have k := mul_le_mul_of_nonneg_left (ha.trans hb) kp
  have ⟨l,u⟩ := (r.sends A h.bounded θ i).bounds (h.scale kp)
  rw [← Lat.scalarLat_eq] at l u
  rw [(r.spec i).d_lat k A Y _ l u, error, band_self _ _ h hp, band,
    (r.spec i).strip_prism A k]
  congr 2
  rw [show R.rank Y.obj = rk Y by rfl]
  linear_combination a * rk Y * r.weight_rate θ i

end Road
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTrick
