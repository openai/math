module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Listen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Point
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Basic

/-!
# The point prior from local disk growth
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set Filter BSD.Sonar
open Complex (I)

/-- Disk mass at radius r ≥ 1 bounded by B r² implies third moment budget 16 B.

Here `r` is distance to a fixed center (or any nonnegative quantity). -/
theorem third_moment {r w : ℂ → ℝ}
    (hr : ∀ z, 0 ≤ r z) (hw : ∀ z, 0 ≤ w z)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (u : ℝ), 1 ≤ u → ∀ S : Finset ℂ, (∀ z ∈ S, r z ≤ u) →
      ∑ z ∈ S, w z ≤ B*u^2)
    (S : Finset ℂ) :
    ∑ z ∈ S, w z / (1+r z)^3 ≤ 16*B := by
  classical
  have aux (n : ℕ) (s : Finset ℂ) (hs : ∀ z ∈ s, r z ≤ 2^n) :
      ∑ z ∈ s, w z / (1+r z)^3 ≤ 16*B - 8*B/2^n := by
    induction n generalizing s with
    | zero =>
      simp only [pow_zero, div_one] at *
      refine le_trans (Finset.sum_le_sum (g := w) fun z _ =>
        div_le_self (hw z) (one_le_pow₀ (by linarith [hr z]))) ?_
      linarith [h _ le_rfl s hs]
    | succ n ih =>
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun z => r z ≤ 2^n)]
      have outer : ∑ z ∈ s with ¬r z ≤ 2^n, w z / (1+r z)^3 ≤ 4*B/2^n := by
        calc
          _ ≤ ∑ z ∈ s with ¬r z ≤ 2^n, w z / ((2:ℝ)^n)^3 := by
            apply Finset.sum_le_sum
            intro z hz
            refine div_le_div_of_nonneg_left (hw z) (by positivity)
              (pow_le_pow_left₀ (by positivity) ?_ _)
            linarith [(Finset.mem_filter.mp hz).2]
          _ ≤ B*((2:ℝ)^(n+1))^2 / (2^n)^3 := by
            rw [← Finset.sum_div]
            exact div_le_div_of_nonneg_right (h _ (one_le_pow₀ (by norm_num)) _
              (fun z hz => hs z (Finset.mem_filter.mp hz).1)) (by positivity)
          _ = _ := by rw [pow_succ]; field_simp; ring
      exact (add_le_add (ih _ (fun z hz => (Finset.mem_filter.mp hz).2)) outer).trans
        (by rw [pow_succ]; apply le_of_eq; ring)
  obtain ⟨u,hu⟩ := ((S.finite_toSet).image r).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt u (by norm_num : (1:ℝ) < 2)
  exact (aux n S (fun z hz => (hu (mem_image_of_mem _ (show z ∈ (S : Set ℂ) from hz))).trans hn.le)).trans
    (sub_le_self _ (by positivity))

/-- The point estimate, uniform in a neighborhood for deducing segment estimates. -/
theorem near_estimate {T : Target} (air : Air T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ y : ℝ, |y| ≤ 5*R → ∀ S : Finset ℂ,
      ∑ z ∈ S, |T.m z| / (1 + ‖z-I*y‖)^3 ≤ exp ((1+ε)*log (log R)) / 1000 := by
  obtain ⟨d,C,c,loud⟩ := air.loud
  have cp : 0 < C := by linarith
  have L := tendsto_log_atTop.comp tendsto_log_atTop
  have absorb := (isLittleO_pow_exp_pos_mul_atTop (d*2) he).const_mul_left
    (50000*C*(C*2^d)^2)
  filter_upwards [eventually_ge_atTop (10:ℝ), L.eventually (eventually_ge_atTop 4),
    L.eventually (absorb.bound (by norm_num : (0:ℝ) < 1))] with R r hx ha
  let x := log (log R)
  change 4 ≤ x at hx
  have l : 0 < log R := log_pos (by linarith)
  have xp : 0 < x := by linarith
  have ex : exp x = log R := exp_log l
  simp only [Function.comp_apply, norm_eq_abs, abs_exp, one_mul] at ha
  let c₀ := C*(2*x)^d
  have one : 1 ≤ c₀ := one_le_mul_of_one_le_of_one_le c (one_le_pow₀ (by linarith))
  let B := C * c₀^2 * (3 * log R)
  have lim : 16*B ≤ exp ((1+ε)*x) / 1000 := by
    rw [add_mul, one_mul, exp_add, ex, le_div_iff₀ (by norm_num : (0:ℝ)<1000)]
    have a : 50000*C*c₀^2 ≤ exp (ε*x) := by
      refine le_trans ?_ ((le_abs_self _).trans ha)
      change _ ≤ 50000*C*(C*2^d)^2*x^(d*2)
      dsimp [c₀]; rw [mul_pow (2:ℝ), pow_mul]; ring_nf; exact le_rfl
    dsimp [B]
    nlinarith [mul_nonneg (sub_nonneg.mpr a) l.le,
      show 0 < C*c₀^2*log R from by positivity]
  have ll : 4 ≤ log R := by linarith [add_one_le_exp x]
  intro y hy S
  refine le_trans (third_moment (fun _ => norm_nonneg _) (fun _ => abs_nonneg _)
    (B := B) (by dsimp [B]; positivity) ?_ S) lim
  have ylog := log_nonneg (show 1 ≤ 2+|y| by linarith [abs_nonneg y])
  have yy : log (2+|y|) ≤ 2 * log R := by
    simpa [log_pow] using log_le_log (show 0 < 2+|y| by positivity)
      (show 2+|y| ≤ R^2 by nlinarith)
  have fee : C * (1 + log (2 + log (2+|y|))) ^ d ≤ c₀ := by
    have po := log_nonneg (show 1 ≤ 2 + log (2+|y|) by linarith)
    unfold c₀
    gcongr
    have a := log_le_log (show 0 < 2 + log (2+|y|) by linarith)
      (show _ ≤ 3*log R by linarith)
    rw [log_mul (by norm_num) l.ne'] at a
    change _ ≤ log 3 + x at a
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

  intro u u1 s hs
  have v := loud y (c₀*u) (fee.trans (le_mul_of_one_le_right (by linarith) u1))
  refine le_trans (sum_abs_le_mass ?_ (air.finite _ (isCompact_closedBall _ _))) (v.trans ?_)
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hs z hz).trans (le_mul_of_one_le_left (by linarith) one)
  · have p : 1 ≤ c₀*u := one_le_mul_of_one_le_of_one_le one u1
    calc
      _ ≤ C * (c₀*u) * (c₀*u * (3*log R)) := by
        gcongr
        nlinarith
      _ = _ := by dsimp [B]; ring

theorem mass_of_bound {f : ℂ → ℝ} {B : ℝ}
    (h0 : ∀ z, 0 ≤ f z)
    (h : ∀ s : Finset ℂ, ∑ z ∈ s, f z ≤ B) :
    ∃ m ≤ B, HasSum f m :=
  let a := summable_of_sum_le h0 h
  ⟨_, a.tsum_le_of_sum_le h, a.hasSum⟩

theorem prior_rate {T : Target} (air : Air T) {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℝ, ∀ y : ℝ, H ≤ |y| →
      Prior T.m 3 y ((1+ε) * log (log (3 + |y|))) := by
  obtain ⟨H,h⟩ := eventually_atTop.mp (near_estimate air he)
  refine ⟨H, fun y hy => ?_⟩
  have hu := h (3 + |y|) (by linarith) y (by linarith [abs_nonneg y])
  unfold Prior
  refine mass_of_bound (fun z => by positivity) ?_
  exact fun s => (hu s).trans (div_le_self (exp_pos _).le (by norm_num))

/-! ## Segment prior -/

private theorem cover_grid {R : ℝ} (h : 1 ≤ R) (z : ℂ) :
    ∃ n ∈ Finset.range (⌊2*R⌋₊ + 1),
      ‖z-I*((2*R+n:ℝ):ℂ)‖ ≤ rangeDist (3*R) R z + 2 := by
  let f (x : ℝ) : ℂ := I*x
  have ne : (f '' window (3*R) R).Nonempty := ⟨_, 3*R,
    show |3*R-3*R| ≤ R by rw [sub_self, abs_zero]; linarith, rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,d⟩ := (Metric.infDist_lt_iff ne).mp
    (show Metric.infDist z _ < rangeDist (3*R) R z + 1 from lt_add_of_pos_right _ zero_lt_one)
  change |y - 3*R| ≤ R at hy
  obtain ⟨yl,yr⟩ := abs_le.mp hy
  let n := ⌊y-2*R⌋₊
  have l : (n : ℝ) ≤ y-2*R := Nat.floor_le (by linarith)
  have r : y-2*R < n+1 := Nat.lt_floor_add_one _
  refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by linarith))), ?_⟩
  calc
    _ ≤ dist z (f y) + dist (f y) (f (2*R+n)) := by
      rw [← dist_eq_norm]
      exact dist_triangle ..
    _ ≤ _ := by
      have dd : dist (f y) (f (2*R+n)) ≤ 1 := by
        dsimp only [f]
        rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
          Complex.norm_real, norm_eq_abs]
        apply abs_le.mpr
        constructor <;> linarith
      linarith

private theorem near_segment {T : Target} (t : Air T) :
    ∀ᶠ R : ℝ in atTop, ∀ S : Finset ℂ,
      ∑ z ∈ S, |T.m z| / (1 + rangeDist (3*R) R z)^3 ≤ R * exp (2*log (log R)) / 2 := by
  filter_upwards [near_estimate t zero_lt_one, eventually_ge_atTop (1:ℝ)] with R a r
  let G := Finset.range (⌊2*R⌋₊ + 1)
  let f (n : ℕ) (z : ℂ) := |T.m z| / (1+‖z-I*((2*R+n:ℝ):ℂ)‖)^3
  have N := Nat.floor_le (by linarith : 0 ≤ 2*R)
  intro S
  let E := exp (2*log (log R))
  have b n (hn : n ∈ G) : ∑ z ∈ S, f n z ≤ E/1000 := by
    have : (n:ℝ) ≤ 2*R :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).trans N
    rw [show E = exp ((1+1)*log (log R)) by norm_num [E]]
    exact a (2*R+n) (abs_le.mpr (by constructor <;> linarith)) S
  have pos z : 0 ≤ rangeDist (3*R) R z := Metric.infDist_nonneg
  calc
    _ ≤ ∑ z ∈ S, ∑ n ∈ G, 27 * f n z := by
      apply Finset.sum_le_sum
      intro z _
      obtain ⟨n, hn, d⟩ := cover_grid r z
      refine le_trans ?_ (Finset.single_le_sum (f := fun n => 27*f n z)
        (fun _ _ => by dsimp [f]; positivity) hn)
      have ph := pos z
      dsimp only [f]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ |T.m z| * (3 * (1+rangeDist (3*R) R z))^3 := by gcongr; linarith
        _ = _ := by ring
    _ ≤ ∑ _n ∈ G, 27 * (E/1000) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (b n hn) (by norm_num)
    _ ≤ _ := by
      change _ ≤ R * E / 2
      simp only [Finset.sum_const, nsmul_eq_mul, G, Finset.card_range, Nat.cast_add, Nat.cast_one]
      have ep : 0 < E := exp_pos _
      nlinarith

theorem segment_rate (air : ∀ T, Air T) : SegmentLaw := by
  intro T U
  filter_upwards [near_segment (air T), near_segment (air U)] with R t u
  unfold SegmentPrior
  have pos z : 0 ≤ rangeDist (3*R) R z := Metric.infDist_nonneg
  refine mass_of_bound (fun z => by have := pos z; positivity) (fun s => ?_)
  refine le_trans ?_ ((add_le_add (t s) (u s)).trans (by linarith))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have := pos z
  rw [← add_div]
  exact div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
