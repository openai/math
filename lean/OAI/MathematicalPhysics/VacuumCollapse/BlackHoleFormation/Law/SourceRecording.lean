module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn

/-!
# Actual performance vs score

Price and angular estimates for long beats, and a readout
in terms of a disk drive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Graph
open scoped Topology ContDiff Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

/-!
## Repeating the score

Timeline arithmetic, periodicity and convergence of steps at a fixed
phase.
-/

namespace Score

variable {s : Score} {c : Core}

@[simp] lemma beat_zero (s : Score) : s.beat 0 = 0 := by simp [beat]

lemma beat_add (s : Score) (j i : ℕ) : s.beat (j+i) = s.beat j + s.beat i := by
  simp only [beat, Nat.cast_add, add_mul, neg_add]

lemma beat_stride (s : Score) : s.beat s.k = -s.duration := rfl

lemma Valid.nonpos (h : s.Valid) (j : ℕ) : s.beat j ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg j) h.dt.le)

lemma Match.beat_seam (h : s.Match c) (n : ℕ) : s.beat (n*s.k) = seam c n := by
  rw [beat, seam, Nat.cast_mul, mul_assoc, h.time]; rfl

lemma Valid.period (h : s.Valid) : s.limit.Window s.duration s.limit where
  conformal p := by
    rw [h.metric]
    refine ⟨(Real.exp (2*s.ρ*s.duration))⁻¹, inv_pos.mpr (Real.exp_pos _), ?_⟩
    rw [inv_smul_smul₀ (Real.exp_ne_zero _)]
  radius := h.radius

lemma translation (s : Score) (c : Core) (b : ℝ) (n : ℕ) :
    (Ticker.ofCore c).Window (seam c n) (s.window c b n) where
  conformal p := by
    rw [add_comm p]
    exact ⟨_, inv_pos.mpr (pow_pos (mul_pos (Real.exp_pos _) (unit_pos _ _ _)) _), rfl⟩
  radius q := by
    simp only [Ticker.ofCore, window, rWin]
    rw [add_comm, Prod.mk_add_mk, zero_add]

lemma Match.readings [SpeedAPI] (h : s.Match c) (t u : ℝ) {x : V 3} (hx : x ≠ 0) :
    TendsCAt 3 atTop
      (fun n z => (Ticker.ofCore c).ticket (seam c n+z.1,seam c n+z.2.1,z.2.2))
      s.limit.ticket (t,u,x) := by
  obtain ⟨b, hb⟩ := h.deep
  have e (n : ℕ) (z : ℝ × ℝ × V 3) := (translation s c b n).ticket z.1 z.2.1 z.2.2
  simp only [← e, Prod.mk.eta]
  exact hb.toRegularLimit.ticket t u hx

lemma Match.regular (h : s.Match c) : s.limit.Regular :=
  h.deep.choose_spec.toRegular

lemma Valid.beta (h : s.Valid) : 0 < s.tune.β := by
  by_contra! hn
  have he := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) hn)
    (zero_le_one.trans h.valid.wide)
  exact (lt_of_lt_of_le (lt_trans (by norm_num) h.large) h.valid.scale).not_ge he

lemma Valid.limits (h : s.Valid) : Icc (0.9 * s.A) (1.1 * s.A) ⊆ Icc 1 (4*s.ρ*s.dt) := by
  have hj : (1 : ℝ) ≤ s.tune.j := Nat.one_le_cast.mpr h.valid.large
  have he : s.tune.χ ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (show (1 : ℝ) ≤ 200 * s.tune.j by linarith only [hj]) |>.trans (by norm_num)
  refine Icc_subset_Icc (by linarith only [h.large]) ?_
  rw [Motif.A, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [he,h.rate.1]) h.dt.le

end Score

/-!
## Uniform Lipschitz controls

From translated-window convergence for late steps; compactness for the
finite remainder.
-/

open scoped NNReal

section Compact

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}

lemma compact_lip {f : E → F} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) : ∃ C, LipschitzOnWith C f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro x hx
  obtain ⟨C,U,hU,hL⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩

/-- Fill in finitely many early indices. -/
lemma fill_uniform {R : Type} [LinearOrder R] {P : ℕ → R → Prop}
    (hm : ∀ n, Monotone (P n)) (h : ∀ n, ∃ c, P n c) (he : ∃ c, ∀ᶠ n in atTop, P n c) :
    ∃ c, ∀ n, P n c := by
  obtain ⟨c,hc⟩ := he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  have he' : ∀ k, ∃ d ≥ c, ∀ n < k, P n d := by
    intro k
    induction k with
    | zero => exact ⟨c, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨d,hcd,hd⟩ := ih
      obtain ⟨e,he⟩ := h k
      refine ⟨max d e,hcd.trans (le_max_left ..), fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | rfl
      · exact hm n (le_max_left ..) (hd n hn)
      · exact hm _ (le_max_right ..) he
  obtain ⟨d,hcd,hd⟩ := he' N
  exact ⟨d, fun n => (lt_or_ge n N).elim (hd n) (fun hn => hm n hcd (hN n hn))⟩

private lemma uniform_lip {f g : ℕ → E → F} {g₀ : E → F}
    (hK : IsCompact K) (h : TendsCOn 1 atTop g g₀ K)
    (hfg : ∀ n, EqOn (f n) (g n) K)
    (hf : ∀ n, ∀ x ∈ K, ContDiffAt ℝ 1 (f n) x) :
    ∃ C, ∀ n, LipschitzOnWith C (f n) K := by
  apply fill_uniform (fun _ _ _ hab ha => ha.weaken hab) (fun n => compact_lip hK (hf n))
  obtain ⟨C,hC⟩ := compact_lip hK fun x hx => (h x hx).contDiffAt
  refine ⟨1+C, ?_⟩
  filter_upwards [h.eventually_lipschitzOnWith_sub hK le_rfl zero_lt_one] with n hn x hx y hy
  rw [hfg n hx, hfg n hy]
  simpa only [Pi.sub_apply, sub_add_cancel] using hn.add hC hx hy

end Compact

lemma sphere_ne {n : ℕ} {x : V n} (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (hx.symm ▸ zero_lt_one)

namespace Score.Plays

variable [SpeedAPI] {s : Score} {c : Core} (h : s.Plays c)
include h

private def slab (c : Core) : Set (ℝ × ℝ × V 3) :=
  Icc (-c.T) 0 ×ˢ Icc (-c.T) 0 ×ˢ {x | rad x = 1}

private def data (c : Core) (n : ℕ) (z : ℝ × ℝ × V 3) :=
  (traceAngle c (seam c n + z.1) (seam c n + z.2.1) z.2.2,
   price c (seam c n + z.1) (seam c n + z.2.1) z.2.2)

private lemma slabs : ∃ C, ∀ n, LipschitzOnWith C (data c n) (slab c) := by
  refine uniform_lip (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_rad_eq _)))
    (fun z hz => (h.readings _ _ (sphere_ne hz.2.2)).of_le (by decide)) ?_ ?_
  · intro n z hz
    have ht := add_nonpos (h.market.seam_nonpos n) hz.1.2
    have hu := add_nonpos (h.market.seam_nonpos n) hz.2.1.2
    exact Prod.ext (h.market.go ht hu hz.2.2).symm (h.market.fee ht hu hz.2.2).symm
  · intro n z hz
    have ht := add_nonpos (h.market.seam_nonpos n) hz.1.2
    have hu := add_nonpos (h.market.seam_nonpos n) hz.2.1.2
    exact (((h.market.trace_cd ht hu hz.2.2).of_le (by decide)).prodMk
      (h.market.price_cd ht hu hz.2.2)).comp z
        ((contDiffAt_const.add contDiffAt_fst).prodMk
          ((contDiffAt_const.add contDiffAt_snd.fst).prodMk contDiffAt_snd.snd))

lemma uniform : ∃ C > 0, ∀ n, ∀ t ∈ Icc (seam c (n+1)) (seam c n),
    ∀ x y, rad x = 1 → rad y = 1 →
    dist (traceAngle c (seam c n) t x) (traceAngle c (seam c n) t y) ≤ C * dist x y ∧
    |price c (seam c n) t x - price c (seam c n) t y| ≤ C * dist x y := by
  obtain ⟨C,hC⟩ := h.slabs
  refine ⟨↑(C+1), by positivity, ?_⟩
  intro n t ht x y hx hy
  have mem (x : V 3) (hx : rad x = 1) : (0,t-seam c n,x) ∈ slab c := by
    refine ⟨⟨neg_nonpos.mpr h.market.pos.le, le_rfl⟩,
      ⟨?_, sub_nonpos.mpr ht.2⟩, hx⟩
    rw [le_sub_iff_add_le, add_comm, ← sub_eq_add_neg, ← seam_succ]
    exact ht.1
  have b := ((hC n).weaken (le_add_of_nonneg_right zero_le_one)).dist_le_mul
    _ (mem x hx) _ (mem y hy)
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq] at b
  simpa [data, Real.dist_eq] using b

end Score.Plays

/-!
## Bunching the beats

Composing short-step estimates yields the price separation for
transmission and a stringent angular Lipschitz bound even in the
station limit.
-/

namespace Score.Plays

variable [SpeedAPI] {s : Score} {c : Core} (h : s.Plays c)
include h

private lemma chain (i m : ℕ) {x y : V 3} (hx : rad x = 1) (hy : rad y = 1) :
    price c (s.beat i) (s.beat (i+m)) x ∈ Icc (m : ℝ) (m * (4*s.ρ*s.dt)) ∧
    dist (traceAngle c (s.beat i) (s.beat (i+m)) x)
      (traceAngle c (s.beat i) (s.beat (i+m)) y) ≤
      Real.exp (price c (s.beat i) (s.beat (i+m)) x / 10) * dist x y := by
  induction m with
  | zero =>
    simp [h.market.trace_self (h.nonpos i) hx, h.market.trace_self (h.nonpos i) hy]
  | succ m ih =>
    obtain ⟨δ,-,ha⟩ := h.cadence
    have hi := h.nonpos i
    have hm := h.nonpos (i+m)
    have hs := h.nonpos (i+m+1)
    have hz := h.market.rad_trace hi hm hx
    have hw := h.market.rad_trace hi hm hy
    have hp := (ha (i+m)).fee hz
    have hl := (ha (i+m)).lip hz hw
    rw [h.market.fee hm hs hz] at hp hl
    rw [h.market.go hm hs hz, h.market.go hm hs hw,
      h.market.trace_comp hi hm _ hx, h.market.trace_comp hi hm _ hy] at hl
    rw [← Nat.add_assoc, h.market.price_add hi hm hs hx, Nat.cast_succ]
    refine ⟨?_, hl.trans ?_⟩
    · rw [add_mul, one_mul]
      exact ⟨add_le_add ih.1.1 (h.limits hp).1, add_le_add ih.1.2 (h.limits hp).2⟩
    rw [add_div, Real.exp_add, mul_comm (Real.exp _) (Real.exp _), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le

lemma stride (n : ℕ) {x y : V 3} (hx : rad x = 1) (hy : rad y = 1) :
    price c (seam c n) (seam c (n+1)) x ∈ Icc 1 (4*s.ρ*c.T) ∧
    dist (traceAngle c (seam c n) (seam c (n+1)) x)
        (traceAngle c (seam c n) (seam c (n+1)) y) ≤
      Real.exp (price c (seam c n) (seam c (n+1)) x / 10) * dist x y := by
  rw [← h.beat_seam, ← h.beat_seam, Nat.add_mul, one_mul]
  have ht : 4*s.ρ*c.T = s.k * (4*s.ρ*s.dt) := by rw [h.time,duration]; ring
  rw [ht]
  exact (h.chain _ _ hx hy).imp_left fun hp =>
    Icc_subset_Icc_left (Nat.one_le_cast.mpr h.k) hp

lemma premium {z : V 3} (hz : rad z = 1) : Premium c z := by
  obtain ⟨C,hC,hL⟩ := h.uniform
  refine ⟨hz, 1/3, by norm_num, max C (4*s.ρ*c.T), hC.trans_le (le_max_left ..),
    1, zero_lt_one, .of_forall fun n => ?_⟩
  have ha := h.market.rad_trace le_rfl (h.market.seam_nonpos n) hz
  have hp := (h.stride n ha ha).1
  refine ⟨⟨(by norm_num : (3:ℝ)*(1/3) ≤ 1).trans hp.1,
    hp.2.trans (le_max_right ..)⟩, fun x hx _ => ⟨?_, ?_⟩⟩
  · rw [dist_comm, dist_comm x]
    refine (h.stride n ha hx).2.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) dist_nonneg)
    linarith only [hp.1]
  · exact (hL n _ (left_mem_Icc.mpr (h.market.seam_lt n).le) _ _ hx ha).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)

private lemma step_limit {x : V 3} (hx : rad x = 1) :
    Tendsto (fun n => traceAngle c (seam c n) (seam c (n+1)) x)
      atTop (𝓝 (s.limit.go 0 (-c.T) x)) := by
  refine ((h.readings 0 (-c.T) (sphere_ne hx)).tendsto_apply tendsto_const_nhds).fst_nhds.congr
    (fun n => ?_)
  simp only [Ticker.ticket, add_zero, ← sub_eq_add_neg, ← seam_succ]
  exact h.market.go (h.market.seam_nonpos _) (h.market.seam_nonpos _) hx

lemma bunching {x y : V 3} (hx : rad x = 1) (hy : rad y = 1) :
    dist (s.limit.go 0 (-c.T) x) (s.limit.go 0 (-c.T) y) ≤
      Real.exp (s.ρ * c.T / 2) * dist x y := by
  apply le_of_tendsto ((h.step_limit hx).dist (h.step_limit hy))
  refine .of_forall fun n => (h.stride n hx hy).2.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ?_) dist_nonneg)
  obtain ⟨ha,hb⟩ := (h.stride n hx hy).1
  linarith only [ha,hb]

lemma lag (m n : ℕ) {x : V 3} (hx : rad x = 1) :
    |bill c x (n+m) - bill c x n| ≤ m * (4*s.ρ*c.T) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
    refine (abs_sub_le _ (bill c x (n+m)) _).trans ?_
    rw [h.market.bill_succ hx, add_comm]
    have ha := h.market.rad_trace le_rfl (h.market.seam_nonpos (n+m)) hx
    exact add_le_add ih ((abs_of_nonneg (zero_le_one.trans (h.stride _ ha ha).1.1)).trans_le
      (h.stride _ ha ha).1.2)

end Score.Plays

/-!
## Eventual entry into the polar disk

At most one label remains south forever, by inverse contraction;
all others rise in latitude up to the disk, then stay. This is
an actual-performance statement (uses control from calibration
even for the earliest turns).
-/

namespace Score

/-- Angle at beat `j`, starting from a label at the fold. -/
@[expose] def pitch (s : Score) (c : Core) (j : ℕ) (x : V 3) : V 3 :=
  traceAngle c 0 (s.beat j) x

@[expose] def stuck (s : Score) (c : Core) : Set (V 3) :=
  {x | rad x = 1 ∧ ∀ j, s.pitch c j x 2 ≤ s.b}

namespace Plays

variable {s : Score} {c : Core} (h : s.Plays c) {x : V 3}
include h

lemma pitch_zero (hx : rad x = 1) : s.pitch c 0 x = x := by
  rw [pitch, beat_zero, h.market.trace_self le_rfl hx]

lemma rad_pitch (j : ℕ) (hx : rad x = 1) : rad (s.pitch c j x) = 1 :=
  h.market.rad_trace le_rfl (h.nonpos j) hx

variable [SpeedAPI]

lemma carry (i j : ℕ) (hx : rad x = 1) :
    (Ticker.ofCore c).go (s.beat i) (s.beat j) (s.pitch c i x) = s.pitch c j x := by
  rw [h.market.go (h.nonpos i) (h.nonpos j) (h.rad_pitch i hx)]
  exact h.market.trace_comp le_rfl (h.nonpos i) _ hx

lemma unique_stuck : (s.stuck c).Subsingleton := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
  let d j := dist (s.pitch c j x) (s.pitch c j y)
  have hb : BddAbove (range d) := by
    refine ⟨1+1, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact (dist_le_norm_add_norm ..).trans (add_le_add
      ((norm_le_rad _).trans (h.rad_pitch j hx).le)
      ((norm_le_rad _).trans (h.rad_pitch j hy).le))
  have hh : ⨆ j, d j ≤ (⨆ j, d j) / 2 := by
    obtain ⟨_,_,ha⟩ := h.cadence
    apply ciSup_le
    intro j
    have hs := (ha j).repels (h.rad_pitch (j+1) hx) (h.rad_pitch (j+1) hy) (hx' _) (hy' _)
    rw [h.carry _ _ hx, h.carry _ _ hy] at hs
    exact hs.trans (div_le_div_of_nonneg_right (le_ciSup hb (j+1)) (by norm_num))
  have hz : d 0 ≤ 0 := by linarith only [hh, le_ciSup hb 0]
  simpa [d, h.pitch_zero hx, h.pitch_zero hy] using hz

private lemma rising (hx : rad x = 1) :
    ∃ δ > 0, ∀ j, s.b ≤ s.pitch c j x 2 →
      min (s.pitch c j x 2) (high s.d) + δ ≤ s.pitch c (j+1) x 2 := by
  obtain ⟨δ,hδ,ha⟩ := h.cadence
  refine ⟨δ,hδ,fun j hj => ?_⟩
  rw [← h.carry j (j+1) hx]
  exact (ha j).rises (h.rad_pitch j hx) hj

lemma stays (hx : rad x = 1) {j : ℕ} (hj : high s.d ≤ s.pitch c j x 2) :
    high s.d < s.pitch c (j+1) x 2 := by
  obtain ⟨δ,hδ,hr⟩ := h.rising hx
  have hb : s.b < high s.d := lt_trans (h.b.2.trans (by norm_num)) (Disk.high_pos h.d)
  have hs := hr j (hb.le.trans hj)
  rw [min_eq_right hj] at hs
  exact (lt_add_of_pos_right _ hδ).trans_le hs

lemma enters (hx : rad x = 1) (hgood : x ∉ s.stuck c) :
    ∃ j, high s.d < s.pitch c j x 2 := by
  have hstart : ¬ ∀ j, s.pitch c j x 2 ≤ s.b := fun hall => hgood ⟨hx,hall⟩
  obtain ⟨j,hj⟩ := not_forall.mp hstart
  by_contra! hlow
  obtain ⟨δ,hδ,hr⟩ := h.rising hx
  obtain ⟨n,hn⟩ := exists_nat_gt ((high s.d - s.b) / δ)
  rw [div_lt_iff₀ hδ] at hn
  have grow (k : ℕ) : s.b + k*δ ≤ s.pitch c (j+k) x 2 := by
    induction k with
    | zero => simpa using (lt_of_not_ge hj).le
    | succ k ih =>
      have hh := hr (j+k) ((le_add_of_nonneg_right (by positivity)).trans ih)
      rw [min_eq_left (hlow _)] at hh
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (add_le_add_left ih _).trans hh
  exact (not_le_of_gt hn) (le_sub_iff_add_le'.mpr ((grow n).trans (hlow _)))

end Plays
end Score

/-!
## Following the limiting drive

Set up a common periodic pattern in target coordinates, and show
that actual performances follow it, in the precise sense needed for
the statistical theorem.

* The near-target margin comes from shallow calibration.
* Summable errors against the period come from deep-window
  convergence — they can include an arbitrarily long, arbitrarily
  bad, but finite transient.
-/

open Stat

namespace Score

private lemma summable_witness {k : ℕ} (hk : 0 < k) {P : ℕ → ℝ → Prop}
    (h : ∀ j, ∃ r, P j r)
    (hs : ∀ i, ∃ e, Summable e ∧ ∀ᶠ n in atTop, P (n*k+i) (e n)) :
    ∃ e, Summable e ∧ ∀ j, P j (e j) := by
  classical
  have : ∀ i : Fin k, ∃ e, Summable e ∧ ∀ n, P (n*k+i) (e n) := by
    intro i
    obtain ⟨e,he,he'⟩ := hs i
    obtain ⟨N,hN⟩ := eventually_atTop.mp he'
    refine ⟨fun n => if N ≤ n then e n else (h (n*k+i)).choose, he.congr_cofinite ?_,
      fun n => ?_⟩
    · rw [Nat.cofinite_eq_atTop]
      exact (eventually_ge_atTop N).mono (fun n hn => (ite_eq_left hn).symm)
    · beta_reduce
      split
      · exact hN n ‹_›
      · exact (h _).choose_spec
  choose f hf hf' using this
  have hsum : Summable (Function.uncurry f) := by
    apply summable_norm_iff.mp
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun i => (hf i).norm, (hasSum_fintype _).summable⟩
  have : NeZero k := ⟨hk.ne'⟩
  let E := (Nat.divModEquiv k).trans (Equiv.prodComm _ _)
  refine ⟨_, hsum.comp_injective E.injective, ?_⟩
  intro j
  obtain ⟨⟨i,n⟩,rfl⟩ := E.symm.surjective j
  rw [Function.comp_apply, E.apply_symm_apply]
  exact hf' i n

/-- Model disk drive, shared across performances. -/
abbrev model (s : Score) : Drive (V 2) := s.drive s.limit

/-- Actual disk drive. -/
abbrev actual (s : Score) (c : Core) : Drive (V 2) := s.drive (Ticker.ofCore c)

variable {s : Score} {c : Core}

lemma Valid.periodic (h : s.Valid) : Function.Periodic s.model s.k := by
  intro i
  rw [add_comm]
  unfold model drive
  rw [h.period.polar, Nat.add_assoc, beat_add, beat_add s s.k, beat_stride,
    add_neg_cancel_left, add_neg_cancel_left]

lemma Valid.repeat (h : s.Valid) (n i : ℕ) : s.model (n*s.k+i) = s.model i := by
  rw [add_comm]
  exact h.periodic.nsmul n i

lemma Match.phase (h : s.Match c) (b : ℝ) (n i : ℕ) :
    s.actual c (n*s.k+i) = s.drive (s.window c b n) i := by
  unfold actual drive
  rw [(translation ..).polar, Nat.add_assoc, beat_add, beat_add s (n*s.k), h.beat_seam]

namespace Plays

variable [SpeedAPI] (h : s.Plays c)
include h

lemma actual_reg (i : ℕ) : (s.actual c i).Regular 1 0 :=
  Polar.regular h.d (by decide) (by decide) fun _ => h.market.ticket_cd (h.nonpos _) (h.nonpos _)

lemma model_reg (i : ℕ) : (s.model i).Regular 2 1 :=
  Polar.regular h.d (by decide) (by decide) fun y hy =>
    ((h.readings _ _ hy).contDiffAt.of_le (by decide : (2:ℕ∞ω) ≤ 3)).comp y
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

private lemma model_reg' (i : ℕ) : (s.model i).Regular 1 0 :=
  ⟨fun _ hx => ((h.model_reg i).smooth _ hx).of_le (by decide),
    fun _ hx => ((h.model_reg i).cost _ hx).of_le (by decide)⟩

lemma errors : ∃ e, Summable e ∧ ∀ j, (s.actual c j).Near (s.model j) (e j) 0 := by
  apply summable_witness h.k (fun j => Compare.bounded (h.actual_reg j) (h.model_reg' j))
  obtain ⟨b,hb⟩ := h.deep
  obtain ⟨r,hr,hf⟩ := hb.ticket
  intro i
  have hw n : (s.drive (s.window c b n) i).Regular 1 0 := by
    rw [← h.phase]
    exact h.actual_reg _
  refine ⟨boost (-r), summable_boost (neg_neg_of_pos hr), ?_⟩
  filter_upwards [Polar.fast h.d (hf _ _) (h.model_reg' i) hw] with n hn
  have e : boost (-r) n = 1 / boost r n := by rw [boost, boost, neg_mul, Real.exp_neg, one_div]
  rw [h.phase b, h.repeat, e]
  exact hn

lemma suitable : s.target.Suitable (s.actual c) := by
  obtain ⟨δ,hδ,hδ'⟩ := h.cadence
  refine ⟨h.actual_reg, fun i => ?_⟩
  obtain ⟨r,hr⟩ := (hδ' i).disk
  exact ⟨r, Compare.weaken hr (by linarith [s.target.tol_pos])⟩

lemma follows (m : ℕ) : s.target.Follows ((s.actual c).drop m) s.model := by
  obtain ⟨e,he,he'⟩ := h.errors
  exact ⟨⟨fun i => h.actual_reg (m+i), fun i => h.suitable.near (m+i)⟩, m,
    fun i => e (m+i), he.comp_injective (add_right_injective m), fun i => he' (m+i)⟩

lemma fees (i : ℕ) (x) (hx : x ∈ disk) :
    (s.model i).cost x ∈ Icc (0.9 * s.A / s.tune.β) (1.1 * s.A / s.tune.β) := by
  obtain ⟨_, _, ha⟩ := h.cadence
  have hn := Disk.rad_north h.d hx
  have ht := ((h.readings (s.beat i) (s.beat (i+1)) (sphere_ne hn)).tendsto_apply
    tendsto_const_nhds).snd_nhds
  have hfee : s.limit.fee (s.beat i) (s.beat (i+1)) (north s.d x) ∈ Icc (0.9 * s.A) (1.1 * s.A) := by
    refine isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
    rw [← h.beat_seam, ← beat_add, ← beat_add, ← Nat.add_assoc]
    exact (ha _).fee hn
  exact ⟨div_le_div_of_nonneg_right hfee.1 h.beta.le,
    div_le_div_of_nonneg_right hfee.2 h.beta.le⟩

lemma pattern : s.target.Pattern s.model := by
  obtain ⟨δ,hδ,hδ'⟩ := h.cadence
  obtain ⟨e,he,he'⟩ := h.errors
  obtain ⟨n,hn⟩ := eventually_atTop.mp (he.tendsto_atTop_zero.eventually (gt_mem_nhds hδ))
  refine ⟨⟨_, h.k, h.periodic⟩, h.model_reg, fun i => ?_⟩
  rw [← h.repeat n i]
  obtain ⟨r,hr⟩ := (hδ' (n*s.k+i)).disk
  refine ⟨r, Compare.weaken (Compare.triangle (Compare.flip (he' _)) hr) ?_⟩
  have hlt : e (n*s.k+i) < δ := hn _ ((Nat.le_mul_of_pos_right n h.k).trans (Nat.le_add_right ..))
  linarith only [hlt]

end Plays
end Score

/-!
## Recording the actual turns

Once the trajectory is in the cap, price is the exact rescaled sum of
successive disk-drive costs. We also allow dropping an initial
segment, costing a bounded error.
-/

namespace Score

/-- Point in disk coordinates (when applicable). -/
@[expose] def point (s : Score) (c : Core) (j : ℕ) (x : V 3) : V 2 :=
  read s.d (s.pitch c j x)

/-- In the disk after `j` turns. -/
@[expose] def Patch (s : Score) (c : Core) (j : ℕ) (x : V 3) : Prop :=
  rad x = 1 ∧ high s.d ≤ s.pitch c j x 2

@[expose] def back (s : Score) (c : Core) (j : ℕ) (y : V 2) :=
  traceAngle c (s.beat j) 0 (north s.d y)

namespace Plays

variable {s : Score} {c : Core} (h : s.Plays c)
variable {x : V 3} {y : V 2} {j : ℕ}
include h

lemma cd_pitch (j : ℕ) (hx : rad x = 1) :
    ContDiffAt ℝ 1 (s.pitch c j) x :=
  ((h.market.trace_cd le_rfl (h.nonpos j) hx).of_le (by decide : (1:ℕ∞ω) ≤ 3)).comp x
    (f := fun z => (0,s.beat j,z))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

lemma cd_point (j : ℕ) (hx : rad x = 1) :
    ContDiffAt ℝ 1 (s.point c j) x :=
  (scan s.d).contDiff.contDiffAt.comp x (h.cd_pitch j hx)

lemma cd_back (j : ℕ) (hy : y ∈ disk) :
    ContDiffAt ℝ 1 (s.back c j) y :=
  ((h.market.trace_cd (h.nonpos j) le_rfl (Disk.rad_north h.d hy)).of_le
    (by decide : (1:ℕ∞ω) ≤ 3)).comp y
      (f := fun z => (s.beat j,0,north s.d z))
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk ((Disk.cd h.d hy).of_le (by decide))))

lemma mem_disk (hx : s.Patch c j x) : s.point c j x ∈ disk :=
  Disk.read_mem h.d (h.rad_pitch j hx.1) hx.2

lemma reads (hx : s.Patch c j x) : north s.d (s.point c j x) = s.pitch c j x :=
  Disk.north_read h.d (h.rad_pitch j hx.1) ((Disk.high_pos h.d).le.trans hx.2)

lemma left (hx : s.Patch c j x) : s.back c j (s.point c j x) = x := by
  rw [back, h.reads hx, pitch, h.market.trace_comp le_rfl (h.nonpos j) _ hx.1,
    h.market.trace_self le_rfl hx.1]

lemma right (j : ℕ) (hy : y ∈ disk) :
    s.Patch c j (s.back c j y) ∧ s.point c j (s.back c j y) = y := by
  have hu := Disk.rad_north h.d hy
  have e : s.pitch c j (s.back c j y) = north s.d y := by
    rw [pitch, back, h.market.trace_comp (h.nonpos j) le_rfl _ hu,
      h.market.trace_self (h.nonpos j) hu]
  exact ⟨⟨h.market.rad_trace (h.nonpos j) le_rfl hu, e.symm ▸ Disk.north_high h.d hy⟩,
    by rw [point, e, Disk.read_north h.d]⟩

variable [SpeedAPI]

section Disk

variable (hx : s.Patch c j x)
include hx

lemma stays_in (n : ℕ) : s.Patch c (j+n) x := by
  induction n with
  | zero => exact hx
  | succ n ih => exact ⟨hx.1, (h.stays hx.1 ih.2).le⟩

lemma orbit (n : ℕ) :
    ((s.actual c).drop j).orbit n (s.point c j x) = s.point c (j+n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Drive.orbit_succ, ih]
    simp only [Drive.drop, actual, drive, polarTurn]
    rw [h.reads (h.stays_in hx n), h.carry _ _ hx.1]
    rfl

private lemma total (n : ℕ) : price c 0 (s.beat (j+n)) x =
    price c 0 (s.beat j) x + s.tune.β * ((s.actual c).drop j).total n (s.point c j x) := by
  induction n with
  | zero => rw [Drive.total_zero, Nat.add_zero, mul_zero, add_zero]
  | succ n ih =>
    rw [h.market.price_add le_rfl (h.nonpos (j+n)) (h.nonpos _) hx.1, Drive.total_succ,
      ih, mul_add, ← add_assoc (price ..)]
    congr 1
    rw [Drive.tick, h.orbit hx]
    simp only [Drive.drop, actual, drive, polarTurn]
    rw [h.reads (h.stays_in hx n), mul_div_cancel₀ _ h.beta.ne']
    exact (h.market.fee (h.nonpos _) (h.nonpos _) (h.rad_pitch _ hx.1)).symm

end Disk

lemma bounded_error {m : ℕ} (hx : s.Patch c (m*s.k) x) :
    ∃ K, ∀ n,
      |bill c x n - s.tune.β * ((s.actual c).drop (m*s.k)).total (n*s.k) (s.point c (m*s.k) x)| ≤ K := by
  refine ⟨m * (4*s.ρ*c.T) + |bill c x m|, fun n => ?_⟩
  have e := h.total hx (n*s.k)
  rw [← add_mul, add_comm m, h.beat_seam, h.beat_seam, ← bill, ← bill] at e
  rw [← sub_eq_iff_eq_add'.mpr e, ← sub_add]
  exact (abs_add_le ..).trans (add_le_add ((abs_sub_comm ..).trans_le (h.lag m n hx.1)) le_rfl)

end Plays
end Score

/-! ## Numerical placement of the spectrum -/

namespace Score

lemma Plays.prize [SpeedAPI] {s : Score} {c : Core} (h : s.Plays c) {P : Profile}
    (hw : s.tune.β * s.k * (1/2) ≤ P.hi - P.lo)
    (hb : ∀ a b : ℝ, (∀ n x, x ∈ disk → (s.model n).cost x ∈ Icc a b) →
      P.band ⊆ Icc (s.tune.β * s.k * a) (s.tune.β * s.k * b)) :
    (P.reciprocal (4 * (s.ρ * s.duration))).Rated s.tune.j s.tune.L⁻¹ := by
  let S := s.k * s.A
  have hk : (0 : ℝ) < s.k := Nat.cast_pos.mpr h.k
  have hp : 0 < S := mul_pos hk (lt_trans (by norm_num) h.large)
  have hL := zero_lt_one.trans_le h.valid.wide
  have hj : (0 : ℝ) < s.tune.j := Nat.cast_pos.mpr h.valid.large
  have hg : P.lo < P.hi := sub_pos.mp ((mul_pos (mul_pos h.beta hk) (by norm_num)).trans_le hw)
  have hd (a : ℝ) : s.tune.β * s.k * (a * s.A / s.tune.β) = a * S := by
    rw [← mul_div_assoc, div_eq_iff h.beta.ne']; unfold S; ring
  specialize hb _ _ h.fees
  rw [hd, hd] at hb
  have hl := (hb (left_mem_Icc.mpr hg.le)).1
  have hh := (hb (right_mem_Icc.mpr hg.le)).2
  have pl := (mul_pos (by norm_num) hp).trans_le hl
  have ph := pl.trans hg
  have e : 4 * (s.ρ * s.duration) = s.tune.j * (800 * (s.ρ * S)) := by
    unfold S duration Motif.A Core.Tune.χ
    field_simp
    ring
  let N := s.tune.j * (800 * (s.ρ * S))
  have min : 100 * (s.tune.j : ℝ) < N / P.hi := by
    rw [lt_div_iff₀ ph, mul_comm 100, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hj
    linarith only [hh, hp, mul_le_mul_of_nonneg_right h.rate.1 hp.le]
  rw [e]
  refine ⟨min, (div_lt_iff₀ pl).mpr ?_, ?_⟩
  · rw [mul_comm 2000, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hj
    linarith only [hl, hp, mul_le_mul_of_nonneg_right h.rate.2 hp.le]
  · have size : P.lo ≤ 100 * (P.hi - P.lo) * s.tune.L := by
      have a : s.A ≤ _ := h.valid.scale
      dsimp only [S] at hh hp
      linarith only [hh, hp, hg, mul_le_mul_of_nonneg_left a hk.le,
        mul_le_mul_of_nonneg_right hw hL.le]
    change _ ≤ N / P.lo - N / P.hi
    rw [show N/P.lo - N/P.hi = ((P.hi - P.lo) * (N / P.hi)) / P.lo by field_simp,
      le_div_iff₀ pl, mul_assoc, inv_mul_le_iff₀ hL]
    refine (mul_le_mul_of_nonneg_left size hj.le).trans ?_
    rw [show (s.tune.j : ℝ) * (100 * _ * _) = s.tune.L * ((P.hi-P.lo)*(100*s.tune.j)) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left min.le (sub_nonneg.mpr hg.le)) hL.le

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
