module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path.Probe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVPocket

/-!
# Adaptive time intervals and form bounds

We localize time for testing and recovering wave paths.
As in ADS Xray, the interval size tracks distance to focal
times down to a minimum length. Here the times are supplied
by the list of potentials. This lets us prove the form
bound, testing from X to its dual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction

section

open Micro Ultra RM Action Years WGeo
open MeasureTheory Rake RM.Period
open scoped Real ComplexConjugate Years.TimePrice

theorem lip_nonneg (c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (h : a < b) (t) : 0 ≤ lip c a b t := by
  rw [lip]
  rcases lt_or_ge (t-c) 0 with ht | ht
  · rw [ramp_zero ((a+b)/2) (by linarith) (by linarith), sub_zero]
    exact (ramp_range _ (by linarith) _).1
  · rw [ramp_one _ (by linarith) (by linarith)]
    exact sub_nonneg.mpr (ramp_range _ (by linarith) _).2

namespace Dials

/-! ## Partition of unity -/

variable [Period]

/-- A bump in the interval. -/
def tab (r : ℝ → ℝ) (c : ℝ) := lip c (0.0005 * r c) (0.001 * r c)

/-- Denominator. -/
def total (r : ℝ → ℝ) (s : Finset ℝ) := ∑ c ∈ s, wrap c (tab r c)

def node (r : ℝ → ℝ) (s : Finset ℝ) (c t : ℝ) : ℂ :=
  ↑((tab r c t / total r s t : ℝ))

structure Net (r : ℝ → ℝ) (s : Finset ℝ) : Prop where
  rad (c) : r c ∈ Set.Ioc 0 1
  slow (x y) : r x ≤ r y + arc x y
  near (t) : ∃ c ∈ s, arc t c ≤ 0.0005 * r c

namespace Net

variable {r : ℝ → ℝ} {s : Finset ℝ} (h : Net r s)
include h

theorem pos (c) : 0 < r c := (h.rad c).1

theorem lt (c) : 0.0005 * r c < 0.001 * r c := by linarith only [h.pos c]
theorem lo (c) : 0 ≤ 0.0005 * r c := by linarith only [h.pos c]

theorem supp (c) : PathSupp c (0.001 * r c) (tab r c) :=
  lip_supp _ (h.lt c) (h.lo c)
theorem supp' (c) : PathSupp c 2 (tab r c) :=
  (h.supp c).mono (by linarith only [(h.rad c).2])
theorem cd (c) : ContDiff ℝ 1 (tab r c) := lip_cd _ (h.lt c)

theorem deriv_bound (c t) : |deriv (tab r c) t| ≤ 8000 / r c :=
  (lip_d _ (h.lt c) t).trans ((div_le_div_iff₀ (sub_pos.mpr (h.lt c)) (h.pos c)).mpr (by linarith))

theorem total_one (t) : 1 ≤ total r s t := by
  obtain ⟨c, hc, ht⟩ := h.near t
  rw [total, Finset.sum_apply]
  calc
    1 = wrap c (tab r c) t := (lip_one c (h.lt c) (by rwa [abs_near])).symm
    _ ≤ _ := Finset.single_le_sum (f := fun i => wrap i (tab r i) t)
      (fun i _ => lip_nonneg i (h.lo i) (h.lt i) _) hc

theorem nz (t) : total r s t ≠ 0 := (zero_lt_one.trans_le (h.total_one t)).ne'

theorem wcd (c) : ContDiff ℝ 1 (wrap c (tab r c)) := wrap_cd (h.supp' c) (h.cd c)
theorem total_cd : ContDiff ℝ 1 (total r s) := by
  rw [total, show ∑ c ∈ s, wrap c (tab r c) = fun t => ∑ c ∈ s, wrap c (tab r c) t by
    funext t; rw [Finset.sum_apply]]
  exact ContDiff.sum fun c _ => h.wcd c

theorem wderiv (c t) : |deriv (wrap c (tab r c)) t| ≤ 16000 / r t := by
  rw [deriv_wrap (h.supp' c), wrap]
  by_cases ht : |Path.near c t - c| ≤ 0.001 * r c
  · rw [abs_near] at ht
    exact (h.deriv_bound c _).trans ((div_le_div_iff₀ (h.pos c) (h.pos t)).mpr
      (by linarith only [ht, h.slow t c, h.pos c]))
  · rw [(h.supp c).deriv.eq_zero (not_le.mp ht), abs_zero]
    exact div_nonneg (by norm_num) (h.pos t).le

theorem total_deriv (t) : |deriv (total r s) t| ≤ s.card * (16000 / r t) := by
  rw [total, deriv_sum (fun c _ => (h.wcd c).differentiable one_ne_zero _)]
  rw [← Real.norm_eq_abs]
  exact (norm_sum_le_of_le _ (n := fun _ => 16000 / r t) (fun c _ => h.wderiv c t)).trans
    (by simp)

theorem node_supp (c) : PathSupp c (0.001 * r c) (node r s c) :=
  fun t ht => h.supp c t (fun he => ht (by simp [node, he]))

theorem node_path (c) : Tpath (node r s c) :=
  ⟨Complex.ofRealCLM.contDiff.comp ((h.cd c).div h.total_cd h.nz), (h.node_supp c).compact⟩

theorem node_bound (c t) : ‖node r s c t‖ ≤ 1 := by
  rw [node, Complex.norm_real, Real.norm_eq_abs, abs_div]
  exact div_le_one_of_le₀ ((lip_abs _ (h.lt c) t).trans ((h.total_one t).trans (le_abs_self _)))
    (abs_nonneg _)

theorem node_deriv (c t) : ‖deriv (node r s c) t‖ ≤ (8000 + s.card * 32000) / r c := by
  by_cases ht : |t - c| ≤ 0.001 * r c
  swap
  · rw [(h.node_supp c).deriv.eq_zero (not_le.mp ht), norm_zero]
    exact div_nonneg (by positivity) (h.pos c).le
  have hd := ((h.cd c).differentiable one_ne_zero t).hasDerivAt.div
    (h.total_cd.differentiable one_ne_zero t).hasDerivAt (h.nz t)
  change ‖deriv (fun t => (↑((tab r c / total r s) t) : ℂ)) t‖ ≤ _
  rw [hd.ofReal_comp.deriv, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg (total r s t)), div_le_iff₀ (sq_pos_of_ne_zero (h.nz t))]
  have hT := h.total_one t
  have ht' : 16000 / r t ≤ 32000 / r c := by
    rw [div_le_div_iff₀ (h.pos t) (h.pos c)]
    linarith only [h.slow c t, arc_comm c t, arc_le t c, ht, h.pos c]
  rw [add_div, mul_div_assoc, add_mul]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hT)]
    exact mul_le_mul (h.deriv_bound c t) (le_self_pow₀ hT (by decide)) (zero_le_one.trans hT)
      (div_nonneg (by norm_num) (h.pos c).le)
  · rw [abs_mul, mul_comm]
    exact mul_le_mul ((h.total_deriv t).trans (mul_le_mul_of_nonneg_left ht'
      (Nat.cast_nonneg _))) ((lip_abs _ (h.lt c) t).trans (one_le_pow₀ hT)) (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) (h.pos c).le))

theorem node_cut (c) : Cut (node r s c) c (r c) (8000 + s.card * 32000) where
  rad := h.rad c
  path := h.node_path c
  supp := (h.node_supp c).mono (by linarith only [h.pos c])
  bound t := (h.node_bound c t).trans (by linarith only [Nat.cast_nonneg (α := ℝ) s.card])
  deriv := h.node_deriv c

omit h in
theorem total_per (r : ℝ → ℝ) (s : Finset ℝ) : Function.Periodic (total r s) len := by
  intro t
  rw [total, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => wrap_per _ _ t

theorem sum_wrap (t) : ∑ c ∈ s, wrap c (node r s c) t = 1 := by
  have he (c) : wrap c (node r s c) t = ↑(wrap c (tab r c) t / total r s t : ℝ) := by
    rw [wrap, node, per_near (total_per _ _)]
    rfl
  simp_rw [he]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, ← Finset.sum_apply]
  change (↑(total r s t / total r s t) : ℂ) = 1
  exact_mod_cast div_self (h.nz t)

end Net

/-! ## Building the net -/

def pins (v : Veil) : Finset ℝ := insert 0 (v.map PartVeil.tc).toFinset

omit [Period] in
theorem pins_nonempty (v) : (pins v).Nonempty := ⟨_, Finset.mem_insert_self ..⟩

def gap (v : Veil) (t : ℝ) : ℝ := (pins v).inf' (pins_nonempty v) (arc t)
def pitch (v : Veil) (ρ t : ℝ) : ℝ := max ρ (min 1 (gap v t))

theorem pitch_rad (v) {ρ} (hρ : ρ ∈ Set.Ioc 0 1) (c) : pitch v ρ c ∈ Set.Ioc 0 1 :=
  ⟨lt_max_of_lt_left hρ.1, max_le hρ.2 (min_le_left ..)⟩

theorem pitch_piece {v : Veil} (ρ c) {u} (hu : u ∈ v) :
    pitch v ρ c ≤ max ρ (arc c u.tc) := by
  have hm : u.tc ∈ pins v := Finset.mem_insert_of_mem
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hu, rfl⟩))
  exact max_le_max le_rfl ((min_le_right ..).trans (Finset.inf'_le _ hm))

theorem pitch_lower (v ρ c) : ρ ≤ pitch v ρ c := le_max_left ..

theorem pitch_slow (v ρ x y) : pitch v ρ x ≤ pitch v ρ y + arc x y := by
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' (pins_nonempty v) (arc y)
  have hg : gap v x ≤ gap v y + arc x y := by
    rw [gap, gap, he, add_comm]
    exact (Finset.inf'_le _ hz).trans (arc_triangle ..)
  have h := arc_nonneg x y
  rw [pitch, pitch, ← max_add_add_right, ← min_add_add_right]
  exact max_le_max (le_add_of_nonneg_right h) (min_le_min (le_add_of_nonneg_right h) hg)

/-- Enough refinement levels N to reach scale ρ. -/
def depth (n : ℕ) : ℝ := 1 / 2 ^ n

omit [Period] in
theorem depth_pos (n) : 0 < depth n := by unfold depth; positivity

omit [Period] in
theorem exists_level {t : ℝ} (ht : t ≤ 1) {n : ℕ} (hn : depth n ≤ t) :
    ∃ i ≤ n, t ≤ depth i ∧ depth i ≤ 2*t := by
  induction n with
  | zero =>
    norm_num [depth] at hn
    exact ⟨0, le_rfl, by simpa [depth], by unfold depth; norm_num; linarith⟩
  | succ n ih =>
    by_cases h : depth n ≤ t
    · obtain ⟨i, hi, hd⟩ := ih h
      exact ⟨i, hi.trans (Nat.le_succ n), hd⟩
    · refine ⟨n, Nat.le_succ n, le_of_not_ge h, ?_⟩
      exact (show depth n = 2 * depth (n+1) by unfold depth; rw [pow_succ]; field_simp).le.trans
        (mul_le_mul_of_nonneg_left hn zero_le_two)

def offsets : Finset ℤ := Finset.Icc (-⌈100000 * len⌉) ⌈100000 * len⌉

def sites (v : Veil) (n : ℕ) : Finset ℝ :=
  ((pins v) ×ˢ ((Finset.range (n+1)) ×ˢ offsets)).image
    (fun (z,i,k) => z + k * (depth i / 10000))

private theorem snap_grid {t z d : ℝ} (hd : 0 < d) (ht : arc t z ≤ len * d) :
    ∃ k ∈ offsets, arc t (z + k * (d/10000)) ≤ d/10000 := by
  let x := fold (t-z)
  let q := x / (d/10000)
  have hp : 0 < d/10000 := by positivity
  have hq : |q| ≤ 10000 * len := by
    unfold q
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact ht.trans (le_of_eq (by ring))
  have hk : |(round q : ℝ)| ≤ (⌈100000 * len⌉ : ℤ) := calc
    _ ≤ |q - round q| + |q| := by
      rw [abs_sub_comm]; exact norm_le_norm_sub_add (round q : ℝ) q
    _ ≤ 100000 * len := by linarith only [hq, abs_sub_round q, long]
    _ ≤ _ := Int.le_ceil _
  refine ⟨round q, Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hk)), ?_⟩
  have e : arc t (z + round q * (d/10000)) = arc x (round q * (d/10000)) := by
    rw [arc_fold_left, arc, arc, ← sub_sub]
  rw [e]
  refine (arc_le ..).trans ?_
  rw [show x - round q * (d/10000) = (q-round q)*(d/10000) by
        rw [sub_mul, show q * _ = x from div_mul_cancel₀ _ hp.ne'], abs_mul, abs_of_pos hp]
  exact mul_le_of_le_one_left hp.le ((abs_sub_round q).trans (by norm_num))

theorem net (v : Veil) {ρ} (hρ : ρ ∈ Set.Ioc 0 1) {n} (hn : depth n ≤ ρ) :
    Net (pitch v ρ) (sites v n) where
  rad := pitch_rad v hρ
  slow := pitch_slow v ρ
  near t := by
    obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' (pins_nonempty v) (arc t)
    have h := pitch_rad v hρ t
    obtain ⟨i, hi, hl, hu⟩ := exists_level h.2 (hn.trans (pitch_lower ..))
    have hd : arc t z ≤ len * depth i := by
      rw [pitch, gap, he, max_le_iff, min_le_iff] at hl
      rcases hl.2 with hlo|hlo
      · exact (arc_bound ..).trans ((half_le_self len_pos.le).trans
          (le_mul_of_one_le_right len_pos.le hlo))
      · exact hlo.trans (le_mul_of_one_le_left (depth_pos _).le (by linarith only [long]))
    obtain ⟨k, hk, hc⟩ := snap_grid (depth_pos _) hd
    let c := z + k * (depth i/10000)
    refine ⟨c, Finset.mem_image.mpr ⟨(z,i,k),
      Finset.mem_product.mpr ⟨hz, Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi), hk⟩⟩, rfl⟩, ?_⟩
    change arc t c ≤ depth i/10000 at hc
    linarith only [hc, hu, pitch_slow v ρ t c, h.1]

theorem card (v n) : (sites v n).card ≤ (v.length + 1) * ((n+1) * offsets.card) := by
  refine Finset.card_image_le.trans ?_
  have hp : (pins v).card ≤ v.length + 1 :=
    (Finset.card_insert_le ..).trans
      (Nat.add_le_add_right (by simpa using (v.map PartVeil.tc).toFinset_card_le) _)
  rw [Finset.card_product, Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_right _ hp

end Dials

variable [Request] [Design] [Scene]

theorem len_faint [Sparse] : len ≲[faint] 1 := by
  change Yperiod ≲[faint] 1
  refine faint.bound_one.mpr (huge.subpow_ok_iff.mpr (fun ε he hp => ?_))
  obtain ⟨e, he⟩ := std_zero_iff.mp he
  price [Yperiod_bounds, he, hp]

theorem sites_card [Sparse] {v : Hy Veil} (hv : Veil.Basic v) :
    ↑(Dials.sites v steps).card ≲[faint] 1 := by
  have h : Ev ((Dials.sites v steps).card ≤ (v.length + 1) * ((steps+1) * Dials.offsets.card)) :=
    .of_forall (Dials.card ..)
  simp only [Dials.offsets, Int.card_Icc] at h
  aprice [h, len_faint, steps_faint, hv.length]

/-! ## Scales and timing -/

/-- Frequency scale in the polynomial range. -/
structure Pitch (p : Hy ℝ) : Prop where
  pos : Ev (0 < p)
  poly : p ≲[coarse] 1

/-- Shortest interval size. -/
def baseTime [UIdx] (p : ℝ) : ℝ := min 1 (N ^ (0.7 : ℝ) / p)

theorem base_rad {p : Hy ℝ} (hp : Pitch p) :
    Ev (baseTime p ∈ Set.Ioc 0 1) := by
  have hN : Ev (0 < N ^ (0.7 : ℝ)) := by price []
  filter_upwards [hp.pos, hN] with i h n using
    ⟨lt_min zero_lt_one (div_pos n h), min_le_left ..⟩

theorem base_inv {p : Hy ℝ} (hp : Pitch p) :
    (baseTime p)⁻¹ ≲[coarse] 1 := by
  unfold baseTime
  price [hp.pos, hp.poly]

theorem base_depth {p : Hy ℝ} (hp : Pitch p) :
    Ev (Dials.depth steps ≤ baseTime p) := by
  have h := steps_upper (base_inv hp)
  have hb : Ev (0 < baseTime p) := (base_rad hp).mono (·.1)
  unfold Dials.depth
  aprice [h, hb]

structure Timed (v : Hy Veil) (p c R : Hy ℝ) : Prop extends Pitch p where
  rad : Ev (R ∈ Set.Ioc 0 1)
  base : Ev (baseTime p ≤ R)
  near : Ev (∀ u ∈ v, R ≤ max (baseTime p) (arc c u.tc))

namespace Timed
variable {v : Hy Veil} {p c R : Hy ℝ} (h : Timed v p c R)
include h

theorem pos_R : Ev (0 < R) := h.rad.mono (·.1)
theorem le_R : Ev (R ≤ 1) := h.rad.mono (·.2)

theorem inv_R : R⁻¹ ≲[coarse] 1 := by
  have hb : Ev (0 < baseTime p) := (base_rad h.toPitch).mono (·.1)
  aprice [h.base, hb, base_inv h.toPitch]

theorem to_scale (hp : 1 ≺[faint] p) : RakeScale p R where
  p_pos := h.pos
  R_pos := h.pos_R
  R_le := h.le_R
  p_poly := h.poly
  high := by
    have hb := h.base
    unfold baseTime at hb
    price [hp, hb, h.pos, huge.one_strict]

end Timed

/-- A partition by intervals compatible with the pieces of v. -/
structure Dialing (v : Hy Veil) (p : Hy ℝ) (s : Hy (Finset ℝ))
    (r : Hy (ℝ → ℝ)) (χ : Hy (ℝ → ℝ → ℂ)) : Prop where
  count : ↑s.card ≲[faint] 1
  sum : Ev (∀ t, ∑ c ∈ s, wrap c (χ c) t = 1)
  timed (c : Hy ℝ) : Timed v p c (r c)
  cut (c : Hy ℝ) : HasCut (χ c) c (r c)
  supp : Ev (∀ c, PathSupp c (0.001 * r c) (χ c))

theorem dialing [Sparse] {v : Hy Veil} (hv : Veil.Basic v) {p : Hy ℝ} (hp : Pitch p) :
    ∃ s r χ, Dialing v p s r χ := by
  let r : Hy (ℝ → ℝ) := Dials.pitch v (baseTime p)
  let s : Hy (Finset ℝ) := Dials.sites v steps
  have hc : ↑s.card ≲[faint] 1 := sites_card hv
  have hn : Ev (Dials.Net r s) := by
    filter_upwards [base_rad hp, base_depth hp] with i h d using Dials.net v h d
  refine ⟨s, r, Dials.node r s, hc, hn.mono fun h => h.sum_wrap,
    fun c => ?_, fun c => ?_, hn.mono fun h => h.node_supp⟩
  · exact ⟨hp, hn.mono (fun h => h.rad c), .of_forall (Dials.pitch_lower ..),
      .of_forall fun _ hu => Dials.pitch_piece _ _ hu⟩
  · exact ⟨8000 + s.card * 32000, by aprice [hc], hn.mono fun h => h.node_cut c⟩

/-! ## On a matched interval, mismatch is affordable

Only nearby potential frequencies can overlap.
If they are nearby and we're on spacing given by the
timing condition, the potential radius needs to be large
enough for activity; in that case we can use the sharp
phase error estimates of the quantization.
-/

/-- Isolate matching factor larger than all bands. -/
def Coupled (p q : ℝ) : Prop := p ≤ 2^50 * q ∧ q ≤ 2^50 * p

section
variable [Press] [UIdx]

theorem matrix_zero_piece {p : ℝ} {r : Rake} (ht : r.Tight p)
    {u : PartVeil} (hc : ¬Coupled p u.p) (he : Press.Rules) (t) :
    r.matrix t ⊚ u.space t = 0 := by
  ext j i
  have hz (k) : (r.matrix t).get j k * (u.space t).get k i = 0 := by
    by_contra h
    have ha := ht.matrix_support _ _ _ (left_ne_zero_of_mul h)
    have hb := (he.piece_space u t (right_ne_zero_of_mul h)).band_out
    apply hc
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]
  rw [MatOp.mul_get, MatOp.zero_get, MatOp.ap_eq, pair]
  simp [MatOp.col_apply, MatOp.dag_get, hz]
  exact map_zero hsum

omit [Request] [Design] [Scene]

def miss (u : PartVeil) (r : Rake) (t : ℝ) : MatOp (S3.Freq × WaveIx) r.Label :=
  r.matrix t ⊚ u.space t - MatOp.diag (u.rate r t) ⊚ r.matrix t

theorem mismatch_nil (r : Rake) (t : ℝ) : Veil.mismatch [] [] r t = 0 := by
  simp [Veil.mismatch, Veil.space_nil, rate_nil]

theorem mismatch_cons (u : PartVeil) (v : Veil) (r : Rake) (t : ℝ) :
    Veil.mismatch (u::v) (u::v) r t = miss u r t + v.mismatch v r t := by
  rw [Veil.mismatch, Veil.space_cons, rate_cons, Pi.add_apply, Pi.add_apply, map_add,
    MatOp.add_mul, MatOp.mul_add, miss, Veil.mismatch]
  abel

theorem mismatch_mbd {r : Rake} {t A : ℝ} {v : Veil}
    (h : ∀ u ∈ v, MBd 1 1 (miss u r t) A) :
    MBd 1 1 (v.mismatch v r t) (v.length * A) := by
  induction v with
  | nil =>
    rw [mismatch_nil, List.length_nil, Nat.cast_zero, zero_mul]
    exact MBd.zero
  | cons u v ih =>
    rw [mismatch_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1, add_mul,
      one_mul]
    exact (h _ (by simp)).add (ih (fun _ hu => h _ (by simp [hu])))

theorem miss_rate_zero {r : Rake} {t} {u : PartVeil} (he : u.rate r t = 0) :
    miss u r t = r.matrix t ⊚ u.space t := by simp [miss, he]

end

theorem time_off {r : Hy Rake} {u : Hy PartVeil} (hu : PartVeil.Basic u)
    {t : Hy ℝ} (ht : Ev (2*u.R ≤ arc t u.tc)) : Ev (u.rate r t = 0) := by
  filter_upwards [ht, hu.time, hu.R_pos] with i ht h hp
  have he (s x ξ) : u.sym s t x ξ = 0 := by
    by_contra hn
    linarith only [ht, hp, h _ _ _ _ hn]
  funext j
  rw [PartVeil.rate, PartVeil.val, he, smul_zero, Pi.zero_apply]

theorem freq_off {p c R t : Hy ℝ} {r : Hy Rake}
    (hr : Ev (r.Structured p R c)) (ht : Ev (t ∈ probeSlot c R))
    {u : Hy PartVeil} (hu : PartVeil.Basic u) (hc : Ev (¬Coupled p u.p)) :
    Ev (u.rate r t = 0) := by
  filter_upwards [hr, ht, hu.band, hu.p_pos, hc] with i hr ht h hp hc
  funext j
  rw [PartVeil.rate, PartVeil.val]
  suffices u.sym (r.side j) t (r.center t j) (u.p⁻¹ • r.mom t j) = 0 by
    rw [this, smul_zero, Pi.zero_apply]
  by_contra hn
  have ha := h _ _ _ _ hn
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul,
    Set.mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp] at ha
  have ht' := slot_iff.mp ht
  have hb := hr.freq_band t (by linarith only [ht', abs_nonneg (t-c)]) (r.side j) j.1
  apply hc
  unfold mom at ha
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hp]

namespace Timed
variable {v : Hy Veil} {p c R t : Hy ℝ} {u : Hy PartVeil}
  (h : Timed v p c R)
include h

theorem close (ht : Ev (t ∈ probeSlot c R))
    (hm : Ev (u ∈ v)) (hu : PartVeil.Basic u)
    (hc : Ev (Coupled p u.p)) (ha : Ev (arc t u.tc < 2*u.R)) :
    rakeWidth p R / u.R ≲[faint] N ^ (-0.2 : ℝ) ∧
    N ^ (0.2 : ℝ) ≲[faint] u.p * rakeWidth p R ∧ R ≲[faint] u.R := by
  have he : Ev (R ≤ max (baseTime p) (3*u.R)) := by
    filter_upwards [h.near, hm, ht, ha, h.pos_R] with i h m ht ha hR
    rcases le_max_iff.mp (h u m) with le | le
    · exact le.trans (le_max_left ..)
    · refine le_trans ?_ (le_max_right ..)
      linarith only [le, slot_iff.mp ht, arc_triangle c t u.tc, arc_comm c t, arc_le t c, ha, hR]
  have hb := h.base
  unfold Coupled at hc
  unfold baseTime at he hb
  unfold rakeWidth
  price [hc, he, hb, h.pos, h.pos_R, hu.high, hu.R_le, hu.R_pos, huge.one_strict]

end Timed

variable [Press] [PressAPI]

section
variable [RakeData] [RakeBasic] [PocketAPI]

theorem Timed.miss_omb {v : Hy Veil} {p c R t : Hy ℝ} {u : Hy PartVeil}
    (h : Timed v p c R) (hp : RakeScale p R)
    (hm : Ev (u ∈ v)) (hu : PartVeil.Basic u) (ht : Ev (t ∈ probeSlot c R)) :
    OMB faint 1 1 (miss u (rake p R c) t) R⁻¹ := by
  have hr := RakeBasic.structured hp c
  rcases ev_or.mp (show Ev (Coupled p u.p ∨ ¬Coupled p u.p) from .of_forall (em _)) with hc | hc
  swap
  · apply RMB.zero.congr
    filter_upwards [hr, PressAPI.rules, hc, freq_off hr ht hu hc] with i hr he hn hz
    rw [miss_rate_zero hz, matrix_zero_piece hr.toTight hn he]
  rcases ev_or.mp (show Ev (arc t u.tc < 2*u.R ∨ 2*u.R ≤ arc t u.tc)
    from .of_forall (lt_or_ge ..)) with ha | ha
  swap
  · have he := (PressAPI.far hu ha).half
    have hz : Ev (u.rate (rake p R c) t = 0) := time_off hu ha
    refine RMB.of_mbd ?_
    filter_upwards [hr, hz, he, h.rad] with i hr hz he hR
    rw [miss_rate_zero hz]
    exact ((hr.matrix_mbd t).mul he).mono
      ((show (1 : ℝ) * (1/2) ≤ 1 by norm_num).trans ((one_le_inv₀ hR.1).mpr hR.2))
  obtain ⟨ha', hb', hr'⟩ := h.close ht hm hu hc ha
  have ht' : Ev (|t - c| ≤ 0.003 * R) := by
    filter_upwards [ht, h.pos_R] with i ht hR
    linarith only [slot_iff.mp ht, hR]
  exact (PocketAPI.packet hp ht' hu ha' hb').trans (by
    price [hr', h.pos_R, hu.R_pos])

end

omit [Request] [Design] [Scene] [Press] [PressAPI] in
theorem uniform_omb (b : Budget) {α : Type} [Nonempty α] (p : Hy (α → Prop))
    {I J : Hy Type} (T : [UIdx] → α → MatOp I J)
    {A : Hy ℝ} (hA : Ev (0 ≤ A)) (h : ∀ z : Hy α, Ev (p z) → OMB b 1 1 (T z) A) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (∀ z, p z → MBd 1 1 (T z) (C * A)) := by
  obtain ⟨C, hC, hpos, he⟩ := uniform_le b p (fun z => bdNorm 1 1 (T z).run) (fun _ => A)
    (hA.mono fun h _ _ => h) (fun z hz => (RMB.iff.mp (h z hz)).2)
  have hm : Ev (∀ z, p z → MMaps 1 1 (T z)) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).maps
  refine ⟨C, hC, hpos, ?_⟩
  filter_upwards [hm, he] with i hm he using fun z hz => (hm z hz).self.mono (he z hz)

/-- Error in matching the phase on the interval. -/
def Matches (v : Hy Veil) (r : Hy Rake) (c R : Hy ℝ) : Prop :=
  ∃ C : Hy ℝ, C ≲[faint] 1 ∧ Ev (0 ≤ C) ∧
    Ev (∀ t ∈ probeSlot c R, MBd 1 1 (v.mismatch v r t) (C / R))

omit [PressAPI] in
theorem matches_of_parts {v : Hy Veil} {r : Hy Rake} {c R : Hy ℝ}
    (hv : Veil.Basic v) (hR : Ev (0 < R))
    (h : ∀ u : Hy PartVeil, Ev (u ∈ v) → ∀ t : Hy ℝ, Ev (t ∈ probeSlot c R) →
      OMB faint 1 1 (miss u r t) R⁻¹) :
    Matches v r c R := by
  obtain ⟨C, hC, hcp, hb⟩ := uniform_omb faint
    (fun z : PartVeil × ℝ => z.1 ∈ v ∧ z.2 ∈ probeSlot c R) (fun z => miss z.1 r z.2)
    (hR.mono fun h => inv_nonneg.mpr h.le)
    (fun z hz => h z.1 (hz.mono (·.1)) z.2 (hz.mono (·.2)))
  refine ⟨v.length * C, by aprice [hC, hv.length],
    hcp.mono fun h => mul_nonneg (Nat.cast_nonneg _) h.le, ?_⟩
  filter_upwards [hb] with i h
  intro t ht
  rw [div_eq_mul_inv, mul_assoc]
  exact mismatch_mbd (fun u hm => h (u, t) ⟨hm, ht⟩)

theorem Timed.matches_rake [RakeData] [RakeBasic] [PocketAPI]
    {v : Hy Veil} {p c R : Hy ℝ} (h : Timed v p c R)
    (hv : Veil.Basic v) (hp : RakeScale p R) : Matches v (rake p R c) c R :=
  matches_of_parts hv h.pos_R (fun u hm _ => h.miss_omb hp hm (hv.pieces u hm))

end

/-!
# Form bound for a phase potential

Here we prove the form bound and an approximation for pairing against
pieces tightly time-localized. This uses both analysis and testing on
the packet side.
-/

section

open Micro Ultra RM Action Years WGeo
open MeasureTheory Rake
open scoped Real

section

variable [Period]

/-- Pairing on a slice. -/
def sample (y z : Wave) (t : ℝ) : ℂ := pair (atTime y t) (atTime z t)

theorem sample_per (y z) : Function.Periodic (sample y z) Period.len :=
  fun t => by rw [sample, atTime_per, atTime_per, sample]

variable [TimeAPI] {x y z : Wave}

theorem sample_cont (hy : Fits (full 1) y) (hz : Fits (full 1) z) :
    Continuous (sample y z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := wtendsto_atTime_one (hy.wmono (temp_le_full zero_le_one)) t
  have g := wtendsto_atTime_one (hz.wmono (temp_le_full zero_le_one)) t
  exact WTendsto.pair_weak (by rwa [inv_one]) (by rw [inv_one]; exact slice_fits hy _)
    g.tendsto (.of_forall (crest_ball hz))

theorem pair_sample (hy : Fits (full 1) y) (hz : Fits (full 1) z) :
    pair y z = ∫ t, sample y z t ∂timeVol :=
  pair_eq_atTime_one (floor1 hy) (floor1 hz)

end

/-- Pairing on the packet side. -/
def cue [Period] (u : PartVeil) (r : Rake) (y x : Wave) (t : ℝ) : ℂ :=
  inner ℂ (r.coeff y t) (u.rate r t • r.coeff x t)

theorem vol_slot {R} (hR : 0 ≤ R) (c) : volume.real (probeSlot c R) ≤ R := by
  rw [probeSlot, Real.volume_real_Icc]
  exact max_le (by linarith) hR

variable [Request] [Design] [Scene] [Press]

section

variable [UIdx] [TimeAPI] {x y : Wave} {u : PartVeil} {r : Rake}
  (hw : Press.Rules) (hp : 0 < u.p) (hr : r.Tight u.p)
  (hx : Fits (full 1) x)
include hw hp hr hx

theorem sample_coeff (y t) :
    sample y (u.op x) t = inner ℂ (r.coeff y t) (r.coeff (u.op x) t) := by
  rw [sample, ← conj_pair, ← inner_conj_symm, ← pair_synth]
  congr 2
  symm
  funext k
  rw [hr.synth_coeff, (hw.local_piece u).exact_slice (sliceable_of_one (floor1 hx))]
  by_cases h : ∃ i, (u.space t).get k i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hb := (hw.piece_space u t hi).band_out
    rw [rakeDiag_one hp, one_mul]
    constructor <;> linarith only [hb.1, hb.2, hp]
  · push Not at h
    have he : (u.space t)†.col k = 0 := by
      ext
      simp [MatOp.col_apply, MatOp.dag_get, h]
    rw [MatOp.ap_eq, he, pair_zero_left, mul_zero]

variable [BaseAPI] (hy : Fits (full 1) y)
include hy

theorem cue_error {t A} (hm : MBd 1 1 (miss u r t) A) :
    ‖sample y (u.op x) t - cue u r y x t‖ ≤ crest y * (A * crest x) := by
  have he : r.coeff (u.op x) t - u.rate r t • r.coeff x t =
      WithLp.toLp 2 (miss u r t (atTime x t)) := by
    rw [miss, MatOp.sub_ap, (hr.matrix_rowFin _).mul_ap,
      (MatOp.RowFin.diag _).mul_ap, coeff_apply, coeff_apply,
      (hw.local_piece u).exact_slice (sliceable_of_one (floor1 hx)), WithLp.toLp_sub]
    congr 1
    ext i; dsimp; rw [MatOp.diag_ap]
  rw [sample_coeff hw hp hr hx, cue, ← inner_sub_right, he]
  refine (norm_inner_le_norm ..).trans (mul_le_mul (hr.coeff_bound (crest_ball hy _)) ?_
    (norm_nonneg _) (crest_nonneg hy))
  rw [norm_toLp]
  exact (hm.ap (crest_ball hx _)).wnorm_le

theorem slot_error (hz : Fits (full 1) (u.op x)) (hc : Continuous (u.rate r))
    {c R A B} (hR : 0 < R) (hA : 0 ≤ A)
    (hm : ∀ t ∈ probeSlot c R, MBd 1 1 (miss u r t) (A / R))
    {χ : ℝ → ℂ} (hχ : Continuous χ) (hB : ∀ t, ‖χ t‖ ≤ B) :
    ‖(∫ t in probeSlot c R, χ t * sample y (u.op x) t) -
      ∫ t in probeSlot c R, χ t * cue u r y x t‖ ≤ B * A * crest x * crest y := by
  have cc : Continuous (cue u r y x) :=
    (coeff_cont hr hy).inner (continuous_act hc (coeff_cont hr hx))
  rw [← integral_sub]
  case hf => exact (hχ.mul (sample_cont hy hz)).continuousOn.integrableOn_Icc
  case hg => exact (hχ.mul cc).continuousOn.integrableOn_Icc
  have b := (norm_nonneg _).trans (hB 0)
  have xx := crest_nonneg hx
  have yy := crest_nonneg hy
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    (fun t ht => by
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hB t) (cue_error hw hp hr hx hy (hm t ht)) (norm_nonneg _) b)).trans
    ((mul_le_mul_of_nonneg_left (vol_slot hR.le _) (by positivity)).trans ?_)
  apply le_of_eq
  field_simp

end

/-! ## Pairing for tightly supported pieces -/

open RM.Period

omit [Request] [Design] [Scene] [Press] in
theorem arc_cell [Period] {c t} (ht : t ∈ cell c) : arc t c = |t - c| := by
  rw [arc_comm, arc, fold, (toIcoMod_eq_self _).mpr, abs_sub_comm]
  constructor <;> linarith only [ht.1, ht.2]

section

variable [UIdx] [TimeAPI] {x y : Wave} {u : PartVeil}
  (hw : Press.Rules) (hx : Fits (full 1) x) (hy : Fits (full 1) y)
  (hz : Fits (full 1) (u.op x))
include hw hx hy hz

theorem spill {c R A} (hR : R ≤ 1) (hA : 0 ≤ A)
    (ht : ∀ t, 0.002 * R < arc t c → MBd 1 1 (u.space t) A) :
    ‖pair y (u.op x) - ∫ t in probeSlot c R, sample y (u.op x) t‖ ≤
      crest y * (A * crest x) * len := by
  have hs : probeSlot c R ⊆ cell c :=
    fun _ h => short_cell (by linarith only [slot_iff.mp h, hR])
  have hf := sample_cont hy hz
  rw [pair_sample hy hz, ← integral_cell (sample_per _ _)
    ((memLp_timeVol hf).integrable le_rfl) c, ← setIntegral_sdiff
    (show MeasurableSet (probeSlot c R) from measurableSet_Icc)
    (show IntegrableOn _ (cell c) volume from hf.integrableOn_Ioc) hs]
  have hb : volume (cell c) < ⊤ := measure_Ioc_lt_top
  have hd : volume.real (cell c) = len := by
    rw [cell, Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left len_pos.le]
  refine (norm_setIntegral_le_of_norm_le_const
    ((measure_mono Set.sdiff_subset).trans_lt hb) ?_).trans
    (mul_le_mul_of_nonneg_left ((measureReal_mono Set.sdiff_subset hb.ne).trans hd.le)
      (mul_nonneg (crest_nonneg hy) (mul_nonneg hA (crest_nonneg hx))))
  rintro t ⟨h₁, h₂⟩
  rw [slot_iff, not_le, ← arc_cell h₁] at h₂
  rw [sample, (hw.local_piece u).exact_slice (sliceable_of_one (floor1 hx))]
  exact (crest_ball hy t).pair_le_one ((ht t h₂).ap (crest_ball hx t))

theorem tight_error [BaseAPI] {r : Rake} (hp : 0 < u.p) (hr : r.Tight u.p)
    (hc : Continuous (u.rate r))
    {c R A B} (hR : R ∈ Set.Ioc 0 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm : ∀ t ∈ probeSlot c R, MBd 1 1 (miss u r t) (A / R))
    (ht : ∀ t, 0.002 * R < arc t c → MBd 1 1 (u.space t) B) :
    ‖pair y (u.op x) - ∫ t in (c - 0.002 * R)..(c + 0.002 * R), cue u r y x t‖ ≤
      crest y * (B * crest x) * len + A * crest x * crest y := by
  rw [intervalIntegral.integral_of_le (by linarith only [hR.1]), ← integral_Icc_eq_integral_Ioc]
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans
    (add_le_add (spill hw hx hy hz hR.2 hB ht) ?_)
  simpa only [one_mul, probeSlot] using slot_error hw hp hr hx hy hz hc hR.1 hA hm
    (continuous_const (y := (1 : ℂ))) (fun _ => (norm_one (α := ℂ)).le)

end

open scoped Years.TimePrice

theorem tight_tail [PressAPI] {u : Hy PartVeil} (hu : PartVeil.Basic u)
    (hs : Ev u.TightTime) :
    Ev (∀ t, 0.002 * u.R < arc t u.tc → MBd 1 1 (u.space t) (N ^ (-0.0005 : ℝ))) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  have hb : RMB coarse.Little 1 1 (u.space t) 1 := by
    apply PressAPI.tail hu
    have he : Ev (u.R * N ^ (-0.01 : ℝ) ≤ 0.001 * u.R) := by price [hu.R_pos, huge.one_strict]
    filter_upwards [he, hs, ht] with i he hs ht
    intro t' ht' s x ξ
    by_contra hn
    linarith only [he, ht, ht', hs _ _ _ _ hn, arc_triangle t t' u.tc, arc_comm t t']
  rcases RMB.iff.mp hb with ⟨hm, hn⟩
  have h : Ev (bdNorm 1 1 (u.space t).run ≤ N ^ (-0.0005 : ℝ)) := by
    price [hn, huge.same_poly]
  filter_upwards [hm, h] with i hm h using hm.self.mono h

theorem tight_slot [RakeData] [PocketAPI] {u : Hy PartVeil} (hu : PartVeil.Basic u) :
    ∃ A : Hy ℝ, A ≲[faint] N ^ (-0.0005 : ℝ) ∧ Ev (0 ≤ A) ∧
      Ev (∀ t ∈ probeSlot u.tc u.R, MBd 1 1 (miss u (rake u.p u.R u.tc) t) (A / u.R)) := by
  have ha : Ev (0 ≤ N ^ (-0.0005 : ℝ)) := by price []
  have h (t : Hy ℝ) (ht : Ev (t ∈ probeSlot u.tc u.R)) :
      OMB faint 1 1 (miss u (rake u.p u.R u.tc) t) (N ^ (-0.0005 : ℝ) / u.R) := by
    have he : Ev (|t - u.tc| ≤ 0.003 * u.R) := by
      filter_upwards [ht, hu.R_pos] with i ht hr
      linarith only [slot_iff.mp ht, hr]
    refine PocketAPI.packet (rake_scale hu.toScale) he hu ?_ ?_
    all_goals
      unfold rakeWidth
      price [hu.high, hu.p_pos, hu.R_pos, hu.R_le, huge.one_strict]
  obtain ⟨C, hC, cp, hm⟩ := uniform_omb faint (fun t => t ∈ probeSlot u.tc u.R)
    (miss u (rake u.p u.R u.tc)) (by aprice [ha, hu.R_pos]) h
  refine ⟨C * N ^ (-0.0005 : ℝ), by aprice [hC], by aprice [cp, ha], ?_⟩
  simpa only [mul_div_assoc] using hm

theorem piece_maps [PressAPI] {u : Hy PartVeil} (hu : PartVeil.Basic u) (s : ℝ) :
    Ev (MMaps (full s) (full s) u.op) := by
  simpa [Lane.wt] using ((PressAPI.shift_piece hu).bound s).maps

section

variable [Kit] [GraphAPI] [Stage] [Harness.Path] [JointAPI] [TimeAPI] [BaseAPI]

omit [Press] in
theorem crest_bound {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    crest x ≲[faint] X opPath x := by
  have he : Ev (0 ≤ crest x ∧ crest x ≤ 2 * X opPath x) := by
    filter_upwards [hx, path_clock] with i hx h using ⟨crest_nonneg hx, crest_le (h.energy hx)⟩
  aprice [he]

variable [PressAPI] [RakeData] [RakeBasic] [PocketAPI] [Sparse]

theorem part_pair {u : Hy PartVeil} (hu : PartVeil.Basic u) (ht : Ev u.TightTime)
    {x y : Hy Wave} (hx : Ev (Fits (full 1) x)) (hy : Ev (Fits (full 1) y)) :
    ‖pair y (u.op x) -
        ∫ t in (u.tc - 0.002 * u.R)..(u.tc + 0.002 * u.R),
          cue u (rake u.p u.R u.tc) y x t‖ ≲[faint]
      N ^ (-0.0005 : ℝ) * X opPath x * X opPath y := by
  obtain ⟨A, hA, ap, hm⟩ := tight_slot hu
  have hr := RakeBasic.structured (rake_scale hu.toScale) u.tc
  have bp : Ev (0 ≤ N ^ (-0.0005 : ℝ)) := by price []
  have hb : crest y * (N ^ (-0.0005 : ℝ) * crest x) * len + A * crest x * crest y ≲[faint]
      N ^ (-0.0005 : ℝ) * X opPath x * X opPath y := by
    aprice [len_faint, crest_bound hx, crest_bound hy, hA]
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans hb
  filter_upwards [PressAPI.rules, hx, hy, piece_maps hu 1, hu.p_pos, hr, cont_part_rate hr hu,
    hu.R_pos, hu.R_le, ap, bp, hm, tight_tail hu ht] with i hw hx hy hz hp hr hc hR he ha hb hm ht
  exact tight_error hw hx hy (hz.ap hx) hp hr.toTight hc ⟨hR, he⟩ ha hb hm ht

variable [Yard] [RakeDynamics] [RakePositive]

theorem veilPathThm : VeilPathAPI where
  phase_bound {_ _ c} h {_} hv hs {_} hL hl {_ _ _} ha :=
    phase_bound ((heard hv hL hl h c).toneable hs (h.R_pos.and h.R_le) hL) ha
  phase_approx {_ _ c} h {_} hv hs {_} hL hl {_ _ _} ha {_} hu :=
    phase_approx ((heard hv hL hl h c).toneable hs (h.R_pos.and h.R_le) hL) ha hu
  part_pair := part_pair

end

/-! ## The form on a matched slot -/

section
omit [Request] [Design] [Scene] [Press]
variable [Period] {R c B : ℝ} {χ : ℝ → ℂ} (hχ : Cut χ c R B)

def cloth (c R : ℝ) : ℝ → ℂ := fun t => curtain c R t

include hχ

theorem cue_integral (u : PartVeil) (r : Rake) (y x : Wave) :
    (∫ t in probeSlot c R, χ t * cue u r y x t) =
      ∫ t, inner ℂ ((cloth c R • r.coeff y) t)
        (muted (u.rate r) c R t • (χ • r.coeff x) t) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    by_cases ht : χ t = 0
    · rw [Pi.smul_apply', Pi.smul_apply', ht, zero_mul, zero_smul, smul_zero, inner_zero_right]
    have ht' : |t - c| ≤ 0.0021 * R := by linarith only [hχ.supp t ht, hχ.pos]
    have he : cloth c R t = 1 := by
      rw [cloth, curtain, lip_one _ (by linarith only [hχ.pos]) ht', Complex.ofReal_one]
    rw [cue, Pi.smul_apply', Pi.smul_apply', he, one_smul, muted_eq hχ.pos _ ht',
      smul_comm _ (χ t), inner_smul_right]
  · intro t ht
    rw [slot_iff, not_le] at ht
    rw [hχ.supp.eq_zero ht, zero_mul]

theorem cue_form [KitPt] [TimeAPI] [JointAPI] [BaseAPI]
    {u : PartVeil} {r : Rake} {C K D} (h : Shuttle r u.p C)
    (hh : Heard (muted (u.rate r) c R) R K D)
    {x y : Wave} (hx : Fits (full 2) x) (hy : Fits (full 2) y) :
    ‖∫ t in probeSlot c R, χ t * cue u r y x t‖ ≤ K * √2 *
      ((2 * C * lipCost * (2 * B * X opPath x)) *
      (2 * C * lipCost * (2 * 5000 * X opPath y))) := by
  have cp := curtain_path hχ.pos c
  have hc : Tpath (cloth c R) := cp.map Complex.ofRealCLM
  have hb : T R (cloth c R) ≤ 2 * 5000 :=
    (T_map_one R cp Complex.ofRealCLM (fun _ => (Complex.norm_real _).le)).trans
      ((T_le_atom R cp).trans (curtain_atom hχ.pos hχ.rad.2 c))
  have hs : PathSupp c 1 (cloth c R) := by
    intro t ht
    exact ((curtain_supp hχ.pos c t (fun he => ht (by simp [cloth, he])))).trans
      (by linarith only [hχ.rad.2])
  rw [cue_integral hχ]
  have cn := mul_nonneg (by positivity : (0:ℝ) ≤ 2) h.nonneg
  have cs := mul_nonneg cn lipCost_nonneg
  refine (hh.form (h.path hc hy) (h.path hχ.path hx)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ((h.analysis R hχ.path hχ.supp_one hx).trans ?_)
      ((h.analysis R hc hs hy).trans ?_) (T_nonneg ..) ?_)
      (mul_nonneg hh.K0 (Real.sqrt_nonneg _)))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hχ.norm (Xr_nonneg ..)) cs
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (Xr_nonneg ..)) cs
  · exact mul_nonneg cs (mul_nonneg (mul_nonneg (by positivity) hχ.nonneg) (Xr_nonneg ..))

end

section
omit [Press]
variable {u : Hy PartVeil}

theorem basic_one (hu : PartVeil.Basic u) : Veil.Basic [u] where
  length := by simp only [List.length_cons, List.length_nil]; aprice []
  pieces w hw := by
    have he : Ev (w = u) := by simpa using hw
    refine {
      p_pos := by filter_upwards [he, hu.p_pos] with i h g; rwa [h]
      R_pos := by filter_upwards [he, hu.R_pos] with i h g; rwa [h]
      R_le := by filter_upwards [he, hu.R_le] with i h g; rwa [h]
      high := by filter_upwards [he, hu.high] with i h g; rwa [h]
      periodic := by filter_upwards [he, hu.periodic] with i h g; rwa [h]
      time := by filter_upwards [he, hu.time] with i h g; rwa [h]
      band := by filter_upwards [he, hu.band] with i h g; rwa [h]
      bound := by filter_upwards [he, hu.bound] with i h g; rwa [h]
      lip := by filter_upwards [he, hu.lip] with i h g; rwa [h]
      p_poly := ?_ }
    have h : Ev (w.p = u.p) := he.mono fun h => by rw [h]
    aprice [h, hu.p_poly]

theorem light_one {flow : Hy VFlow} {L : Hy ℝ} (hl : PartVeil.LightOn u flow L) :
    Veil.LightOn [u] flow L := by
  intro w hw s t q hq f hf hs
  have he : Ev (w = u) := by simpa using hw
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (hl s t q hq f hf hs)
  filter_upwards [he] with i h
  rw [h]

end

def nodePair [Period] (c R : ℝ) (χ : ℝ → ℂ) (y z : Wave) : ℂ :=
  ∫ t in probeSlot c R, χ t * sample y z t

section

variable [Kit] [GraphAPI] [Stage] [Harness.Path] [JointAPI] [TimeAPI] [BaseAPI]
  [PressAPI] [RakeData] [RakeBasic] [PocketAPI] [Yard] [RakeDynamics] [RakePositive]

theorem node_form {u : Hy PartVeil} (hu : PartVeil.Basic u)
    {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hl : PartVeil.LightOn u (Ray.flow Yard.dome) L)
    {x y : Hy Wave} (hx : Ev (Fits (full 2) x)) (hy : Ev (Fits (full 2) y))
    {c R : Hy ℝ} {χ : Hy (ℝ → ℂ)} (ht : Timed [u] u.p c R) (hc : HasCut χ c R) :
    ‖nodePair c R χ y (u.op x)‖ ≲[faint] L * X opPath x * X opPath y := by
  have hp := ht.to_scale (by price [hu.high, hu.R_pos, hu.R_le, huge.one_strict])
  let r : Hy Rake := rake u.p R c
  obtain ⟨B, hB, hb⟩ := hc
  obtain ⟨C, hC, hs⟩ := warp_rake hp c
  obtain ⟨K, D, hK, -, hh⟩ := heard (basic_one hu) hL (light_one hl) hp c
  obtain ⟨A, hA, ap, hm⟩ := ht.matches_rake (basic_one hu) hp
  simp only [rate_one] at hh
  simp only [mismatch_cons, mismatch_nil, add_zero] at hm
  have hf : B * A * crest x * crest y + K * √2 *
      ((2 * C * lipCost * (2 * B * X opPath x)) *
      (2 * C * lipCost * (2 * 5000 * X opPath y))) ≲[faint] L * X opPath x * X opPath y := by
    aprice [hB, hA, crest_bound (hx.mono floor2), crest_bound (hy.mono floor2), hC, hK, hL]
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans hf
  have hr : Ev (Continuous (u.rate r)) := cont_part_rate (RakeBasic.structured hp c) hu
  filter_upwards [hx, hy, hb, hs, hh, ap, hm, hr, hu.p_pos, PressAPI.rules, piece_maps hu 1]
    with i hx hy hb hs hh ap hm hr hp hw hz
  exact (norm_le_norm_sub_add ..).trans (add_le_add
    (slot_error hw hp hs.tight (floor2 hx) (floor2 hy) (hz.ap (floor2 hx)) hr hb.pos ap hm
      hb.path.continuous hb.bound)
    (cue_form hb hs hh hx hy))

end

section
omit [Request] [Design] [Scene] [Press]

variable [Period] [TimeAPI] {y z : Wave} (hy : Fits (full 1) y) (hz : Fits (full 1) z)
include hy hz

theorem node_wrap {c R B} {χ : ℝ → ℂ} (hχ : Cut χ c R B) :
    Integrable (fun t => wrap c χ t * sample y z t) timeVol ∧
      (∫ t, wrap c χ t * sample y z t ∂timeVol) = nodePair c R χ y z := by
  let f := fun t => χ t * sample y z t
  have hs : PathSupp c 2 f :=
    fun t h => hχ.supp_one.mono (by norm_num) t (left_ne_zero_of_mul h)
  have he : (fun t => wrap c χ t * sample y z t) = wrap c f := by
    funext t
    rw [wrap, wrap]
    dsimp only [f]
    rw [per_near (sample_per _ _)]
  have hi := (memLp_timeVol (wrap_cont hs
    (hχ.path.continuous.mul (sample_cont hy hz)))).integrable le_rfl
  rw [he, integral_wrap hs hi]
  exact ⟨hi, (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
    rw [slot_iff, not_le] at ht
    simp [f, hχ.supp.eq_zero ht]).symm⟩

theorem tile (s : Finset ℝ) {rad : ℝ → ℝ} {χ : ℝ → ℝ → ℂ}
    (h : ∀ c, ∃ B, Cut (χ c) c (rad c) B)
    (he : ∀ t, ∑ c ∈ s, wrap c (χ c) t = 1) :
    pair y z = ∑ c ∈ s, nodePair c (rad c) (χ c) y z := by
  choose B hB using h
  rw [pair_sample hy hz, ← Finset.sum_congr rfl (fun c _ => (node_wrap hy hz (hB c)).2),
    ← integral_finsetSum _ (fun c _ => (node_wrap hy hz (hB c)).1)]
  simp only [← Finset.sum_mul, he, one_mul]

end

omit [Request] [Design] [Scene] [Press] in
theorem form_of_dense [Period] {D V : Drum} (hD : MMaps (full 1) 1 D)
    (hV : MMaps (full 1) 1 V) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x y, Fits (full 2) x → Fits (full 2) y →
      ‖pair y (V x)‖ ≤ K * X D x * X D y)
    {x} (hx : Fits (full 1) x) : Xdual D (V x) ≤ K * X D x := by
  refine le_of_tendsto_of_tendsto' (tendsto_XdualR D 1 (hx.tendsto_proj.map hV))
    ((tendsto_Xr D 1 hD hx.tendsto_proj).const_mul K) (fun s => ?_)
  have hs := FinSupp.proj_finset s x
  have hn := fun w : Wave => mul_nonneg hK (Xr_nonneg D 1 w)
  refine XdualR_le_fin D 1 hD (hn _) (fun y hy => ?_) (hV.ap (hs.fits _))
  rw [mul_comm]
  exact (h _ _ (hs.fits _) (hy.fits _)).trans
    (mul_le_mul_of_nonneg_left (Xr_le_atom D 1 (hy.fits _)) (hn _))

omit [Request] [Design] [Scene] in
theorem list_form [UIdx] {x y : Wave} {A : ℝ} {v : Veil}
    (h : ∀ u ∈ v, ‖pair y (u.op x)‖ ≤ A) :
    ‖pair y (v.op x)‖ ≤ v.length * A := by
  induction v with
  | nil => simp [Veil.op_nil]
  | cons u v ih =>
    rw [Veil.op_cons, MatOp.add_ap, pair_add_right, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_comm _ 1, add_mul, one_mul]
    exact (norm_add_le ..).trans (add_le_add (h _ (by simp)) (ih (fun _ hu => h _ (by simp [hu]))))

variable [Kit] [GraphAPI] [Stage] [Harness.Path] [JointAPI] [TimeAPI] [BaseAPI]
  [PressAPI] [RakeData] [RakeBasic] [PocketAPI] [Yard] [RakeDynamics] [RakePositive] [Sparse]

theorem regular {u : Hy PartVeil} (hu : PartVeil.Basic u)
    {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hl : PartVeil.LightOn u (Ray.flow Yard.dome) L)
    {x y : Hy Wave} (hx : Ev (Fits (full 2) x)) (hy : Ev (Fits (full 2) y)) :
    ‖pair y (u.op x)‖ ≲[faint] L * X opPath x * X opPath y := by
  obtain ⟨s, rad, χ, h⟩ := dialing (basic_one hu) ⟨hu.p_pos, hu.p_poly⟩
  have hc : Ev (∀ c, ∃ B, Cut (χ c) c (rad c) B) := by
    refine ev_forall.mpr fun c => ?_
    obtain ⟨_, -, he⟩ := h.cut c
    exact he.mono fun hb => ⟨_, hb⟩
  obtain ⟨C, hC, -, hb⟩ := uniform_le faint (fun _ => True)
    (fun c => ‖nodePair c (rad c) (χ c) y (u.op x)‖)
    (fun _ => L * X opPath x * X opPath y)
    (hL.mono fun l _ _ => mul_nonneg (mul_nonneg (zero_le_one.trans l)
      (Xr_nonneg ..)) (Xr_nonneg ..))
    (fun c _ => node_form hu hL hl hx hy (h.timed c) (h.cut c))
  have he : Ev (‖pair y (u.op x)‖ ≤ s.card * (C * (L * X opPath x * X opPath y))) := by
    filter_upwards [hc, h.sum, hx, hy, piece_maps hu 1, hb] with i hc he hx hy hz hb
    rw [tile (floor2 hy) (hz.ap (floor2 hx)) s hc he, ← nsmul_eq_mul]
    exact (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ (fun c _ => hb c trivial))
  aprice [he, h.count, hC]

theorem form {v : Hy Veil} (hv : Veil.Basic v)
    {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hl : Veil.LightOn v (Ray.flow Yard.dome) L)
    {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    Xdual opPath (v.op x) ≲[faint] L * X opPath x := by
  obtain ⟨C, hC, cp, hb⟩ := uniform_le faint
    (fun z : PartVeil × Wave × Wave => z.1 ∈ v ∧ Fits (full 2) z.2.1 ∧ Fits (full 2) z.2.2)
    (fun z => ‖pair z.2.2 (z.1.op z.2.1)‖)
    (fun z => L * X opPath z.2.1 * X opPath z.2.2)
    (hL.mono fun l _ _ => mul_nonneg (mul_nonneg (zero_le_one.trans l)
      (Xr_nonneg ..)) (Xr_nonneg ..))
    (fun z hz => regular (hv.pieces _ (hz.mono (·.1))) hL (hl _ (hz.mono (·.1)))
      (hz.mono (·.2.1)) (hz.mono (·.2.2)))
  have he : Ev (Xdual opPath (v.op x) ≤ (v.length * (C * L)) * X opPath x) := by
    filter_upwards [hx, path_omb.maps, press_maps hv 1, hL, cp, hb] with i hx hD hV l p hb
    refine form_of_dense hD (hV.wmono le_rfl (full.one_le zero_le_one))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg p.le (zero_le_one.trans l))) ?_ hx
    intro y z hy hz
    have hu (u) (hu : u ∈ v) : ‖pair z (u.op y)‖ ≤ C * (L * X opPath y * X opPath z) :=
      hb (u,y,z) ⟨hu, hy, hz⟩
    have hm := list_form hu
    simpa only [mul_assoc] using hm
  refine (Budget.Bound.of_le (.of_forall (XdualR_nonneg ..)) he).trans ?_
  aprice [hv.length, hC]

theorem form_piece {u : Hy PartVeil} (hu : PartVeil.Basic u)
    {L : Hy ℝ} (hL : Ev (1 ≤ L)) (hl : PartVeil.LightOn u (Ray.flow Yard.dome) L)
    {x : Hy Wave} (hx : Ev (Fits (full 1) x)) :
    Xdual opPath (u.op x) ≲[faint] L * X opPath x := by
  simpa only [Veil.op_cons, Veil.op_nil, add_zero] using
    form (basic_one hu) hL (light_one hl) hx

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Path.veilPathThm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Path
