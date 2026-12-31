module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFSpace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocalDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Dyadic envelopes

We bound the Sobolev norms of the weighted pieces by sequences
("envelopes") varying slowly under change of scale. These are
convenient e.g. for localization and Newton estimates. The numerical
majorization uses a dyadic kernel with uniformly summable rows.
We also collect geometry and asymptotic comparisons for the dyadic charts.

Recipe: `WDom.of_charts`, `RDom.charts`. Given fields varying along the
ultrafilter, the weighted norm bound is equivalent to ordinary local
Sobolev bounds in dyadic zooms (`x ↦ f(D x)`, `D` any sequence of dyadic
scales; locally at any standard point — nonzero if zooming to infinity).
Expected size there: `D^weight` times an envelope in the scale index.
See also `RDom.wchart`, which zooms by non-dyadic ratios.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

section
namespace AFWeight

theorem radius_eq (i : ℕ) : radius i = 2 ^ (i-1) := by
  cases i <;> simp [radius]

theorem radius_ge (i : ℕ) : 1 ≤ radius i := by
  rw [radius_eq]; exact one_le_pow₀ (by norm_num)

theorem radius_pos (i : ℕ) : 0 < radius i := lt_of_lt_of_le zero_lt_one (radius_ge i)

theorem radius_pow_pos (i : ℕ) (a : ℝ) : 0 < radius i ^ a :=
  Real.rpow_pos_of_pos (radius_pos _) _

theorem summable_radius {a : ℝ} (ha : a < 0) :
    Summable fun i => radius i ^ a := by
  rw [← summable_nat_add_iff 1]
  apply (summable_geometric_of_lt_one
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) a)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha)).congr
  intro i
  rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
  rfl

def stretch (r : ℝ) := max (r ^ (1/8 : ℝ)) (r ^ (-(1/8) : ℝ))

def Slow (p : ℕ → ℝ) : Prop :=
  ∀ i j, p i ≤ stretch (radius i / radius j) * p j

private def decay (i j : ℕ) : ℝ :=
  (stretch (radius i / radius j))⁻¹

variable {r s : ℝ}

theorem stretch_one : stretch 1 = 1 := by simp [stretch]

theorem stretch_ge (hr : 0 < r) : 1 ≤ stretch r := by
  rcases le_total 1 r with h | h
  · exact (Real.one_le_rpow h (by norm_num : (0 : ℝ) ≤ 1/8)).trans (le_max_left ..)
  · exact (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h
      (by norm_num : (-(1/8) : ℝ) ≤ 0)).trans (le_max_right ..)

theorem stretch_pos (hr : 0 < r) : 0 < stretch r :=
  zero_lt_one.trans_le (stretch_ge hr)

theorem stretch_mul (hr : 0 < r) (hs : 0 < s) :
    stretch (r * s) ≤ stretch r * stretch s := by
  refine max_le ?_ ?_ <;> rw [Real.mul_rpow hr.le hs.le]
  · exact mul_le_mul (le_max_left ..) (le_max_left ..) (Real.rpow_nonneg hs.le _)
      (stretch_pos hr).le
  · exact mul_le_mul (le_max_right ..) (le_max_right ..) (Real.rpow_nonneg hs.le _)
      (stretch_pos hr).le

theorem stretch_inv (hr : 0 < r) : stretch r⁻¹ = stretch r := by
  simp only [stretch, Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv, max_comm]

private theorem ratio_pos (i j : ℕ) : 0 < radius i / radius j :=
  div_pos (radius_pos _) (radius_pos _)

private theorem decay_nn (i j) : 0 ≤ decay i j :=
  (inv_pos.mpr (stretch_pos (ratio_pos i j))).le

private theorem decay_le_one (i j) : decay i j ≤ 1 :=
  inv_le_one_of_one_le₀ (stretch_ge (ratio_pos i j))

private theorem decay_self (i) : decay i i = 1 := by
  rw [decay, div_self (radius_pos _).ne', stretch_one, inv_one]

private theorem decay_slow (i j k) :
    decay k i ≤ stretch (radius i / radius j) * decay k j := by
  rw [decay, decay, ← div_eq_mul_inv, inv_eq_one_div]
  rw [div_le_div_iff₀ (stretch_pos (ratio_pos k i)) (stretch_pos (ratio_pos k j)),
    one_mul, mul_comm]
  simpa only [div_mul_div_cancel₀ (radius_pos i).ne'] using
    stretch_mul (ratio_pos k i) (ratio_pos i j)

open Finset in
private theorem decay_sum :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i (s : Finset ℕ), ∑ j ∈ s, decay i j ≤ C := by
  let f (n : ℤ) := (stretch (2 ^ n))⁻¹
  have hn (n) : 0 ≤ f n := (inv_pos.mpr (stretch_pos (by positivity))).le
  have hp : Summable (fun n : ℕ => f n) := by
    refine ((summable_nat_add_iff 1).mpr
      (summable_radius (by norm_num : (-(1/8) : ℝ) < 0))).of_nonneg_of_le (fun n => hn n) ?_
    intro n
    dsimp only [f]
    rw [Real.rpow_neg (radius_pos _).le, zpow_natCast]
    exact inv_anti₀ (radius_pow_pos _ _) (le_max_left ..)
  have hs : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hp, hp.congr fun n => by dsimp only [f]; rw [zpow_neg, stretch_inv (by positivity)]⟩
  refine ⟨(∑' n, f n) + 1, le_add_of_nonneg_left (tsum_nonneg hn), fun i s => ?_⟩
  have ht : s ⊆ range (s.sup id + 1) :=
    fun _ hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  apply le_trans (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => decay_nn ..)
  let k (j : ℕ) := ((i-1 : ℕ) : ℤ) - j
  have he j : decay i (j+1) = f (k j) := by
    dsimp only [f, k]
    rw [decay, radius_eq i, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    rfl
  rw [sum_range_succ']
  have hi : Function.Injective k := fun _ _ h => Int.ofNat_inj.mp (sub_right_injective h)
  refine add_le_add ?_ (decay_le_one ..)
  simp only [he, ← sum_image hi.injOn]
  exact hs.sum_le_tsum _ fun j _ => hn j

private theorem slow_majorant (m : Mode) :
    ∃ C : ℝ, 0 < C ∧ ∀ q r, SeqLe m q r →
      ∃ p, SeqLe m p (C * r) ∧ Slow p ∧ ∀ i, q i ≤ p i := by
  cases m with
  | sup =>
    refine ⟨1, zero_lt_one, fun q r h => ⟨fun _ => r, ?_, ?_, h.le⟩⟩
    · rw [one_mul]
      exact SeqLe.sup (fun _ => h.nonneg) fun _ => le_rfl
    · exact fun i j => le_mul_of_one_le_left h.nonneg (stretch_ge (ratio_pos i j))
  | l2 =>
    obtain ⟨C, hC, hb⟩ := decay_sum
    have hc := zero_lt_one.trans_le hC
    refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hc, fun q r h => ?_⟩
    let f j i := decay i j * q i ^ 2
    let p j := Real.sqrt (∑' i, f j i)
    have hn (j i) : 0 ≤ f j i := mul_nonneg (decay_nn ..) (sq_nonneg _)
    have hs (j) : Summable (f j) := h.summable.of_nonneg_of_le (hn j)
      (fun i => mul_le_of_le_one_left (sq_nonneg _) (decay_le_one i j))
    have hp (j) : 0 ≤ p j := Real.sqrt_nonneg _
    have he (j) : p j ^ 2 = ∑' i, f j i := Real.sq_sqrt (tsum_nonneg (hn j))
    refine ⟨p, SeqLe.l2 hp (mul_nonneg (Real.sqrt_nonneg _) h.nonneg) ?_, ?_, ?_⟩
    · intro s
      rw [mul_pow, Real.sq_sqrt hc.le]
      simp only [he, ← Summable.tsum_finsetSum (fun i _ => hs i)]
      have hm := mul_le_mul_of_nonneg_left (h.summable.tsum_le_of_sum_le (h.sum rfl)) hc.le
      apply le_trans _ hm
      rw [← h.summable.tsum_mul_left C]
      refine Summable.tsum_le_tsum (fun i => ?_) (summable_sum (fun j _ => hs j))
        (h.summable.mul_left C)
      simp only [f, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hb i s) (sq_nonneg _)
    · intro i j
      have hn' := stretch_ge (ratio_pos i j)
      apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans hn') (hp j))
      rw [mul_pow, he, he, ← (hs j).tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k => ?_) (hs i) ((hs j).mul_left _)
      dsimp only [f]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((decay_slow i j k).trans (mul_le_mul_of_nonneg_right
          (le_self_pow₀ hn' (by decide)) (decay_nn ..))) (sq_nonneg _)
    · intro i
      apply le_of_sq_le_sq _ (hp i)
      rw [he]
      have hm := (hs i).le_tsum i (fun j _ => hn i j)
      simpa only [f, decay_self, one_mul] using hm

open Gauge

/-- External sequence bound for an envelope `p`. -/
def Env (m : Mode) (p : ℋ (ℕ → ℝ)) (a : ℋ ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ Ev (SeqLe m p (C * |a|))

variable {m : Mode} {p : ℋ (ℕ → ℝ)} {a : ℋ ℝ}

namespace Env

theorem nn (h : Env m p a) : Ev (∀ i, 0 ≤ p i) :=
  let ⟨_, _, he⟩ := h
  he.mono (·.nn)

theorem dom (h : Env m p a) (i : ℋ ℕ) : ordinary.Dom (p i) a := by
  obtain ⟨C, -, he⟩ := h
  refine ⟨C, ?_⟩
  evt [he]
  rw [Real.norm_of_nonneg (he.nn i)]
  exact he.le _

theorem mul_right (h : Env m p a) (b : ℋ ℝ) : Env m (fun i => |b| * p i) (a * b) := by
  obtain ⟨C, hc, he⟩ := h
  refine ⟨C, hc, ?_⟩
  evt [he]
  rw [abs_mul, ← mul_assoc, mul_comm _ |b|]
  exact he.mul (abs_nonneg _)

theorem sup (a : ℋ ℝ) : Env .sup (fun _ => |a|) a := by
  refine ⟨1, zero_le_one, Ev.all ?_⟩
  intro
  rw [one_mul]
  exact SeqLe.sup (fun _ => abs_nonneg _) fun _ => le_rfl

theorem geometric (m : Mode) (a : ℋ ℝ) {b : ℝ} (hb : b < 0) :
    Env m (fun i => |a| * radius i ^ b) a := by
  have hs : Summable fun i => (radius i ^ b) ^ 2 :=
    (summable_radius (add_neg hb hb)).congr fun i => by rw [Real.rpow_add (radius_pos i), sq]
  have h := SeqLe.of_summable (fun i => (radius_pow_pos i b).le) hs
  refine ⟨_, h.nonneg, Ev.all ?_⟩
  intro
  rw [mul_comm _ |a|]
  refine SeqLe.mul ?_ (abs_nonneg a)
  exact ⟨h.nn, h.le, fun _ => h.sum rfl⟩

end Env

variable {j : ℕ} {δ : ℝ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℋ (X 3 → E)}

/-- To obtain a global bound, it suffices to control individual pieces by
an envelope. -/
theorem wdom_of_env (hp : Env m p a)
    (h : ∀ i : ℋ ℕ, RDom (hOnSpace j (zone i) E) (piece δ f i) (p i)) :
    WDom m j δ f a := by
  obtain ⟨C, _, he⟩ := hp
  obtain ⟨D, hd, hu⟩ := RDom.uniform (fun i => hOnSpace j (zone i) E)
    (piece δ f) p (fun _ => True) (fun i _ => h i)
  apply RDom.of_const (C := D * C)
  evt [he, hu]
  rw [mul_assoc]
  apply bd_of_seq (he.mul hd.le)
  intro i
  simpa only [abs_of_nonneg (he.nn i)] using hu i trivial

/-- Global control yields a slow envelope. -/
theorem env_of_wdom (h : WDom m j δ f a) :
    ∃ p : ℋ (ℕ → ℝ), Env m p a ∧ Ev (Slow p) ∧
      ∀ i : ℋ ℕ, RDom (hOnSpace j (zone i) E) (piece δ f i) (p i) := by
  obtain ⟨C, hc, he⟩ := h.exists_const
  obtain ⟨D, hd, hm⟩ := slow_majorant m
  have hu : Ev (∃ p, SeqLe m p (D * C * |a|) ∧ Slow p ∧
      ∀ i, (hOnSpace j (zone i) E).Bd (p i) (piece δ f i)) := by
    evt [he]
    rw [mul_assoc]
    obtain ⟨p, h1, h2, h3⟩ := hm _ _ (bd_seq he)
    exact ⟨p, h1, h2, fun i => ⟨space_zonal he.has i, h3 i⟩⟩
  obtain ⟨p, hp⟩ := Ev.exists_iff.mp hu
  exact ⟨p, ⟨D * C, (mul_pos hd hc).le, hp.mono (·.1)⟩, hp.mono (·.2.1),
    fun i => RDom.of_bd (hp.mono (·.2.2 i))⟩

end AFWeight
end

section
namespace AFWeight
open Gauge

/-! ## Dyadic charts -/

theorem isOpen_ball : IsOpen ball :=
  isOpen_lt continuous_len continuous_const

theorem isOpen_annulus : IsOpen annulus :=
  (isOpen_lt continuous_const continuous_len).inter (isOpen_lt continuous_len continuous_const)

theorem isOpen_zone (i : ℕ) : IsOpen (zone i) := by
  cases i
  · exact isOpen_ball
  · exact isOpen_annulus

theorem bounded_zone (i : ℕ) : Bornology.IsBounded (zone i) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun x hx => mem_closedBall_zero_iff.mpr ((norm_le_len x).trans ?_)⟩
  cases i
  · exact le_of_lt hx
  · exact hx.2.le

theorem closure_ann_ne {x} (h : x ∈ closure annulus) : x ≠ 0 :=
  have h0 : 1/2 ≤ len x := closure_minimal (t := {x : X 3 | 1/2 ≤ len x})
    (fun _ hx => hx.1.le) (isClosed_le continuous_const continuous_len) h
  len_pos.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le h0)

/-- Points where a rescaled chart stays nondegenerate. -/
def GoodPt (D : ℋ ℝ) (x : X 3) := x ≠ 0 ∨ ordinary.Dom D 1

theorem zone_fixed (i : ℋ ℕ) : ∃ k : ℕ, Ev (zone i = zone k) := by
  have h : Ev (zone i = zone 0 ∨ zone i = zone 1) := Ev.all (by
    intro
    cases i
    · exact Or.inl rfl
    · exact Or.inr rfl)
  rcases Ev.or_iff.mp h with h | h <;> exact ⟨_, h⟩

theorem goodPt_zone {i : ℋ ℕ} {x : X 3} (hx : Ev (x ∈ closure (zone i))) :
    GoodPt (radius i) x := by
  by_cases h : x = 0
  · right
    apply (Dom.const (1 : ℝ)).congr
    evt [hx]
    revert hx
    cases i
    · exact fun _ => rfl
    · exact fun hx => (closure_ann_ne hx h).elim
  · exact .inl h

private theorem exists_ann (z : X 3) (hz : 1 ≤ len z) :
    ∃ i : ℕ, len ((radius (i+1))⁻¹ • z) ∈ Set.Icc (2/3) (4/3) := by
  obtain ⟨i, hl, hu⟩ := exists_nat_pow_near
    (by linarith : 1 ≤ 3/2 * len z) (by norm_num : (1 : ℝ) < 2)
  refine ⟨i, ?_⟩
  rw [len_smul, abs_of_pos (inv_pos.mpr (radius_pos _)), Set.mem_Icc,
    le_inv_mul_iff₀ (radius_pos _), inv_mul_le_iff₀ (radius_pos _), radius]
  rw [pow_succ] at hu
  constructor
  · linarith only [hl]
  · linarith only [hu]

theorem exists_zone (z : X 3) :
    ∃ i, (radius i)⁻¹ • z ∈ zone i := by
  rcases le_total (len z) 1 with h | h
  · refine ⟨0, ?_⟩
    rw [radius, inv_one, one_smul]
    exact h.trans_lt (by norm_num : (1 : ℝ) < 2)
  · obtain ⟨i, hlo, hhi⟩ := exists_ann z h
    exact ⟨i+1, lt_of_lt_of_le (by norm_num) hlo, lt_of_le_of_lt hhi (by norm_num)⟩

private theorem lim_len {x : ℋ (X 3)} {a b : ℝ}
    (h : Ev (len x ∈ Set.Icc a b)) : ∃ y, len y ∈ Set.Icc a b ∧ Cv x y :=
  exists_cv_mem (s := len ⁻¹' Set.Icc a b)
    ((isCompact_closedBall (0 : X 3) b).of_isClosed_subset
      (isClosed_Icc.preimage continuous_len)
      (fun z hz => mem_closedBall_zero_iff.mpr ((norm_le_len z).trans hz.2))) h

/-- Every sequence of points lies in the interior of some rescaled chart
with standard part still in the chart. -/
theorem exists_chart (z : ℋ (X 3)) :
    ∃ (i : ℋ ℕ) (x : X 3), Ev (x ∈ zone i) ∧ Cv ((radius i)⁻¹ • z) x := by
  have h : Ev (len z ≤ 1 ∨ 1 ≤ len z) := Ev.all (le_total ..)
  rcases Ev.or_iff.mp h with h | h
  · obtain ⟨x, hx, hv⟩ := lim_len (h.mono fun hz => ⟨len_nonneg _, hz⟩)
    exact ⟨0, x, Ev.all (hx.2.trans_lt (by norm_num)),
      by simpa only [radius, inv_one, one_smul] using hv⟩
  · obtain ⟨i, hi⟩ := Ev.exists_iff.mp (h.mono (exists_ann z))
    obtain ⟨x, hx, hv⟩ := lim_len hi
    exact ⟨i+1, x, Ev.all ⟨lt_of_lt_of_le (by norm_num) hx.1,
      lt_of_le_of_lt hx.2 (by norm_num)⟩, hv⟩

/-! ## Comparable scales -/

def bracket (x : X 3) : ℝ := Real.sqrt (1 + len x ^ 2)

theorem bracket_sq (x) : bracket x ^ 2 = 1 + len x ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem bracket_ge (x) : 1 ≤ bracket x :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem bracket_pos (x) : 0 < bracket x :=
  zero_lt_one.trans_le (bracket_ge x)

theorem bracket_smul {d : ℝ} (hd : 0 < d) (x) :
    bracket (d • x) / d = Real.sqrt (d⁻¹ ^ 2 + len x ^ 2) := by
  have h : 0 ≤ bracket (d • x) / d := (div_pos (bracket_pos _) hd).le
  refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) h).mpr ?_ |>.symm
  rw [← sq, div_pow, bracket_sq, len_smul, abs_of_pos hd, mul_pow, add_div,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hd.ne'), one_div, inv_pow]

/-- Positive and comparable. -/
structure Like (r s : ℋ ℝ) : Prop where
  left : Ev (0 < r)
  right : Ev (0 < s)
  cv : ∃ a : ℝ, 0 < a ∧ Cv (r/s) a

variable {r s t : ℋ ℝ}

theorem Like.symm (h : Like r s) : Like s r := by
  obtain ⟨a, ha, hc⟩ := h.cv
  exact ⟨h.right, h.left, a⁻¹, inv_pos.mpr ha,
    Cv.congr_ev (hc.inv₀ ha.ne') (Ev.all (inv_div ..))⟩

theorem Like.trans (h : Like r s) (h' : Like s t) : Like r t := by
  obtain ⟨a, ha, hc⟩ := h.cv
  obtain ⟨b, hb, hd⟩ := h'.cv
  exact ⟨h.left, h'.right, _, mul_pos ha hb,
    Cv.congr_ev (hc.mul hd) (h.right.mono fun hs => div_mul_div_cancel₀ hs.ne')⟩

theorem Like.rpow (h : Like r s) (p : ℝ) : Like (r ^ p) (s ^ p) := by
  obtain ⟨a, ha, hc⟩ := h.cv
  refine ⟨h.left.mono (Real.rpow_pos_of_pos · _), h.right.mono (Real.rpow_pos_of_pos · _),
    a ^ p, Real.rpow_pos_of_pos ha _, Cv.congr_ev (hc.rpow_const (.inl ha.ne')) ?_⟩
  evt [h.left, h.right] with hr hs
  exact Real.div_rpow hr.le hs.le _

theorem Like.dom (h : Like r s) : ordinary.Dom r s := by
  obtain ⟨a, -, hc⟩ := h.cv
  exact ((hc.dom.mul_right s).congr_right (Ev.all (one_mul _))).congr
    (h.right.mono fun hs => div_mul_cancel₀ _ hs.ne')

theorem Like.stretch_dom (h : Like r s) : ordinary.Dom (stretch (r/s)) 1 := by
  obtain ⟨a, ha, hc⟩ := h.cv
  exact (hc.post (f := stretch)
    ((continuousAt_id.rpow_const (.inl ha.ne')).max
      (continuousAt_id.rpow_const (.inl ha.ne')))).dom

variable {i j : ℋ ℕ}

theorem Env.shift {m : Mode} {p : ℋ (ℕ → ℝ)} {a : ℋ ℝ} (h : Env m p a)
    (hs : Ev (Slow p)) (hl : Like (radius i) (radius j)) :
    ordinary.Dom (p i) (p j) := by
  apply ((hl.stretch_dom.mul_right (p j)).congr_right (Ev.all (one_mul _))).mono_left
  evt [h.nn, hs] with nn slow
  rw [Real.norm_of_nonneg (nn i)]
  exact (slow i j).trans (le_abs_self _)

theorem GoodPt.cv_inv {x} (h : GoodPt r x) (hr : Ev (1 ≤ r)) :
    ∃ a : ℝ, Cv r⁻¹ a ∧ (x ≠ 0 ∨ 0 < a) := by
  rcases h with h | h
  · obtain ⟨a, -, hc⟩ := exists_cv_mem (x := r⁻¹) (s := Set.Icc 0 1)
      isCompact_Icc (hr.mono fun hp =>
        ⟨inv_nonneg.mpr (zero_le_one.trans hp), inv_le_one_of_one_le₀ hp⟩)
    exact ⟨a, hc, .inl h⟩
  · obtain ⟨a, hc⟩ := h.exists_cv
    have ha := zero_lt_one.trans_le (hc.mem_closed isClosed_Ici hr)
    exact ⟨a⁻¹, hc.inv₀ ha.ne', .inr (inv_pos.mpr ha)⟩

theorem GoodPt.like {z : ℋ (X 3)} {x} (h : GoodPt r x) (hr : Ev (1 ≤ r))
    (hx : Cv (r⁻¹ • z) x) :
    Like (bracket z) r := by
  obtain ⟨a, hc, ha⟩ := h.cv_inv hr
  have hp : Ev (0 < r) := hr.mono (zero_lt_one.trans_le ·)
  have hlen := hx.post continuous_len.continuousAt
  refine ⟨Ev.all (bracket_pos _), hp, _, ?_,
    Cv.congr_ev (((hc.pow 2).add (hlen.pow 2)).sqrt) ?_⟩
  · rcases ha with ha | ha
    · have : 0 < len x := len_pos.mpr ha
      positivity
    · positivity
  · evt [hp]
    simpa only [smul_inv_smul₀ hp.ne'] using (bracket_smul hp (r⁻¹ • z)).symm

/-- A standard point good in rescaling r has a neighborhood falling in
a single (possibly varying) dyadic zone, at comparable scale. Indeed
the point stays interior even after taking standard part in that zone. -/
theorem GoodPt.cover {x} (h : GoodPt r x) (hr : Ev (1 ≤ r)) :
    ∃ (j : ℋ ℕ) (a : ℝ), 0 < a ∧ Cv (r / radius j) a ∧ Ev (a • x ∈ zone j) := by
  obtain ⟨j, y, hy, hc⟩ := exists_chart (r • x)
  have hg := goodPt_zone (hy.mono fun hp => subset_closure hp)
  have hr' : Like (bracket (r • x)) r :=
    h.like hr (cv_const.congr_ev
      (hr.mono fun hp => (inv_smul_smul₀ (zero_lt_one.trans_le hp).ne' _).symm))
  obtain ⟨a, ha, hv⟩ := (hr'.symm.trans (hg.like (Ev.all (radius_ge _)) hc)).cv
  have he : y = a • x := tendsto_nhds_unique hc
    (Cv.congr_ev (hv.smul (cv_const (a := x))) (Ev.all (by
      intro; rw [smul_smul, div_eq_inv_mul])))
  exact ⟨j, a, ha, hv, he ▸ hy⟩

end AFWeight
end

/-! ## Local criterion for weighted bounds -/

open Gauge AFWeight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : Mode} {n : ℕ} {δ : ℝ} {f : ℋ (X 3 → E)} {a : ℋ ℝ} {p : ℋ (ℕ → ℝ)}

theorem AFWeight.piece_of_charts {i : ℋ ℕ}
    (h : ∀ x, GoodPt (radius i) x →
      LDom n (fun y => f (radius i • y)) x (a * radius i ^ δ)) :
    HDom n (piece δ f i) (zone i) a := by
  obtain ⟨k, hk⟩ := zone_fixed i
  apply RDom.hMono (U := closure (zone k)) _
    (hk.mono fun he => he.symm ▸ subset_closure)
  apply LDom.compact (bounded_zone k).isCompact_closure
  intro x hx
  have hl := h x (goodPt_zone (hk.mono fun he => he.symm ▸ hx))
  apply (hl.smul (Dom.refl (a := radius i ^ (-δ)))).congr_right
  evt []
  rw [Real.rpow_neg (radius_pos _).le, mul_left_comm, inv_mul_cancel₀ (radius_pow_pos _ _).ne',
    mul_one]

/-- To control a field, it suffices to test it in each dyadic
rescaling, locally at every good standard point. -/
theorem WDom.of_charts (hp : Env m p a)
    (h : ∀ (i : ℋ ℕ) x, GoodPt (radius i) x →
      LDom n (fun y => f (radius i • y)) x (p i * radius i ^ δ)) :
    WDom m n δ f a :=
  wdom_of_env hp fun i => piece_of_charts (h i)

private theorem one_chart
    (h : ∀ i : ℋ ℕ, HDom n (piece δ f i) (zone i) (p i))
    {D : ℋ ℝ} (hd : Ev (1 ≤ D)) {x} (hg : GoodPt D x) :
    ∃ i : ℋ ℕ, Like (radius i) D ∧ LDom n (fun y => f (D • y)) x (p i * D ^ δ) := by
  obtain ⟨i, r, hr, hc, hx⟩ := hg.cover hd
  obtain ⟨k, hk⟩ := zone_fixed i
  have hx' : r • x ∈ zone k :=
    Ev.const_iff.mp ((hx.and hk).mono fun ⟨h1, h2⟩ => h2 ▸ h1)
  have hl : LDom n (piece δ f i) (r • x) (p i) :=
    ⟨_, (isOpen_zone k).mem_nhds hx',
      (h i).hMono (hk.mono fun he => he.symm.le)⟩
  have like : Like (radius i) D := Like.symm
    ⟨hd.mono (zero_lt_one.trans_le ·), Ev.all (radius_pos _), _, hr, hc⟩
  refine ⟨i, like, ?_⟩
  apply (((hl.dilate hc hr.ne').smul (like.rpow δ).dom).congr_right
    (Ev.all (mul_comm ..))).congr
  evt []
  funext y
  rw [Pi.smul_apply, piece, smul_smul, ← Real.rpow_add (radius_pos _), add_neg_cancel,
    Real.rpow_zero, one_smul, smul_smul, mul_div_cancel₀ _ (radius_pos _).ne']

/-- Converse of `WDom.of_charts`, with an envelope slowly varying in scale. -/
theorem RDom.charts (h : WDom m n δ f a) :
    ∃ p : ℋ (ℕ → ℝ), Env m p a ∧ Ev (Slow p) ∧
      ∀ (i : ℋ ℕ) x, GoodPt (radius i) x →
        LDom n (fun y => f (radius i • y)) x (p i * radius i ^ δ) := by
  obtain ⟨p, hp, hs, hb⟩ := env_of_wdom h
  refine ⟨p, hp, hs, fun i x hx => ?_⟩
  obtain ⟨_, hl, hf⟩ := one_chart hb (Ev.all (radius_ge _)) hx
  exact hf.trans ((hp.shift hs hl).mul_right _)

/-- When approximating a fixed field we want a fixed envelope for dominated convergence. -/
theorem AFWeight.charts_const {f : X 3 → E} (h : (space m n δ E).Has f) :
    ∃ p : ℕ → ℝ, Env m p 1 ∧ ∀ (i : ℋ ℕ) x, GoodPt (radius i) x →
      LDom n (fun y => f (radius i • y)) x (p i * radius i ^ δ) := by
  obtain ⟨C, _, hC⟩ := slow_majorant m
  obtain ⟨p, hp, hs, hm⟩ := hC _ _ (Mode.seq h)
  have he : Env m p 1 := ⟨_, hp.nonneg, Ev.all (by simpa using hp)⟩
  refine ⟨p, he, fun i x hx => ?_⟩
  have hb (k : ℋ ℕ) : HDom n (piece δ f k) (zone k) (p k) :=
    RDom.of_bd (Ev.all ⟨space_zonal h _, hm _⟩)
  obtain ⟨_, hl, hf⟩ := one_chart hb (Ev.all (radius_ge _)) hx
  exact hf.trans ((he.shift (Ev.all hs) hl).mul_right _)

theorem WDom.of_sup
    (h : ∀ (i : ℋ ℕ) x, GoodPt (radius i) x →
      LDom n (fun y => f (radius i • y)) x (a * radius i ^ δ)) :
    WDom .sup n δ f a :=
  WDom.of_charts (Env.sup a) fun i x hx =>
    (h i x hx).trans (Dom.refl.abs_right.mul_right _)

theorem RDom.wchart (h : WDom m n δ f a) {D : ℋ ℝ} (hd : Ev (1 ≤ D))
    {x} (hg : GoodPt D x) :
    LDom n (fun y => f (D • y)) x (a * D ^ δ) := by
  obtain ⟨_, hp, -, hb⟩ := env_of_wdom h
  obtain ⟨i, -, hf⟩ := one_chart hb hd hg
  exact hf.trans ((hp.dom i).mul_right _)

theorem RDom.wdyad (h : WDom m n δ f a) {i : ℋ ℕ} {x} (hg : GoodPt (radius i) x) :
    LDom n (fun y => f (radius i • y)) x (a * radius i ^ δ) :=
  h.wchart (Ev.all (radius_ge _)) hg

theorem WDom.of_sup_zero (h : ∀ (i : ℋ ℕ) x, GoodPt (radius i) x →
      LDom n (fun y => f (radius i • y)) x a) :
    WDom .sup n 0 f a :=
  WDom.of_sup fun i x hx => (h i x hx).congr_right
    (Ev.all (by intro; rw [Real.rpow_zero, mul_one]))

theorem RDom.wdyad_zero (h : WDom m n 0 f a) {i : ℋ ℕ} {x} (hg : GoodPt (radius i) x) :
    LDom n (fun y => f (radius i • y)) x a :=
  (h.wdyad hg).congr_right (Ev.all (by intro; rw [Real.rpow_zero, mul_one]))

theorem RDom.wloc (h : WDom m n δ f a) (x) : LDom n f x a := by
  have hg : GoodPt 1 x := .inr Dom.refl
  simpa only [one_smul, Real.one_rpow, mul_one] using h.wchart (Ev.all le_rfl) hg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
