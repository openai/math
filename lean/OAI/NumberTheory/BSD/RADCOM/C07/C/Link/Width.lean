module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross
import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

/-!
# Link ray sandwich

Given an open upward domain and its extension by a two-axis test factor
(a,b), move out along link increments (a - k x)^2. The ray has a base
offset parameter c which lets us also include a zero-price test shift.
We prove domain inclusions and squeeze a monotone function on the ray,
at small widths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter Topology QMat

structure LinkRay where
  x : ℕ
  a : ℕ
  b : ℕ
  k : ℚ
  c : ℚ

namespace LinkRay

abbrev axis (i : ℕ) : HMat ℕ := HMat.diagId {i}

variable (L : LinkRay)

def dir : HMat ℕ :=
  (unitRow L.a - L.k • unitRow L.x).sq

def test (t : ℚ) : HMat ℕ :=
  (t-L.c) • axis L.a + L.c • axis L.b

def base (d : HMat ℕ) : HMat ℕ :=
  d + L.test 0

def point (d : HMat ℕ) (t : ℚ) : HMat ℕ :=
  L.base d + t • L.dir

theorem dir_step (h : color L.x = color L.a) : L.dir.Step := by
  have hx : (unitRow L.x).Ray (color L.a) := by rw [← h]; exact .unitRow L.x
  exact .sq ((QMat.Graded.unitRow L.a).sub (hx.rat_smul _))

theorem dir_on {S : Finset ℕ} (hx : L.x ∈ S) (ha : L.a ∈ S) : L.dir.On S :=
  ((cols_unitRow ha).sub (show (L.k • unitRow L.x).Cols S from by
    simpa only [Rat.cast_smul_eq_qsmul] using (cols_unitRow hx).smul (L.k : ℝ))).sq

theorem axis_width {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) : (axis i).Width S :=
  (.diagId _ : (axis i).Width {i}).mono (Finset.singleton_subset_iff.mpr hi)

theorem test_width {S : Finset ℕ} (ha : L.a ∈ S) (hb : L.b ∈ S) (t) : (L.test t).Width S :=
  ((axis_width ha).rat_smul _).add ((axis_width hb).rat_smul _)

/-- At parameter t² the ray is sandwiched at split widths; both inequalities
use the same identity with t of either sign. -/
theorem sandwich_id (d : HMat ℕ) (t : ℚ) :
    (d + ((t^2+t)*L.k^2) • axis L.x + L.test (t^2*(1+t))) =
      L.point d (t^2) + t • (t • unitRow L.a + L.k • unitRow L.x).sq := by
  unfold point base test dir axis
  rw [sq_sub, sq_add]
  simp only [sq_rat_smul, cross_rat_smul, rat_smul_cross, sq_unitRow]
  module

theorem sandwich_sup (d : HMat ℕ) (t : ℚ) (ht : 0 ≤ t) :
    L.point d (t^2) ≤ d + ((t^2+t)*L.k^2) • axis L.x + L.test (t^2*(1+t)) := by
  rw [sandwich_id]
  exact le_add_of_nonneg_right (smul_nonneg ht (QMat.sq_nonneg _))

theorem sandwich_inf (d : HMat ℕ) (t : ℚ) (ht : 0 ≤ t) :
    d + ((t^2+ -t)*L.k^2) • axis L.x + L.test (t^2*(1+ -t)) ≤ L.point d (t^2) := by
  rw [show t^2 = (-t)^2 by ring, sandwich_id, neg_smul]
  exact add_le_of_nonpos_right (neg_nonpos.mpr (smul_nonneg ht (QMat.sq_nonneg _)))

variable {L} {S T : Finset ℕ} {D E : Set (HMat ℕ)} {d : HMat ℕ}

theorem eventually_axis (h : Pen.Domain S D) {x : ℕ} (hx : x ∈ S) (hd : d ∈ D) :
    ∀ᶠ t : ℚ in 𝓝 0, d + t • axis x ∈ D := by
  obtain ⟨q,hq,hmem⟩ := h.lower hd
  filter_upwards [eventually_ge_nhds (neg_neg_of_pos hq)] with t ht
  refine h.upper hmem ((h.width hd).add ((axis_width hx).rat_smul _)) ?_
  rw [sub_eq_add_neg, add_le_add_iff_left]
  have hmono : axis x ≤ HMat.diagId S :=
    HMat.diagId_mono (Finset.singleton_subset_iff.mpr hx)
  apply (neg_le_neg (smul_le_smul_of_nonneg_left hmono hq.le)).trans
  rw [← neg_smul]
  exact smul_le_smul_of_nonneg_right ht (HMat.Step.axis x).nonneg

/-- Width domains of a module and its extension by a test. -/
structure Window (L : LinkRay) (S T : Finset ℕ) (D E : Set (HMat ℕ)) : Prop where
  old : Pen.Domain S D
  new : Pen.Domain T E
  sub : S ⊆ T
  hx : L.x ∈ S
  ha : L.a ∈ T
  hb : L.b ∈ T
  color : color L.x = color L.a
  joint {d t} : d ∈ D → 0 < t → d + L.test t ∈ E

namespace Window
variable (w : Window L S T D E)
include w

theorem dir_on : L.dir.On T := L.dir_on (w.sub w.hx) w.ha

theorem dir_step : L.dir.Step := L.dir_step w.color

omit w in
private theorem small (L : LinkRay) (m : ℚ → ℚ) (hm : Tendsto m (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => (t^2 + m t) * L.k^2) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℚ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  simpa using ((ht.pow 2).add hm).mul_const (L.k^2)

/-- Domain inclusion along link ray. -/
theorem mem (hd : d ∈ D) {r : ℚ} (hr : 0 < r) : L.point d r ∈ E := by
  have ht : Tendsto (fun t : ℚ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs := small L (fun t => -t) (by simpa using ht.neg)
  have hsq : Tendsto (fun t : ℚ => t^2) (𝓝[>] 0) (𝓝 0) := by simpa using ht.pow 2
  obtain ⟨t,htp,ht1,htr,hd'⟩ := (eventually_mem_nhdsWithin.and
    ((ht.eventually (eventually_lt_nhds zero_lt_one)).and
      ((hsq.eventually (eventually_le_nhds hr)).and
        (hs.eventually (eventually_axis w.old w.hx hd))))).exists
  change 0 < t at htp
  have hpoint : (L.point d r).Width T :=
    (((w.old.width hd).mono w.sub).add (L.test_width w.ha w.hb _)).add
      ((w.dir_step.width w.dir_on).rat_smul _)
  have hpos : 0 < t^2*(1 + -t) := mul_pos (by positivity) (by rwa [← sub_eq_add_neg, sub_pos])
  refine w.new.upper (w.joint hd' hpos) hpoint ((L.sandwich_inf d t htp.le).trans ?_)
  exact add_le_add_right (smul_le_smul_of_nonneg_right htr w.dir_step.nonneg) _

/-- Limit of the new readings divided by ray parameter.
We assume the old readings continuous along the axis of interest. -/
theorem limit (hd : d ∈ D) (r g : HMat ℕ → ℝ)
    (hr : Tendsto (fun t : ℚ => r (d + t • axis L.x)) (𝓝 0) (𝓝 (r d)))
    (hg : MonotoneOn g E)
    (hjoint : ∀ d t, d ∈ D → 0 < t → g (d + L.test t) = t * r d) :
    Tendsto (fun t : ℚ => g (L.point d (t^2)) / (t : ℝ)^2)
      (𝓝[>] 0) (𝓝 (r d)) := by
  have ht : Tendsto (fun t : ℚ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  let bound (m : ℚ → ℚ) (t : ℚ) : ℝ := (1 + (m t : ℝ)) *
    r (d + ((t^2+m t)*L.k^2) • axis L.x)
  have hb (m) (hm : Tendsto m (𝓝[>] 0) (𝓝 0)) :
      Tendsto (bound m) (𝓝[>] 0) (𝓝 (r d)) := by
    have hcast := (Rat.continuous_coe_real.tendsto 0).comp hm
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hcast).mul (hr.comp (small L m hm))
  have hn : Tendsto (fun t : ℚ => -t) (𝓝[>] 0) (𝓝 0) := by simpa using ht.neg
  have hm := eventually_axis w.old w.hx hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hb _ hn) (hb _ ht) ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin,
      ht.eventually (eventually_lt_nhds zero_lt_one),
      (small L _ hn).eventually hm] with t htp ht1 hd'
    change 0 < t at htp
    have hp : 0 < t^2 * (1+ -t) := mul_pos (by positivity) (by rwa [← sub_eq_add_neg, sub_pos])
    have h := hg (w.joint hd' hp) (w.mem hd (by positivity)) (L.sandwich_inf d t htp.le)
    rw [hjoint _ _ hd' hp] at h
    unfold bound
    push_cast at *
    apply (le_div_iff₀ (by positivity)).mpr
    linear_combination h
  · filter_upwards [eventually_mem_nhdsWithin, (small L _ ht).eventually hm]
      with t htp hd'
    change 0 < t at htp
    have hp : 0 < t^2 * (1+t) := by positivity
    have h := hg (w.mem hd (by positivity)) (w.joint hd' hp) (L.sandwich_sup d t htp.le)
    rw [hjoint _ _ hd' hp] at h
    unfold bound
    push_cast at *
    apply (div_le_iff₀ (by positivity)).mpr
    linear_combination h

end Window

/-- Extracting exact equality in the affine case. -/
theorem affine_of_limit (f : ℚ → ℝ) (r : ℝ)
    (h : Tendsto (fun t : ℚ => f (t^2) / (t : ℝ)^2) (𝓝[>] 0) (𝓝 r))
    (a b : ℝ) (ha : ∀ t, 0 < t → f t = a + t * b)
    {t} (ht : 0 < t) : f t = t * r := by
  have hsq : Tendsto (fun t : ℚ => (t : ℝ)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Rat.continuous_coe_real.tendsto 0).mono_left nhdsWithin_le_nhds).pow 2
  have hzero := (h.mul hsq).sub (hsq.mul_const b)
  rw [show r * 0 - 0 * b = 0 by ring] at hzero
  have ha0 : a = 0 := by
    apply tendsto_nhds_unique tendsto_const_nhds (hzero.congr' _)
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [ha _ (by positivity), div_mul_cancel₀ _ (by positivity)]
    push_cast
    ring
  have hr : b = r := by
    apply tendsto_nhds_unique tendsto_const_nhds (h.congr' _)
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [ha _ (by positivity), ha0, zero_add, div_eq_iff (by positivity)]
    push_cast
    ring
  rw [ha _ ht, ha0, zero_add, hr]

end LinkRay
end OAI.NumberTheory.BSD.RADCOM
