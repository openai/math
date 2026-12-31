module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Rim.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStationGeo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import Mathlib.Analysis.Calculus.BumpFunction.Convolution -- internal
import Mathlib.Analysis.Calculus.ContDiff.Convolution -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Moving the rim close to H ([V] N2)

Construct the coordinate map from:

* a smooth function f, close in C¹ to the station certificate (via
  periodic mollification on a fundamental domain). Radial derivative
  positive when f ≥ 0.25+d, so every high enough level is a radial
  graph, giving the new spherical levels of radius 1.5-f;
* a clock correction T(f) with T' sufficiently large compared to
  inverse minimum speed of f along future curves at low levels.
  At high levels use the old condition.

Thus `Rim.exists_good`. Proof sections:
* The coordinate map (through `Motion.valid`): chart given f, d and T.
* Clock adjustment (through `Motion.finish`): causality; rim good.
* Periodicity and smoothing: C¹ approximation.
* Construction: choose the data by approximation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl

-- begin internal

namespace Move
open Extensions
open scoped Price

open scoped Accelerate FastAdditive

/-! ## The coordinate map -/

def pt (t : ℝ) (θ : X 3) (r : ℝ) := X.cons t (r • θ)
def dir (x : X 4) := ang (X.tail x)

variable {t r s a b L : ℝ} {θ : X 3} {x y : X 4}

lemma unit_dir (hx : 0 < rad x) : dir x ∈ shell 3 :=
  ang_mem (rad_pos.mp hx)

lemma smooth_dir (hx : 0 < rad x) : CAt ⊤ dir x :=
  (contDiffAt_ang (rad_pos.mp hx)).comp x X.contDiff_tail.contDiffAt

lemma rad_pt (h : θ ∈ shell 3) (hr : 0 ≤ r) : rad (pt t θ r) = r := by
  simp [pt, len_smul, show len θ = 1 from h, abs_of_nonneg hr]

lemma dir_pt (h : θ ∈ shell 3) (hr : 0 < r) : dir (pt t θ r) = θ := by
  simp [pt, dir, ang_smul hr, ang_of_mem h]

lemma pt_dir (x : X 4) : pt (x 0) (dir x) (rad x) = x := by
  simp [pt, dir, rad]

lemma time_pt : pt t θ r 0 = t := X.cons_zero _ _

lemma pt_echo {s : Side} :
    pt (t - s.sign * L) θ r = echo s L (pt t θ r) := by
  rw [echo_eq, pt, pt, ← X.cons_add]
  simp [sub_eq_add_neg]

lemma deriv_pt : HasDerivAt (pt t θ) (X.cons 0 θ) r := by
  apply (hasDerivAt_const r t).xcons
  simpa using (hasDerivAt_id' r).smul_const θ

/-- Would-be radial function; no time conditions yet.
The threshold d leaves room: rim has level 0.25+4d. -/
structure Wheel where
  f : X 4 → ℝ
  d : ℝ
  pos : 0 < d
  small : d < 0.001
  smooth (x : X 4) : CAt ⊤ f x
  rim {x : X 4} : 0.495 ≤ rad x → f x = rad x
  nonzero {x : X 4} : 0.25 + d ≤ f x → 0 < rad x
  slope {x : X 4} : x ∈ tube 1 → 0.25 + d ≤ f x → 0 < fderiv ℝ f x (radial x)

namespace Wheel

variable (w : Wheel)

lemma uphill (h : θ ∈ shell 3) (hr : 0 ≤ r) (hf : 0.25 + w.d ≤ w.f (pt t θ r)) :
    ∃ d > 0, HasDerivAt (fun u => w.f (pt t θ u)) d r := by
  have he := rad_pt (t := t) h hr
  have hp : 0 < r := he ▸ w.nonzero hf
  rcases le_or_gt r 1 with i | i
  · refine ⟨_, w.slope (tube_mem.mpr (he.trans_le i)) hf, ?_⟩
    change HasDerivAt _ (fderiv ℝ _ _ (X.cons 0 (dir (pt t θ r)))) _
    rw [dir_pt h hp]
    exact ((w.smooth _).diff le_top).hasFDerivAt.comp_hasDerivAt r deriv_pt
  · refine ⟨_, one_pos, (hasDerivAt_id' r).congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds i] with u hu
    rw [w.rim, rad_pt h (zero_le_one.trans hu.le)]
    rw [rad_pt h (zero_le_one.trans hu.le)]
    exact le_trans (by norm_num) hu.le

lemma cont (t) (θ) : Continuous (fun r => w.f (pt t θ r)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (w.smooth _).continuousAt.comp deriv_pt.continuousAt

lemma unique (h : θ ∈ shell 3) (ha : 0.25 + w.d ≤ a)
    (hr : 0 ≤ r) (her : w.f (pt t θ r) = a)
    (hs : 0 ≤ s) (hes : w.f (pt t θ s) = a) : r = s := by
  have aux {u v} (hu : 0 ≤ u) (he : w.f (pt t θ u) = a) (huv : u < v) :
      a < w.f (pt t θ v) :=
    OneWay.up huv (w.cont t θ).continuousOn
      (fun _ hx eq => w.uphill h (hu.trans hx.1) (ha.trans_eq eq.symm)) he.ge
  exact le_antisymm
    (le_of_not_gt fun h => (aux hs hes h).ne her.symm)
    (le_of_not_gt fun h => (aux hr her h).ne hes.symm)

lemma large (hx : 0.495 ≤ w.f x) : w.f x = rad x := by
  have ha : 0.25 + w.d ≤ w.f x := by price only [hx, w.small]
  have hp : 0 ≤ w.f x := by price
  have unit := unit_dir (w.nonzero ha)
  refine w.unique (t := x 0) unit ha hp ?_ (rad_nonneg _) (by rw [pt_dir])
  rw [w.rim, rad_pt unit hp]
  exact (rad_pt unit hp).symm ▸ hx

lemma iff_le (ha : 0.495 ≤ a) : w.f x ≤ a ↔ rad x ≤ a := by
  constructor <;> intro h <;> by_contra! j
  · exact j.not_ge ((w.rim (ha.trans j.le)).symm.trans_le h)
  · exact j.not_ge ((w.large (ha.trans j.le)).trans_le h)

def root (t : ℝ) (θ : X 3) (a : ℝ) : ℝ :=
  Classical.epsilon fun r => 0 ≤ r ∧ w.f (pt t θ r) = a

lemma root_spec (h : θ ∈ shell 3) (ha : 0.25 + w.d ≤ a) :
    0 < w.root t θ a ∧ w.f (pt t θ (w.root t θ a)) = a := by
  have lo : w.f (pt t θ 0) < a := by
    by_contra! i
    exact (w.nonzero (ha.trans i)).ne' (rad_pt h le_rfl)
  have hp : 0 ≤ a + 1 := by price only [ha, w.pos]
  have eq := rad_pt (t := t) h hp
  have hi : a ≤ w.f (pt t θ (a + 1)) := by
    rw [w.rim (by rw [eq]; price only [ha, w.pos]), eq]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc hp (w.cont t θ).continuousOn ⟨lo.le, hi⟩
  have s : 0 ≤ w.root t θ a ∧ w.f (pt t θ (w.root t θ a)) = a :=
    Classical.epsilon_spec (p := fun u => 0 ≤ u ∧ w.f (pt t θ u) = a) ⟨r, hr.1, e⟩
  exact ⟨(w.nonzero (s.2.symm ▸ ha)).trans_eq (rad_pt h s.1), s.2⟩

lemma root_echo (h : Periodic w.f L) :
    w.root (t - Side.inner.sign * L) θ a = w.root t θ a := by
  simp [root, pt_echo, h.echo]

end Wheel

/-- Clock function T, keeping old transition at high levels. -/
structure Motion extends Wheel where
  T : ℝ → ℝ
  reg (a : ℝ) : CAt ⊤ T a
  fixed {a : ℝ} : 0.499 ≤ a → T a = a

namespace Motion
open scoped Est

variable (m : Motion)

def out (x : X 4) := pt (m.T (m.f x) - x 0) (dir x) (1.5 - m.f x)
def lev (y : X 4) := 1.5 - rad y
def τ (y : X 4) := m.T (lev y) - y 0
def foot (y : X 4) := m.root (m.τ y) (dir y) (lev y)
def back (y : X 4) := pt (m.τ y) (dir y) (m.foot y)

def chart : Rim where
  R := 1.25 - 4 * m.d
  d := m.d
  ρ x := 1.5 - m.f x
  out := m.out
  back := m.back

lemma echo_out (h : Periodic m.f L) : m.out (echo .inner L x) = echo .outer L (m.out x) := by
  rw [out, h.echo, echo_time, dir, echo_tail, out, ← pt_echo]
  unfold dir
  congr 1
  rw [Side.sign, Side.sign]
  ring

lemma echo_back (h : Periodic m.f L) : m.back (echo .outer L y) = echo .inner L (m.back y) := by
  have l : lev (echo .outer L y) = lev y := by simp [lev]
  have u : m.τ (echo .outer L y) = m.τ y - Side.inner.sign * L := by
    rw [τ, l, echo_time, τ, Side.sign, Side.sign]; ring
  have d : dir (echo .outer L y) = dir y := by simp [dir]
  rw [back, foot, l, u, d, m.root_echo h, pt_echo]
  rfl

lemma smooth_lev (hy : 0 < rad y) : CAt ⊤ lev y :=
  .sub (CAt.const _) (rad_cAt hy)

lemma smooth_τ (hy : 0 < rad y) : CAt ⊤ m.τ y := by
  unfold τ
  have ht := m.reg (lev y)
  have hl := smooth_lev hy
  est

lemma smooth_out (hx : 0 < rad x) : CAt ⊤ m.out x := by
  unfold out pt
  have hf := m.smooth x
  have hd := smooth_dir hx
  have ht := m.reg (m.f x)
  est

lemma back_spec (hy : 0 < rad y) (hl : 0.25 + m.d ≤ lev y) :
    m.f (m.back y) = lev y ∧ m.out (m.back y) = y := by
  have h := m.root_spec (t := m.τ y) (unit_dir hy) hl
  have e : m.f (m.back y) = lev y := h.2
  refine ⟨e, ?_⟩
  rw [out, e, back, foot, dir_pt (unit_dir hy) h.1, time_pt, τ, sub_sub_cancel,
    lev, sub_sub_cancel, pt_dir]

lemma out_spec (hx : 0.25 + m.d ≤ m.f x) (hl : m.f x < 1.5) :
    rad (m.out x) = 1.5 - m.f x ∧ m.back (m.out x) = x := by
  have h := unit_dir (m.nonzero hx)
  have e : rad (m.out x) = _ := rad_pt h (sub_nonneg.mpr hl.le)
  have l : lev (m.out x) = m.f x := by rw [lev, e, sub_sub_cancel]
  have u : m.τ (m.out x) = x 0 := by rw [τ, l, out, time_pt, sub_sub_cancel]
  have a : dir (m.out x) = dir x := dir_pt h (sub_pos.mpr hl)
  have s := m.root_spec (t := x 0) h hx
  have r : m.root (x 0) (dir x) (m.f x) = rad x :=
    m.unique h hx s.1.le s.2 (rad_nonneg _) (by rw [pt_dir])
  exact ⟨e, by rw [back, foot, l, u, a, r, pt_dir]⟩

/-- The radial root depends smoothly on the exterior point.
IFT gives a smooth root `g` locally; identify using uniqueness. -/
lemma smooth_back (hy : 0 < rad y) (hl : 0.25 + m.d < lev y) :
    CAt ⊤ m.back y := by
  have hu := m.smooth_τ hy
  have hd := smooth_dir hy
  suffices CAt ⊤ m.foot y by unfold back pt; est
  let f := fun z : X 4 × ℝ => m.f (pt (m.τ z.1) (dir z.1) z.2) - lev z.1
  have reg : CAt ⊤ f (y, m.foot y) := by
    have := smooth_lev hy
    unfold f pt
    est
    exact m.smooth _
  have he := m.root_spec (t := m.τ y) (unit_dir hy) hl.le
  obtain ⟨d, hd', hs⟩ := m.uphill (unit_dir hy) he.1.le (hl.le.trans_eq he.2.symm)
  obtain ⟨g, hg, hgy, ev, -⟩ :=
    reg.implicit_solution_real le_top (hs.sub_const (lev y)) hd'.ne'
  have hz : f (y, m.foot y) = 0 := sub_eq_zero.mpr he.2
  apply hg.congr_of_eventuallyEq
  filter_upwards [ev,
    continuous_rad.continuousAt.eventually (lt_mem_nhds hy),
    (smooth_lev hy).continuousAt.eventually (lt_mem_nhds hl),
    hg.continuousAt.eventually (lt_mem_nhds (he.1.trans_eq hgy.symm))]
    with z e h1 h2 h3
  obtain ⟨a, b⟩ := m.root_spec (t := m.τ z) (unit_dir h1) h2.le
  exact m.unique (unit_dir h1) h2.le a.le b h3.le (sub_eq_zero.mp (e.trans hz))

lemma out_cross (hx : 0.499 < rad x) : m.out x = cross .inner x := by
  rw [out, m.rim (by price), m.fixed hx.le]
  unfold pt dir ang cross rad
  rw [smul_smul, ← div_eq_mul_inv]
  rfl

lemma back_cross (hy : rad y ∈ Ioo 0 1.001) : m.back y = cross .outer y := by
  have h : rad y ∈ Ioo 0 1.5 := ⟨hy.1, hy.2.trans (by norm_num)⟩
  have r := rad_cross (s := .outer) h
  have l : 0.499 < rad (cross .outer y) := by price only [r, hy]
  have e := m.rim (show 0.495 ≤ _ from le_trans (by norm_num) l.le)
  have a : m.out (cross .outer y) = y :=
    (m.out_cross l).trans (cross_cross (s := .outer) h)
  have lo : 0.25 + m.d ≤ m.f (cross .outer y) := by price only [m.small, e, l]
  have hi : m.f (cross .outer y) < 1.5 := by price only [e, r, h.1]
  exact (congrArg m.back a).symm.trans (m.out_spec lo hi).2

lemma inside : x ∈ m.chart.near ↔ m.f x ≤ 1 ∧ 0.25 + 2 * m.d ≤ m.f x := by
  change (rad x ≤ 1 ∧ 1.5 - m.f x ≤ 1.25 - 4 * m.d + 2 * m.d) ↔ _
  rw [m.iff_le (by norm_num)]
  constructor <;> intro h <;> price

lemma outside : y ∈ m.chart.backSet ↔ lev y ≤ 1 ∧ 0.25 + 2 * m.d ≤ lev y := by
  change (rad y ≤ 1.25 - 4 * m.d + 2 * m.d ∧ 0.5 ≤ rad y) ↔ _
  unfold lev
  constructor <;> intro h <;> price

lemma high (hx : x ∈ m.chart.near) : 0.25 + m.d < m.f x :=
  lt_of_lt_of_le (by price only [m.pos]) (m.inside.mp hx).2

lemma low (hx : x ∈ m.chart.near) : m.f x < 1.5 :=
  lt_of_le_of_lt (m.inside.mp hx).1 (by norm_num)

lemma outer_high (hy : y ∈ m.chart.backSet) : 0.25 + m.d < lev y :=
  lt_of_lt_of_le (by price only [m.pos]) (m.outside.mp hy).2

lemma outer_pos (hy : y ∈ m.chart.backSet) : 0 < rad y :=
  lt_of_lt_of_le (by norm_num) hy.2

lemma valid (hp : Periodic m.f L) : m.chart.Chart L where
  width := m.pos
  lo := by simp only [chart]; price only [m.small]
  hi := by simp only [chart]; price only [m.pos]
  reg x _ := (CAt.const _).sub (m.smooth x)
  periodic x := congrArg (1.5 - ·) (hp x)
  reg_out _ hx := m.smooth_out (m.nonzero (m.high hx).le)
  reg_back _ hy := m.smooth_back (m.outer_pos hy) (m.outer_high hy)
  echo_out _ := m.echo_out hp
  echo_back _ := m.echo_back hp
  maps_out x hx := by
    change m.out x ∈ _
    rw [m.outside, lev, (m.out_spec (m.high hx).le (m.low hx)).1, sub_sub_cancel]
    exact m.inside.mp hx
  maps_back y hy := by
    change m.back y ∈ _
    rw [m.inside, (m.back_spec (m.outer_pos hy) (m.outer_high hy).le).1]
    exact m.outside.mp hy
  radius x hx := (m.out_spec (m.high hx).le (m.low hx)).1
  back_out x hx := by
    filter_upwards [(m.smooth x).continuousAt.eventually
      (Ioo_mem_nhds (m.high hx) (m.low hx))] with z hz
    exact (m.out_spec hz.1.le hz.2).2
  out_back y hy := by
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds (m.outer_pos hy)),
      (smooth_lev (m.outer_pos hy)).continuousAt.eventually (lt_mem_nhds (m.outer_high hy))]
      with z h h'
    exact (m.back_spec h h'.le).2
  over x hx := by
    change _ ↔ 1.5 - m.f x ≤ 1
    constructor
    · intro h
      rw [m.rim (le_trans (by norm_num) h.1)]
      price only [h.1]
    · intro h
      rw [m.large (by price only [h])] at h
      exact ⟨by price only [h], hx⟩
  out_eq x hx := by
    have l : 0.499 < rad x := lt_of_lt_of_le (by norm_num) hx.1
    filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds l)] with z hz
    exact m.out_cross hz
  back_eq y hy := by
    have l : rad y < 1.001 := lt_of_le_of_lt hy.2 (by norm_num)
    filter_upwards [continuous_rad.continuousAt.eventually
      (Ioo_mem_nhds (over_rad hy).1 l)] with z hz
    exact m.back_cross hz

end Motion

/-! ## Clock adjustment -/

def tuck (s : ℝ) := s * Real.smoothTransition (500 * s)

lemma tuck_zero (h : s ≤ 0) : tuck s = 0 := by
  rw [tuck, Real.smoothTransition.zero_of_nonpos (by price), mul_zero]

lemma tuck_smooth : CAt ⊤ tuck s :=
  contDiffAt_id.mul (Real.smoothTransition.contDiff.contDiffAt.comp s
    (contDiffAt_const.mul contDiffAt_id))

lemma tuck_mono : Monotone tuck := by
  intro a b h
  rcases le_or_gt b 0 with j | j
  · rw [tuck_zero j, tuck_zero (h.trans j)]
  exact mul_le_mul h (Real.smoothTransition.monotone (by price))
    (Real.smoothTransition.nonneg _) j.le

/-- New time is clock(f) minus inner time. Push slope up for low levels.
If μ bounds f-speed below then `μ * clock'` will already exceed 1 there. -/
def clock (μ s : ℝ) := s - μ⁻¹ * tuck (0.499 - s)

lemma clock_smooth {μ} : CAt ⊤ (clock μ) s :=
  contDiffAt_id.sub (contDiffAt_const.mul (tuck_smooth.comp s (contDiffAt_const.sub contDiffAt_id)))

lemma clock_deriv {μ : ℝ} (h : 0 < μ) :
    1 ≤ deriv (clock μ) s ∧ (s ≤ 0.496 → 1 < μ * deriv (clock μ) s) := by
  have dt := (tuck_smooth (s := 0.499 - s)).diff le_top
  have ds := hasDerivAt_id' s
  have dd := ds.sub ((dt.hasDerivAt.comp s (ds.const_sub 0.499)).const_mul μ⁻¹)
  change HasDerivAt (clock μ) _ s at dd
  rw [dd.deriv, mul_neg_one, mul_neg, sub_neg_eq_add]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) tuck_mono.deriv_nonneg), ?_⟩
  intro hl
  have de : deriv tuck (0.499 - s) = 1 := by
    refine ((hasDerivAt_id' (0.499 - s)).congr_of_eventuallyEq ?_).deriv
    have k : 0.002 < 0.499 - s := by price only [hl]
    filter_upwards [lt_mem_nhds k] with x hx
    rw [tuck, Real.smoothTransition.one_of_one_le (by price only [hx]), mul_one]
  rw [de, mul_one, mul_add, mul_one, mul_inv_cancel₀ h.ne']
  exact lt_add_of_pos_left _ h

open ER

lemma grad_dot (f : X 4 → ℝ) (x v : X 4) :
    grad4 f x ⬝ᵥ v = fderiv ℝ f x v := by
  rw [dotProduct_comm, fderiv_eq_sum (ι := Fin 4)]
  rfl

lemma Motion.dot (m : Motion) (hx : 0 < rad x) (v : X 4) :
    jac m.out x 0 ⬝ᵥ v = fderiv ℝ m.f x v * deriv m.T (m.f x) - v 0 := by
  change (jac m.out x).mv v 0 = _
  rw [jac_mv]
  exact ((Moves.of_diff ((m.smooth_out hx).diff le_top)).apply 0).eq
    (((Moves.of_diff ((m.smooth x).diff le_top)).deriv
      ((m.reg _).diff le_top).hasDerivAt).sub ((Moves.id x v).apply 0))
    (Eventually.of_forall fun _ => time_pt)

lemma clock_time {g : Mat 4} {σ : X 4} (hg : Temporal g)
    (h : ∀ v : X 4, v 0 = 1 → Future g dtCov v → 0 < σ ⬝ᵥ v) :
    IsTime g dtCov σ := by
  refine hg.isTime_iff.mpr fun v hv hne => ?_
  have hp := Temporal.coord_pos hg hv hne
  have hi := h _ (show ((v 0)⁻¹ • v) 0 = 1 from inv_mul_cancel₀ hp.ne')
    (hv.smul (inv_pos.mpr hp).le)
  rw [dotProduct_smul, smul_eq_mul] at hi
  exact pos_of_mul_pos_right hi (inv_pos.mpr hp).le

variable {k : ℕ∞} {g : Pair} {H : Horizon} {μ δ : ℝ}

/-- If f increases with speed ≥ μ in `near`, the new time will be
future-increasing. Also we test closeness using the cutoff corresponding
to the end of the collar, level 0.25 + 5d. -/
lemma Motion.finish (m : Motion) (hp : Periodic m.f L) (hg : Good k g)
    (hμ : 0 < μ) (ht : m.T = clock μ)
    (fast : ∀ x ∈ tube 1, 0.25 + m.d ≤ m.f x → 0 < gap H x ∧
      ∀ v : X 4, v 0 = 1 → Future (g .inner x) dtCov v → μ ≤ fderiv ℝ m.f x v)
    (close : ∀ x ∈ tube 1, m.f x ≤ 0.25 + 5 * m.d → gap H x < δ) :
    m.chart.Good L (g .inner) H ∧ m.chart.Close H δ := by
  have temporal (x : X 4) (hx : x ∈ m.chart.near) :=
    (hg.good .inner x hx.1).eventually_temporal.self_of_nhds
  refine ⟨{
    m.valid hp with
    time := ?_
    radial := ?_
    room := fun x hx => (fast x hx.1 (m.high hx).le).1
  }, ?_⟩
  · intro x hx
    refine clock_time (temporal x hx) fun v hv hF => ?_
    have hi := (m.high hx).le
    have hs := (fast x hx.1 hi).2 v hv hF
    obtain ⟨h1, h2⟩ := clock_deriv (s := m.f x) hμ
    change 0 < jac m.out x 0 ⬝ᵥ v
    rw [m.dot (m.nonzero hi), hv, ht]
    apply sub_pos.mpr
    rcases le_or_gt (m.f x) 0.496 with h | h
    · exact lt_of_lt_of_le (h2 h) (mul_le_mul_of_nonneg_right hs (zero_le_one.trans h1))
    · have l : 0.495 < m.f x := lt_trans (by norm_num) h
      have e : m.f =ᶠ[𝓝 x] rad :=
        ((m.smooth x).continuousAt.eventually (lt_mem_nhds l)).mono fun _ j => m.large j.le
      have sw := hg.both x hx.1
        (le_trans (by norm_num) (l.le.trans_eq e.self_of_nhds))
      have vn : v ≠ 0 := by rintro rfl; exact zero_ne_one hv
      have sp := sw.speed (m.nonzero hi) (temporal _ hx) hF vn
      change _ < fderiv ℝ rad x v at sp
      rw [hv, ← e.fderiv_eq] at sp
      exact sp.trans_le (le_mul_of_one_le_right (hμ.le.trans hs) h1)
  · intro x hx
    refine clock_time (temporal x hx) fun v hv hF => ?_
    rw [neg_dotProduct, grad_dot]
    have e := ((Moves.const x v 1.5).sub (Moves.of_diff ((m.smooth x).diff le_top))).velocity
    change fderiv ℝ m.chart.ρ x v = _ at e
    rw [e, zero_sub, neg_neg]
    exact hμ.trans_le ((fast x hx.1 (m.high hx).le).2 v hv hF)
  · intro x hx
    apply close x hx.1
    have e := hx.2
    change 1.25 - 4 * m.d - m.d ≤ 1.5 - m.f x at e
    price only [e]

/-! ## Periodicity and smoothing -/

variable {f g' : X 4 → ℝ}

lemma per_diff (h : Periodic f L) : Periodic (fderiv ℝ f) L :=
  Function.Periodic.fderiv_real h

lemma speed_bound (hL : 0 < L) (hg : Good k g) (hp : Periodic (g .inner) L) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ tube 1, ∀ v : X 4, v 0 = 1 →
        Future (g .inner x) dtCov v → ‖v‖ ≤ B := by
  have hc : ContinuousOn (temporalSize ∘ g .inner) (tube 1) := by
    intro x hx
    have h := hg.good .inner x hx
    exact (h.temporal.temporalSize_cont.comp h.smooth.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := ((PeriodCompact.tube hL 1).image
    (fun x => congrArg temporalSize (hp x)) hc).bddAbove
  obtain ⟨B, -, hB⟩ := temporal_norm_le 3 C
  refine ⟨max B 1, le_max_right _ _, fun x hx v hv h => ?_⟩
  have i : temporalSize (g .inner x) ≤ C := hC ⟨_, hx, rfl⟩
  have j := hB _ (hg.good _ x hx).temporal i v h
  rw [hv, mul_one] at j
  exact j.trans (le_max_left _ _)

def round (x : X 4) :=
  rad x * Real.smoothTransition (10 * rad x - 1)

lemma smooth_round (x : X 4) : CAt ⊤ round x := by
  rcases lt_or_ge (rad x) 0.1 with h | h
  · apply (CAt.const 0).congr_of_eventuallyEq
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [round, Real.smoothTransition.zero_of_nonpos (by price), mul_zero]
  · have hr := rad_cAt (k := ⊤) (show 0 < rad x by price)
    exact hr.mul (Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul hr).sub contDiffAt_const))

lemma round_eq (h : 0.49 ≤ rad x) : round x = rad x := by
  rw [round, Real.smoothTransition.one_of_one_le (by price), mul_one]

lemma per_round : Periodic round L := by
  intro x
  change round (echo .inner L x) = _
  rw [round, rad_echo]
  rfl

variable {ε : ℝ}

section

open MeasureTheory
open ContinuousLinearMap (lsmul)
open scoped Convolution

/-- Here it's the factor without compact support that we differentiate. -/
lemma conv_deriv {p : X 4 → ℝ} (hp : Continuous p) (hs : HasCompactSupport p)
    (hf : ContDiff ℝ 1 f) :
    fderiv ℝ (p ⋆[lsmul ℝ ℝ, volume] f) x =
      (p ⋆[lsmul ℝ ℝ, volume] fderiv ℝ f) x := by
  have hf' := hf.continuous_fderiv (by simp)
  let F y z := p z • f (y - z)
  let D y z := p z • fderiv ℝ f (y - z)
  have cont (y) : Continuous (F y) := hp.smul
    (hf.continuous.comp (continuous_const.sub continuous_id'))
  have cont' : Continuous (D x) := hp.smul
    (hf'.comp (continuous_const.sub continuous_id'))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x 1).prod hs).bddAbove_image
    (hf'.comp (continuous_fst.sub continuous_snd)).norm.continuousOn
  change fderiv ℝ (fun y => ∫ z, F y z) x = ∫ z, D x z
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := D)
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (cont y).aestronglyMeasurable)
    ((cont x).integrable_of_hasCompactSupport ?_)
    cont'.aestronglyMeasurable ?_
    (((hp.integrable_of_hasCompactSupport hs).norm).mul_const B) ?_).fderiv
  · change HasCompactSupport (p • (fun y => f (x - y)))
    exact hs.smul_right
  · refine Eventually.of_forall fun z y hy => ?_
    by_cases hz : p z = 0
    · simp [D, hz]
    · exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left
        (hB ⟨(y, z), ⟨hy, subset_tsupport _ hz⟩, rfl⟩) (norm_nonneg _))
  · exact Eventually.of_forall fun z _ _ =>
      ((hasFDerivAt_comp_sub z).mpr
        (hf.differentiable (by simp) _).hasFDerivAt).const_smul (p z)

lemma moll (hf : ∀ x, CAt 1 f x) (hp : Periodic f L)
    {K : Set (X 4)} (hK : IsCompact K) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ u : X 4 → ℝ, (∀ x, CAt ⊤ u x) ∧ Periodic u L ∧
      (∀ x, (∀ y, dist y x < δ → f y = 0) → u x = 0) ∧
      ∀ x ∈ K, dist (f x) (u x) ≤ ε ∧ dist (fderiv ℝ f x) (fderiv ℝ u x) ≤ ε := by
  have reg : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.mpr hf
  have c := reg.continuous
  have d := reg.continuous_fderiv (by simp)
  obtain ⟨r, hr, h⟩ := Metric.mem_uniformity_dist.mp (hK.uniformContinuousAt_of_continuousAt
    _ (fun _ _ => (c.prodMk d).continuousAt) (Metric.dist_mem_uniformity he))
  let b : ContDiffBump (0 : X 4) := {
    rOut := min r δ
    rIn := min r δ / 2
    rIn_pos := by positivity
    rIn_lt_rOut := half_lt_self (by positivity) }
  let p := b.normed volume
  have bp : ContDiff ℝ (↑(⊤ : ℕ∞)) p := b.contDiff_normed
  have sp : HasCompactSupport p := b.hasCompactSupport_normed
  refine ⟨p ⋆[lsmul ℝ ℝ, volume] f, fun x =>
    (sp.contDiff_convolution_left _ bp c.locallyIntegrable).contDiffAt,
    fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    dsimp only
    rw [add_sub_right_comm, hp _]
  · have hx0 := hx x (by rwa [dist_self])
    refine Eq.trans (b.normed_convolution_eq_right ?_) hx0
    intro y hy
    rw [hx0, hx y (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _))]
  · rw [conv_deriv bp.continuous sp reg]
    have near {y} (hy : y ∈ Metric.ball x b.rOut) :
        dist (f y) (f x) ≤ ε ∧ dist (fderiv ℝ f y) (fderiv ℝ f x) ≤ ε := by
      have i : dist x y < r :=
        (dist_comm x y).trans_lt ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _))
      rw [dist_comm, dist_comm (fderiv ℝ f y), ← max_le_iff]
      exact le_of_lt (h i hx)
    rw [dist_comm, dist_comm (fderiv ℝ f x)]
    exact ⟨b.dist_normed_convolution_le c.aestronglyMeasurable (fun _ hy => (near hy).1),
      b.dist_normed_convolution_le d.aestronglyMeasurable (fun _ hy => (near hy).2)⟩
end

/-- Periodic C¹ approximation that's still exactly radius from 0.495 on:
subtract a smooth rounding of radius before mollifying.
Work on a slab, then wrap any given point there. -/
lemma approx (hf : COn 1 f (tube 1)) (hp : Periodic f L) (hL : 0 < L)
    (hr : ∀ x ∈ tube 1, 0.49 ≤ rad x → f x = rad x) (he : 0 < ε) :
    ∃ u : X 4 → ℝ, (∀ x, CAt ⊤ u x) ∧ Periodic u L ∧
      (∀ x, 0.495 ≤ rad x → u x = rad x) ∧
      ∀ x ∈ tube 1, |f x - u x| ≤ ε ∧ ‖fderiv ℝ f x - fderiv ℝ u x‖ ≤ ε := by
  let F x := if rad x ≤ 1 then f x - round x else 0
  have hz (x : X 4) (h : 0.49 ≤ rad x) : F x = 0 := by
    unfold F
    split
    · rw [round_eq h, hr x (by assumption) h, sub_self]
    · rfl
  have reg (x : X 4) : CAt 1 F x := by
    rcases lt_or_ge (rad x) 1 with h | h
    · apply ((hf x h.le).sub ((smooth_round x).lower le_top)).congr_of_eventuallyEq
      filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact ite_eq_left hy.le
    · apply (CAt.const 0).congr_of_eventuallyEq
      have i : 0.49 < rad x := lt_of_lt_of_le (by norm_num) h
      filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds i)] with y hy
      exact hz y hy.le
  have per : Periodic F L := by
    intro x
    change F (echo .inner L x) = _
    simp [F, hp.echo, per_round.echo]
  obtain ⟨u, hu, pu, zu, bd⟩ := moll reg per
    (slab_compact (isCompact_Icc (a := 0) (b := L))) (δ := 0.001) (by norm_num) he
  refine ⟨u + round, fun x => (hu x).add (smooth_round x), ?_, ?_, ?_⟩
  · exact fun x => congrArg₂ (· + ·) (pu x) (per_round x)
  · intro x hx
    rw [Pi.add_apply, round_eq (by price only [hx]), zu, zero_add]
    intro y hy
    apply hz
    have i : |rad y - rad x| ≤ 2 * dist y x := by
      refine (abs_len_sub_len_le _ _).trans ((X.len_tail_le (y - x)).trans ((len_le _).trans ?_))
      rw [dist_eq_norm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    price only [i, hx, hy]
  · intro x hx
    obtain ⟨n, hn⟩ := (PeriodCompact.tube hL 1).slip hx
    have h := bd (echo .inner (n * L) x) hn
    rw [(per.int_mul n).echo, (pu.int_mul n).echo,
      ((per_diff per).int_mul n).echo, ((per_diff pu).int_mul n).echo] at h
    have e : EqOn f (F + round) (tube 1) := by
      intro y hy
      rw [Pi.add_apply]
      unfold F
      rw [ite_eq_left (tube_mem.mp hy), sub_add_cancel]
    have hd := tube_uniqueDiffOn one_pos x hx
    have Dr := (smooth_round x).diff le_top
    have DF := (reg x).diff le_rfl
    have ed : fderiv ℝ f x = fderiv ℝ (F + round) x := by
      rw [← fderivWithin_eq_fderiv hd ((hf _ hx).diff le_rfl),
        ← fderivWithin_eq_fderiv hd (DF.add Dr)]
      exact fderivWithin_congr' e hx
    rw [← Real.dist_eq, ← dist_eq_norm, e hx, ed,
      fderiv_add DF Dr, fderiv_add ((hu x).diff le_top) Dr,
      Pi.add_apply, Pi.add_apply, dist_add_right, dist_add_right]
    exact h

/-! ## Construction -/

/-- First choose d small so that 0.25 + 5d will still be near horizon.
At levels ≥ 0.25 + d/2, certificate speed among unit-time future vectors
is at least c d / 2. So we can take μ = c d / 4 for the new clock.
Finally choose ε so the smooth approximation still has that speed μ
from level 0.25 + d. -/
lemma construct {j : ℕ∞} {c : ℝ}
    (hL : 0 < L) (hg : Good k g) (pg : Periodic (g .inner) L)
    (hH : IsHorizon j .inner (g .inner) univ H)
    (cf : Cert 1 .inner (g .inner) univ H f c) (pf : Periodic f L)
    (hδ : 0 < δ) :
    ∃ r : Rim, r.Good L (g .inner) H ∧ r.Close H δ := by
  have hc := cf.pos
  obtain ⟨B, hB, bound⟩ := speed_bound hL hg pg
  have hB' : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨d, hd, hd'⟩ := exists_between (show 0 < min 0.001 (c * δ / 10) by positivity)
  obtain ⟨small, close⟩ := lt_min_iff.mp hd'
  let μ := c * d / 4
  have hm : 0 < μ := by unfold μ; positivity
  have mc : μ < c :=
    (div_lt_self (mul_pos hc hd) (by norm_num)).trans
      (mul_lt_of_lt_one_right hc (small.trans (by norm_num)))
  obtain ⟨ε, he, he'⟩ := exists_between (show 0 < min (d / 2) (μ / B) by positivity)
  obtain ⟨ed, em⟩ := lt_min_iff.mp he'
  obtain ⟨u, hu, pu, ru, near⟩ := approx
    (fun x hx => cf.reg x trivial hx) pf hL
    (fun x hx => cf.rim x trivial hx) he
  have diff {x v} (hx : x ∈ tube 1) (hv : ‖v‖ ≤ B) :
      fderiv ℝ f x v - fderiv ℝ u x v ≤ μ := by
    let A := fderiv ℝ f x - fderiv ℝ u x
    exact (le_abs_self (A v)).trans ((A.le_opNorm v).trans
      ((mul_le_mul (near x hx).2 hv (norm_nonneg _) he.le).trans
        ((lt_div_iff₀ hB').mp em).le))
  have high {x} (hx : x ∈ tube 1) (hi : 0.25 + d ≤ u x) : 0.25 + d / 2 ≤ f x := by
    price only [ed, hi, (near x hx).1]
  have room {x} (hx : x ∈ tube 1) (hi : 0.25 + d ≤ u x) : 0 < gap H x :=
    (cf.gt trivial hx).mp ((lt_add_of_pos_right _ (half_pos hd)).trans_le (high hx hi))
  have nz {x} (hi : 0.25 + d ≤ u x) : 0 < rad x := by
    rcases le_or_gt (rad x) 1 with h | h
    · exact lt_trans (lt_trans (by norm_num) (hH.range x trivial).1)
        (sub_pos.mp (room h hi))
    exact zero_lt_one.trans h
  have slope {x} (hx : x ∈ tube 1) (hi : 0.25 + d ≤ u x) :
      0 < fderiv ℝ u x (radial x) := by
    have norm : ‖radial x‖ ≤ 1 := by
      rw [radial, X.norm_cons, norm_zero]
      exact max_le zero_le_one ((norm_le_len _).trans_eq (len_ang (rad_pos.mp (nz hi))))
    price only [mc, diff hx (norm.trans hB), cf.slope x trivial hx (room hx hi).le]
  let m : Motion := {
    toWheel := ⟨u, d, hd, small, hu, ru _, nz, slope⟩
    T := clock μ
    reg _ := clock_smooth
    fixed h := by rw [clock, tuck_zero (sub_nonpos.mpr h), mul_zero, sub_zero] }
  refine ⟨_, m.finish pu hg hm rfl ?_ ?_⟩
  · intro x hx hi
    refine ⟨room hx hi, fun v hv hF => ?_⟩
    change μ ≤ fderiv ℝ u x v
    have s := cf.speed x trivial hx (room hx hi).le v hv hF
    rw [Side.sign] at s
    price only [s, mul_le_mul_of_nonneg_left (high hx hi) hc.le,
      diff hx (bound x hx v hv hF), show μ = c * d / 4 from rfl]
  · intro x hx hi
    change u x ≤ 0.25 + 5 * d at hi
    by_contra! h
    price only [cf.bound le_rfl hH trivial hx (hδ.le.trans h),
      mul_le_mul_of_nonneg_left h hc.le, close, ed, hd, hi, (near x hx).1]

end Move

-- end internal

/-- For the given station geometry, choose an enlarged rim arbitrarily close
to H on its future side. -/
public theorem Rim.exists_good {M : ℕ} {α L : ℝ} {g : Pair}
    {H : Side → Horizon} {m : Mark}
    (h : StationOpt M α L g H m) (hM : 100 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : Rim, r.Good L (g .inner) (H .inner) ∧ r.Close (H .inner) δ := /-impl-/ by
  obtain ⟨_, _, cf, pf⟩ := h.cert .inner
  have hk : (1 : ℕ∞) ≤ (↑(M - 10 : ℕ)) := by exact_mod_cast (show 1 ≤ M - 10 by omega)
  exact Move.construct h.pos h.good (h.periodic _) (h.horizon _) (cf.mono hk le_rfl) pf hδ

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
