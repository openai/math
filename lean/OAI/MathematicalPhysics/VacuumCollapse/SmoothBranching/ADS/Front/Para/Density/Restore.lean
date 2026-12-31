module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Density.Bin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIDispersionFlake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVFrozen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpatAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Restoring the bin energies at a snapshot

Here is the Hilbert space calculation for our version of ADS. We want to read off transported bin energies
using any of the short-time analyzing frames. And we want to use
*different* frames for the different band pairs in the density.

For this, first split each bin energy exactly into padded band
pairs by radial spectral gates, using a *constant* frequency ratio
depending on the bin label. Then each pairing can be analyzed on
packets:

* By exact spectral radius support we can invoke tightness.
* Freeze each radial filter and the energy test in the bin, so we
  measure the packet coefficients of the wave itself, not a
  filtered wave.
* We can now exploit proximity of bin label and packet label to
  change the frequency ratio into the desired one.

We also need a square-sum estimate for energies assigned at
emission. It comes from the very same calculation for arbitrary
waves, before using proximity. This saves a separate operator
square-root or positivity argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Density

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section
open scoped RealArith

open Micro RM Ultra Years Lamp Null Action Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Tariff Years.TimePrice

theorem cap_sum {I : Type} (s : Finset I) {f : I → ℂ} {C : ℝ}
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ s.card * C := by
  simpa using (norm_sum_le_of_le s h)

abbrev Vec := SField WaveIx

/-- Spatial spectral gate, with ratio k. -/
def hood (p k : ℝ) : Tool :=
  MatOp.diag fun j => bumpBand (k * slam j.1 / p)

/-- A gated pairing. -/
def duo (pq : ℝ × ℝ) (k : ℝ) (y : Vec) : ℂ :=
  pair (hood pq.1 k y) (hood pq.2 k y)

theorem hood_val (p k) (y : Vec) (j) :
    hood p k y j = ↑(bumpBand (k * slam j.1 / p)) * y j :=
  MatOp.diag_ap ..

section

variable [Request] [Design] [Moment] [CutAPI]

theorem duo_sum {G k} (h : 1 ≤ floorP) (hg : G ≤ m ^ (-10 : ℝ)) (hk : k ∈ Icc 1 2)
    {y : Vec} (hy : Fits 1 y) (s : ∀ j, y j ≠ 0 → slam j.1 ∈ Icc (2 * floorP) (G / 4)) :
    ∑ pq ∈ pad G, duo pq k y = ↑(wnorm 1 y ^ 2) := by
  rw [← hy.pair_self]
  simp_rw [duo, hood, MatOp.pair_diag]
  rw [← pair_sum_right]
  congr 1
  funext j
  simp only [Finset.sum_apply, MatOp.dag_diag, MatOp.diag_ap, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, ← Finset.sum_mul, ← Complex.ofReal_sum]
  by_cases e : y j = 0
  · rw [e, mul_zero]
  change (↑(∑ pq ∈ pad G, gate pq k (slam j.1)) : ℂ) * _ = _
  rw [pad_sum h hg hk (s j e), Complex.ofReal_one, one_mul]

end

section

variable [CutAPI]

theorem duo_frame {pq : ℝ × ℝ} (hp : 0 < pq.1) {k} (hk : k ∈ Icc 1 2)
    {r : Rake} (h : r.Tight pq.1) (t : ℝ) (y : Vec) :
    duo pq k y = pair (r.matrix t (hood pq.1 k y)) (r.matrix t (hood pq.2 k y)) := by
  have res : (r.matrix t)† (r.matrix t (hood pq.1 k y)) = hood pq.1 k y := by
    funext j
    rw [h.matrix_resolution, hood_val]
    by_cases e : bumpBand (k * slam j.1 / pq.1) = 0
    · simp [e]
    rw [Rake.rakeDiag_one hp, one_mul]
    have a := bumpBand_support hp e
    have b := slam_pos j.1
    rw [abs_of_nonneg (mul_nonneg (zero_le_one.trans hk.1) b.le)] at a
    constructor <;> rarith [hp, a.1, a.2, le_mul_of_one_le_left b.le hk.1,
      mul_le_mul_of_nonneg_right hk.2 b.le]
  rw [← conj_pair (r.matrix t (hood pq.2 k y)), MatOp.pair_finSupp' (Rake.finite_finSupp _),
    res, conj_pair]; rfl

/-- The corresponding diagonal on packet labels. -/
def hoodTag (r : Rake) (t p k : ℝ) : MatOp r.Label r.Label :=
  MatOp.diag fun j => bumpBand (k * rad (r.pulse t j) / p)

theorem band_norm (x : ℝ) : ‖(↑(bumpBand x) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (bumpBand_mem _).1]
  exact (bumpBand_mem _).2

theorem hood_bd (p k : ℝ) : MBd 1 1 (hood p k) 1 :=
  MBd.diag zero_le_one fun _ => by simpa only [Wt.one_apply, one_mul] using band_norm _

theorem tag_bd (r : Rake) (t p k : ℝ) : MBd 1 1 (hoodTag r t p k) 1 :=
  MBd.diag zero_le_one fun _ => by simpa only [Wt.one_apply, one_mul] using band_norm _

def upBand (x : ℝ) : ℝ := Real.smoothTransition (2 * x) * bumpBand x

theorem upBand_eq {x} (h : 0 ≤ x) : upBand x = bumpBand x := by
  unfold upBand
  by_cases e : bumpBand x = 0
  · rw [e, mul_zero]
  have b := bumpBand_support (x := x) zero_lt_one (by rw [div_one]; exact e)
  rw [abs_of_nonneg h] at b
  rw [Real.smoothTransition.one_of_one_le (by rarith [b.1]), one_mul]

theorem up_cut : RingCut upBand where
  smooth := (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    bumpBand_smooth
  supp := by
    refine ⟨2, one_le_two, fun x h => ?_⟩
    have xp : 0 < x := by
      by_contra! n
      exact left_ne_zero_of_mul h (Real.smoothTransition.zero_of_nonpos (by rarith [n]))
    have b := bumpBand_support (x := x) zero_lt_one
      (by rw [div_one]; exact right_ne_zero_of_mul h)
    rw [abs_of_pos xp] at b
    exact ⟨by rarith [b.1], by rarith [b.2]⟩

theorem ring_hood {p k} (hp : 0 < p) (hk : 0 < k) : ringOp upBand (p / k) = hood p k := by
  unfold ringOp hood
  congr 1; funext j
  rw [upBand_eq (div_nonneg (slam_pos _).le (by positivity)), div_div_eq_mul_div, mul_comm _ k]

omit [CutAPI] in
theorem pulse_rad (r : Rake) (t) (i) : rad (r.pulse t i) = rad (r.mom t i) := by
  rw [Rake.pulse, rad_smul]
  cases (r.side i) <;> simp [Sense.val]

theorem tag_display (r : Rake) (t) {p k} (hp : 0 < p) (hk : 0 < k) :
    r.display t Prod.fst (p / k) (fun _ ξ => upBand (rad ξ) • 1) = hoodTag r t p k := by
  ext ⟨j, a⟩ ⟨i, b⟩
  rw [Rake.display_get, hoodTag, MatOp.diag_get, pulse_rad]
  rw [upBand_eq (rad_nonneg _), rad_smul, abs_of_pos (by positivity), inv_div, div_mul_eq_mul_div]
  by_cases h : j = i
  · subst j
    by_cases e : a = b
    · subst a
      simp [Rake.mom, Rake.side]
    · simp [e, unit]
  · simp [h, unit]

/-- Gate interference. -/
def Clear (r : Rake) (t p k ε : ℝ) : Prop :=
  MBd 1 1 (r.matrix t ⊚ hood p k - hoodTag r t p k ⊚ r.matrix t) ε

end

variable [Request] [Design]

def leakRate [Moment] : ℝ := N ^ (-0.2 : ℝ)
def testCost [Moment] : ℝ := N ^ (0.001 : ℝ)

section

variable [Scene] [Sparse] [RakeData] [SpatAPI] [FreezeAPI] [CutAPI]

theorem clear {p R tc t q k : Hy ℝ}
    (hs : RakeScale p R) (hp : Ev (N ^ (0.6 : ℝ) ≤ p * R))
    (ht : Ev (|t - tc| ≤ 0.003 * R)) (hq : Ev (p ≤ 8 * q)) (hk : Ev (1 ≤ k ∧ k ≤ 2)) :
    Ev (Clear (rake p R tc) t q k leakRate) := by
  have hz : Ev (1 ≤ q / k) := by
    price [hp, hq, hk, hs.R_pos, hs.R_le]
  have cut := up_cut.snap (b := faint) (I := WaveIx) (k := 1) hz 128
  have fr := (FreezeAPI.snap hs ht (.of_forall zero_le_one) hz (.of_forall le_rfl)
    (by price [hz]) cut Prod.fst Prod.fst (.of_forall (by
      intro _ x ξ j i a
      by_contra n
      exact a (by simp [show j ≠ i from fun e => n (congrArg _ e)])))).1
  obtain ⟨c, hc, b⟩ := fr
  have le : Ev (c ≤ leakRate) := by
    unfold leakRate
    unfold rakeWidth at b
    price [b, hp, hq, hk, hs.R_pos, hs.R_le]
  filter_upwards [hc, le, hk, hq, hs.p_pos] with _ hc le hk hq pp
  have qp : 0 < q := by rarith [pp, hq]
  have kp := zero_lt_one.trans_le hk.1
  rw [Clear, ← ring_hood qp kp, ← tag_display _ _ qp kp]
  exact Bd.mono hc le

end

theorem testCost_pos [Moment] : 0 < testCost := Real.rpow_pos_of_pos N_pos _
theorem leakRate_pos [Moment] : 0 < leakRate := Real.rpow_pos_of_pos N_pos _

def blurred [Moment] : ℝ := leakRate * testCost + leakRate
def slip [Moment] : ℝ := blurred * testCost + (testCost + blurred) * blurred

theorem blurred_pos [Moment] : 0 < blurred :=
  add_pos (mul_pos leakRate_pos testCost_pos) leakRate_pos

theorem slip_pos [Moment] : 0 < slip :=
  add_pos (mul_pos blurred_pos testCost_pos) (mul_pos (add_pos testCost_pos blurred_pos) blurred_pos)

section

variable [Scene] [WGeo.Yard] [Cups] [UIdx]

/-- Energy observable in one bin. -/
def cup (i : Cell) (u : ℝ) : Tool :=
  Cups.Y true (bin i) u

def tag (i : Cell) (u : ℝ) (r : Rake) (t : ℝ) : MatOp r.Label r.Label :=
  r.shadow t (y i u)

/-- Gate then frame. -/
def actual (i : Cell) (u : ℝ) (r : Rake) (t p k : ℝ) (x : Vec) : Arr r.Label :=
  r.matrix t (hood p k (cup i u x))

/-- Symbol action. -/
def ideal (i : Cell) (u : ℝ) (r : Rake) (t p k : ℝ) (x : Vec) : Arr r.Label :=
  hoodTag r t p k (tag i u r t (r.matrix t x))

structure Frozen (i : Cell) (u : ℝ) (r : Rake) (t : ℝ) : Prop where
  bound : MBd 1 1 (cup i u) testCost
  freeze : MBd 1 1 (r.matrix t ⊚ cup i u - tag i u r t ⊚ r.matrix t) leakRate

variable [CutAPI] {i : Cell} {u : ℝ} {r : Rake} {t f p k X : ℝ} {x : Vec}

theorem Frozen.actual_bd (h : Frozen i u r t) (tight : r.Tight f) (p k)
    (hx : Ball 1 x X) : Ball 1 (actual i u r t p k x) (testCost * X) := by
  simpa only [one_mul, actual] using
    (tight.matrix_mbd t).ap ((hood_bd p k).ap (h.bound.ap hx))

variable [BaseAPI]

theorem Frozen.diff (h : Frozen i u r t) (tight : r.Tight f)
    (g : Clear r t p k leakRate) (hx : Ball 1 x X) :
    Ball 1 (actual i u r t p k x - ideal i u r t p k x) (blurred * X) := by
  unfold Clear at g
  have a := g.ap (h.bound.ap hx)
  have b := (tag_bd r t p k).ap (h.freeze.ap hx)
  rw [MatOp.sub_ap, (tight.matrix_rowFin t).mul_ap, (Rake.finite_rowFin _).mul_ap] at a
  rw [one_mul, MatOp.sub_ap, (tight.matrix_rowFin t).mul_ap,
    (Rake.finite_rowFin _).mul_ap, map_sub] at b
  rw [blurred, add_mul, mul_assoc]
  simpa only [sub_add_sub_cancel, actual, ideal] using a.add b

theorem Frozen.ideal_bd (h : Frozen i u r t) (tight : r.Tight f)
    (g : Clear r t p k leakRate) (hx : Ball 1 x X) :
    Ball 1 (ideal i u r t p k x) ((testCost + blurred) * X) := by
  rw [add_mul]
  simpa only [sub_sub_cancel] using
    (h.actual_bd tight p k hx).sub (h.diff tight g hx)

theorem Frozen.duo_diff (h : Frozen i u r t) {pq : ℝ × ℝ} (hp : 0 < pq.1)
    (tight : r.Tight pq.1) (hk : k ∈ Icc 1 2)
    (g : Clear r t pq.1 k leakRate) (g' : Clear r t pq.2 k leakRate)
    (hx : Ball 1 x X) :
    ‖duo pq k (cup i u x) -
      pair (ideal i u r t pq.1 k x) (ideal i u r t pq.2 k x)‖ ≤ slip * X ^ 2 := by
  rw [duo_frame hp hk tight t]
  change ‖pair (actual i u r t pq.1 k x) (actual i u r t pq.2 k x) - _‖ ≤ _
  rw [← sub_add_sub_cancel _ (pair (ideal i u r t pq.1 k x) (actual i u r t pq.2 k x)),
    ← pair_sub_left, ← pair_sub_right]
  refine (norm_add_le ..).trans ((add_le_add
    ((h.diff tight g hx).pair_le_one (h.actual_bd tight _ _ hx))
    ((h.ideal_bd tight g hx).pair_le_one (h.diff tight g' hx))).trans ?_)
  unfold slip
  exact le_of_eq (by ring)

end

section

variable [Scene] [WGeo.Yard] [UIdx]

theorem ideal_sum (pq : ℝ × ℝ) (u : ℝ) (r : Rake) (t : ℝ)
    (K : Cell → ℝ) (F : Cell → ℂ) (x : Vec) :
    ∑ i ∈ cells, pair (ideal i u r t pq.1 (K i) x) (ideal i u r t pq.2 (K i) x) * F i =
      quad (r.matrix t x) (fun j => mask pq K F u (r.center t j) (r.pulse t j)) := by
  unfold quad mask
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (t := cells)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ((Rake.finite_fits 1 _).hasSum_pair_one (Rake.finite_fits _ _)).tsum_eq,
    tsum_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ideal, hoodTag, tag, Rake.shadow, MatOp.diag_ap, map_mul, Complex.conj_ofReal,
    Complex.real_smul, gate, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [← Complex.conj_mul']
  ring

end

section
variable [Scene] [WGeo.Yard] [Cups] [UIdx] [RakePt]

/-- Bin-energy reading. -/
def bins (u : ℝ) (F : Cell → ℂ) (x : Vec) : ℂ :=
  ∑ i ∈ cells, wnorm 1 (cup i u x) ^ 2 • F i

/-- Padded frame reading with the multiplier from the bins. -/
def castDay (u G : ℝ) (s : LocalScale) (t : ℝ)
    (K : Cell → ℝ) (F : Cell → ℂ) (x : Vec) : ℂ :=
  ∑ pq ∈ pad G, let r := s.frame pq.1
    quad (r.matrix t x) (fun j => mask pq K F u (r.center t j) (r.pulse t j))

structure Negative (u G : ℝ) (s : LocalScale) (t : ℝ) : Prop where
  lower : 1 ≤ floorP
  upper : G ≤ m ^ (-10 : ℝ)
  cup_bd (i) (hi : i ∈ cells) : MBd 1 1 (cup i u) testCost
  support (i) (hi : i ∈ cells) (x : Vec) (j) (h : cup i u x j ≠ 0) :
    slam j.1 ∈ Icc (2 * floorP) (G / 4)
  tight (pq) (h : pq ∈ pad G) : (s.frame pq.1).Tight pq.1
  freeze (pq) (h : pq ∈ pad G) (i) (hi : i ∈ cells) :
    Frozen i u (s.frame pq.1) t
  clear (pq) (h : pq ∈ pad G) (k) (hk : k ∈ Icc 1 2) :
    Clear (s.frame pq.1) t pq.1 k leakRate ∧ Clear (s.frame pq.1) t pq.2 k leakRate

variable {u G : ℝ} {s : LocalScale} {t : ℝ}

def restorationFee (G : ℝ) : ℝ := (pad G).card * cells.card * (2 * slip)

/-- The restoration estimate, with arbitrary weights and frequency ratios. -/
theorem Negative.restore [BaseAPI] [CutAPI] (h : Negative u G s t)
    {K : Cell → ℝ} {F : Cell → ℂ}
    (hk : ∀ i ∈ cells, K i ∈ Icc 1 2) (hf : ∀ i ∈ cells, ‖F i‖ ≤ 2)
    {x : Vec} {X : ℝ} (hx : Ball 1 x X) :
    ‖bins u F x - castDay u G s t K F x‖ ≤ restorationFee G * X ^ 2 := by
  have e : bins u F x =
      ∑ pq ∈ pad G, ∑ i ∈ cells, duo pq (K i) (cup i u x) * F i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_mul,
      duo_sum h.lower h.upper (hk i hi) ((h.cup_bd i hi).ap hx).fits (h.support i hi x)]
    rfl
  rw [e, castDay, ← Finset.sum_sub_distrib]
  have cost : restorationFee G * X ^ 2 =
      (pad G).card * (cells.card * (slip * X ^ 2 * 2)) := by unfold restorationFee; ring
  rw [cost]
  refine cap_sum _ fun pq hp => ?_
  rw [← ideal_sum, ← Finset.sum_sub_distrib]
  refine cap_sum _ fun i hi => ?_
  rw [← sub_mul, norm_mul]
  obtain ⟨g, g'⟩ := h.clear pq hp _ (hk i hi)
  exact mul_le_mul
    ((h.freeze pq hp i hi).duo_diff (pad_pos hp).1 (h.tight pq hp) (hk i hi) g g' hx)
    (hf i hi) (norm_nonneg _) (mul_nonneg slip_pos.le (sq_nonneg _))

def crowdFee (G : ℝ) : ℝ := restorationFee G + (pad G).card * cap

/-- Square-sum estimate with no proximity hypothesis. -/
theorem Negative.crowd [BaseAPI] [CutAPI] [Pace]
    (o : Optic.Outlook) (h : Negative u G s t)
    {x : Vec} {X : ℝ} (hx : Ball 1 x X) :
    ∑ i ∈ cells, wnorm 1 (cup i u x) ^ 2 ≤ crowdFee G * X ^ 2 := by
  have a := h.restore (K := 1) (F := 1) (fun _ _ => ⟨le_rfl, one_le_two⟩)
    (fun _ _ => by simp) hx
  have b : ‖castDay u G s t 1 1 x‖ ≤ (pad G).card * (X ^ 2 * cap) := by
    refine cap_sum _ fun pq hp => ?_
    have c : wnorm 1 ((s.frame pq.1).matrix t x) ≤ X := by
      simpa using (((h.tight pq hp).matrix_mbd t).ap hx).wnorm_le
    refine (quad_bound _ (C := cap) ?_).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (wnorm_nonneg ..) c 2) cap_pos.le)
    intro j
    rw [← mul_one cap]
    exact mask_bound o _ _ zero_le_one (fun _ _ => by simp) _ _ _
  have e : bins u 1 x = ↑(∑ i ∈ cells, wnorm 1 (cup i u x) ^ 2) := by
    simp [bins, Complex.real_smul]
  rw [e] at a
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  unfold crowdFee
  refine (norm_le_norm_sub_add _ (castDay u G s t 1 1 x)).trans
    ((add_le_add a b).trans (le_of_eq (by ring)))

end

/-! ## Valid reading scales -/

variable [Scene] [Pace]

/-- Scales on which the restoration estimate works. -/
structure Surface (u G : Hy ℝ) (s : Hy LocalScale) (t : Hy ℝ) : Prop where
  hr : Ev (u ∈ hours)
  range : Ev (m⁻¹ * N ^ (-0.001 : ℝ) ≤ G ∧ G ≤ m⁻¹ * N ^ (0.001 : ℝ))
  tracked : Ev (10 ^ 6 * Optic.weHigh true * Real.exp (-sigma * u) ≤ G / 4)
  radius : Ev (m * N ^ (0.95 : ℝ) ≤ s.R ∧ s.R ≤ 1)
  near : Ev (|t - s.c.1| ≤ 0.003 * s.R)

namespace Surface
variable {u G : Hy ℝ} {s : Hy LocalScale} {t : Hy ℝ}
variable (h : Surface u G s t)
include h

variable [Sparse]

theorem padded : Ev (hardPairs G ⊆ pad G) := by
  have b : Ev (floorP ≤ G * N ^ (-0.04 : ℝ)) := by
    unfold floorP; price [h.range]
  exact b.mono hard_pad

theorem scale {p : Hy ℝ} (hp : Ev (p ∈ rack G)) :
    RakeScale p s.R ∧ Ev (N ^ (0.6 : ℝ) ≤ p * s.R) := by
  have p0 := hp.mono rack_pos
  have r0 : Ev (0 < s.R) := by price [h.radius]
  have lo : Ev (floorP ≤ p) := hp.mono fun hp => (rack_mem hp).2.1
  have hi : Ev (p ≤ G) := hp.mono fun hp => (rack_mem hp).2.2
  have high : Ev (N ^ (0.6 : ℝ) ≤ p * s.R) := by
    unfold floorP at lo
    price [lo, h.radius]
  refine ⟨⟨p0, r0, h.radius.mono fun a => a.2, by price [high], ?_⟩, high⟩
  price [p0, hi, h.range, huge.same_poly.1]

theorem room : Ev (1 ≤ floorP ∧ G ≤ m ^ (-10 : ℝ)) := by
  unfold floorP
  price [h.range]

variable [WGeo.Yard] [Cups] [CupsAPI]

theorem touched :
    Ev (∀ i ∈ cells, ∀ (x : Vec) j, cup i u x j ≠ 0 → slam j.1 ∈ Icc (2 * floorP) (G / 4)) := by
  have lo : Ev (2 * floorP ≤ Optic.weLow true * Optic.rho / (10 ^ 6)) := by
    simp only [floorP, Optic.weLow, ite_true, Optic.rho, Optic.nu]; price []
  refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
  filter_upwards [(CupsAPI.y _ (spice hi)).rim, h.hr, h.tracked, lo] with _ r hu g lo x j ne
  obtain ⟨k, hk, -⟩ := exists_of_ap_ne ne
  have e := (r.support u hu j k hk).1
  exact ⟨lo.trans e.1, e.2.trans g⟩

variable [Lamp] [RakeData] [Kit] [Harness.Lower] [Press]
variable [Marker] [CutAPI] [RakeBasic] [FlakeAPI] [SpatAPI] [FreezeAPI]

theorem negative : Ev (Negative u G s t) := by
  have bd : Ev (∀ i ∈ cells, MBd 1 1 (cup i u) testCost) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi =>
      ((Marker.bin _ (spice hi)).and h.hr).mono fun a => a.1 _ a.2
  have a : Ev (∀ pq ∈ pad G, (s.frame pq.1).Tight pq.1 ∧
      (∀ i ∈ cells, Frozen i u (s.frame pq.1) t) ∧
      ∀ k ∈ Icc 1 2, Clear (s.frame pq.1) t pq.1 k leakRate ∧
        Clear (s.frame pq.1) t pq.2 k leakRate) := by
    refine ev_forall.mpr fun pq => ev_imp.mpr fun hp => ?_
    obtain ⟨scale, high⟩ := h.scale (hp.mono fun a => (pad_mem a).1)
    refine ((RakeBasic.structured scale s.c.1).mono fun a => a.toTight).and (Ev.and ?_ ?_)
    · refine ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_
      filter_upwards [bd, hi, FlakeAPI.freezeY scale high h.hr h.near (spice hi)]
        with _ b hi f
      exact ⟨b i hi, f⟩
    · refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_
      exact (clear scale high h.near (by price [scale.p_pos]) hk).and
        (clear scale high h.near (hp.mono fun a => (pad_mem a).2.2.1) hk)
  filter_upwards [bd, h.room, h.touched, a] with _ b r x a
  exact ⟨r.1, r.2, b, x, fun pq hp => (a pq hp).1, fun pq hp => (a pq hp).2.1,
    fun pq hp => (a pq hp).2.2⟩

end Surface

section
omit [Pace]
variable [Sparse] [DyadAPI]

theorem fee_payable (G : Hy ℝ) :
    restorationFee G ≲[faint] N ^ (-0.1 : ℝ) := by
  unfold restorationFee slip blurred leakRate testCost
  price [pad_card G, card]

theorem crowd_payable (G : Hy ℝ) : Ev (crowdFee G ≤ N ^ (2 * b)) := by
  unfold crowdFee
  price [fee_payable G, pad_card G, cap_le]

end

variable [Sparse] [Timing]

theorem surface_exists (u : Hy ℝ) (hu : Ev (u ∈ hours)) :
    ∃ (G : Hy ℝ) (s : Hy LocalScale), Surface u G s 0 := by
  refine ⟨m⁻¹ * N ^ (0.001 : ℝ), ⟨(0, 1), 1⟩, hu, by price [], ?_, ?_, ?_⟩
  · have a : Ev (Real.exp (-sigma * u) ≤ 1) :=
      (sigma_small.and hu).mono fun b =>
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b.1.1.le) b.2.1)
    simp only [Optic.weHigh, ite_true]; price [a]
  · change Ev (_ ≤ 1 ∧ 1 ≤ (1 : ℝ))
    price []
  · exact .of_forall (by intro _; norm_num)

variable [WGeo.Yard] [Cups] [CupsAPI] [Lamp] [RakeData] [Kit] [Harness.Lower] [Press]
variable [Marker] [CutAPI] [RakeBasic] [FlakeAPI] [SpatAPI] [FreezeAPI]
variable [BaseAPI] [DyadAPI] [Optic.Geometry]

def IsBessel [UIdx] : Prop :=
  ∀ u ∈ hours, ∀ x : Vec, Fits 1 x →
    ∑ i ∈ cells, wnorm 1 (cup i u x) ^ 2 ≤ N ^ (2 * b) * wnorm 1 x ^ 2

theorem bessel : Ev IsBessel := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  obtain ⟨G, s, h⟩ := surface_exists u hu
  filter_upwards [Optic.Geometry.bounds, h.negative, crowd_payable G] with _ o n c x hx
  exact (n.crowd o (hx.ball_iff.mpr le_rfl)).trans (mul_le_mul_of_nonneg_right c (sq_nonneg _))

end

/-! ## From bins to packets

We now finish the restoration argument, using the proximity
hypothesis and removing the frequency padding.
-/

open Micro RM Ultra Years Lamp Null Action Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Tariff Years.TimePrice

variable [Request] [Design] [Scene]

section

variable [UIdx] [RakePt] [StagePt]

/-- Packet reading at one band pair. -/
def printPair (s : LocalScale) (pq : ℝ × ℝ) (A : Reading) (t : ℝ) (x : Vec) : ℂ :=
  let r := s.frame pq.1
  quad (r.matrix t x) (fun j => weight pq A t (r.center t j) (r.pulse t j))

/-- Packet energy read on a snapshot. -/
def gallery (s : LocalScale) (G : ℝ) (A : Reading) (t : ℝ) (x : Vec) : ℂ :=
  ∑ pq ∈ hardPairs G, printPair s pq A t x

theorem print_smul (s : LocalScale) (pq : ℝ × ℝ) (A : Reading) (t : ℝ) (a : ℝ) (x : Vec) :
    printPair s pq A t (a • x) = a ^ 2 • printPair s pq A t x := by
  unfold printPair
  dsimp only
  rw [LinearMap.map_smul_of_tower, quad_smul]

variable [CutAPI]

variable {s : LocalScale} {pq : ℝ × ℝ} {A : Reading} {t : ℝ} {x : Vec} {X : ℝ}

theorem print_bound (hp : 0 < pq.1) (hA : Test s A) (hk : ∀ z, 1 ≤ key t z)
    (hx : wnorm 1 ((s.frame pq.1).matrix t x) ≤ X) :
    ‖printPair s pq A t x‖ ≤ X ^ 2 * (m * pq.1) :=
  (quad_bound _ (fun _ => weight_bound hp hA t hk ..)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wnorm_nonneg ..) hx _)
      (mul_nonneg m_pos.le hp.le))

theorem print_diff (hp : 0 < pq.1) (hA : Test s A) (hk : ∀ z, 1 ≤ key t z) (x y : Vec) :
    ‖printPair s pq A t x - printPair s pq A t y‖ ≤
      wnorm 1 ((s.frame pq.1).matrix t (x - y)) *
        (wnorm 1 ((s.frame pq.1).matrix t x) + wnorm 1 ((s.frame pq.1).matrix t y)) *
          (m * pq.1) := by
  rw [map_sub]
  exact quad_diff _ _ (mul_nonneg m_pos.le hp.le) (fun _ => weight_bound hp hA t hk ..)

variable [WGeo.Yard] [Cups] [Pace]

/-- Bad-set hypothesis in every used pair. -/
def Close (u G : ℝ) (s : LocalScale) (t : ℝ) (x : Vec) : Prop :=
  ∀ pq ∈ pad G, let r := s.frame pq.1
    wnorm 1 ((r.onFront true s.R (N ^ (-0.02 : ℝ)) u t)ᶜ.indicator (r.matrix t x))
      ≤ N ^ (-0.1 : ℝ)

def perPair (G X : ℝ) : ℝ :=
  X ^ 2 * small +
    (N ^ (-0.1 : ℝ)) ^ 2 * (cap * 2 + m * G) +
    X ^ 2 * (m * (8 * (G * N ^ (-0.04 : ℝ))))

variable {u G D : ℝ}

theorem Negative.positive [BaseAPI] (h : Negative u G s t)
    (o : Optic.Outlook) (hv : View u s.R) (hD : 0 ≤ D) (hd : UniformKey D)
    (hd' : err D ≤ small) (padOK : hardPairs G ⊆ pad G)
    (hk : ∀ z, key t z ∈ Icc 1 2)
    (hA : Test s A) (hx : Ball 1 x X) (hc : Close u G s t x) :
    ‖bins u (readBin A u) x - gallery s G A t x‖ ≤
      restorationFee G * X ^ 2 + (pad G).card * perPair G X := by
  have lb (z) := (hk z).1
  have hf := fun i hi => read_bound o hv.sig hv.hr hA (i := i) hi
  refine (norm_sub_le_norm_sub_add_norm_sub _ (castDay u G s t (readKey t u) (readBin A u) x) _).trans
    (add_le_add (h.restore (fun i _ => hk (loc i u)) hf hx) ?_)
  classical
  have e : gallery s G A t x =
      ∑ pq ∈ pad G, if pq ∈ hardPairs G then printPair s pq A t x else 0 := by
    rw [← Finset.sum_filter, show (pad G).filter (· ∈ hardPairs G) = hardPairs G by
      ext; exact Finset.mem_filter.trans ⟨And.right, fun hx => ⟨padOK hx, hx⟩⟩]
    rfl
  rw [e, castDay, ← Finset.sum_sub_distrib]
  refine cap_sum _ fun pq hpq => ?_
  obtain ⟨hp, hq⟩ := pad_pos hpq
  have freq := (rack_mem (pad_mem hpq).1).2.2
  have gy := hp.trans_le freq
  have ball : wnorm 1 ((s.frame pq.1).matrix t x) ≤ X := by
    simpa using (((h.tight pq hpq).matrix_mbd t).ap hx).wnorm_le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (printPair s pq A t x) _).trans
    (add_le_add ?_ ?_)
  · rw [printPair, quad_sub]
    have pos := add_nonneg (mul_nonneg cap_pos.le zero_le_two) (mul_nonneg m_pos.le gy.le)
    refine (quad_local _ ((s.frame pq.1).onFront true s.R (N ^ (-0.02 : ℝ)) u t)
      (C := cap * 2 + m * G) ?_ small_pos.le ?_).trans (add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wnorm_nonneg ..) ball _) small_pos.le)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (wnorm_nonneg ..) (hc pq hpq) _) pos))
    · intro j
      exact (norm_sub_le ..).trans (add_le_add
        (mask_bound o _ _ zero_le_two hf ..)
        ((weight_bound hp hA t lb ..).trans (mul_le_mul_of_nonneg_left freq m_pos.le)))
    · rintro j ⟨a, b, z⟩
      exact (approx o hv hD hd hp hq hA t b z).trans hd'
  · split
    · rw [sub_self, norm_zero]
      have := N_pos; have := m_pos; positivity
    · rename_i e
      rw [sub_zero]
      exact (print_bound hp hA lb ball).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pad_extra hpq e) m_pos.le) (sq_nonneg _))

end

variable [Pace] [WGeo.Yard] [Cups] [Lamp] [Kit] [Press] [Span]

namespace Surface

variable {v : Hy Veil} {φ : Hy Signal} {q : Hy ℝ}

theorem raw_fit [FlameAPI] [BaseAPI] (f : Fire true v φ q) (u : Hy ℝ) :
    Ev (Fits 1 (raw true v φ u)) := by
  filter_upwards [(FlameAPI.flicker f).finite] with _ h
  exact (show FinSupp _ from (finite_spat_le (m⁻¹ ^ 2)).subset
    fun i hi => le_of_not_gt (fun g => hi (h u i g))).fits _

variable [Sparse] [RakeData] [FlakeAPI]
variable {u G : Hy ℝ} {s : Hy LocalScale} {t : Hy ℝ} (h : Surface u G s t)

include h

omit [Kit] in
theorem close (f : Fire true v φ q)
    (hf : Ev (Optic.A + |Real.sin u| ≤ s.R * N ^ (2 * Optic.tau))) :
    Ev (Close u G s t (raw true v φ u)) := by
  refine ev_forall.mpr fun pq => ev_imp.mpr fun hp => ?_
  obtain ⟨a, b⟩ := h.scale (hp.mono fun p => (pad_mem p).1)
  exact FlakeAPI.bad a b h.hr h.near hf f

variable [Timing] [Harness.Lower] [Marker] [Stage]
variable [BaseAPI] [DyadAPI] [Optic.Geometry] [CutAPI] [RakeBasic] [SpatAPI] [FreezeAPI]
variable [CovSizeAPI] [FlameAPI] [CupsAPI]

/-- Energy recovery for a hard snapshot. -/
theorem energy (f : Fire true v φ q)
    (hf : Ev (Optic.A + |Real.sin u| ≤ s.R * N ^ (2 * Optic.tau)))
    {A : Hy Reading} (hA : Ev (Test s A)) :
    ‖bins u (readBin A u) (raw true v φ u) -
     gallery s G A t (raw true v φ u)‖ ≲[faint] small := by
  let X : Hy ℝ := wnorm 1 (raw true v φ u)
  have hx : X ≲[faint] 1 := (FlameAPI.flicker f).energy u
  have cost : perPair G X ≲[faint] small := by
    unfold perPair small
    price [hx, h.range, cap_le]
  have e : Ev (‖bins u (readBin A u) (raw true v φ u) -
      gallery s G A t (raw true v φ u)‖ ≤
      restorationFee G * X ^ 2 + (pad G).card * perPair G X) := by
    obtain ⟨D, hD, d⟩ := uniform
    obtain ⟨_, _, k⟩ := CovSizeAPI.law
    have w := view h.hr (by price [h.radius]) (h.radius.mono fun a => a.2) hf
    filter_upwards [h.negative, Optic.Geometry.bounds, w, d, err_le D, h.padded, k, hA,
      raw_fit f u, h.close f hf] with _ n o w d derr pad k a x c
    exact n.positive o w hD d derr pad (fun z => k.bound ..) a (x.ball_iff.mpr le_rfl) c
  unfold small at cost ⊢
  price [cost, hx, e, pad_card G, fee_payable G]

end Surface

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Density
