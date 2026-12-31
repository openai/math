module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalLatitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchFlipData
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Outer seams — doors

A door encodes the two seams used to enter the past and future quiet caps at
the outer end of the cylinder, with Cauchy data and quiet-leg certificates.
Here we specify *anchor doors*, before the splice. Compare Za and Ak1.

As on quiet caps, Cauchy data on each seam use outward orientation, i.e.,
for the minus (past) seam, **opposite** to that of increasing cylinder time.
We use physical Cartesian `X` coordinates on the cylinder, and its spatial
coordinates `y` parametrize each seam, also serving as the quiet bottom coordinates.
The central opening is specified by a radial section at one fixed expanding
chamber time. On the seam this corresponds to physical `X` time `Q` near the
section, well within the horizontal plateau. We normalize the band's label
so that, on that piece, it expresses the gap measured in **chamber radius**.

Both graphs are horizontal in the center and in the exterior. Thus in the punctured center
the future seam cuts across constant latitude levels transversally, even though
in the X chart it is just horizontal. We compare `marker` to chamber radius there;
once we leave the plateau, the marker is well in the quiet zone. We also verify
that, as long as the bend is gentle relative to cone speeds, both seams are
spacelike even when translated in the whole closed slab between them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

@[expose] public section

noncomputable section
section
namespace Door

open Filter Set Real
open scoped Topology ContDiff

/-- Radius at which the bend starts, time offset, and seam height.
At height `u` the future plateau is the disk at constant time `ℓ + u`;
the past plateau is its reflected image across time `ℓ`. -/
structure Pattern where
  B : ℝ
  ℓ : ℝ
  u : ℝ

def bump (B : ℝ) (y : V 3) : ℝ :=
  Real.smoothTransition (2 - rad y / B)

/-- Section radii in chamber coordinates, on the unit sphere. -/
abbrev Section := V 3 → ℝ

def InBand (r : Section) : Prop :=
  ∀ x, rad x = 1 → r x ∈ Ioo 0.136 0.183

namespace Pattern

variable (P : Pattern)

structure Good : Prop where
  pos : 0 < P.u
  small : |P.ℓ| < 0.001 * P.u
  large : 2 * P.u < P.B

def D := 3 * P.B

def Q := P.ℓ + P.u

def T := log P.Q

def plus (y : V 3) := P.ℓ + P.u * bump P.B y

def minus (y : V 3) := P.ℓ - P.u * bump P.B y

def plusChart (p : V 4) := tx (P.plus (sp p) + p 0) (sp p)

def minusChart (p : V 4) := tx (P.minus (sp p) - p 0) (sp p)

variable (g : V 4 → Mat 4 4)

def plusMetric := Coord.pullback P.plusChart g

def minusMetric := Coord.pullback P.minusChart g

/-- Both flattening times increasing across the closed slab in X. -/
def Upright : Prop :=
  ∀ x, x ≠ 0 → x 0 ∈ Icc (P.minus (sp x)) (P.plus (sp x)) →
    (Cone.ofSlice (g x)).temporal (grad (fun p => p 0 - P.plus (sp p)) x) ∧
    (Cone.ofSlice (g x)).temporal (grad (fun p => p 0 - P.minus (sp p)) x)

/-- Radius threshold minus the chamber radius at the corresponding point
on the *virtual* horizontal disk (algebraically continued off the plateau).
The value at the center is only chosen for its sign. -/
def marker (r : Section) (y : V 3) : ℝ :=
  if y = 0 then -1
  else r (angle y) - rad (Cyl.ofDisk (P.Q⁻¹ • y))

/-- Gap label normalized to a quiet-cap band centered at `a / 2`. -/
def alpha (r : Section) (a : ℝ) (y : V 3) := P.marker r y + a / 2

def sectionAt (H : RadGraph) : Section := fun y => H.r (P.T, y)

def scale (c : ℝ) : Pattern := ⟨c * P.B, c * P.ℓ, c * P.u⟩

end Pattern

/-- Data, mass and static-end radius for both seams. -/
structure Legs where
  m : ℝ
  R : ℝ
  plus : Data
  minus : Data

/-- Common-leg properties. -/
structure Common (P : Pattern) (d : Legs) : Prop where
  mass : 0 < d.m
  room : 4 * P.D < d.R
  join (y) : 0.7 * P.D ≤ rad y → d.plus y = d.minus.flipK y
  static (y) : d.R / 2 ≤ rad y → d.minus y = Data.schwarzschild d.m y

/-- Weak door: quiet certificates and Cauchy agreement through radius `D₀`
(`P.D` or `2 * P.D`). -/
structure Weak (k : ℕ∞ω) (g : V 4 → Mat 4 4)
    (P : Pattern) (d : Legs) (r : Section) (a D₀ : ℝ) : Prop
    extends Common P d where
  past : ∃ c K v, Quiet.Past k d.m d.R d.minus c K v
  future : ∃ c K h, Quiet.Future k d.m d.R d.plus (P.alpha r a) a c K h
  minus (y) : rad y ≤ D₀ → d.minus =ᶠ[𝓝 y] Coord.sliceData (P.minusMetric g) 0
  plus (y) : rad y ≤ D₀ → 0 ≤ P.alpha r a y →
    d.plus =ᶠ[𝓝 y] Coord.sliceData (P.plusMetric g) 0

/-- Initial door, given alongside a strict anchor horizon. -/
structure Anchor (k : ℕ∞ω) (g : V 4 → Mat 4 4)
    (P : Pattern) (r : Section) (a : ℝ) : Prop where
  good : P.Good
  upright : P.Upright g
  width : a ∈ Ioo 0 0.0001
  legs : ∃ d, Weak k g P d r a (2 * P.D)

end Door
end

section

open Door
open scoped ContDiff

/-- Record of a chosen door at the anchor. -/
class Front where
  P : Pattern
  r : Section
  a : ℝ

structure FrontValid [Front] (k : ℕ) (g : V 4 → Mat 4 4) : Prop where
  anchor : Anchor k g Front.P Front.r Front.a
  inBand : InBand Front.r
  cd (x) : x ≠ 0 → ContDiffAt ℝ k (Front.r ∘ angle) x

end

namespace Door
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Real Cyl
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

variable {P : Pattern} {B a c : ℝ} {y : V 3} {x p : V 4} {r : Section} {k : ℕ∞ω}

/-! ## Basic geometry of seams -/

lemma bump_nonneg (B : ℝ) (y : V 3) : 0 ≤ bump B y := smoothTransition.nonneg _

lemma bump_le_one (B : ℝ) (y : V 3) : bump B y ≤ 1 := smoothTransition.le_one _

lemma bump_one (hB : 0 < B) (hy : rad y ≤ B) : bump B y = 1 := by
  apply smoothTransition.one_of_one_le
  rw [le_sub_comm, div_le_iff₀ hB]
  norm_num; exact hy

lemma bump_zero (hB : 0 < B) (hy : 2 * B ≤ rad y) : bump B y = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hB).mpr hy))

lemma cd_bump (hB : 0 < B) : ContDiff ℝ ∞ (bump B) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y = 0
  · subst y
    have h : rad (0 : V 3) < B := rad_zero.symm ▸ hB
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_rad.continuousAt.eventually (eventually_lt_nhds h)] with y hy
    exact bump_one hB hy.le
  exact smoothTransition.contDiff.contDiffAt.comp y
    (contDiffAt_const.sub ((contDiffAt_rad hy).div_const B))

lemma bump_scale (hc : 0 < c) (B : ℝ) (y : V 3) : bump (c * B) (c • y) = bump B y := by
  rw [bump, rad_smul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne', bump]

namespace Pattern
open Cone.Extensions

section Scale
variable (P)

lemma scale_D (c : ℝ) : (P.scale c).D = c * P.D := mul_left_comm _ _ _

lemma scale_Q (c : ℝ) : (P.scale c).Q = c * P.Q := (mul_add _ _ _).symm

lemma scale_plus (hc : 0 < c) (y : V 3) : (P.scale c).plus (c • y) = c * P.plus y := by
  simp only [plus, scale, bump_scale hc, mul_add, mul_assoc]

lemma scale_minus (hc : 0 < c) (y : V 3) : (P.scale c).minus (c • y) = c * P.minus y := by
  simp only [minus, scale, bump_scale hc, mul_sub, mul_assoc]

lemma scale_plusChart (hc : 0 < c) (p : V 4) :
    (P.scale c).plusChart (c • p) = c • P.plusChart p := by
  simp only [plusChart, sp_smul, scale_plus P hc, Pi.smul_apply, smul_eq_mul, ← tx_smul, mul_add]

lemma scale_minusChart (hc : 0 < c) (p : V 4) :
    (P.scale c).minusChart (c • p) = c • P.minusChart p := by
  simp only [minusChart, sp_smul, scale_minus P hc, Pi.smul_apply, smul_eq_mul, ← tx_smul, mul_sub]

lemma scale_marker (hc : 0 < c) (r : Section) (y : V 3) :
    (P.scale c).marker r (c • y) = P.marker r y := by
  by_cases h : y = 0
  · simp [h, marker]
  simp only [marker, ite_eq_right h, ite_eq_right (smul_ne_zero hc.ne' h), angle_smul hc, scale_Q,
    mul_inv_rev, mul_smul, inv_smul_smul₀ hc.ne']

lemma scale_alpha (hc : 0 < c) (r : Section) (a : ℝ) (y : V 3) :
    (P.scale c).alpha r a (c • y) = P.alpha r a y := by simp only [alpha, scale_marker P hc]

end Scale

lemma marker_zero (P : Pattern) (r : Section) : P.marker r 0 = -1 := ite_eq_left rfl

/-! ## Seam ranges -/

namespace Good

variable (h : P.Good)
include h

lemma B_pos : 0 < P.B := (mul_pos (by norm_num) h.pos).trans h.large

lemma D_pos : 0 < P.D := mul_pos (by norm_num) h.B_pos

lemma Q_pos : 0 < P.Q := by
  unfold Q
  linarith only [h.pos, (abs_lt.mp h.small).1]

lemma Q_lt : P.Q < 2 * P.u := by
  unfold Q
  linarith only [h.pos, (abs_lt.mp h.small).2]

lemma Q_lt_B : P.Q < P.B := h.Q_lt.trans h.large

lemma exp_T : exp P.T = P.Q := exp_log h.Q_pos

lemma scale_T (hc : 0 < c) : (P.scale c).T = log c + P.T := by
  rw [T, scale_Q, log_mul hc.ne' h.Q_pos.ne', T]

lemma scale (hc : 0 < c) : (P.scale c).Good := by
  unfold Pattern.scale
  constructor
  · exact mul_pos hc h.pos
  · dsimp
    rw [abs_mul, abs_of_pos hc, mul_left_comm _ c]
    exact mul_lt_mul_of_pos_left h.small hc
  · dsimp
    rw [mul_left_comm _ c]
    exact mul_lt_mul_of_pos_left h.large hc

lemma cd_plus : ContDiff ℝ ∞ P.plus :=
  contDiff_const.add (contDiff_const.mul (cd_bump h.B_pos))

lemma cd_minus : ContDiff ℝ ∞ P.minus :=
  contDiff_const.sub (contDiff_const.mul (cd_bump h.B_pos))

lemma plus_le (y : V 3) : P.plus y ≤ P.Q :=
  add_le_add le_rfl <| mul_le_of_le_one_right h.pos.le (bump_le_one ..)

lemma le_minus (y : V 3) : P.ℓ - P.u ≤ P.minus y :=
  sub_le_sub le_rfl <| mul_le_of_le_one_right h.pos.le (bump_le_one ..)

lemma minus_le (y : V 3) : P.minus y ≤ P.ℓ :=
  sub_le_self _ (mul_nonneg h.pos.le (bump_nonneg ..))

lemma le_plus (y : V 3) : P.ℓ ≤ P.plus y :=
  le_add_of_nonneg_right (mul_nonneg h.pos.le (bump_nonneg ..))

lemma minus_le_plus (y : V 3) : P.minus y ≤ P.plus y := (h.minus_le y).trans (h.le_plus y)

lemma plus_inner (hy : rad y ≤ P.B) : P.plus y = P.Q := by
  rw [plus, bump_one h.B_pos hy, mul_one, Q]

lemma minus_inner (hy : rad y ≤ P.B) : P.minus y = P.ℓ - P.u := by
  rw [minus, bump_one h.B_pos hy, mul_one]

lemma minus_neg (hy : rad y ≤ P.B) : P.minus y < 0 := by
  rw [h.minus_inner hy]
  linarith only [h.pos, (abs_lt.mp h.small).2]

lemma plus_outer (hy : 2 * P.B ≤ rad y) : P.plus y = P.ℓ := by
  rw [plus, bump_zero h.B_pos hy, mul_zero, add_zero]

lemma minus_outer (hy : 2 * P.B ≤ rad y) : P.minus y = P.ℓ := by
  rw [minus, bump_zero h.B_pos hy, mul_zero, sub_zero]

lemma abs_le (hx : x 0 ∈ Icc (P.minus (sp x)) (P.plus (sp x))) : |x 0| ≤ P.B := by
  refine _root_.abs_le.mpr ⟨le_trans ?_ ((h.le_minus _).trans hx.1),
    hx.2.trans ((h.plus_le _).trans h.Q_lt_B.le)⟩
  linarith only [h.pos, (abs_lt.mp h.small).1, h.large]

lemma minus_mem (y : V 3) : tx (P.minus y) y ∈ domI := by
  by_cases hy : y = 0
  · exact Or.inr (h.minus_neg (by rw [hy, rad_zero]; exact h.B_pos.le))
  exact Or.inl ((sp_tx _ _).trans_ne hy)

lemma minus_ne (y : V 3) : tx (P.minus y) y ≠ 0 := domI_subset_X (h.minus_mem y)

lemma plus_ne (y : V 3) : tx (P.plus y) y ≠ 0 := by
  intro eq
  have hy : y = 0 := by simpa using congrArg sp eq
  have ht : P.plus y = 0 := congrFun eq 0
  rw [h.plus_inner (by rw [hy, rad_zero]; exact h.B_pos.le)] at ht
  exact h.Q_pos.ne' ht

end Good

/-! ## Comparing the two radii

Once the chamber radius exceeds .126, X-time is exactly exponential
of E-time and X-space is the corresponding multiple of the disk inversion.
-/

open World

lemma ofE_eq (hx : 0.126 ≤ rad (sp x)) :
    ofE x = tx (exp (x 0)) (exp (x 0) • toDisk (sp x)) := by
  rw [← tx_sp (ofE x), ofE_time (radiusAt_half.le.trans hx)]
  congr 1
  conv_lhs =>
    rw [← tx_sp x, ofE_tx _ (le_trans (by norm_num) hx), sp_ofD, sp_tx, tx_zero]

lemma disk_lt (hy : 0.126 ≤ rad y) : rad (toDisk y) < 0.126 := by
  have hy₀ := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hy)
  have h : 1/2 ≤ rD (toDisk y) := by
    rw [rD_toDisk hy₀, le_rI_iff hy₀]
    exact radiusAt_half.le.trans hy
  rw [le_rD_iff (toDisk_eq_zero.not.mpr hy₀)] at h
  exact h.trans_lt ((radiusAt_strictMono (by norm_num)).trans radiusAt_half)

lemma rad_sp_ofE (hx : 0.126 ≤ rad (sp x)) : rad (sp (ofE x)) < exp (x 0) := by
  rw [ofE_eq hx, sp_tx, rad_smul, abs_of_pos (exp_pos _)]
  exact mul_lt_of_lt_one_right (exp_pos _) ((disk_lt hx).trans (by norm_num))

lemma angle_ofE (x : V 4) : angle (sp (ofE x)) = angle (sp x) := by
  rw [ofE, sp_ofI, angle_smul (exp_pos _), sp_switch]

lemma angle_toE (hp : p ∈ domI) : angle (sp (toE p)) = angle (sp p) := by
  rw [← angle_ofE (toE p), ofE_toE hp]

lemma toE_space (hp : p ∈ domI) (hr : 0.126 ≤ rad (sp (toE p))) :
    sp (toE p) = ofDisk ((p 0)⁻¹ • sp p) := by
  conv_rhs => rw [← ofE_toE hp, ofE_eq hr, tx_zero, sp_tx]
  rw [inv_smul_smul₀ (exp_pos _).ne', ofDisk_toDisk]

lemma plus_mem (P : Pattern) (hy : y ≠ 0) : tx (P.plus y) y ∈ domI :=
  Or.inl ((sp_tx _ _).trans_ne hy)

namespace Good

variable (h : P.Good)
include h

lemma plateau (hp : p ∈ domI) (hq : p 0 ≤ P.Q) (hr : 0.126 ≤ rad (sp (toE p))) :
    exp (toE p 0) = p 0 ∧ rad (sp p) < P.B := by
  have ht := ofE_time (radiusAt_half.le.trans hr)
  have hs := rad_sp_ofE hr
  rw [ofE_toE hp] at ht hs
  rw [← ht] at hs
  exact ⟨ht.symm, hs.trans (hq.trans_lt h.Q_lt_B)⟩

lemma minus_low (y : V 3) : rad (sp (toE (tx (P.minus y) y))) < 0.126 := by
  by_contra! hr
  have hq := (h.minus_le_plus y).trans (h.plus_le y)
  obtain ⟨ht, hy⟩ := h.plateau (h.minus_mem y) hq hr
  rw [sp_tx] at hy
  exact (h.minus_neg hy.le).asymm ((exp_pos _).trans_eq ht)

/-- At high chamber radius along the future seam, time is frozen at `P.T`
and the formal marker really measures excess radius there. -/
lemma plus_high (hy : y ≠ 0) (hr : 0.126 ≤ rad (sp (toE (tx (P.plus y) y)))) :
    rad y < P.B ∧ toE (tx (P.plus y) y) = tx P.T (ofDisk (P.Q⁻¹ • y)) := by
  obtain ⟨ht, hs⟩ := h.plateau (P.plus_mem hy) (h.plus_le y) hr
  rw [sp_tx] at hs
  refine ⟨hs, ?_⟩
  rw [← tx_sp (toE _), toE_space (P.plus_mem hy) hr, tx_zero, sp_tx]
  congr 1
  · apply exp_injective
    rw [ht, tx_zero, h.plus_inner hs.le, h.exp_T]
  · rw [h.plus_inner hs.le]

lemma marker_high (hy : y ≠ 0) (hr : 0.126 ≤ rad (sp (toE (tx (P.plus y) y)))) (r : Section) :
    P.marker r y = r (angle y) - rad (sp (toE (tx (P.plus y) y))) := by
  rw [marker, ite_eq_right hy, (h.plus_high hy hr).2, sp_tx]

lemma marker_gap (hy : y ≠ 0) (hr : 0.126 ≤ rad (sp (toE (tx (P.plus y) y)))) (H : RadGraph) :
    P.marker (P.sectionAt H) y = -H.gap (toE (tx (P.plus y) y)) := by
  rw [h.marker_high hy hr, RadGraph.gap, neg_sub, RadGraph.base, angle_toE (P.plus_mem hy),
    sp_tx, (h.plus_high hy hr).2]
  rfl

/-- Conversely, the high region of the horizontal slice is still well within the plateau. -/
lemma plus_at (hy : 0.126 ≤ rad y) :
    rad (P.Q • toDisk y) < P.B ∧
    ofE (tx P.T y) = tx (P.plus (P.Q • toDisk y)) (P.Q • toDisk y) := by
  have hB : rad (P.Q • toDisk y) < P.B := by
    rw [rad_smul, abs_of_pos h.Q_pos]
    exact (mul_lt_of_lt_one_right h.Q_pos ((disk_lt hy).trans (by norm_num))).trans h.Q_lt_B
  refine ⟨hB, ?_⟩
  rw [ofE_eq (by rwa [sp_tx]), tx_zero, h.exp_T, sp_tx, h.plus_inner hB.le]

lemma disk_high (hy : 0.126 ≤ rad (ofDisk (P.Q⁻¹ • y))) :
    rad y < P.B ∧ toE (tx (P.plus y) y) = tx P.T (ofDisk (P.Q⁻¹ • y)) := by
  obtain ⟨hb, he⟩ := h.plus_at hy
  rw [toDisk_ofDisk, smul_inv_smul₀ h.Q_pos.ne'] at hb he
  exact ⟨hb, by rw [← he, toE_ofE]⟩

lemma high_of_marker (hr : InBand r) (hy : y ≠ 0) (hm : P.marker r y ≤ 0.001) :
    0.135 < rad (sp (toE (tx (P.plus y) y))) := by
  rw [marker, ite_eq_right hy] at hm
  have h135 : 0.135 < rad (ofDisk (P.Q⁻¹ • y)) := by
    linarith only [hm, (hr _ (rad_angle y)).1]
  rw [(h.disk_high (le_trans (by norm_num) h135.le)).2, sp_tx]
  exact h135

lemma marker_low (hr : InBand r) (hy : y ≠ 0)
    (hs : rad (sp (toE (tx (P.plus y) y))) ≤ 0.135) :
    0.001 < P.marker r y :=
  lt_of_not_ge fun hm => hs.not_gt (h.high_of_marker hr hy hm)

lemma marker_outer (hr : InBand r) (hy : P.B ≤ rad y) : 0.001 < P.marker r y := by
  have hne := rad_pos_iff.mp (h.B_pos.trans_le hy)
  apply h.marker_low hr hne
  by_contra! hs
  exact hy.not_gt (h.plus_high hne (le_trans (by norm_num) hs.le)).1

lemma marker_sign {H : RadGraph}
    (hH : ∀ t x, rad x = 1 → H.r (t, x) ∈ Ioo 0.136 0.183) (hy : y ≠ 0) :
    0 ≤ P.marker (P.sectionAt H) y ↔ H.gap (toE (tx (P.plus y) y)) ≤ 0 := by
  by_cases hr : 0.126 ≤ rad (sp (toE (tx (P.plus y) y)))
  · rw [h.marker_gap hy hr, neg_nonneg]
  push Not at hr
  exact iff_of_true
    (le_trans (by norm_num)
      (h.marker_low (r := P.sectionAt H) (hH _) hy (hr.trans (by norm_num)).le).le)
    (sub_nonpos.mpr (le_trans (hr.le.trans (by norm_num)) (hH _ _ (rad_angle _)).1.le))

end Good

/-! ## Marker regularity -/

private lemma radiusAt_big : 2 < radiusAt 2000 := by
  unfold radiusAt rim
  linarith only [Real.add_one_le_exp (2000/100)]

lemma Good.marker_small (h : P.Good) : ∀ᶠ y in 𝓝 0, ∀ r, InBand r → P.marker r y ≤ -1 := by
  have c : Continuous (fun y : V 3 => rad (P.Q⁻¹ • y)) :=
    continuous_rad.comp (continuous_id.const_smul P.Q⁻¹)
  have h₀ : rad (P.Q⁻¹ • (0 : V 3)) < radiusAt (-99 * 2000) := by
    rw [smul_zero, rad_zero]; exact radiusAt_pos _
  filter_upwards [c.continuousAt.eventually (eventually_lt_nhds h₀)] with y hy r hr
  by_cases hne : y = 0
  · rw [hne, marker_zero]
  rw [marker, ite_eq_right hne]
  have hz := smul_ne_zero (inv_ne_zero h.Q_pos.ne') hne
  have hy' : radiusAt 2000 ≤ rad (ofDisk (P.Q⁻¹ • y)) := by
    rw [← le_rI_iff (ofDisk_eq_zero.not.mpr hz), rI_ofDisk hz, le_rD_iff hz]
    exact hy.le
  linarith only [radiusAt_big.trans_le hy', (hr _ (rad_angle y)).2]

namespace Good

variable (h : P.Good)
include h

private lemma cd_radius (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => rad (ofDisk (P.Q⁻¹ • y))) y :=
  have hz := smul_ne_zero (inv_ne_zero h.Q_pos.ne') hy
  (contDiffAt_rad (ofDisk_eq_zero.not.mpr hz)).comp (g := rad) y
    ((contDiffAt_ofDisk hz).comp y (contDiffAt_id.const_smul P.Q⁻¹))

lemma cd_marker (hk : k ≤ ∞) (hy : y ≠ 0) (hr : ContDiffAt ℝ k (r ∘ angle) y) :
    ContDiffAt ℝ k (P.marker r) y := by
  refine (hr.sub ((h.cd_radius hy).of_le hk)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hy] with z hz
  exact ite_eq_right hz

lemma tends_marker {ι : Type*} {l : Filter ι} {r' : ι → Section}
    (hk : k ≤ ∞) (hy : y ≠ 0) (hr : TendsCAt k l (fun i => r' i ∘ angle) (r ∘ angle) y) :
    TendsCAt k l (fun i => P.marker (r' i)) (P.marker r) y := by
  refine (hr.sub ((h.cd_radius hy).of_le hk).tendsCAt).congr ?_ ?_
  · filter_upwards [tendsto_snd.eventually (eventually_ne_nhds hy)] with z hz
    symm
    exact ite_eq_right hz
  · filter_upwards [eventually_ne_nhds hy] with z hz
    symm
    exact ite_eq_right hz

end Good

lemma ofDisk_ray (hy : y ≠ 0) (s : ℝ) :
    ofDisk (exp s • y) = exp (-s / 99) • ofDisk y := by
  rw [ofDisk, ofDisk, smul_smul, smul_smul, ← exp_add, ← exp_add, rD, rD,
    rI_exp_smul hy]
  congr 2
  ring

lemma radius_deriv (hc : c ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (fun s => rad (ofDisk (c • exp s • y))) (-rad (ofDisk (c • y)) / 99) 0 := by
  have e (s : ℝ) : rad (ofDisk (c • exp s • y)) = exp (-s / 99) * rad (ofDisk (c • y)) := by
    rw [smul_comm, ofDisk_ray (smul_ne_zero hc hy), rad_smul, abs_of_pos (exp_pos _)]
  simp only [e]
  convert! (((hasDerivAt_id' (0 : ℝ)).neg.div_const 99).exp.mul_const (rad (ofDisk (c • y)))) using 1
  norm_num
  ring

lemma Good.marker_fderiv_pos (h : P.Good) (hy : y ≠ 0)
    (hd : DifferentiableAt ℝ (P.marker r) y) :
    0 < fderiv ℝ (P.marker r) y y := by
  have ds : HasDerivAt (fun s => exp s • y) y 0 := by
    simpa using (Real.hasDerivAt_exp 0).smul_const y
  have df : HasFDerivAt (P.marker r) (fderiv ℝ (P.marker r) y) (exp 0 • y) := by
    rw [exp_zero, one_smul]; exact hd.hasFDerivAt
  have hc := (inv_ne_zero h.Q_pos.ne')
  let R := rad (ofDisk (P.Q⁻¹ • y))
  have dm : HasDerivAt (fun s => P.marker r (exp s • y)) (-(-R / 99)) 0 := by
    refine ((radius_deriv hc hy).const_sub (r (angle y))).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun s => by
      change P.marker r (exp s • y) = _
      rw [marker, ite_eq_right (smul_ne_zero (exp_pos _).ne' hy), angle_smul (exp_pos _)]
  rw [(df.comp_hasDerivAt (f := fun s => exp s • y) 0 ds).unique dm, neg_div, neg_neg]
  have hr : 0 < R := rad_pos_iff.mpr (ofDisk_eq_zero.not.mpr (smul_ne_zero hc hy))
  positivity

/-! ## Straightening -/

section Charts

open _root_.Matrix

variable (P)

def plusInv (p : V 4) := tx (p 0 - P.plus (sp p)) (sp p)

@[simp] lemma plusInv_plusChart (p : V 4) : P.plusInv (P.plusChart p) = p := by
  simp [plusInv, plusChart]

@[simp] lemma plusChart_plusInv (p : V 4) : P.plusChart (P.plusInv p) = p := by
  simp [plusInv, plusChart]

@[simp] lemma minusChart_minusChart (p : V 4) : P.minusChart (P.minusChart p) = p := by
  simp [minusChart]

lemma plus_bottom (y : V 3) : P.plusChart (tx 0 y) = tx (P.plus y) y := by simp [plusChart]

lemma minus_bottom (y : V 3) : P.minusChart (tx 0 y) = tx (P.minus y) y := by simp [minusChart]

variable {P}

lemma Good.cd_plusChart (h : P.Good) : ContDiff ℝ ∞ P.plusChart :=
  ((h.cd_plus.comp contDiff_sp).add (contDiff_apply ..)).tx contDiff_sp

lemma Good.cd_minusChart (h : P.Good) : ContDiff ℝ ∞ P.minusChart :=
  ((h.cd_minus.comp contDiff_sp).sub (contDiff_apply ..)).tx contDiff_sp

lemma Good.cd_plusInv (h : P.Good) : ContDiff ℝ ∞ P.plusInv :=
  ((contDiff_apply ..).sub (h.cd_plus.comp contDiff_sp)).tx contDiff_sp

section

variable {e f : V 4 → V 4} (de : ContDiff ℝ ∞ e) (df : ContDiff ℝ ∞ f)
  (h : Function.LeftInverse f e)
include de df h

private lemma straight_mul (p : V 4) : jacmat f (e p) * jacmat e p = 1 := by
  rw [← jacmat_comp (df.differentiable (by simp) _) (de.differentiable (by simp) _),
    h.id, jacmat_id]

private lemma straight_det (p : V 4) : (jacmat e p).det ≠ 0 := by
  intro hz
  have h₀ := congrArg Matrix.det (straight_mul de df h p)
  rw [det_mul, hz, mul_zero, det_one] at h₀
  exact zero_ne_one h₀

private lemma straight_cone {c : Cone 4} (hc : c.Good)
    (ht : c.temporal (grad (fun x => f x 0) (e p))) :
    Sliced (pull c.g (jacmat e p)) ∧
      Cone.ofSlice (pull c.g (jacmat e p)) = c.pull (jacmat e p) := by
  have hd := straight_det de df h p
  have hc' := hc.pull hd
  have hg : grad (fun x => f x 0) (e p) = jacmat f (e p) 0 :=
    funext fun _ => pd_apply (df.differentiable (by simp) _) _
  have ht' := (c.pull_temporal hd).mpr ht
  rw [hg, mulVec_transpose] at ht'
  change (c.pull _).temporal ((jacmat f (e p) * jacmat e p) 0) at ht'
  have he : (1 : Mat 4 4) 0 = Pi.single 0 1 := by
    ext i
    simp only [one_apply, Pi.single_apply, eq_comm]
  rw [straight_mul de df h p, he] at ht'
  exact ⟨hc'.sliced ht', hc'.slice_eq ht'⟩

end

namespace Good

variable (h : P.Good) {g : V 4 → Mat 4 4}
include h

lemma det_plus (p : V 4) : (jacmat P.plusChart p).det ≠ 0 :=
  straight_det h.cd_plusChart h.cd_plusInv P.plusInv_plusChart p

lemma det_minus (p : V 4) : (jacmat P.minusChart p).det ≠ 0 :=
  straight_det h.cd_minusChart h.cd_minusChart P.minusChart_minusChart p

lemma cone_plus (hg : Sliced (g (P.plusChart p)))
    (ht : (Cone.ofSlice (g (P.plusChart p))).temporal
      (grad (fun x => x 0 - P.plus (sp x)) (P.plusChart p))) :
    Sliced (P.plusMetric g p) ∧
      Cone.ofSlice (P.plusMetric g p) =
        (Cone.ofSlice (g (P.plusChart p))).pull (jacmat P.plusChart p) :=
  straight_cone h.cd_plusChart h.cd_plusInv P.plusInv_plusChart hg.good ht

lemma cone_minus (hg : Sliced (g (P.minusChart p)))
    (ht : (Cone.ofSlice (g (P.minusChart p))).temporal
      (grad (fun x => x 0 - P.minus (sp x)) (P.minusChart p))) :
    Sliced (P.minusMetric g p) ∧
      Cone.ofSlice (P.minusMetric g p) =
        (Cone.ofSlice (g (P.minusChart p))).reverse.pull (jacmat P.minusChart p) := by
  refine straight_cone h.cd_minusChart h.cd_minusChart P.minusChart_minusChart hg.good.reverse ?_
  rw [Cone.reverse_temporal]
  have he : (fun x => x 0 - P.minus (sp x)) = -(fun x => P.minusChart x 0) :=
    funext fun _ => (neg_sub ..).symm
  have gn (f : V 4 → ℝ) (x : V 4) : grad (-f) x = -grad f x :=
    funext fun _ => pd_neg
  rw [he, gn] at ht
  exact ht

end Good
end Charts

abbrev UprightAt (P : Pattern) (m : Mat 4 4) (x : V 4) : Prop :=
  (Cone.ofSlice m).temporal (grad (fun p => p 0 - P.plus (sp p)) x) ∧
  (Cone.ofSlice m).temporal (grad (fun p => p 0 - P.minus (sp p)) x)

def slab (P : Pattern) : Set (V 4) :=
  {x | x 0 ∈ Icc (P.minus (sp x)) (P.plus (sp x))}

variable {g : V 4 → Mat 4 4} {m : Mat 4 4}

private lemma cd_offset {u : V 3 → ℝ} (du : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x : V 4 => x 0 - u (sp x)) :=
  (contDiff_apply ..).sub (du.comp contDiff_sp)

lemma UprightAt.eventually {ι : Type*} {l : Filter ι} {μ : ι → Mat 4 4} {z : ι → V 4}
    (hu : P.UprightAt m x) (h : P.Good) (hm : Sliced m)
    (hs : ∀ᶠ i in l, Sliced (μ i)) (hμ : Tendsto μ l (𝓝 m)) (hz : Tendsto z l (𝓝 x)) :
    ∀ᶠ i in l, P.UprightAt (μ i) (z i) := by
  have hc := hμ.cone_ofSlice hm (hs.mono (fun _ hi => hi.isSymm))
  have hg {u} (du : ContDiff ℝ ∞ u) :=
    ((cd_offset du).contDiffAt.grad (show ∞ + 1 ≤ ∞ by simp)).continuousAt.tendsto.comp hz
  exact (hc.eventually_temporal (hg h.cd_plus) hu.1).and
    (hc.eventually_temporal (hg h.cd_minus) hu.2)

namespace Upright

variable (hu : P.Upright g) (h : P.Good)
  (hs : ∀ x ∈ X, Sliced (g x)) (hc : ∀ x ∈ X, ContinuousAt g x)

include hu h hs hc

lemma near (hx : x ≠ 0) (hb : x ∈ P.slab) :
    ∀ᶠ y in 𝓝 x, Sliced (g y) ∧ P.UprightAt (g y) y := by
  have ht : ∀ᶠ y in 𝓝 x, Sliced (g y) :=
    (eventually_ne_nhds hx).mono fun _ hy => hs _ hy
  exact ht.and (UprightAt.eventually (hu _ hx hb) h (hs _ hx) ht (hc _ hx) tendsto_id)

lemma sliced_plus (y : V 3) :
    ∀ᶠ p in 𝓝 (tx 0 y), Sliced (P.plusMetric g p) := by
  have ht : Tendsto P.plusChart (𝓝 (tx 0 y)) (𝓝 (tx (P.plus y) y)) := by
    rw [← P.plus_bottom]
    exact h.cd_plusChart.continuous.continuousAt
  have hb : tx (P.plus y) y ∈ P.slab := by simp [slab, h.minus_le_plus]
  filter_upwards [ht.eventually (hu.near h hs hc (h.plus_ne y) hb)] with p hp
  exact (h.cone_plus hp.1 hp.2.1).1

lemma sliced_minus (y : V 3) :
    ∀ᶠ p in 𝓝 (tx 0 y), Sliced (P.minusMetric g p) := by
  have ht : Tendsto P.minusChart (𝓝 (tx 0 y)) (𝓝 (tx (P.minus y) y)) := by
    rw [← P.minus_bottom]
    exact h.cd_minusChart.continuous.continuousAt
  have hb : tx (P.minus y) y ∈ P.slab := by simp [slab, h.minus_le_plus]
  filter_upwards [ht.eventually (hu.near h hs hc (h.minus_ne y) hb)] with p hp
  exact (h.cone_minus hp.1 hp.2.2).1

end Upright

/-! ## Change of length units -/

section Scale

variable (P g)

lemma scale_slab (hc : 0 < c) (x : V 4) :
    c • x ∈ (P.scale c).slab ↔ x ∈ P.slab := by
  simp only [slab, mem_ofPred_eq, mem_Icc, sp_smul, Pi.smul_apply, smul_eq_mul, scale_minus P hc,
    scale_plus P hc, mul_le_mul_iff_right₀ hc]

private lemma scale_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f F : V 4 → E} (hc : 0 < c) (hf : ∀ x, F (c • x) = c • f x) (x : V 4) (i : Fin 4) :
    pd i F (c • x) = pd i f x := by
  have he : (fun x => F (c • x)) = c • f := funext hf
  have hd : c • fderiv ℝ F (c • x) = c • fderiv ℝ f x := by
    rw [← fderiv_comp_smul, he, fderiv_const_smul_field, Pi.smul_apply]
  have hd' := congrArg (c⁻¹ • ·) hd
  simp only [inv_smul_smul₀ hc.ne'] at hd'
  rw [pd, hd', pd]

private lemma scale_metric {f F : V 4 → V 4}
    (hc : 0 < c) (hf : ∀ x, F (c • x) = c • f x) (p : V 4) :
    Coord.pullback F g (c • p) = Coord.pullback f (fun x => g (c • x)) p := by
  have hj : jacmat F (c • p) = jacmat f p := by
    ext i j
    rw [jacmat_apply, scale_pd hc hf, jacmat_apply]
  rw [Coord.pullback, hj, hf, Coord.pullback]

lemma scale_plusMetric (hc : 0 < c) (p : V 4) :
    (P.scale c).plusMetric g (c • p) = P.plusMetric (fun x => g (c • x)) p :=
  scale_metric g hc (P.scale_plusChart hc) p

lemma scale_minusMetric (hc : 0 < c) (p : V 4) :
    (P.scale c).minusMetric g (c • p) = P.minusMetric (fun x => g (c • x)) p :=
  scale_metric g hc (P.scale_minusChart hc) p

private lemma scale_offset {u U : V 3 → ℝ} (hc : 0 < c)
    (hu : ∀ y, U (c • y) = c * u y) (x : V 4) :
    grad (fun p => p 0 - U (sp p)) (c • x) = grad (fun p => p 0 - u (sp p)) x := by
  funext i
  refine scale_pd hc ?_ x i
  intro p
  rw [sp_smul, hu, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_sub]

lemma scale_uprightAt (hc : 0 < c) (x : V 4) :
    (P.scale c).UprightAt m (c • x) ↔ P.UprightAt m x := by
  rw [UprightAt, scale_offset hc (P.scale_plus hc), scale_offset hc (P.scale_minus hc), UprightAt]

lemma scale_upright (hc : 0 < c) :
    (P.scale c).Upright g ↔ P.Upright (fun x => g (c • x)) := by
  constructor
  · intro h x hx hb
    exact (P.scale_uprightAt hc x).mp (h _ (smul_ne_zero hc.ne' hx) ((P.scale_slab hc x).mpr hb))
  · intro h x
    obtain ⟨y, rfl⟩ : ∃ y, c • y = x := ⟨_, smul_inv_smul₀ hc.ne' x⟩
    intro hy hb
    have hn : y ≠ 0 := by rintro rfl; exact hy (smul_zero _)
    exact (P.scale_uprightAt hc y).mpr (h y hn ((P.scale_slab hc y).mp hb))

end Scale

/-! ## Bending estimate and stability -/

def bend (P : Pattern) : Set (V 4) :=
  P.slab ∩ {x | rad (sp x) ∈ Icc P.B (2 * P.B)}

namespace Good

variable (h : P.Good)
include h

lemma closed_slab : IsClosed P.slab := by
  have ct : Continuous (fun x : V 4 => x 0) := continuous_apply _
  exact (isClosed_le (h.cd_minus.continuous.comp continuous_sp) ct).inter
    (isClosed_le ct (h.cd_plus.continuous.comp continuous_sp))

lemma slab_rad (hx : x ∈ P.slab) : rad x ≤ P.B + rad (sp x) := by
  have ht := h.abs_le hx
  nth_rw 1 [← tx_sp x]
  rw [rad_tx, Real.sqrt_le_iff]
  refine ⟨add_nonneg h.B_pos.le (rad_nonneg _), ?_⟩
  have hsq : (x 0)^2 ≤ P.B^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ht _
  linarith only [hsq, mul_nonneg h.B_pos.le (rad_nonneg (sp x))]

lemma plus_rad (y : V 3) : rad (tx (P.plus y) y) ≤ P.B + rad y := by
  simpa only [sp_tx] using h.slab_rad (x := tx (P.plus y) y) (by simp [slab, h.minus_le_plus])

lemma minus_rad (y : V 3) : rad (tx (P.minus y) y) ≤ P.B + rad y := by
  simpa only [sp_tx] using h.slab_rad (x := tx (P.minus y) y) (by simp [slab, h.minus_le_plus])

lemma compact_bend : IsCompact P.bend := by
  refine (isCompact_rad_le (P.B + 2 * P.B)).of_isClosed_subset ?_ ?_
  · exact h.closed_slab.inter (isClosed_Icc.preimage (continuous_rad.comp continuous_sp))
  · exact fun x hx => (h.slab_rad hx.1).trans (add_le_add le_rfl hx.2.2)

lemma bend_ne (hx : x ∈ P.bend) : x ≠ 0 := by
  rintro rfl
  have := h.B_pos.trans_le hx.2.1
  simp at this

end Good

/-- Differential of the unit-height bump. Agreement with horizontal
normals away from the bend is used for noncompact stability. -/
private lemma bump_flat (hB : 0 < B) (hy : rad y ∉ Icc B (2 * B)) :
    fderiv ℝ (bump B) y = 0 := by
  have hc := continuous_rad.continuousAt (x := y)
  rcases lt_or_ge (rad y) B with hy'|hy'
  · have he : bump B =ᶠ[𝓝 y] fun _ => 1 :=
      (hc.eventually (eventually_lt_nhds hy')).mono fun _ hz => bump_one hB hz.le
    rw [he.fderiv_eq]
    simp
  · have hout : 2 * B < rad y := lt_of_not_ge fun hh => hy ⟨hy', hh⟩
    have he : bump B =ᶠ[𝓝 y] fun _ => 0 :=
      (hc.eventually (eventually_gt_nhds hout)).mono fun _ hz => bump_zero hB hz.le
    rw [he.fderiv_eq]
    simp

private lemma bump_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∀ y, ‖fderiv ℝ (bump B) y‖ ≤ C / B := by
  have cf := (cd_bump (B := 1) zero_lt_one).continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_rad_le (2 * 1)).exists_bound_of_continuousOn cf.continuousOn
  have h1 (y : V 3) : ‖fderiv ℝ (bump 1) y‖ ≤ max C 1 := by
    rcases le_or_gt (rad y) (2 * 1) with hy|hy
    · exact (hC y hy).trans (le_max_left ..)
    · rw [bump_flat zero_lt_one (fun h => hy.not_ge h.2), norm_zero]
      exact zero_le_one.trans (le_max_right ..)
  refine ⟨max C 1, by positivity, fun B hB y => ?_⟩
  have he : (fun y => bump B (B • y)) = bump 1 := by
    funext z
    simpa using bump_scale hB 1 z
  rw [le_div_iff₀ hB, mul_comm]
  specialize h1 (B⁻¹ • y)
  rwa [← he, fderiv_comp_smul, smul_inv_smul₀ hB.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos hB] at h1

namespace Good

variable (h : P.Good)
include h

private lemma offset_dot (w : ℝ) (x v : V 4) :
    grad (fun p => p 0 - (P.ℓ + w * bump P.B (sp p))) x ⬝ᵥ v =
      v 0 - w * fderiv ℝ (bump P.B) (sp x) (sp v) := by
  let pr : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hd := ((cd_bump h.B_pos).differentiable (by simp) (sp x)).hasFDerivAt
  have hd' := hd.comp x (spCLM 3).hasFDerivAt
  rw [grad_dot]
  exact DFunLike.congr_fun (pr.hasFDerivAt.sub
    ((hd'.const_smul w).const_add P.ℓ)).fderiv v

private lemma of_bump
    (hb : ∀ v, (Cone.ofSlice m).causal v → v ≠ 0 →
      |P.u * fderiv ℝ (bump P.B) (sp x) (sp v)| < v 0) :
    P.UprightAt m x := by
  constructor
  · intro v hv hne
    simp only [plus]
    rw [h.offset_dot]
    exact sub_pos.mpr (abs_lt.mp (hb v hv hne)).2
  · intro v hv hne
    have he : P.minus = fun y => P.ℓ + -P.u * bump P.B y :=
      funext fun y => by rw [minus, neg_mul]; rfl
    rw [he, h.offset_dot, neg_mul]
    exact sub_pos.mpr (neg_lt.mp (abs_lt.mp (hb v hv hne)).1)

lemma of_bend (hs : ∀ x ∈ X, Sliced (g x))
    (hu : ∀ x ∈ P.bend, P.UprightAt (g x) x) :
    P.Upright g := by
  intro x hx hsx
  by_cases hy : rad (sp x) ∈ Icc P.B (2 * P.B)
  · exact hu x ⟨hsx, hy⟩
  apply h.of_bump
  intro v hv hne
  rw [bump_flat h.B_pos hy, zero_apply, mul_zero, abs_zero]
  simpa using (hs _ hx).temporal v hv hne

end Good

/-- A sufficiently slow bend only sees speeds on a compact annulus in X. -/
lemma gentle (M : ℝ) (hM : 0 < M) :
    ∃ k : ℝ, 0 < k ∧ ∀ (P : Pattern) (g : V 4 → Mat 4 4),
      P.Good → k * P.u < P.B → (∀ x ∈ X, Sliced (g x)) →
      (∀ x ∈ P.bend, ∀ v, (Cone.ofSlice (g x)).causal v → ‖sp v‖ ≤ M * v 0) →
      P.Upright g := by
  obtain ⟨C, hC, hd⟩ := bump_bound
  refine ⟨C * M, mul_pos hC hM, ?_⟩
  intro P g h hk hs hspeed
  apply h.of_bend hs
  intro x hx
  apply h.of_bump
  intro v hv hne
  have ht : 0 < v 0 := by simpa using (hs _ (h.bend_ne hx)).temporal v hv hne
  have hd' := hd _ h.B_pos (sp x)
  rw [abs_mul, abs_of_pos h.pos, ← Real.norm_eq_abs]
  calc
    _ ≤ P.u * ((C / P.B) * (M * v 0)) := by
      apply mul_le_mul_of_nonneg_left _ h.pos.le
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul hd' (hspeed _ hx _ hv) (norm_nonneg _) (div_nonneg hC.le h.B_pos.le)
    _ = ((C * M * P.u) / P.B) * v 0 := by ring
    _ < v 0 := mul_lt_of_lt_one_left ht ((div_lt_one h.B_pos).mpr hk)

lemma Upright.eventually {ι : Type*} {l : Filter ι} {g' : ι → V 4 → Mat 4 4}
    (hu : P.Upright g) (h : P.Good) (hs : ∀ x ∈ X, Sliced (g x))
    (hs' : ∀ᶠ i in l, ∀ x ∈ X, Sliced (g' i x)) (ht : TendsCOn k l g' g X) :
    ∀ᶠ i in l, P.Upright (g' i) := by
  have he : ∀ᶠ i in l, ∀ x ∈ P.bend, P.UprightAt (g' i x) x := by
    apply h.compact_bend.eventually_all
    intro x hx
    have hn := h.bend_ne hx
    refine UprightAt.eventually (hu _ hn hx.1) h (hs _ hn) ?_ (ht x hn).tendsto tendsto_snd
    filter_upwards [tendsto_fst.eventually hs',
      tendsto_snd.eventually (eventually_ne_nhds hn)] with z hz hz'
    exact hz _ hz'
  filter_upwards [hs', he] with i hs hu
  exact h.of_bend hs hu

end Pattern

/-! ## Narrowing and widening

Widening uses that, although our plus-leg matching requirement is conditional
on the marker, matching holds on *open neighborhoods* there.
-/

namespace Pattern

lemma alpha_zero (P : Pattern) (r : Section) : P.alpha r 0 = P.marker r :=
  funext fun _ => by rw [alpha, zero_div, add_zero]

lemma alpha_mono (P : Pattern) (r : Section) {a b : ℝ} (hab : a ≤ b) (y : V 3) :
    P.alpha r a y ≤ P.alpha r b y :=
  add_le_add le_rfl <| div_le_div_of_nonneg_right hab (by norm_num)

lemma alpha_ne (ha : a ≤ 0.0001) (hy : 0 ≤ P.alpha r a y) : y ≠ 0 := by
  rintro rfl
  rw [alpha, marker_zero] at hy
  linarith only [ha, hy]

namespace Good

variable (h : P.Good) (hc : ∀ y, y ≠ 0 → ContinuousAt (r ∘ angle) y)

include h hc

lemma cont_marker (hy : y ≠ 0) : ContinuousAt (P.marker r) y := by
  refine ((hc y hy).sub (h.cd_radius hy).continuousAt).congr ?_
  filter_upwards [eventually_ne_nhds hy] with z hz
  exact (ite_eq_right hz).symm

lemma marker_upper (hr : InBand r) {b : ℝ} (hy : P.marker r y < b) :
    ∀ᶠ z in 𝓝 y, P.marker r z < b := by
  by_cases hn : y = 0
  · subst y
    rw [marker_zero] at hy
    exact h.marker_small.mono fun _ hz => (hz _ hr).trans_lt hy
  exact (h.cont_marker hc hn).eventually (eventually_lt_nhds hy)

lemma closed_alpha (hr : InBand r) (a : ℝ) : IsClosed {y | 0 ≤ P.alpha r a y} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have iff (z) : z ∈ {y | 0 ≤ P.alpha r a y}ᶜ ↔ P.marker r z < -(a / 2) := by
    rw [mem_compl_iff, mem_ofPred_eq, alpha, not_le, ← lt_sub_iff_add_lt, zero_sub]
  exact (h.marker_upper hc hr ((iff y).mp hy)).mono fun z hz => (iff z).mpr hz

end Good
end Pattern

namespace Weak

variable {d : Legs} {D₀ : ℝ} {g : V 4 → Mat 4 4}

lemma of_le {j : ℕ∞ω} (w : Weak k g P d r a D₀) (hj : j ≤ k) :
    Weak j g P d r a D₀ := by
  obtain ⟨_, _, _, hp⟩ := w.past
  obtain ⟨_, _, _, hf⟩ := w.future
  exact { w with past := ⟨_, _, _, hp.of_le hj⟩, future := ⟨_, _, _, hf.of_le hj⟩ }

lemma narrow (w : Weak k g P d r a D₀) {b : ℝ} (hb : 0 ≤ b) (ha : b ≤ a) :
    Weak k g P d r b D₀ where
  toCommon := w.toCommon
  past := w.past
  minus := w.minus
  plus y hy hy' := w.plus y hy (hy'.trans (P.alpha_mono r ha y))
  future := by
    obtain ⟨c, K, v, hf⟩ := w.future
    have h0 : 0 ≤ (a - b) / 2 := by linarith
    have e : P.alpha r b = fun x => P.alpha r a x - (a - b) / 2 := by
      funext x
      unfold Pattern.alpha
      ring
    rw [e]
    exact ⟨_, _, _, hf.clip h0 hb (by linarith)⟩

/-- Obtain an anchor-width leg from a single-face certificate. -/
lemma widen [Quiet.Widen] (w : Weak k g P d r 0 D₀) (hk : 3 ≤ k)
    (h : P.Good) (hr : InBand r) (hc : ∀ y, y ≠ 0 → ContinuousAt (r ∘ angle) y) :
    ∀ᶠ a in 𝓝[>] 0, Weak k g P d r a D₀ := by
  have hlow (y) (hy : P.marker r y < 0) : ∃ b < 0, ∀ᶠ z in 𝓝 y, P.marker r z < b := by
    obtain ⟨b, hb, hb'⟩ := exists_between hy
    exact ⟨b, hb', h.marker_upper hc hr hb⟩
  have he : ∀ᶠ a in 𝓝 0, ∀ y ∈ {y | rad y ≤ D₀}, 0 ≤ P.alpha r a y →
      d.plus =ᶠ[𝓝 y] Coord.sliceData (P.plusMetric g) 0 := by
    apply (isCompact_rad_le D₀).eventually_all
    intro y hy
    by_cases hm : 0 ≤ P.marker r y
    · have eg := w.plus y hy (by rwa [Pattern.alpha_zero])
      exact (tendsto_snd.eventually eg.eventuallyEq_nhds).mono fun _ hz _ => hz
    obtain ⟨b, hb, hz⟩ := hlow y (not_le.mp hm)
    filter_upwards [tendsto_fst.eventually (eventually_lt_nhds (neg_pos.mpr hb)),
      tendsto_snd.eventually hz] with z hz' hz hm
    unfold Pattern.alpha at hm
    exfalso
    linarith only [hz', hz, hb, hm]
  obtain ⟨c, K, v, hf⟩ := w.future
  rw [Pattern.alpha_zero] at hf
  have hu : ∀ᶠ a in 𝓝[>] 0, ∃ K' v', Quiet.Future k d.m d.R d.plus (P.alpha r a) a c K' v' := by
    refine Quiet.Widen.future hk hf hlow ?_ ?_
    · intro y hy
      have hn : y ≠ 0 := by rintro rfl; rw [Pattern.marker_zero] at hy; norm_num at hy
      obtain ⟨b, hb, hb'⟩ := exists_between hy
      exact ⟨b, hb, (h.cont_marker hc hn).eventually (eventually_gt_nhds hb')⟩
    · have hd : P.B < 4 * P.D := by
        unfold Pattern.D
        linarith only [h.B_pos]
      exact ⟨_, by norm_num, fun _ hy => h.marker_outer hr ((hd.trans w.room).le.trans hy)⟩
  filter_upwards [hu, he.filter_mono nhdsWithin_le_nhds] with a ha he
  exact { w with future := ⟨c, ha⟩, plus := he }

end Weak

end Door

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach
