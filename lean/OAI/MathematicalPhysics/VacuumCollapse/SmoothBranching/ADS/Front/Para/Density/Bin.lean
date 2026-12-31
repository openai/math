module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaGlow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Generator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastFrontOpticPartition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Binning the hard energy

Here we set up a model as in ADS. Recall our use
of transported tests, rather than a parametrix. This file focuses
on the associated partition and estimates for its symbols at any
one point of phase space.

We use angular bins at launch, weighted by frequency at launch.
At a label sufficiently close to the flowout, a bin detecting
that label also detects a nearby ray: the slightly adjusted very
center of that bin on the offset surface. We can then estimate at
the label the frequency change used for energy as well as the
value of a test density on phase space.

* `weight`: target density multiplier for one pair of bands.
* `mask`: sum over bins of an expression factored for energy
  recovery. Its phase dependence is through the transported
  energy symbols and the scalar frequency radius.
* `approx`: estimate to replace weight by mask near the flowout.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Density

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith Ultra.Auction

open Micro RM Ultra Years Lamp Null Action Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Tariff Years.TimePrice

abbrev Cell := Bool × V 3

variable [Request] [Design]

def tol : ℝ := 1 / (c 4 : ℝ)

section

variable [Moment]

def mesh : ℝ := N ^ (-tol)

theorem mesh_pos : 0 < mesh := Real.rpow_pos_of_pos N_pos _

def jetC : ℕ → ℝ := (ribbon (V 3)).choose

theorem exists_bins : ∃ I b, Ribbon {x : V 3 | rad x = 1} mesh I b jetC := by
  refine (ribbon (V 3)).choose_spec ?_ mesh_pos
  refine Metric.isBounded_closedBall (x := 0) (r := 1) |>.subset fun x hx => ?_
  simpa using (norm_le_rad x).trans_eq hx

def stars := exists_bins.choose

def bump := exists_bins.choose_spec.choose

theorem grid : Ribbon {x : V 3 | rad x = 1} mesh stars bump jetC :=
  exists_bins.choose_spec.choose_spec

def cells : Finset Cell := Finset.univ ×ˢ stars

def bin (i : Cell) (a : Bool) : V 3 → ℝ := if i.1 = a then bump i.2 else 0

theorem star {i : Cell} (h : i ∈ cells) : i.2 ∈ stars :=
  (Finset.mem_product.mp h).2

theorem star_unit {i : Cell} (h : i ∈ cells) : rad i.2 = 1 :=
  grid.centers (star h)

theorem support {i : Cell} (h : i ∈ cells) {a v} (hv : bin i a v ≠ 0) :
    i.1 = a ∧ ‖v - i.2‖ < mesh := by
  unfold bin at hv
  split at hv
  · exact ⟨by assumption, by simpa [dist_eq_norm] using grid.support _ (star h) v hv⟩
  · exact (hv rfl).elim

theorem partition (a : Bool) {v} (hv : rad v = 1) :
    ∑ i ∈ cells, (bin i a v) ^ 2 = 1 := by
  rw [cells, Finset.sum_product_right]
  cases a <;> simpa [bin] using (grid.sum_eq_one (x := v) (y := v) hv
    (by rw [dist_self]; exact div_nonneg mesh_pos.le (by norm_num)))

end

section

variable [Scene]

theorem card : (↑cells.card) ≲[faint] N ^ (0.0001 : ℝ) := by
  have h : Ev (↑cells.card ≤ 2 * (1 + 8 * 1 / mesh) ^ 3) := .of_forall (by
    intro _
    have p := grid.card (by exact Finset.Subset.refl stars) zero_le_one (x := 0)
      (fun i hi => by rw [dist_zero_right]; exact (norm_le_rad i).trans_eq (grid.centers hi))
    simp [cells]
    simpa [V] using p)
  unfold mesh tol at h
  price [h]

theorem spice {i : Hy Cell} (hi : Ev (i ∈ cells)) :
    Optic.Spice binRate (bin i) where
  smooth := by
    filter_upwards [hi] with _ h a
    unfold bin
    split
    · exact grid.smooth _ (star h)
    · exact contDiff_const
  jet k := by
    have p : Ev (jetC k / mesh ^ k ≤ N ^ (binRate * ((k : ℝ) + 1))) := by
      unfold mesh tol binRate; price []
    filter_upwards [hi, p] with _ h p a x
    unfold bin
    split
    · exact (grid.jet _ (star h) x k).trans p
    · simpa using Real.rpow_nonneg N_pos.le _

end

/-- Total cap on squared symbol sizes. -/
def cap [Moment] : ℝ := m * (32 * Optic.weHigh true)

theorem cap_pos [Moment] : 0 < cap :=
  mul_pos m_pos (mul_pos (by norm_num) (Optic.weHigh_pos _))

section

variable [Scene] [WGeo.Yard] [UIdx]

/-- Transported symbol value at a label. -/
def y (i : Cell) (u : ℝ) (x : S3) (ξ : V 3) : ℝ :=
  Optic.Y true (bin i) u x ξ

/-- Model ray. -/
def loc (i : Cell) (u : ℝ) : Directions :=
  ((Optic.off i.1 i.2 u).1, sph.toSph (Optic.off i.1 i.2 u).2)

/-- Change of spatial magnitude on marked ray. -/
def factor (i : Cell) (u : ℝ) : ℝ :=
  rad (Optic.mark i.1 i.2 u).2

open Optic hiding A mark

variable {u : ℝ} {x : S3} {ξ : V 3} {a : Bool}

theorem base_mem : base true a u x ξ ∈ Icc 0 1 :=
  ⟨mul_nonneg (iris_nonneg ..) (band_nonneg ..),
   (mul_le_of_le_one_left (band_nonneg ..) (iris_le_one ..)).trans (band_le_one ..)⟩

theorem base_energy (h : base true a u x ξ ≠ 0) :
    energy u x ξ < 32 * weHigh true :=
  (band_support (right_ne_zero_of_mul h)).2

variable [Pace]

theorem single (o : Outlook) (h : base true a u x ξ ≠ 0) (i : Cell) :
    y i u x ξ ^ 2 = bin i a (aim u x ξ) ^ 2 *
      (m * energy u x ξ * base true a u x ξ ^ 2) := by
  rw [y, Y, J, Finset.sum_eq_single a]
  · rw [mul_pow, Real.sq_sqrt (mul_nonneg m_pos.le (energy_nonneg ..)), mul_pow]
    ring
  · intro b _ ne
    exact mul_eq_zero_of_left (by_contra fun hb =>
      ne (o.unique (base_tube hb) (base_tube h))) _
  · simp

theorem y_cap (o : Outlook) (u : ℝ) (x : S3) (ξ : V 3) :
    ∑ i ∈ cells, y i u x ξ ^ 2 ≤ cap := by
  by_cases e : ∃ a, base true a u x ξ ≠ 0
  · obtain ⟨a, h⟩ := e
    simp_rw [single o h]
    rw [← Finset.sum_mul, partition a (o.aim_unit u x (base_tube h).1), one_mul]
    exact (mul_le_of_le_one_right (mul_nonneg m_pos.le (energy_nonneg ..))
      (pow_le_one₀ base_mem.1 base_mem.2)).trans (mul_le_mul_of_nonneg_left
        (base_energy h).le m_pos.le)
  · push Not at e
    simpa [y, Y, J, e] using cap_pos.le

end

/-- Band factor at a radius, with magnitude conversion k. -/
def gate (pq : ℝ × ℝ) (k r : ℝ) : ℝ :=
  bumpBand (k * r / pq.1) * bumpBand (k * r / pq.2)

section
omit [Request] [Design]
variable [CutAPI]

theorem gate_mem (pq : ℝ × ℝ) (k r : ℝ) : gate pq k r ∈ Icc 0 1 :=
  ⟨mul_nonneg (bumpBand_mem _).1 (bumpBand_mem _).1,
    (mul_le_of_le_one_left (bumpBand_mem _).1 (bumpBand_mem _).2).trans (bumpBand_mem _).2⟩

theorem gate_abs (pq : ℝ × ℝ) (k r : ℝ) : |gate pq k r| ≤ 1 := by
  rw [abs_of_nonneg (gate_mem ..).1]; exact (gate_mem ..).2

omit [CutAPI] in
/-- A product-difference estimate. -/
theorem smul_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (x y : E) :
    ‖a • x - b • y‖ ≤ |a| * ‖x - y‖ + |a - b| * ‖y‖ := by
  rw [show a • x - b • y = a • (x - y) + (a - b) • y by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]]
  exact (norm_add_le ..).trans (add_le_add (norm_smul_le ..) (norm_smul_le ..))

omit [CutAPI] in
theorem mul_diff (a b x y : ℝ) : |a * x - b * y| ≤ |a| * |x - y| + |a - b| * |y| :=
  smul_diff a b x y

theorem bump_lip :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p k l r : ℝ, 0 < p → 1 ≤ k → 1 ≤ l →
      |bumpBand (k * r / p) - bumpBand (l * r / p)| ≤ C * |k - l| := by
  have cs : HasCompactSupport bumpBand := by
    refine .of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2)) fun x hx => ?_
    exact abs_le.mp (by simpa using (bumpBand_support (x := x) zero_lt_one (by rw [div_one]; exact hx)).2.le)
  obtain ⟨C, hC⟩ := bumpBand_smooth.lipschitzWith_of_hasCompactSupport cs (by simp)
  refine ⟨↑C * 2, by positivity, fun p k l r hp hk hl => ?_⟩
  by_cases hr : |r| ≤ 2 * p
  · have h := hC.dist_le_mul (k * r / p) (l * r / p)
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, ← sub_mul] at h
    aprice [hr, h, hp, C.coe_nonneg]
  · have z (m : ℝ) (hm : 1 ≤ m) : bumpBand (m * r / p) = 0 := by
      by_contra ne
      have le := (bumpBand_support hp ne).2
      rw [abs_mul] at le
      exact hr ((le_mul_of_one_le_left (abs_nonneg _) (hm.trans (le_abs_self _))).trans le.le)
    rw [z _ hk, z _ hl, sub_zero, abs_zero]
    positivity

theorem gate_lip :
    ∃ C : ℝ, ∀ (pq : ℝ × ℝ) (k l r : ℝ), 0 < pq.1 → 0 < pq.2 → 1 ≤ k → 1 ≤ l →
      |gate pq k r - gate pq l r| ≤ C * |k - l| := by
  obtain ⟨C, _, h⟩ := bump_lip
  have b (x) : |bumpBand x| ≤ 1 := by
    rw [abs_of_nonneg (bumpBand_mem _).1]; exact (bumpBand_mem _).2
  refine ⟨C + C, fun pq k l r hp hq hk hl => (mul_diff ..).trans ?_⟩
  rw [add_mul]
  exact add_le_add
    ((mul_le_of_le_one_left (abs_nonneg _) (b _)).trans (h _ _ _ _ hq hk hl))
    ((mul_le_of_le_one_right (abs_nonneg _) (b _)).trans (h _ _ _ _ hp hk hl))

end

abbrev Reading := Directions → ℂ

def key [StagePt] (t : ℝ) (z : Directions) : ℝ :=
  covSize (t, z.1) z.2

section
variable [Scene] [WGeo.Yard] [UIdx]

/-- Weight for reading the model at a bin. -/
def readBin (A : Reading) (u : ℝ) (i : Cell) : ℂ :=
  (factor i u / 2) • A (loc i u)

def readKey [StagePt] (t u : ℝ) (i : Cell) : ℝ :=
  key t (loc i u)

/-- Desired weight on a packet, including `m`. -/
def weight [StagePt] (pq : ℝ × ℝ) (A : Reading) (t : ℝ) (x : S3) (ξ : V 3) : ℂ :=
  let z := (x, sph.toSph ξ)
  (m * rad ξ) • gate pq (key t z) (rad ξ) • (1 / 2:ℝ) • A z

/-- Bin-mask weight on a packet. -/
def mask (pq : ℝ × ℝ) (K : Cell → ℝ) (F : Cell → ℂ)
    (u : ℝ) (x : S3) (ξ : V 3) : ℂ :=
  ∑ i ∈ cells, y i u x ξ ^ 2 • gate pq (K i) (rad ξ) • F i

variable [CutAPI]

omit [WGeo.Yard] in
theorem weight_bound [StagePt] {pq : ℝ × ℝ} {A : Reading} {s : LocalScale}
    (hp : 0 < pq.1) (hA : Test s A) (t : ℝ) (hk : ∀ z, 1 ≤ key t z)
    (x : S3) (ξ : V 3) : ‖weight pq A t x ξ‖ ≤ m * pq.1 := by
  unfold weight
  set z := (x, sph.toSph ξ)
  change ‖(m * rad ξ) • gate pq (key t z) (rad ξ) • (1 / 2:ℝ) • A z‖ ≤ _
  by_cases e : gate pq (key t z) (rad ξ) = 0
  · rw [e, zero_smul, smul_zero, norm_zero]; exact mul_nonneg m_pos.le hp.le
  have h := (bumpBand_support hp (left_ne_zero_of_mul e)).2
  simp only [norm_smul, Real.norm_eq_abs]
  aprice [h, hk z, hA.bound z, gate_abs pq (key t z) (rad ξ), m_pos, hp]

end

omit [Request] [Design] in
/-- Finite positive combination with complex coefficients. -/
theorem norm_mix {I : Type} (s : Finset I) (w : I → ℝ) (a : I → ℂ)
    (C : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, w i ≠ 0 → ‖a i‖ ≤ C) :
    ‖∑ i ∈ s, w i • a i‖ ≤ (∑ i ∈ s, w i) * C := by
  rw [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw i hi)]
  by_cases h : w i = 0
  · rw [h, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (ha i hi h) (hw i hi)

section

open Optic hiding A mark

variable [Scene] [Pace] [WGeo.Yard] [UIdx]

theorem mask_bound [CutAPI] (o : Outlook)
    (pq : ℝ × ℝ) (K : Cell → ℝ) {F : Cell → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ i ∈ cells, ‖F i‖ ≤ C) (u : ℝ) (x : S3) (ξ : V 3) :
    ‖mask pq K F u x ξ‖ ≤ cap * C := by
  unfold mask
  refine (norm_mix _ _ _ C (fun _ _ => sq_nonneg _) ?_).trans
    (mul_le_mul_of_nonneg_right (y_cap o ..) hC)
  intro i hi _
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (gate_abs ..)).trans (hF i hi)

omit [WGeo.Yard] in
theorem day (hs : 0 < sigma) {u} (hu : u ∈ hours) : Day u :=
  ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hu.1, by
    have b := hu.2
    unfold noon at b
    aprice [hs, b, hu.1]⟩

theorem factor_abs (o : Outlook) (hs : 0 < sigma) {u} (hu : u ∈ hours)
    {i} (hi : i ∈ cells) : |factor i u| ≤ 4 := by
  rw [factor, abs_of_nonneg (rad_nonneg _)]
  exact (o.mark_energy _ (star_unit hi) (day hs hu)).2.trans
    (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hs.le hu.1))))

theorem read_bound (o : Outlook) (hs : 0 < sigma) {u} (hu : u ∈ hours)
    {s A} (hA : Test s A) {i} (hi : i ∈ cells) : ‖readBin A u i‖ ≤ 2 := by
  rw [readBin, norm_smul]
  aprice [factor_abs o hs hu hi, hA.bound (loc i u)]

end

section
omit [Request] [Design]

theorem turn (x y : V 3) :
    rad x * dist (sph.toSph x) (sph.toSph y) ≤ 2 * rad (x - y) := by
  let a := sph.incl (sph.toSph x)
  let b := sph.incl (sph.toSph y)
  change rad x * dist a b ≤ _
  rw [dist_eq_norm, ← Real.norm_of_nonneg (rad_nonneg x), ← norm_smul, smul_sub]
  have e : rad x • a - rad x • b = (x - y) - (rad x - rad y) • b := by
    rw [show rad x • a = x from sph.rad_smul_incl_toSph _, sub_smul,
      show rad y • b = y from sph.rad_smul_incl_toSph _]
    abel
  rw [e, two_mul]
  refine (norm_le_rad _).trans ((rad_sub_le ..).trans (add_le_add le_rfl ?_))
  rw [rad_smul, show rad b = 1 from sph.rad_incl _, mul_one]
  exact abs_rad_sub_rad_le x y

theorem dist_chord (x y : S3) : dist x y ≤ rad (x.1 - y.1) := by
  change dist x.1 y.1 ≤ _
  rw [dist_eq_norm]; exact norm_le_rad _

end

/-- Error factor for geometric comparisons. -/
def wiggle [Moment] : ℝ := 2 ^ 7 * Optic.nu ^ 5 * mesh

/-- Scale hypothesis for observing the front, and some simple comparisons. -/
structure View [Scene] [Pace] [UIdx] (u R : ℝ) : Prop where
  sig : 0 < sigma
  hr : u ∈ hours
  pos : 0 < R
  le : R ≤ 1
  focus : Optic.A + |Real.sin u| ≤ R * Optic.nu ^ 2
  nu : 1 ≤ Optic.nu
  small : Optic.A ≤ mesh
  magnify : N ^ (-0.02 : ℝ) ≤ mesh
  fine : mesh < 1

section

open Optic hiding A mark
variable [Scene] [Pace] [WGeo.Yard] [UIdx]

/-- Front and label comparisons, assuming a bin detects the aim. -/
theorem wiggle_ray (o : Outlook) {u R : ℝ} (h : View u R)
    {a : Bool} {x : S3} {ξ : V 3}
    (hb : |base true a u x ξ - 1| ≤ mesh)
    (hz : rad (z a u x ξ) ≤ R * mesh)
    {i} (hi : i ∈ cells) (hf : bin i a (aim u x ξ) ≠ 0) :
    dist x (loc i u).1 / R ≤ wiggle ∧
    dist (sph.toSph ξ) (loc i u).2 ≤ wiggle ∧
    |m * rad ξ - m * energy u x ξ * base true a u x ξ ^ 2 * factor i u| ≤
      cap * wiggle := by
  obtain ⟨rfl, hd⟩ := support hi hf
  have ne : base true i.1 u x ξ ≠ 0 := by
    intro e
    rw [e, zero_sub, abs_neg, abs_one] at hb
    exact h.fine.not_ge hb
  have tube := base_tube ne
  have dt := day h.sig h.hr
  have aim_ok := o.aim_unit u x tube.1
  have star := star_unit hi
  have ang : rad (aim u x ξ - i.2) ≤ 2 * mesh := by
    exact (rad_le _).trans (mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) hd.le (norm_nonneg _) (by norm_num))
  constructor
  · rw [div_le_iff₀ h.pos]
    refine (dist_triangle _ (off i.1 (aim u x ξ) u).1 _).trans
      ((add_le_add ((dist_chord ..).trans (o.tube_pos dt tube))
      ((dist_chord _ (off i.1 i.2 u).1).trans (o.off_pos _ aim_ok star dt))).trans ?_)
    unfold wiggle
    aprice [hz, h.nu, h.focus, ang, h.pos, mesh_pos, Optic.A_pos, rad_nonneg (aim u x ξ - i.2)]
  let e := energy u x ξ
  let q := (off i.1 i.2 u).2
  have ep : 0 < e := o.energy_pos _ _ tube.1
  have mom : rad (ξ - e • q) ≤ 2 ^ 2 * e * nu * mesh := by
    rw [← sub_add_sub_cancel ξ (e • (off i.1 (aim u x ξ) u).2) (e • q), ← smul_sub]
    refine (rad_add_le ..).trans ?_
    rw [rad_smul, abs_of_pos ep]
    refine (add_le_add (o.tube_mom dt tube)
      (mul_le_mul_of_nonneg_left (o.off_mom _ aim_ok star dt) ep.le)).trans ?_
    have zle := hz.trans (mul_le_of_le_one_left mesh_pos.le h.le)
    rw [← mul_assoc e nu, ← mul_add]
    have le := (add_le_add zle ang).trans (show _ ≤ 2 ^ 2 * mesh by rarith [mesh_pos])
    refine (mul_le_mul_of_nonneg_left le (mul_nonneg ep.le nu_pos.le)).trans ?_
    unfold e
    exact le_of_eq (by ring)
  constructor
  · have a := turn ξ (e • q)
    rw [sph.toSph_smul ep] at a
    change dist _ (sph.toSph q) ≤ _
    have b : nu⁻¹ * e ≤ rad ξ := (o.tube_energy dt tube).1
    unfold wiggle; aprice [a, b, ep, mom, h.nu, mesh_pos]
  let b := base true i.1 u x ξ
  let d := factor i u
  have be : |1 - b ^ 2| ≤ 2 * mesh := by
    have ba : b ∈ Icc 0 1 := base_mem
    change |b - 1| ≤ _ at hb
    aprice [hb, ba.1, ba.2, mesh_pos]
  have rd := abs_rad_sub_rad_le ξ (e • q)
  rw [rad_smul, abs_of_pos ep] at rd
  have dd : |rad q - d| ≤ nu * Optic.A :=
    (abs_rad_sub_rad_le ..).trans (o.off_mark i.1 star dt).2
  have fd : |d| ≤ 2 ^ 2 := (factor_abs o h.sig h.hr hi).trans (by norm_num)
  have st : |rad q - b ^ 2 * d| ≤ 2 ^ 4 * nu * mesh := by
    rw [show rad q - b ^ 2 * d = rad q - d + (1 - b ^ 2) * d by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    refine (add_le_add (dd.trans (mul_le_mul_of_nonneg_left h.small nu_pos.le))
      (mul_le_mul be fd (abs_nonneg _) (mul_nonneg zero_le_two mesh_pos.le))).trans ?_
    rarith [mesh_pos, le_mul_of_one_le_left mesh_pos.le h.nu]
  have cost : m * e ≤ cap :=
    mul_le_mul_of_nonneg_left (base_energy ne).le m_pos.le
  rw [show m * rad ξ - m * e * b ^ 2 * d =
    m * (rad ξ - e * rad q + e * (rad q - b ^ 2 * d)) by ring]
  unfold wiggle
  aprice [rd.trans mom, st, cost, h.nu, m_pos, ep, mesh_pos]

end

section

omit [Request] [Design]

variable [StagePt]

/-- Angular multiplier and gate as a function of the ray. -/
def filterVal (pq : ℝ × ℝ) (A : Reading) (t r : ℝ) (z : Directions) : ℂ :=
  gate pq (key t z) r • (1 / 2:ℝ) • A z

def UniformKey (D : ℝ) : Prop :=
  ∀ (s : LocalScale), 0 < s.R → s.R ≤ 1 →
  ∀ pq : ℝ × ℝ, 0 < pq.1 → 0 < pq.2 →
  ∀ A, Test s A → ∀ t r z w,
    ‖filterVal pq A t r z - filterVal pq A t r w‖ ≤
      D * (dist z.1 w.1 / s.R + dist z.2 w.2)

theorem filter_bound [CutAPI] (pq : ℝ × ℝ) {s A} (hA : Test s A)
    (t r : ℝ) (z : Directions) : ‖filterVal pq A t r z‖ ≤ 1 := by
  simp only [filterVal, norm_smul]
  aprice [gate_abs pq (key t z) r, hA.bound z]

end

theorem uniform [Scene] [Stage] [CutAPI] [CovSizeAPI] :
    ∃ D : ℝ, 0 ≤ D ∧ Ev (UniformKey D) := by
  obtain ⟨C, hC, c⟩ := CovSizeAPI.law
  obtain ⟨B, b⟩ := gate_lip
  refine ⟨1 + |B| * C, by positivity, ?_⟩
  filter_upwards [c] with _ c s hp hR pq hp' hq' A hA t r z w
  have k : |key t z - key t w| ≤ C * (dist z.1 w.1 / s.R + dist z.2 w.2) := by
    refine (c.lip (t, z.1) (t, w.1) z.2 w.2).trans (mul_le_mul_of_nonneg_left
      (add_le_add ?_ le_rfl) hC.le)
    simpa [Prod.dist_eq] using le_div_self (dist_nonneg (x := z.1) (y := w.1)) hp hR
  have lb (u) : 1 ≤ key t u := (c.bound ..).1
  unfold filterVal
  refine (smul_diff ..).trans ?_
  rw [← smul_sub, norm_smul, norm_smul, add_mul]
  refine add_le_add (mul_le_mul (gate_abs ..)
    ((mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hA.lip z w))
    (by positivity) zero_le_one) ?_
  refine (mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_left
    (norm_nonneg _) (by norm_num)).trans (hA.bound w))).trans ?_
  rw [mul_assoc]
  exact (b _ _ _ _ hp' hq' (lb z) (lb w)).trans
    (mul_le_mul (le_abs_self _) k (abs_nonneg _) (abs_nonneg _))

def err [Moment] (D : ℝ) : ℝ :=
  4 * cap * (D * (wiggle + wiggle)) + cap * wiggle

section
open Optic hiding A mark
variable [Scene] [Pace] [WGeo.Yard] [CutAPI] [UIdx] [StagePt]

/-- The packet multiplier comparison. -/
theorem approx (o : Outlook) {s : LocalScale} {u : ℝ} (h : View u s.R)
    {D} (hD : 0 ≤ D) (hd : UniformKey D)
    {pq : ℝ × ℝ} (hp : 0 < pq.1) (hq : 0 < pq.2)
    {A} (hA : Test s A) (t : ℝ)
    {a : Bool} {x : S3} {ξ : V 3}
    (hb : |base true a u x ξ - 1| ≤ N ^ (-0.02 : ℝ))
    (hz : rad (z a u x ξ) ≤ s.R * N ^ (-0.02 : ℝ)) :
    ‖mask pq (readKey t u) (readBin A u) u x ξ - weight pq A t x ξ‖ ≤ err D := by
  have hb := hb.trans h.magnify
  have hz := hz.trans (mul_le_mul_of_nonneg_left h.magnify h.pos.le)
  have ne : base true a u x ξ ≠ 0 := by
    intro e; rw [e, zero_sub, abs_neg, abs_one] at hb; exact h.fine.not_ge hb
  have part := partition a (o.aim_unit u x (base_tube ne).1)
  let z : Directions := (x, sph.toSph ξ)
  let F := filterVal pq A t (rad ξ)
  let d (i) := m * energy u x ξ * base true a u x ξ ^ 2 * factor i u
  let w (i) := bin i a (aim u x ξ) ^ 2
  change ∑ i ∈ cells, w i = 1 at part
  have e : mask pq (readKey t u) (readBin A u) u x ξ =
      ∑ i ∈ cells, w i • d i • F (loc i u) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [single o ne]
    unfold w d F readKey readBin filterVal
    simp only [smul_smul]
    congr 1
    ring
  rw [e]
  change ‖_ - (m * rad ξ) • F z‖ ≤ _
  rw [← one_smul ℝ ((m * rad ξ) • F z), ← part, Finset.sum_smul, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine (norm_mix _ _ _ (err D) (fun _ _ => sq_nonneg _) ?_).trans (by rw [part, one_mul])
  intro i hi he
  have bin_ne : bin i a (aim u x ξ) ≠ 0 := fun e => he (by simp [e])
  obtain ⟨h1, h2, h3⟩ := wiggle_ray o h hb hz hi bin_ne
  have near := (hd s h.pos h.le pq hp hq A hA t (rad ξ) z (loc i u)).trans
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hD)
  rw [norm_sub_rev] at near
  rw [abs_sub_comm] at h3
  have bd : |d i| ≤ 4 * cap := by
    have c : m * energy u x ξ ≤ cap :=
      mul_le_mul_of_nonneg_left (base_energy ne).le m_pos.le
    unfold d
    have b : base true a u x ξ ∈ Icc 0 1 := base_mem
    aprice [c, m_pos, energy_nonneg u x ξ, b.1, b.2, factor_abs o h.sig h.hr hi]
  exact (smul_diff ..).trans (add_le_add
    (mul_le_mul bd near (norm_nonneg _) (by have := cap_pos; positivity))
    ((mul_le_of_le_one_right (abs_nonneg _) (filter_bound pq hA ..)).trans h3))

end

section

def small [Moment] : ℝ := N ^ (-1 / (c 5 : ℝ))

theorem small_pos [Moment] : 0 < small := Real.rpow_pos_of_pos N_pos _

variable [Scene]

theorem cap_le : cap ≲[faint] N ^ b := by
  simp only [cap, Optic.weHigh, ite_true]; price []

theorem err_le [Sparse] (D : ℝ) : Ev (err D ≤ small) := by
  unfold err wiggle mesh tol small Optic.nu
  unfold Optic.tau
  price [cap_le]

theorem view [Sparse] [Pace] [Timing] {u R : Hy ℝ} (hu : Ev (u ∈ hours))
    (hp : Ev (0 < R)) (hl : Ev (R ≤ 1))
    (hf : Ev (Optic.A + |Real.sin u| ≤ R * N ^ (2 * Optic.tau))) :
    Ev (View u R) := by
  have b : Ev (1 ≤ Optic.nu ∧ Optic.A ≤ mesh ∧ N ^ (-0.02 : ℝ) ≤ mesh ∧ mesh < 1) := by
    unfold Optic.nu Optic.A mesh tol; price []
  have g : Ev (Optic.A + |Real.sin u| ≤ R * Optic.nu ^ 2) := by
    unfold Optic.nu; price [hf, hp]
  filter_upwards [hu, hp, hl, g, b, sigma_small] with _ hu hp hl g b s
  exact ⟨s.1, hu, hp, hl, g, b.1, b.2.1, b.2.2.1, b.2.2.2⟩

end

/-! ## Quadratic readings

On finite label sets, think of a packet test simply as an
expectation with complex weight. We record comparison rules
which avoid any loss for the number of labels.
-/

section
omit [Request] [Design]

variable {J : Type} [Fintype J]

/-- A quadratic reading. -/
def quad (x w : Arr J) : ℂ :=
  ∑ j, ‖x j‖ ^ 2 • w j

theorem quad_sub (x v w : Arr J) :
    quad x v - quad x w = quad x (v - w) := by
  simp [quad, smul_sub, Finset.sum_sub_distrib]

theorem quad_sum {I : Type} (x : Arr J) (s : Finset I) (w : I → Arr J) :
    quad x (fun j => ∑ i ∈ s, w i j) = ∑ i ∈ s, quad x (w i) := by
  simp only [quad, Finset.smul_sum]; rw [Finset.sum_comm]

theorem quad_smul (a : ℝ) (x w : Arr J) :
    quad (a • x) w = a ^ 2 • quad x w := by
  simp only [quad, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_smul,
    Finset.smul_sum]

theorem wnorm_sum (x : Arr J) : wnorm 1 x ^ 2 = ∑ j, ‖x j‖ ^ 2 := by
  have hx : Fits 1 x := (show FinSupp x from Set.toFinite _).fits _
  simpa [tsum_fintype] using hx.energy.tsum_eq.symm

theorem quad_bound (x : Arr J) {w : Arr J} {C : ℝ} (h : ∀ j, ‖w j‖ ≤ C) :
    ‖quad x w‖ ≤ wnorm 1 x ^ 2 * C := by
  rw [wnorm_sum]
  exact norm_mix _ _ _ C (fun _ _ => sq_nonneg _) (fun j _ _ => h j)

theorem quad_local (x : Arr J) {w : Arr J} {C E : ℝ} (S : Set J)
    (h : ∀ j, ‖w j‖ ≤ C) (p : 0 ≤ E) (e : ∀ j ∈ S, ‖w j‖ ≤ E) :
    ‖quad x w‖ ≤ wnorm 1 x ^ 2 * E + wnorm 1 (Sᶜ.indicator x) ^ 2 * C := by
  classical
  rw [wnorm_sum, wnorm_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hj : j ∈ S
  · simp only [indicator_of_notMem (show j ∉ Sᶜ by simp [hj]), norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (e j hj) (sq_nonneg _)
  · rw [indicator_of_mem (mem_compl hj)]
    exact le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) p)
      (mul_le_mul_of_nonneg_left (h j) (sq_nonneg _))

theorem quad_diff (x y : Arr J) {w : Arr J} {C : ℝ} (cp : 0 ≤ C)
    (h : ∀ j, ‖w j‖ ≤ C) :
    ‖quad x w - quad y w‖ ≤
      wnorm 1 (x - y) * (wnorm 1 x + wnorm 1 y) * C := by
  have cs (a b : Arr J) : ∑ j, ‖a j‖ * ‖b j‖ ≤ wnorm 1 a * wnorm 1 b := by
    simpa only [← wnorm_sum, Real.sqrt_sq (wnorm_nonneg _ _)] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖a j‖) (fun j => ‖b j‖)
  rw [mul_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add (cs _ _) (cs _ _)) cp)
  rw [← Finset.sum_add_distrib, Finset.sum_mul, quad, quad, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_smul, norm_smul, ← mul_add]
  refine mul_le_mul ?_ (h j) (norm_nonneg _) (by positivity)
  rw [sq_sub_sq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le ..) (by positivity)

end

/-! ## Frequency padding

For the restoration step we also use lower bands than the ones
in the hard density. We use exactly the same gate factors. The
padded sum of gates has the advantage of being exactly 1 on
every frequency touched by the transported tests.
-/

/-- Lower frequency pad. -/
def floorP [Moment] : ℝ := m⁻¹ * N ^ (-0.16 : ℝ)

section
variable [Moment]

def rack (G : ℝ) : Finset ℝ := dyads.filter fun p => floorP ≤ p ∧ p ≤ G

def pad (G : ℝ) : Finset (ℝ × ℝ) :=
  ((rack G) ×ˢ rack G).filter fun pq => pq.1 ≤ 8 * pq.2 ∧ pq.2 ≤ 8 * pq.1

theorem floor_pos : 0 < floorP :=
  mul_pos (inv_pos.mpr m_pos) (Real.rpow_pos_of_pos N_pos _)

variable {G p : ℝ} {pq : ℝ × ℝ}

theorem rack_mem (h : p ∈ rack G) : p ∈ dyads ∧ p ∈ Icc floorP G :=
  Finset.mem_filter.mp h

theorem pad_mem (h : pq ∈ pad G) :
    pq.1 ∈ rack G ∧ pq.2 ∈ rack G ∧ pq.1 ≤ 8 * pq.2 ∧ pq.2 ≤ 8 * pq.1 := by
  obtain ⟨a, b⟩ := Finset.mem_filter.mp h
  obtain ⟨c, d⟩ := Finset.mem_product.mp a
  exact ⟨c, d, b⟩

theorem rack_pos (h : p ∈ rack G) : 0 < p :=
  floor_pos.trans_le (rack_mem h).2.1

theorem pad_pos (h : pq ∈ pad G) : 0 < pq.1 ∧ 0 < pq.2 :=
  ⟨rack_pos (pad_mem h).1, rack_pos (pad_mem h).2.1⟩

theorem hard_mem (h : pq ∈ hardPairs G) :
    pq.1 ∈ hardDyads G ∧ pq.2 ∈ hardDyads G ∧ pq.1 ≤ 8 * pq.2 ∧ pq.2 ≤ 8 * pq.1 := by
  obtain ⟨a, b⟩ := Finset.mem_filter.mp h
  obtain ⟨c, d⟩ := Finset.mem_product.mp a
  exact ⟨c, d, b⟩

theorem hard_band (h : p ∈ hardDyads G) :
    p ∈ dyads ∧ G * N ^ (-0.04 : ℝ) ≤ p ∧ p ≤ G :=
  Finset.mem_filter.mp h

theorem hard_pad (h : floorP ≤ G * N ^ (-0.04 : ℝ)) :
    hardPairs G ⊆ pad G := by
  have f {p} (m : p ∈ hardDyads G) : p ∈ rack G :=
    Finset.mem_filter.mpr ⟨(hard_band m).1, h.trans (hard_band m).2.1, (hard_band m).2.2⟩
  intro pq e
  obtain ⟨a, b, d⟩ := hard_mem e
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨f a, f b⟩, d⟩

theorem pad_extra (h : pq ∈ pad G) (n : pq ∉ hardPairs G) :
    pq.1 ≤ 8 * (G * N ^ (-0.04 : ℝ)) := by
  obtain ⟨a, b, d⟩ := pad_mem h
  by_contra! e
  refine n (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, d⟩)
  · exact Finset.mem_filter.mpr
      ⟨(rack_mem a).1, by rarith [e, rack_pos a], (rack_mem a).2.2⟩
  · exact Finset.mem_filter.mpr
      ⟨(rack_mem b).1, by rarith [e, d.1], (rack_mem b).2.2⟩

theorem pad_size (G) : (pad G).card ≤ dyads.card * dyads.card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card fun pq h => Finset.mem_product.mpr
    ⟨(rack_mem (pad_mem h).1).1, (rack_mem (pad_mem h).2.1).1⟩

theorem hard_size (G) : (hardPairs G).card ≤ dyads.card * dyads.card := by
  rw [← Finset.card_product]
  exact Finset.card_le_card fun pq h => Finset.mem_product.mpr
    ⟨(hard_band (hard_mem h).1).1, (hard_band (hard_mem h).2.1).1⟩

variable [CutAPI]

theorem rack_sum (h : 1 ≤ floorP) (g : G ≤ m ^ (-10 : ℝ))
    {l} (hl : 2 * floorP ≤ l) (hu : 2 * l ≤ G) :
    ∑ p ∈ rack G, bumpBand (l / p) = 1 := by
  have pos : 1 ≤ l := by rarith [h, hl]
  rw [Finset.sum_subset (show rack G ⊆ dyads from fun p r => (rack_mem r).1),
    bumpBand_sum pos, bumpLow_eq_one]
  · have b := (hu.trans g).trans overflow_size.1.le
    have op : 0 < overflow := by rarith [b, pos]
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one op).mpr b
  · intro p a n
    by_contra ne
    have bd := bumpBand_support (zero_lt_one.trans_le (dyads_size a).1) ne
    rw [abs_of_nonneg (zero_le_one.trans pos)] at bd
    exact n (Finset.mem_filter.mpr ⟨a, by rarith [hl, bd.2], by rarith [hu, bd.1]⟩)

theorem pad_sum (h : 1 ≤ floorP) (g : G ≤ m ^ (-10 : ℝ))
    {k} (hk : k ∈ Icc 1 2) {r} (hr : r ∈ Icc (2 * floorP) (G / 4)) :
    ∑ pq ∈ pad G, gate pq k r = 1 := by
  have rp : 0 ≤ r := by rarith [h, hr.1]
  have e := rack_sum h g (hr.1.trans (le_mul_of_one_le_left rp hk.1))
    (by rarith [hr.2, mul_le_mul_of_nonneg_right hk.2 rp])
  have s : pad G ⊆ rack G ×ˢ rack G := Finset.filter_subset ..
  rw [Finset.sum_subset s]
  · rw [Finset.sum_product]
    simp only [gate, ← Finset.mul_sum, e, mul_one]
  · intro pq m n
    obtain ⟨a, b⟩ := Finset.mem_product.mp m
    by_contra ne
    have p := bumpBand_support (rack_pos a) (left_ne_zero_of_mul ne)
    have q := bumpBand_support (rack_pos b) (right_ne_zero_of_mul ne)
    exact n (Finset.mem_filter.mpr ⟨m, by rarith [p.1, q.2, rack_pos b],
      by rarith [q.1, p.2, rack_pos a]⟩)

end

variable [Scene] [DyadAPI]

theorem pad_card (G : Hy ℝ) : (↑(pad G).card) ≲[faint] 1 := by
  price [dyads_card, show Ev ((pad G).card ≤ dyads.card * dyads.card) from
    .of_forall (pad_size _)]

theorem hard_card (G : Hy ℝ) : (↑(hardPairs G).card) ≲[faint] 1 := by
  price [dyads_card, show Ev ((hardPairs G).card ≤ dyads.card * dyads.card) from
    .of_forall (hard_size _)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Density
