module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge.Flight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstReductionBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Config
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Annular routing

First, one scale of the global right inverse. Input supported on the ring 1 ≤ len ≤ 2.
Two legs and a differential finish:
* First routes into the forward half. Near the negative pole it moves
  sideways (to a tiny positive time), direction selectable. Inside the
  smaller cap use pure symmetric noise to get odd amplitude at t=0.
* Second routes into a tiny pole neighborhood, selecting the witness
  region by a determinant condition.
* Finish by the endpoint differential operator.

The first leg leaves a smoothing-kernel remainder. We handle one kernel
column (source point) at a time: the second leg plus differential finish
give the tail kernel, with divergence exactly that column.

`sail` compresses the unit-scale construction into a single amplitude,
`amp` the dilation average. Regularity via `Floe` (including parameter
dependence); `Cold` is the corresponding hypothesis on the anchor.
See `spread` and `spread_solves` for the global right inverse.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge

set_option autoImplicit false
open scoped Accelerate

open scoped EO Est Price

open Filter Topology MeasureTheory

open Metric
variable {n : ℕ∞} {a : Anchor} {ν x y z v : Pt} {s t : ℝ}

def ringBand : Set Pt := {x | 1 ≤ len x ∧ len x ≤ 2}

def hub : Set Pt := {x | 0 ≤ x 0 ∧ 1/2 ≤ len x ∧ len x ≤ 5}

def trail : Set Pt := {x | 0.001 ≤ len x ∧ len x ≤ 5}

abbrev velocities : Set Pt := closedBall 0 100

def north : Pt := Pi.single 0 1

structure Layout (a : Anchor) : Prop where
  pos : 0 < a.e
  gap : a.e < a.d
  last : a.d < 1

def Lateral (ν : Pt) : Prop := len ν = 1 ∧ ν 0 = 0

def ε (a : Anchor) : ℝ := (a.d - a.e)/10000

/-- Side cone. -/
def shoulder (ν : Pt) (s : ℝ) (x : Pt) : Prop := s * len x ≤ ν ⬝ᵥ x

/-- Support guarantee on points `y` downstream of force at `x`.
Closed cones near the north must be preserved. When starting sufficiently far
south there's a similar sideways guarantee up to the forward half. (Vary `ν`;
this flexibility will be useful in `Center`.) -/
structure Reach (a : Anchor) (ν x y : Pt) : Prop where
  cone {s : ℝ} : 0 ≤ s → s ≤ a.e → x ∈ cone s → y ∈ cone s
  side {s : ℝ} : 0 ≤ s → s ≤ 1/2 →
    x 0 ≤ -len x / 2 → shoulder ν s x →
    0 ≤ y 0 ∨ shoulder ν s y

/-! ## Geometry -/

theorem Layout.lt (ha : Layout a) : a.e < 1 := ha.gap.trans ha.last

theorem Layout.epos (ha : Layout a) : 0 < ε a := by
  unfold ε; price [ha.gap]

theorem Layout.esmall (ha : Layout a) : ε a ≤ 0.0001 := by
  unfold ε; price [ha.last, ha.pos]

@[simp] theorem north_zero : north 0 = 1 := by simp [north]
@[simp] theorem len_north : len north = 1 := by simp [north]

theorem vel_cpt : IsCompact velocities := isCompact_closedBall _ _

theorem ring_cpt : IsCompact ringBand :=
  (isCompact_closedBall 0 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_len)
    (fun x hx => mem_closedBall_zero_iff.mpr ((norm_le_len x).trans hx.2))

theorem hub_cpt : IsCompact hub :=
  (isCompact_closedBall 0 5).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_Icc.preimage continuous_len))
    (fun x hx => mem_closedBall_zero_iff.mpr ((norm_le_len x).trans hx.2.2))

theorem hub_trail : hub ⊆ trail :=
  fun _ h => ⟨le_trans (by norm_num) h.2.1, h.2.2⟩

theorem ring_trail : ringBand ⊆ trail :=
  fun _ h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

theorem trail_ne (h : x ∈ trail) : x ≠ 0 := len_pos.mp (lt_of_lt_of_le (by norm_num) h.1)

def mix (t : ℝ) (x z : Pt) := (1-t) • x + t • z

theorem mix_eq (x v : Pt) (t) : mix t x (x+v) = x + t • v := by
  simp [mix, sub_smul, smul_add, ← add_assoc]

theorem mix_len (ht : t ∈ unitInterval) (x z) :
    len (mix t x z) ≤ (1-t)*len x + t*len z := by
  refine (len_add_le _ _).trans ?_
  rw [len_smul, len_smul, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]

theorem mix_bound (ht : t ∈ unitInterval) {b : ℝ} (hx : len x ≤ b) (hz : len z ≤ b) :
    len (mix t x z) ≤ b := by
  price only [mix_len ht x z, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hz ht.1]

theorem mix_floor (ht : t ∈ unitInterval) (x z) :
    (1-t)*len x - t*len z ≤ len (mix t x z) := by
  rw [sub_le_iff_le_add]
  have := len_sub_le ((1-t) • x + t • z) (t • z)
  rwa [add_sub_cancel_right, len_smul, len_smul, abs_of_nonneg ht.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2)] at this

theorem mix_cone (ht : t ∈ unitInterval) (hs : 0 ≤ s) {b c : ℝ}
    (hx : s * len x ≤ b) (hz : s * len z ≤ c) :
    s * len (mix t x z) ≤ (1-t)*b + t*c := by
  price only [mul_le_mul_of_nonneg_left (mix_len ht x z) hs,
    mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2), mul_le_mul_of_nonneg_left hz ht.1]

theorem mix_dot (t) (ν x z) :
    ν ⬝ᵥ mix t x z = (1-t)*(ν ⬝ᵥ x) + t*(ν ⬝ᵥ z) := by
  simp [mix, dotProduct_add, dotProduct_smul]

def portside (ν : Pt) : Pt := (0.001 : ℝ) • north + (4 : ℝ) • ν

theorem drift (h : len (z-y) ≤ ε a) :
    |z 0 - y 0| ≤ ε a ∧ |len z - len y| ≤ ε a :=
  ⟨(abs_apply_le_len (z-y) 0).trans h, (abs_len_sub_len_le z y).trans h⟩

theorem land_north (ha : Layout a) (h : len (z-y) ≤ ε a)
    (hy : a.e * len y + 2 * ε a ≤ y 0) (ν x) : Reach a ν x z := by
  have hc : a.e * len z ≤ z 0 := by price only [hy, ha.pos, ha.lt, drift h]
  have hz := len_nonneg z
  exact ⟨fun _ hs _ => (mul_le_mul_of_nonneg_right hs hz).trans hc,
    fun _ _ _ _ => .inl ((mul_nonneg ha.pos.le hz).trans hc)⟩

theorem Reach.trans_hub (ha : Layout a) (h : Reach a ν x y) (hy : y ∈ hub)
    (h' : Reach a ν y z) : Reach a ν x z := by
  have hy' : 0 * len y ≤ y 0 := (zero_mul _).trans_le hy.1
  have hz : 0 * len z ≤ z 0 := h'.cone le_rfl ha.pos.le hy'
  rw [zero_mul] at hz
  exact ⟨fun h1 h2 hx => h'.cone h1 h2 (h.cone h1 h2 hx), fun _ _ _ _ => .inl hz⟩

/-- Support guarantee plus annulus control for a whole leg from `x` to `z`. -/
structure Trip (a : Anchor) (ν x z : Pt) : Prop where
  endpt : z ∈ hub
  point {t : ℝ} (ht : t ∈ unitInterval) : mix t x z ∈ trail ∧ Reach a ν x (mix t x z)

theorem Trip.reach (h : Trip a ν x z) : Reach a ν x z := by
  simpa [mix] using (h.point (t := 1) ⟨by norm_num, le_rfl⟩).2

theorem north_hub (ha : Layout a) (hz : len (z - north) ≤ ε a) : z ∈ hub ∧ 0.9 ≤ z 0 := by
  rw [hub, Set.mem_ofPred_eq]
  price +defeq only [drift hz, len_north, north_zero, ha.esmall]

theorem north_reach (ha : Layout a) (hz : len (z - north) ≤ ε a) (ν x) :
    Reach a ν x z := by
  exact land_north ha hz (by unfold ε; price only [len_north, north_zero, ha.lt, ha.last]) ν x

theorem trip_north (ha : Layout a)
    (hx : 1/2 ≤ len x) (hx' : len x ≤ 5) (hx₀ : -0.02 ≤ x 0)
    (hz : len (z - north) ≤ ε a) (ν : Pt) : Trip a ν x z := by
  obtain ⟨he, hz₀⟩ := north_hub ha hz
  have reach := north_reach ha hz ν x
  refine ⟨he, fun {t} ht => ⟨?_, ⟨fun hs h' hc => mix_cone ht hs hc (reach.cone hs h' hc),
    fun _ _ hb => (by price only [hx, hx₀, hb] : False).elim⟩⟩⟩
  -- Stay away from zero: early on by the triangle inequality,
  -- thereafter by looking at the time component.
  refine ⟨?_, mix_bound ht hx' he.2.2⟩
  rcases le_total t 0.05 with h | h
  · price only [hx, he.2.2, ht.1, h, mix_floor ht x z]
  · refine le_trans ?_ (abs_le.mp (abs_apply_le_len _ 0)).2
    change _ ≤ (1-t)*x 0 + t*z 0
    price only [hx₀, hz₀, ht.2, h]

theorem trip_near (ha : Layout a) (hx : x ∈ ringBand)
    (hx₀ : a.e * len x + 2 * ε a ≤ x 0) (hz : len (z-x) ≤ ε a) (ν : Pt) :
    Trip a ν x z := by
  have near (w : Pt) (hw : len (w-x) ≤ ε a) : w ∈ hub := by
    rw [hub, Set.mem_ofPred_eq]
    price +defeq only [hx.1, hx.2, hx₀, drift hw, ha.esmall, ha.pos]
  refine ⟨near z hz, fun {t} ht => ?_⟩
  have hm : len (mix t x z - x) ≤ ε a := by
    rw [show mix t x z - x = t • (z-x) by unfold mix; module,
      len_smul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (len_nonneg _) ht.2).trans hz
  exact ⟨hub_trail (near _ hm), land_north ha hm hx₀ ν x⟩

theorem port_len (hn : Lateral ν) : len (portside ν) ≤ 4.1 := by
  refine (len_add_le _ _).trans ?_
  rw [len_smul, len_smul, len_north, hn.1]; norm_num

theorem Lateral.dot (hn : Lateral ν) (x) : |ν ⬝ᵥ x| ≤ len x := by
  simpa [hn.1] using abs_dot_le ν x

theorem port_hub (ha : Layout a) (hn : Lateral ν) (hz : len (z - portside ν) ≤ ε a) :
    z ∈ hub ∧ z 0 ≤ 0.002 ∧ 3 ≤ ν ⬝ᵥ z := by
  have hd : 3 ≤ ν ⬝ᵥ z := by
    have h : ν ⬝ᵥ portside ν = 4 := by
      simp [portside, dotProduct_add, dotProduct_smul, ← len_sq_dot, hn.1, north, hn.2]
    have k := hn.dot (z - portside ν)
    rw [dotProduct_sub, h] at k
    price +defeq only [k, ha.esmall, hz]
  have hp : portside ν 0 = 0.001 := by simp [portside, hn.2]
  rw [hub, Set.mem_ofPred_eq]
  price +defeq only [hp, hd, drift hz, ha.esmall, port_len hn, hn.dot z]

theorem trip_side (ha : Layout a) (hn : Lateral ν) (hx : x ∈ ringBand)
    (hx₀ : x 0 ≤ -0.01) (hz : len (z - portside ν) ≤ ε a) : Trip a ν x z := by
  obtain ⟨he, hz₀, hd⟩ := port_hub ha hn hz
  refine ⟨he, fun {t} ht =>
    ⟨⟨?_, mix_bound ht (hx.2.trans (by norm_num)) he.2.2⟩, ⟨?_, ?_⟩⟩⟩
  · -- Stay away from zero: early on by time, thereafter by lateral component.
    rcases le_total t 0.5 with htt | htt
    · have hb := (abs_le.mp (abs_apply_le_len (mix t x z) 0)).1
      change _ ≤ (1-t)*x 0 + t*z 0 at hb
      price only [hb, hx₀, hz₀, ht.1, htt]
    · refine le_trans ?_ (abs_le.mp (hn.dot _)).2
      rw [mix_dot]
      have : -2 ≤ ν ⬝ᵥ x := by price only [hx.2, hn.dot x]
      price only [this, hd, htt, ht.2]
  · intro s hs _ hb
    have := (mul_nonneg hs (len_nonneg x)).trans hb
    exfalso; price +defeq only [this, hx₀]
  · intro s hs hs' _ hb
    right
    unfold shoulder; rw [mix_dot]
    exact mix_cone ht hs hb (by price only [hs, hs', he.2.2, hd])

/-! ## Kernels -/

abbrev rise := Real.smoothTransition

def large : ContDiffBump (0 : Pt) := ⟨6, 7, by norm_num, by norm_num⟩

def collar : ContDiffBump north := ⟨0.1, 0.2, by norm_num, by norm_num⟩

def mist (a : Anchor) (z : Pt) : ℝ := rise (1 - len z ^ 2 / ε a ^ 2)

def tucked (a : Anchor) (z : Pt) : Ten := a.g (tuck collar z)

def spark (a : Anchor) := End.spark false (tucked a)

def δ (a : Anchor) := spark a north / 2

/-- Select the final point, expressed relative to north. -/
def glow (a : Anchor) (z : Pt) : ℝ :=
  mist a z * rise (spark a (north + z) - δ a)

def total (f : Pt → ℝ) : ℝ := ∫ z in velocities, f z

def normed (f : Pt → ℝ) (z : Pt) : ℝ := f z / total f

def soft (x : Pt) := Real.sqrt (len x ^ 2 + rise (1 - len x ^ 2))

/-- Side/front crossover. -/
def midway (x : Pt) := rise (100*x 0 + 2)

/-- Tiny velocity cutoff. -/
def tiny (a : Anchor) (x : Pt) :=
  rise ((x 0 - a.e * soft x) / ε a - 2)

def cord (a : Anchor) : Conn :=
  fun x => rise (2000 * len x - 1) • christ a.g x

def frontK (a : Anchor) (ν x v : Pt) : ℝ :=
  (1 - midway x) * normed (mist a) (v + (tuck large x - portside ν))
  + midway x * ((1 - tiny a x) * normed (mist a) (v + (tuck large x - north))
                + tiny a x * normed (mist a) v)

def front (a : Anchor) (ν : Pt) : Leg := ⟨cord a, fun p => frontK a ν p.1 p.2⟩

def rear (a : Anchor) : Leg :=
  ⟨cord a, fun p => normed (glow a) (p.2 + (tuck large p.1 - north))⟩

structure Ready (n : ℕ∞) (a : Anchor) : Prop extends Layout a where
  metric (x : Pt) : x ≠ 0 → MetricAt n a.g x
  spark_pos : 0 < δ a

theorem rise_zero (h : t ≤ 0) : rise t = 0 :=
  Real.smoothTransition.zero_of_nonpos h

theorem rise_one (h : 1 ≤ t) : rise t = 1 :=
  Real.smoothTransition.one_of_one_le h

theorem rise_nn (t) : 0 ≤ rise t := Real.smoothTransition.nonneg _

theorem collar_ne (h : x ∈ closedBall north collar.rOut) : x ≠ 0 := by
  rintro rfl
  have hn : 1 ≤ ‖north‖ := by simpa using norm_le_pi_norm north 0
  have : dist 0 north ≤ 0.2 := h
  rw [dist_zero_left] at this
  price

theorem Ready.tucked_metric (ha : Ready n a) (y) : MetricAt n (tucked a) y :=
  tuck_metric _ (fun _ h => ha.metric _ (collar_ne h))

theorem Ready.lower (ha : Ready n a) {m : ℕ∞} (hm : m ≤ n) : Ready m a :=
  ⟨ha.toLayout, fun x hx => (ha.metric x hx).lower hm, ha.spark_pos⟩

theorem mist_rad (ha : Layout a) (h : mist a x ≠ 0) : len x ≤ ε a := by
  by_contra! hz
  apply h
  apply rise_zero
  rw [sub_nonpos, le_div_iff₀ (by exact pow_pos ha.epos _), one_mul]
  gcongr
  · exact ha.epos.le

theorem mist_pos (a : Anchor) : 0 < mist a 0 := by
  simp [mist, rise_one]

theorem glow_pos (ha : Ready n a) : 0 < glow a 0 := by
  unfold glow; rw [add_zero]
  apply mul_pos (mist_pos _) (Real.smoothTransition.pos_of_pos _)
  have := ha.spark_pos
  unfold δ at this ⊢
  price

structure Spray (f : Pt → ℝ) : Prop where
  cont : Continuous f
  pos : 0 < f 0
  nn (x : Pt) : 0 ≤ f x
  supp (x : Pt) : f x ≠ 0 → ‖x‖ ≤ 1

namespace Spray

variable {f : Pt → ℝ}

theorem off (hf : Spray f) (hx : ‖x‖ ≤ 90) (hv : v ∉ velocities) : f (v+x) = 0 := by
  by_contra h
  apply hv
  apply mem_closedBall_zero_iff.mpr
  have := norm_sub_le (v+x) x
  rw [add_sub_cancel_right] at this
  price [hf.supp _ h]

theorem off_normed (hf : Spray f) (hx : ‖x‖ ≤ 90) (hv : v ∉ velocities) :
    normed f (v+x) = 0 := by simp [normed, hf.off hx hv]

theorem eq_integral (hf : Spray f) : total f = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hv => by
    simpa using hf.off (x := 0) (by simp) hv)

theorem total_pos (hf : Spray f) : 0 < total f := by
  rw [hf.eq_integral]
  apply integral_pos_of_integrable_nonneg_nonzero hf.cont _ hf.nn hf.pos.ne'
  exact hf.cont.integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (fun _ hx => mem_closedBall_zero_iff.mpr (hf.supp _ hx)))

theorem mass (hf : Spray f) (hx : ‖x‖ ≤ 90) :
    HasIntegral (volume.restrict velocities) (fun v => normed f (v+x)) 1 := by
  have hc := (hf.cont.comp (continuous_id'.add (continuous_const (y := x)))).div_const (total f)
  refine ⟨hc.continuousOn.integrableOn_compact vel_cpt, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => hf.off_normed hx),
      integral_add_right_eq_self]
  unfold normed
  rw [integral_div, ← hf.eq_integral, div_self hf.total_pos.ne']

end Spray

theorem mist_spray (ha : Layout a) : Spray (mist a) := by
  refine ⟨?_, mist_pos a, fun _ => rise_nn _, ?_⟩
  · exact Real.smoothTransition.continuous.comp (continuous_const.sub
      ((continuous_len.pow 2).div_const _))
  · intro x hx
    exact (norm_le_len x).trans ((mist_rad ha hx).trans
      (ha.esmall.trans (by norm_num)))

theorem glow_spray (ha : Ready 11 a) : Spray (glow a) := by
  have hm := mist_spray ha.toLayout
  refine ⟨hm.cont.mul (Real.smoothTransition.continuous.comp
      ((Continuous.comp ?_ (continuous_const.add continuous_id')).sub continuous_const)),
    glow_pos ha, fun x => mul_nonneg (hm.nn x) (rise_nn _),
    fun x hx => hm.supp x (left_ne_zero_of_mul hx)⟩
  exact continuous_iff_continuousAt.mpr fun y =>
    (End.spark_reg (n := 0) false (ha.tucked_metric y)).continuousAt

theorem soft_eq (h : 1 ≤ len x) : soft x = len x := by
  unfold soft
  rw [rise_zero (by price), add_zero, Real.sqrt_sq (len_nonneg _)]

/-! ## Parametric estimates -/

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {p : E}

@[est] theorem floe_div {f g : ❄ (E → ℝ)}
    (hf : Floe n f p) (hg : Floe n g p) (hne : @g noon p ≠ 0) :
    Floe n (fun y => f y / g y) p := by
  simpa only [div_eq_mul_inv] using
    hf.mul (hg.smooth (g := fun t => t⁻¹) (by est))

@[est] theorem floe_pow {f : ❄ (E → ℝ)} (hf : Floe n f p) (k : ℕ) :
    Floe n (fun y => (f y)^k) p := hf.smooth (g := (· ^ k)) (by est)

@[est] theorem rise_reg (t) : CAt n rise t :=
  Real.smoothTransition.contDiff.contDiffAt

@[est 2000] theorem floe_sq_len {z : ❄ (E → Pt)} (hz : Floe n z p) :
    Floe n (fun y => len (z y) ^ 2) p :=
  hz.smooth contDiff_len_sq.contDiffAt

@[est] theorem floe_len {z : ❄ (E → Pt)} (hz : Floe n z p) (hne : @z noon p ≠ 0) :
    Floe n (fun y => len (z y)) p :=
  hz.smooth (contDiffAt_len hne)

@[est] theorem floe_soft {z : ❄ (E → Pt)} (hz : Floe n z p) :
    Floe n (fun y => soft (z y)) p := by
  have hf : Floe n (fun y => len (z y) ^ 2 + rise (1 - len (z y)^2)) p := by est
  have hp (x : Pt) : 0 < len x ^ 2 + rise (1 - len x ^ 2) := by
    by_cases h : x = 0
    · simp [h, rise_one]
    · exact add_pos_of_pos_of_nonneg (by positivity) (rise_nn _)
  exact hf.smooth (Real.contDiffAt_sqrt (hp _).ne')

@[estimate a +n]
structure Cold (n : ℕ∞) (a : ❄ (E → Anchor)) (p : E) : Prop where
  ready : Ready n (@a noon p)
  e : Floe n (fun y => (a y).e) p
  d : Floe n (fun y => (a y).d) p
  g (y : Pt) (hy : y ≠ 0) :
    Floe n (fun q : E × Pt => (a q.1).g q.2) (p, y)

namespace Cold

variable {A : ❄ (E → Anchor)}

@[est_weaken] theorem lower (h : Cold n A p) {m : ℕ∞} (hm : m ≤ n) :
    Cold m A p :=
  ⟨h.ready.lower hm, h.e.lower hm, h.d.lower hm, fun _ hy => (h.g _ hy).lower hm⟩

attribute [est] Cold.e Cold.d

@[est] theorem fixed {a : Anchor} (ha : Ready n a) : Cold n (fun _ => a) p := by
  refine ⟨ha, .fixed (by est), .fixed (by est), fun y hy => ?_⟩
  have := (ha.metric y hy).reg
  est

@[est] theorem floe_ε (h : Cold n A p) :
    Floe n (fun y => ε (A y)) p := by
  unfold ε; est; norm_num

variable [Fintype ι]

@[est 10] theorem chain {F κ : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Axes F κ] {z : ❄ (F → E)} {p : F} [Fintype κ]
    (hz : Floe n z p) (h : Cold n A (@z noon p)) :
    Cold n (fun y => A (z y)) p := by
  refine ⟨h.ready, hz.chain h.e, hz.chain h.d, fun y hy => ?_⟩
  have hp : Floe n (fun q : F × Pt => (z q.1, q.2)) (p, y) := by est
  exact hp.chain (h.g _ hy)

theorem diag {F G κ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Axes F κ] [Fintype κ]
    {z : ❄ (E → F)} {f : ❄ (E × F → G)}
    (hz : Floe n z p) (hf : Floe n f (p, @z noon p)) :
    Floe n (fun y => f (y, z y)) p :=
  ((Floe.fixed (f := fun y => y) (by est)).prodMk hz).chain hf

variable {z : ❄ (E → Pt)}

@[est] theorem floe_g (h : Cold n A p) (hz : Floe n z p) (hne : @z noon p ≠ 0) :
    Floe n (fun y => (A y).g (z y)) p :=
  diag hz (h.g _ hne)

@[est] theorem floe_tucked (h : Cold n A p) (hz : Floe n z p) :
    Floe n (fun y => tucked (A y) (z y)) p := by
  unfold tucked
  est
  exact collar_ne (tuck_mem _ _)

@[est] theorem floe_spark (h : Cold (n+11) A p) (hz : Floe n z p) :
    Floe n (fun y => spark (A y) (z y)) p := by
  have hg : Floe (n+11) (fun q : E × Pt => tucked (A q.1) q.2) (p, @z noon p) := by est
  unfold Bridge.spark
  exact diag hz (End.floe_spark false (g := fun u => tucked (A u)) hg
    (h.ready.tucked_metric (@z noon p)).det)

@[est] theorem floe_δ (h : Cold (n+11) A p) : Floe n (fun y => δ (A y)) p := by
  unfold δ; est; norm_num

omit [Fintype ι] in
@[est] theorem floe_mist (h : Cold n A p) (hz : Floe n z p) :
    Floe n (fun y => mist (A y) (z y)) p := by
  unfold mist
  est
  exact pow_ne_zero _ h.ready.toLayout.epos.ne'

@[est] theorem floe_glow (h : Cold (n+11) A p) (hz : Floe n z p) :
    Floe n (fun y => glow (A y) (z y)) p := by
  unfold glow; est

@[est] theorem floe_christ (h : Cold (n+1) A p) (hz : Floe n z p)
    (hne : @z noon p ≠ 0) :
    Floe n (fun y => christ (A y).g (z y)) p := by
  have hg := (h.lower (m := n) (by enat_omega)).floe_g hz hne
  have hi := hg.smooth ((Mat.smoothAt_inv (h.ready.metric _ hne).det).lower le_top)
  unfold christ
  est
  norm_num

@[est] theorem floe_cord (h : Cold (n+1) A p) (hz : Floe n z p) :
    Floe n (fun y => cord (A y) (z y)) p := by
  by_cases he : @z noon p ≠ 0
  · unfold cord; est <;> exact he
  · have hn : {y : Pt | len y < 0.0001} ∈ 𝓝 (@z noon p) :=
      continuous_len.continuousAt.eventually (gt_mem_nhds (by
        rw [not_ne_iff.mp he]; norm_num))
    have ho {z : E → Pt} {A : E → Anchor} {y : E}
        (hc : CAt 0 z y) (hy : len (z y) < 0.0001) :
        (fun u => cord (A u) (z u)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(continuous_len.continuousAt.comp hc.continuousAt).eventually
        (gt_mem_nhds hy)] with u hu
      change len (z u) < _ at hu
      unfold cord; rw [rise_zero (by price only [hu]), zero_smul]
    refine Floe.congr (f := fun _ => 0) (by est)
      (ho (hz.reg.lower zero_le) (show @z noon p ∈ _ from mem_of_mem_nhds hn)) ?_
    intro y hy
    evt [(hz _ hy).uc 0 zero_le, (hz _ hy).val.eventually hn]
    exact ho ‹_› ‹_›

@[est] theorem floe_nm (h : Cold n A p) (hz : Floe n z p) :
    Floe n (fun y => normed (mist (A y)) (z y)) p := by
  unfold normed total
  est
  · exact (mist_spray h.ready.toLayout).total_pos.ne'
  · exact vel_cpt

@[est] theorem floe_ng (h : Cold (n+11) A p) (hz : Floe n z p) :
    Floe n (fun y => normed (glow (A y)) (z y)) p := by
  unfold normed total
  est
  · exact (glow_spray (h.ready.lower (by enat_omega))).total_pos.ne'
  · exact vel_cpt

@[est] theorem floe_frontK (h : Cold n A p) (ν : Pt)
    {v : ❄ (E → Pt)} (hz : Floe n z p) (hv : Floe n v p) :
    Floe n (fun y => frontK (A y) ν (z y) (v y)) p := by
  unfold frontK midway tiny
  est
  all_goals exact h.ready.toLayout.epos.ne'

theorem reg_front (h : Cold (n+1) A p) (ν : Pt) :
    Leg.Regular n (fun y => front (A y) ν) p := by
  constructor <;> intro <;> dsimp only [front] <;> est

theorem reg_rear (h : Cold (n+11) A p) :
    Leg.Regular n (fun y => rear (A y)) p := by
  constructor <;> intro <;> dsimp only [rear] <;> est

theorem floe_amp (h : Cold (n+4) A p) (ν r : Pt)
    {z : ❄ (E → Leg.Params)} (hz : Floe n z p) :
    Floe n (fun y => (front (A y) ν).amp r (z y)) p := by
  have hr := reg_front (n := n+3) (h.lower (by enat_omega)) ν
  exact diag hz (hr.amp r _)

theorem floe_endpt (h : Cold (n+4) A p) (ν r : Pt)
    {z : ❄ (E → Pt × Pt)} (hz : Floe n z p) :
    Floe n (fun y => (front (A y) ν).endpt r (z y)) p :=
  diag hz (((h.lower (by enat_omega)).reg_front (n := n+3) ν).endpt r _)

end Cold

end

theorem front_good (ha : Ready (n+1) a) (ν : Pt) :
    Leg.Good n (front a ν) :=
  ((Cold.fixed ha).reg_front ν).good

theorem rear_good (ha : Ready (n+11) a) :
    Leg.Good n (rear a) :=
  (Cold.fixed ha).reg_rear.good

/-! ## Support and normalization -/

theorem cord_eq (a : Anchor) (hx : x ∈ trail) : cord a x = christ a.g x := by
  unfold cord; rw [rise_one (by price [hx.1]), one_smul]

theorem keep_large (hx : x ∈ trail) : tuck large x = x :=
  tuck_eq _ (mem_closedBall_zero_iff.mpr ((norm_le_len x).trans
    (hx.2.trans (by show (5 : ℝ) ≤ 6; norm_num))))

private theorem bound_shift (hy : len y ≤ 4.1) : ‖tuck large x - y‖ ≤ 90 := by
  have : ‖tuck large x‖ ≤ 7 := mem_closedBall_zero_iff.mp (tuck_mem large x)
  price +defeq [norm_sub_le (tuck large x) y, norm_le_len y]

private theorem bound_north : ‖tuck large x - north‖ ≤ 90 :=
  bound_shift (by rw [len_north]; norm_num)

theorem front_off (ha : Layout a) (hn : Lateral ν) (x v) (hv : v ∉ velocities) :
    (front a ν).k (x, v) = 0 := by
  have hm := mist_spray ha
  have ho : normed (mist a) v = 0 := by
    simpa using hm.off_normed (x := 0) (by simp) hv
  simp [front, frontK, ho, hm.off_normed (bound_shift (port_len hn)) hv,
    hm.off_normed bound_north hv]

theorem front_mass (ha : Layout a) (hn : Lateral ν) (x) :
    (front a ν).mass velocities x = 1 := by
  have hm := mist_spray ha
  have hp : HasIntegral (volume.restrict velocities) (normed (mist a)) 1 := by
    simpa using hm.mass (x := 0) (by simp)
  exact (((hm.mass (bound_shift (x := x) (port_len hn))).smul (1 - midway x)).add
    ((((hm.mass (bound_north (x := x))).smul (1 - tiny a x)).add
      (hp.smul (tiny a x))).smul (midway x))).eq.trans (by simp)

theorem rear_off (ha : Ready 11 a) (x v) (hv : v ∉ velocities) :
    (rear a).k (x, v) = 0 :=
  (glow_spray ha).off_normed bound_north hv

theorem rear_mass (ha : Ready 11 a) (x) :
    (rear a).mass velocities x = 1 :=
  ((glow_spray ha).mass bound_north).eq

private theorem active_add {f g : Pt → ℝ}
    (h : v ∈ tsupport (fun w => f w + g w)) : v ∈ tsupport f ∨ v ∈ tsupport g :=
  tsupport_add f g h

private theorem active_mul {f : Pt → ℝ} {c : ℝ}
    (h : v ∈ tsupport (fun w => c * f w)) : c ≠ 0 ∧ v ∈ tsupport f := by
  refine ⟨fun he => by simp [he] at h, ?_⟩
  exact closure_mono (fun w hw => right_ne_zero_of_mul hw) h

private theorem active_mist (ha : Layout a) {F : Pt → Pt} (hF : Continuous F)
    (h : v ∈ tsupport (fun w => normed (mist a) (F w))) :
    len (F v) ≤ ε a :=
  closure_minimal (fun _ hw => mist_rad ha (left_ne_zero_of_mul hw))
    (isClosed_le (continuous_len.comp hF) continuous_const) h

private theorem active_shift (ha : Layout a)
    (h : v ∈ tsupport (fun w => normed (mist a) (w + (x-y)))) :
    len (x+v-y) ≤ ε a := by
  rw [show x+v-y = v+(x-y) by abel]
  exact active_mist ha (F := fun w => w+(x-y)) (continuous_id'.add continuous_const) h

theorem front_trip (ha : Layout a) (hn : Lateral ν) (hx : x ∈ ringBand)
    (h : (front a ν).Active x v) : Trip a ν x (x+v) := by
  unfold Leg.Active at h
  dsimp only [front, frontK] at h
  rw [keep_large (ring_trail hx)] at h
  rcases active_add h with h | h
  · obtain ⟨hp, h⟩ := active_mul h
    refine trip_side ha hn hx ?_ (active_shift ha h)
    by_contra! ho
    exact hp (sub_eq_zero.mpr (rise_one (by price +defeq only [ho])).symm)
  obtain ⟨hp, h⟩ := active_mul h
  rcases active_add h with h | h
  · refine trip_north ha (by price only [hx.1]) (by price only [hx.2]) ?_
      (active_shift ha (active_mul h).2) _
    by_contra! ho
    exact hp (rise_zero (by price +defeq only [ho]))
  · obtain ⟨hp, h⟩ := active_mul h
    refine trip_near ha hx ?_ (by simpa using active_mist ha continuous_id' h) ν
    by_contra! ho
    apply hp
    unfold tiny
    rw [soft_eq hx.1]
    apply rise_zero
    rw [sub_nonpos, div_le_iff₀ ha.epos]
    price +defeq only [ho]

theorem front_even (ha : Layout a) (ν : Pt)
    (hx : x ∈ ringBand) (hc : x ∈ cone ((a.e+a.d)/2)) (v : Pt) :
    (front a ν).k (x, -v) = (front a ν).k (x, v) := by
  change (a.e+a.d)/2 * len x ≤ x 0 at hc
  have hp : a.e * len x + 3 * ε a ≤ x 0 := by
    unfold ε
    price only [hc, ha.gap, hx.1]
  have hm : midway x = 1 := rise_one (by
    price +defeq only [hp, ha.epos, ha.pos, len_nonneg x])
  have ht : tiny a x = 1 := rise_one (by
    rw [le_sub_iff_add_le, le_div_iff₀ ha.epos, soft_eq hx.1]
    price +defeq only [hp])
  simp [front, frontK, hm, ht, normed, mist]

/-- Final endpoint region. -/
def finalZone (a : Anchor) := {y : Pt | len (y-north) ≤ ε a ∧ δ a ≤ spark a y}

theorem final_hub (ha : Layout a) : finalZone a ⊆ hub :=
  fun _ h => (north_hub ha h.1).1

theorem final_closed (ha : Ready 11 a) : IsClosed (finalZone a) :=
  (isClosed_le (continuous_len.comp (continuous_id'.sub continuous_const))
    continuous_const).inter
    (isClosed_le continuous_const (continuous_iff_continuousAt.mpr fun y =>
      (End.spark_reg (n := 0) false (ha.tucked_metric y)).continuousAt))

theorem final_tucked (ha : Layout a) (hx : x ∈ finalZone a) :
    tucked a =ᶠ[𝓝 x] a.g := by
  have hx' : x ∈ ball north collar.rIn := by
    rw [mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt ((norm_le_len _).trans (hx.1.trans ha.esmall)) (by
      show (0.0001 : ℝ) < 0.1; norm_num)
  filter_upwards [isOpen_ball (x := north) |>.mem_nhds hx'] with y hy
  exact congrArg a.g (tuck_eq collar (ball_subset_closedBall hy))

theorem rear_final (ha : Ready 11 a) (hx : x ∈ hub) (h : (rear a).Active x v) :
    x+v ∈ finalZone a := by
  change v ∈ (fun w => x+w) ⁻¹' finalZone a
  refine closure_minimal ?_ ((final_closed ha).preimage
    (continuous_const.add continuous_id')) h
  intro w hw
  change normed (glow a) (w + (tuck large x - north)) ≠ 0 at hw
  rw [keep_large (hub_trail hx), show w + (x-north) = x+w-north by abel] at hw
  have h : glow a (x+w-north) ≠ 0 := left_ne_zero_of_mul hw
  refine ⟨mist_rad ha.toLayout (left_ne_zero_of_mul h), ?_⟩
  change δ a ≤ spark a (x+w)
  unfold glow at h
  rw [add_sub_cancel] at h
  by_contra! hp
  exact right_ne_zero_of_mul h (rise_zero (sub_nonpos.mpr hp.le))

theorem rear_trip (ha : Ready 11 a) (hx : x ∈ hub) (h : (rear a).Active x v) (ν) :
    Trip a ν x (x+v) :=
  trip_north ha.toLayout hx.2.1 hx.2.2 ((by norm_num : (-0.02 : ℝ) ≤ 0).trans hx.1)
    (rear_final ha hx h).1 ν

/-! ## Tail kernel -/

def unit (i : IX) : Pt := Pi.single i 1

theorem expand (x : Pt) : ∑ i, x i • unit i = x := by
  funext i
  simp [unit, Pi.single_apply]

def deliver (a : Anchor) (p : Pt) (f : Pt → ℝ) (y : Pt) : Ten :=
  (rear a).stress velocities p f y +
  End.finish false (tucked a) (δ a) ((rear a).rem hub p f) y

def tailK (a : Anchor) (ν p x y : Pt) : Ten :=
  ∑ i, deliver a (unit i) (fun z => (front a ν).endpt p (x, z) i) y

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  {q : E} {A : ❄ (E → Anchor)} {x y : ❄ (E → Pt)}

theorem Cold.floe_deliver (h : Cold (n+24) A q) (p : Pt)
    {f : ❄ (E → Pt → ℝ)}
    (hf : ∀ z, Floe (n+10) (fun b : E × Pt => f b.1 b.2) (q, z))
    (hy : Floe n y q) :
    Floe n (fun b => deliver (A b) p (f b) (y b)) q := by
  have hr := Cold.reg_rear (n := n+10+3) (h.lower (by enat_omega))
  have hd := hr.stress hf vel_cpt p (@y noon q)
  have hm := hr.rem hf hub_cpt p (@y noon q)
  have he := End.floe_finish (n := n) (p := (q, @y noon q)) (g := fun b => tucked (A b))
    (δ := fun b => δ (A b)) (f := fun b => (rear (A b)).rem hub p (f b))
    false (by est) (h.ready.tucked_metric _).det hm (by est) h.ready.spark_pos
  exact Cold.diag hy ((hd.lower (by enat_omega)).add he)

theorem Cold.floe_tailK (h : Cold (n+24) A q) (ν p : Pt)
    (hx : Floe (n+10) x q)
    (hy : Floe n y q) :
    Floe n (fun b => tailK (A b) ν p (x b) (y b)) q := by
  refine .sum _ fun i _ => h.floe_deliver _
    (f := fun b z => (front (A b) ν).endpt p (x b, z) i) ?_ hy
  intro z
  exact (Cold.floe_endpt (by est) ν p (by est)).apply i

end

theorem tailK_reg (ha : Ready (n+24) a) (ν p) (z : Pt × Pt) :
    CAt n (fun q : Pt × Pt => tailK a ν p q.2 q.1) z :=
  ((Cold.fixed ha).floe_tailK (q := z) ν p (x := fun q => q.2) (by est)
    (y := fun q => q.1) (by est)).reg

section

variable (ha : Ready 25 a) {f : Pt → ℝ}
  (hz : ∀ y, y ∉ hub → f y = 0) (p : Pt)
include ha hz

theorem rem_final (h : (rear a).rem hub p f y ≠ 0) : y ∈ finalZone a := by
  obtain ⟨x, hx, h⟩ := Leg.rem_active hub_cpt h
  have he := rear_final (ha.lower (by decide)) (by_contra fun hh => hx (hz x hh)) h
  rwa [add_sub_cancel] at he

theorem finish_final
    (h : End.finish false (tucked a) (δ a) ((rear a).rem hub p f) y ≠ 0) :
    y ∈ finalZone a := by
  by_contra hy
  apply h
  apply End.finish_zero
  filter_upwards [(final_closed (ha.lower (by decide))).isOpen_compl.eventually_mem hy]
    with z hz'
  exact by_contra fun h => hz' (rem_final ha hz p h)

theorem deliver_supp (hf : ∀ z, f z ≠ 0 → Reach a ν x z)
    (hy : deliver a p f y ≠ 0) :
    y ∈ trail ∧ Reach a ν x y := by
  unfold deliver at hy
  by_cases h : (rear a).stress velocities p f y = 0
  · rw [h, zero_add] at hy
    have hf := finish_final ha hz p hy
    exact ⟨hub_trail (final_hub ha.toLayout hf), north_reach ha.toLayout hf.1 ν x⟩
  · obtain ⟨z, v, hfz, hv, t, ht, rfl⟩ := Leg.stress_active vel_cpt h
    have hh := by_contra fun k => hfz (hz z k)
    have hm := (rear_trip (ha.lower (by decide)) hh hv ν).point ht
    rw [mix_eq] at hm
    exact ⟨hm.1, Reach.trans_hub ha.toLayout (hf _ hfz) hh hm.2⟩

theorem deliver_bears (hf : ∀ y, CAt 2 f y) (y : Pt) :
    Bears (cord a) (deliver a p f) y (f y • p) := by
  have ha' := ha.lower (m := 11) (by decide)
  have hg := rear_good (n := 14) ha
  have he := Leg.equation (hg.lower (by decide)) vel_cpt (rear_off ha') hf hz p y
  rw [rear_mass ha', one_smul] at he
  have hc := hub_cpt.of_isClosed_subset (final_closed ha') (final_hub ha.toLayout)
  have hr : ∀ y, CAt 11 ((rear a).rem hub p f) y :=
    hg.rem (continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt) hub_cpt p
  have he' := End.bears (b := false) (g := tucked a) hc
    (fun y => (ha.tucked_metric y).lower (by decide))
    hr (fun _ hy => by_contra fun h => hy (rem_final ha hz p h))
    ha.spark_pos (fun _ h => (rem_final ha hz p h).2) y
  unfold deliver
  rw [← sub_add_cancel (f y • p) ((rear a).rem hub p f y)]
  apply he.add
  refine he'.change (or_iff_not_imp_left.mpr fun h => ?_)
  have hm := finish_final ha hz p h
  exact (cord_eq a (hub_trail (final_hub ha.toLayout hm))).trans
    (christ_congr (final_tucked ha.toLayout hm).symm)

end

theorem tail_spec (ha : Ready 25 a) (hn : Lateral ν) (hx : x ∈ ringBand) (p y) :
    Bears (cord a) (tailK a ν p x) y ((front a ν).endpt p (x, y)) ∧
      (tailK a ν p x y ≠ 0 → y ∈ trail ∧ Reach a ν x y) := by
  let f (i : IX) z := (front a ν).endpt p (x, z) i
  have hw i z (hz : f i z ≠ 0) : Trip a ν x z := by
    have he : (front a ν).endpt p (x, z) ≠ 0 := fun h => hz (congrFun h i)
    have := front_trip ha.toLayout hn hx (Leg.endpt_active he)
    rwa [add_sub_cancel] at this
  have hz i z (h : z ∉ hub) : f i z = 0 :=
    by_contra fun he => h (hw i z he).endpt
  have hr i z : CAt 2 (f i) z := by
    have he := (front_good (n := 5) (ha.lower (by decide)) ν).endpt (n := 2) p
    unfold f; est
  constructor
  · rw [← expand ((front a ν).endpt p (x, y))]
    exact Bears.sum fun i _ => deliver_bears ha (hz i) _ (hr i) y
  · intro ho
    obtain ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho
    exact deliver_supp ha (hz i) _ (fun z hz => (hw i z hz).reach) h

/-! ## Unit-scale amplitude

Put front leg and tail into *one* ray integral. Smear the tail in
time away from zero; introduce the corresponding velocity. The factor
`t^4` is Jacobian (see `tail_frame`). This simplifies all subsequent
analysis; in particular the parity mechanism is undisturbed.
-/

def pad : ContDiffBump (0.75 : ℝ) := ⟨0.1, 0.2, by norm_num, by norm_num⟩

/-- Patch amplitude on output `y`, time `t`, velocity `v`. -/
def sail (a : Anchor) (ν p : Pt) (z : Pt × ℝ × Pt) : Ten :=
  let (y, t, v) := z
  let x := y - t • v
  (front a ν).amp p (t, x, v) +
    (pad.normed volume t * t^4) • tailK a ν p x y

/-- Scalar-input leg integral on a velocity ball. -/
def launchPatch (a : Anchor) (ν p : Pt) (f : Pt → ℝ) (y : Pt) : Ten :=
  ∫ t in unitInterval, ∫ v in velocities, f (y-t • v) • sail a ν p (y, t, v)

@[est] theorem Cold.floe_sail {E ι : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
    {q : E} {A : ❄ (E → Anchor)} (h : Cold (n+24) A q) (ν p : Pt)
    {z : ❄ (E → Pt × ℝ × Pt)} (hz : Floe (n+10) z q) :
    Floe n (fun b => sail (A b) ν p (z b)) q := by
  have hp (t) : CAt n (pad.normed volume) t := pad.contDiff_normed.contDiffAt
  dsimp only [sail]
  have hv := hz.snd.snd
  have ht := hz.snd.fst
  refine .add (Cold.floe_amp (by est) _ _ (by est))
    (.smul (by est) (h.floe_tailK _ _ (by est) (by est)))

theorem pad_supp (h : pad.normed volume t ≠ 0) : 0.5 ≤ t ∧ t ∈ unitInterval := by
  have ht : t ∈ tsupport (pad.normed volume) := subset_tsupport _ h
  rw [pad.tsupport_normed_eq, mem_closedBall, Real.dist_eq] at ht
  change |t-0.75| ≤ 0.2 at ht
  unfold unitInterval
  price only [ht]

theorem pad_mass : HasIntegral (volume.restrict unitInterval) (pad.normed volume) 1 := by
  refine ⟨pad.integrable_normed.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, pad.integral_normed]
  exact fun _ h => by_contra fun h' => h (pad_supp h').2

theorem sail_odd (ha : Ready 4 a) (ν p) (hx : x ∈ ringBand)
    (hc : x ∈ cone ((a.e+a.d)/2)) (v : Pt) :
    sail a ν p (x, 0, -v) = - sail a ν p (x, 0, v) := by
  simp [sail, Leg.amp_odd (front_good (n := 3) ha ν) _ _ (front_even ha.toLayout ν hx hc)]

private theorem tail_active (ha : Ready 25 a) (hn : Lateral ν)
    (hx : y-t • v ∈ ringBand) (hp : pad.normed volume t ≠ 0)
    {p} (he : tailK a ν p (y-t • v) y ≠ 0) :
    y ∈ trail ∧ Reach a ν (y-t • v) y ∧ v ∈ velocities := by
  obtain ⟨hy, hr⟩ := (tail_spec ha hn hx _ _).2 he
  refine ⟨hy, hr, mem_closedBall_zero_iff.mpr ((norm_le_len v).trans ?_)⟩
  have hv := len_sub_le y (y-t • v)
  have ht := pad_supp hp
  rw [sub_sub_cancel, len_smul, abs_of_nonneg ht.2.1] at hv
  price only [hv, hy.2, hx.2, ht.1]

theorem sail_supp (ha : Ready 25 a) (hn : Lateral ν)
    (hx : y-t • v ∈ ringBand) (ht : t ∈ unitInterval)
    {p} (he : sail a ν p (y, t, v) ≠ 0) :
    y ∈ trail ∧ Reach a ν (y-t • v) y ∧ v ∈ velocities := by
  by_cases ho : (front a ν).amp p (t, y-t • v, v) = 0
  · dsimp only [sail] at he
    rw [ho, zero_add] at he
    exact tail_active ha hn hx (left_ne_zero_of_mul (unsmul he).1) (unsmul he).2
  have ha' := Leg.amp_active ho
  have hm := (front_trip ha.toLayout hn hx ha').point ht
  rw [mix_eq, sub_add_cancel] at hm
  refine ⟨hm.1, hm.2, closure_minimal ?_ vel_cpt.isClosed ha'⟩
  exact fun _ h => by_contra fun hv => h (front_off ha.toLayout hn _ _ hv)

section
open HasIntegral.Extensions

variable {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem resize (f : Pt → F) (ht : 0 < t) :
    (t^4 : ℝ) • (∫ v : Pt, f (t • v)) = ∫ x, f x := by
  have hr : Module.finrank ℝ Pt = 4 := by simp [Pt, X]
  rw [volume.integral_comp_smul, hr, abs_of_pos (by positivity), smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

theorem cpt_integral [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {s : Set E} (hs : IsCompact s) {f : E → F} (hf : ∀ x, CAt 0 f x) :
    HasIntegral (μ.restrict s) f (∫ x in s, f x ∂μ) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  exact (hc.continuousOn.integrableOn_compact hs).hasIntegral

end

section

variable (ha : Ready 25 a) (hn : Lateral ν) (p : Pt)
  {f : Pt → ℝ} (hf : ∀ x, CAt 2 f x) (hz : ∀ x, x ∉ ringBand → f x = 0)
include ha hn hf hz

private theorem tail_frame (y : Pt) (t : ℝ) :
    HasIntegral (volume.restrict velocities) (fun v =>
      (pad.normed volume t * t^4) • (f (y-t • v) • tailK a ν p (y-t • v) y))
      (pad.normed volume t • (∫ x in ringBand, f x • tailK a ν p x y)) := by
  by_cases ho : pad.normed volume t = 0
  · simpa [ho] using HasIntegral.zero
  let k x := f x • tailK a ν p x y
  have hr x : CAt 0 k x := by
    have ht : CAt 0 (fun z => tailK a ν p z y) x :=
      (tailK_reg (n := 0) (ha.lower (by decide)) ν p _).chain (f := fun z => (y, z)) (by est)
    unfold k; est
  have hi := cpt_integral vel_cpt (μ := volume) (f := fun v => k (y-t • v))
    (fun v => by est)
  refine (hi.smul _).trans ?_
  rw [mul_smul, setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [resize (fun v => k (y-v)) (by price only [(pad_supp ho).1]),
      integral_sub_left_eq_self]
  · intro x hx
    rw [hz x hx, zero_smul]
  · intro v hv
    by_contra h
    obtain ⟨h, h'⟩ := unsmul h
    exact hv (tail_active ha hn (by_contra fun hh => h (hz _ hh)) ho h').2.2

theorem launch_eq (y : Pt) :
    launchPatch a ν p f y =
      (front a ν).stress velocities p f y +
      ∫ x in ringBand, f x • tailK a ν p x y := by
  let g (t : ℝ) (v : Pt) := f (y-t • v) • (front a ν).amp p (t, y-t • v, v)
  have hv t : IntJet 0 (volume.restrict velocities) g t := by
    apply intJet_compact vel_cpt
    intro v _
    unfold g
    have := (front_good (ha.lower (by decide)) ν).amp (n := 0) p
    unfold Function.uncurry
    est
  have ht := cpt_integral isCompact_Icc (μ := volume) (s := unitInterval)
    (f := fun t => ∫ v in velocities, g t v) (fun t => (hv t).reg)
  have hk := pad_mass.smul_right (∫ x in ringBand, f x • tailK a ν p x y)
  rw [one_smul] at hk
  unfold launchPatch
  refine ((ht.add hk).congr (.of_forall fun t => ?_)).eq
  refine (((hv t).b_val.add (tail_frame ha hn p hf hz y t)).congr
    (.of_forall fun v => ?_)).eq.symm
  dsimp only [g, sail]
  rw [smul_add, smul_comm (pad.normed volume t * t^4)]

theorem launch_bears (y : Pt) :
    Bears (christ a.g) (launchPatch a ν p f) y (f y • p) := by
  suffices Bears (cord a) (launchPatch a ν p f) y (f y • p) by
    refine this.change (or_iff_not_imp_left.mpr fun h => ?_)
    obtain ⟨t, ht, h⟩ := int_ne measurableSet_Icc h
    obtain ⟨v, _, h⟩ := int_ne vel_cpt.measurableSet h
    obtain ⟨h, h'⟩ := unsmul h
    exact (cord_eq a (sail_supp ha hn (by_contra fun hh => h (hz _ hh)) ht h').1).symm
  rw [show launchPatch a ν p f = _ from funext (launch_eq ha hn p hf hz)]
  have hi : IntJet 1 (volume.restrict ringBand)
      (fun y x => f x • tailK a ν p x y) y := by
    apply intJet_compact ring_cpt
    intro x _
    have ht := tailK_reg (n := 1) ha ν p (y, x)
    unfold Function.uncurry
    est
  have he := Leg.equation (front_good (ha.lower (by decide)) ν) vel_cpt
    (front_off ha.toLayout hn) hf hz p y
  rw [front_mass ha.toLayout hn, one_smul] at he
  rw [← sub_add_cancel (f y • p) ((front a ν).rem ringBand p f y)]
  apply he.add
  refine Bears.integral hi ?_
  filter_upwards [ae_restrict_mem ring_cpt.measurableSet] with x hx
  exact (tail_spec ha hn hx p y).1.smul _

end

/-! ## Continuous dilation average

Patching in logarithmic scale gives exact dilation covariance, including
for non-periodic inputs. Implement with one amplitude, velocity normalized
relative to output radius. Its time-zero oddness is kept on the smaller cap;
its support remains on comparable radii, with `Reach`.
-/

def zoom (a : Anchor) (r : ℝ) : Anchor := { a with g := fun x => a.g (r • x) }

def Global (n : ℕ∞) (a : Anchor) := ∀ r : ℝ, 0 < r → Ready n (zoom a r)

def strip : Set ℝ := Set.Icc (-Real.log 5) (-Real.log 0.001)

def bar : ContDiffBump (Real.log 2 / 2) :=
  ⟨Real.log 2 / 4, Real.log 2 / 2, by positivity, by
    price [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]⟩

def snip (x : Pt) : ℝ := (len x)⁻¹ ^ 3 * bar.normed volume (Real.log (len x))

/-!
Scale σ (`r` in `packet`), `s = log σ`. In unit coordinates x:
* Input `snip x * f(σ x)` (log partition and force density conversion).
* Unit solver output (`launchPatch`) at `w = y/σ`.
* Multiply by σ⁻² to convert to physical density at y (`sheet` below).

Hence to give normalized stress (additional factor `len y ^ 2`),
and rewriting solver velocity as `len w • v` (Jacobian), the integrand
takes overall factor `len w ^ 6`. This gives `packet`; then integrate in
s (relative to output log radius) to change `sail` into `amp`.
-/
def packet (a : Anchor) (ν p : Pt) (r : ℝ) (y : Pt) (t : ℝ) (v : Pt) : Ten :=
  let w := r⁻¹ • y
  len w ^ 6 • snip (foot w t v) • sail (zoom a r) ν p (w, t, len w • v)

def amp (a : Anchor) (ν p : Pt) (y : Pt) (t : ℝ) (v : Pt) : Ten :=
  ∫ s in strip, packet a ν p (len y * Real.exp s) y t v

/-- Global divergence right inverse with sideways direction `ν`. -/
def spread (a : Anchor) (ν : Pt) (f : Vec) (y : Pt) : Ten :=
  ∑ i, act (amp a ν (unit i)) (fun x => f x i) y

variable {r : ℝ}

@[simp] theorem zoom_one (a : Anchor) : zoom a 1 = a := by simp [zoom]
theorem zoom_zoom (a : Anchor) (r s) : zoom (zoom a r) s = zoom a (r*s) := by
  simp [zoom, mul_smul]

theorem Global.ready (ha : Global n a) : Ready n a := by simpa using ha 1 one_pos

theorem Global.lower (ha : Global n a) {m : ℕ∞} (hm : m ≤ n) : Global m a :=
  fun _ hr => (ha _ hr).lower hm

theorem strip_cpt : IsCompact strip := isCompact_Icc

theorem snip_mem (h : snip x ≠ 0) : x ∈ ringBand := by
  have hp : 0 < len x :=
    lt_of_le_of_ne (len_nonneg _) (fun he => h (by simp [snip, ← he]))
  have ht : Real.log (len x) ∈ tsupport (bar.normed volume) :=
    subset_tsupport _ (right_ne_zero_of_mul h)
  rw [bar.tsupport_normed_eq, mem_closedBall, Real.dist_eq] at ht
  change |_ - _| ≤ Real.log 2 / 2 at ht
  exact ⟨(Real.log_le_log_iff one_pos hp).mp (by rw [Real.log_one]; price +defeq only [ht]),
    (Real.log_le_log_iff hp (by norm_num)).mp (by price +defeq only [ht])⟩

@[est] theorem snip_reg : CAt n snip x := by
  by_cases hx : x ∈ ringBand
  · have hp := trail_ne (ring_trail hx)
    have hl : len x ≠ 0 := len_ne_zero.mpr hp
    have hr : CAt n len x := contDiffAt_len hp
    have hd : CAt n Real.log (len x) := Real.contDiffAt_log.mpr hl
    have hc (t) : CAt n (bar.normed volume) t := bar.contDiff_normed.contDiffAt
    unfold snip
    est
  · exact CAt.congr (by est) (off_support ring_cpt
      (fun _ hy => by_contra fun h => hy (snip_mem h)) hx)

theorem scale_cone (hr : 0 < r) : r • x ∈ cone s ↔ x ∈ cone s := by
  change s * len (r • x) ≤ r * _ ↔ _
  rw [len_smul, abs_of_pos hr, mul_left_comm, mul_le_mul_iff_right₀ hr]
  rfl

theorem scale_shoulder (hr : 0 < r) : shoulder ν s (r • x) ↔ shoulder ν s x := by
  simp [shoulder, abs_of_pos hr, mul_left_comm s r, dotProduct_smul,
    mul_le_mul_iff_right₀ hr]

theorem Reach.unscale {s : ℝ} (hr : 0 < r)
    (h : Reach (zoom a s) ν (r • x) (r • y)) : Reach a ν x y := by
  constructor
  · intro b hb hb' hx
    exact (scale_cone hr).mp (h.cone hb hb' ((scale_cone hr).mpr hx))
  · intro b hb hb' hx hs
    have hx' : (r • x) 0 ≤ -len (r • x)/2 := by
      rw [len_smul, abs_of_pos hr]
      change r * x 0 ≤ _
      price only [mul_le_mul_of_nonneg_left hx hr.le]
    rcases h.side hb hb' hx' ((scale_shoulder hr).mpr hs) with k | k
    · exact .inl (nonneg_of_mul_nonneg_right k hr)
    · exact .inr ((scale_shoulder hr).mp k)

theorem packet_supp (ha : Global 25 a) (hn : Lateral ν)
    {p} (hr : 0 < r) (ht : t ∈ unitInterval) (he : packet a ν p r y t v ≠ 0) :
    RangeOK y t v ∧ Reach a ν (foot y t v) y ∧
      Real.log r - Real.log (len y) ∈ strip := by
  obtain ⟨hx, hs⟩ := unsmul (unsmul he).2
  have hx := snip_mem hx
  obtain ⟨hy, h, hv⟩ := sail_supp (ha _ hr) hn hx ht hs
  have hri := inv_pos.mpr hr
  rw [← foot, foot_scale hri] at h
  rw [foot_scale hri] at hx
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  have hh : 0.001 ≤ len (r⁻¹ • y) := hy
  rw [len_smul, abs_of_pos hri] at hx hx' hy hy'
  refine ⟨⟨?_, ?_, ?_⟩, h.unscale hri, ?_⟩
  · rw [wide, mem_closedBall_zero_iff]
    rw [velocities, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (len_nonneg _)] at hv
    price only [hv, hh]
  · apply le_of_mul_le_mul_left _ hri
    price only [hy', hx]
  · apply le_of_mul_le_mul_left _ hri
    price only [hx', hy]
  · have he : (0 : ℝ) < 0.001 := by norm_num
    have hp := he.trans_le hy
    have hu := Real.log_le_log (by norm_num) hy
    have hl := Real.log_le_log hp hy'
    rw [Real.log_mul hri.ne' (right_ne_zero_of_mul hp.ne'), Real.log_inv] at hu hl
    unfold strip; price only [hu, hl]

@[simp] theorem amp_zero (a ν p t v) : amp a ν p 0 t v = 0 := by simp [amp, packet]

theorem amp_supp (ha : Global 25 a) (hn : Lateral ν)
    {p} (ht : t ∈ unitInterval) (he : amp a ν p y t v ≠ 0) :
    RangeOK y t v ∧ Reach a ν (foot y t v) y := by
  have hy : y ≠ 0 := by rintro rfl; simp at he
  obtain ⟨s, _, hs⟩ := int_ne strip_cpt.measurableSet he
  have := packet_supp ha hn (mul_pos (len_pos.mpr hy) (Real.exp_pos s)) ht hs
  exact ⟨this.1, this.2.1⟩

theorem amp_zoom (a ν p y t v) (hr : 0 < r) :
    amp (zoom a r) ν p y t v = amp a ν p (r • y) t v := by
  unfold amp
  refine integral_congr_ae (.of_forall fun s => ?_)
  unfold packet
  dsimp only
  rw [len_smul r, abs_of_pos hr, mul_assoc r, mul_inv_rev r, zoom_zoom, mul_smul _ r⁻¹,
      inv_smul_smul₀ hr.ne']

theorem amp_odd (ha : Global 4 a) (hc : y ∈ cone ((a.e+a.d)/2)) (ν p v) :
    amp a ν p y 0 (-v) = -amp a ν p y 0 v := by
  by_cases hy : y = 0
  · simp [hy]
  unfold amp
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have hr := mul_pos (len_pos.mpr hy) (Real.exp_pos s)
  unfold packet
  simp only [foot, zero_smul, sub_zero, smul_neg]
  by_cases ho : snip ((len y * Real.exp s)⁻¹ • y) = 0
  · simp only [sub_zero, ho, zero_smul, smul_zero, neg_zero]
  rw [sail_odd (ha _ hr) _ _ (snip_mem ho) ((scale_cone (inv_pos.mpr hr)).mpr hc)]
  simp

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Axes E ι] {q : E} {A : ❄ (E → Anchor)}
  {r t : ❄ (E → ℝ)} {y v : ❄ (E → Pt)}

@[est] theorem floe_inv (hr : Floe n r q) (hne : @r noon q ≠ 0) :
    Floe n (fun z => (r z)⁻¹) q :=
  hr.smooth (g := fun x => x⁻¹) (by est)

@[est] theorem floe_foot (hy : Floe n y q) (ht : Floe n t q) (hv : Floe n v q)
    (hne : @y noon q ≠ 0) :
    Floe n (fun z => foot (y z) (t z) (v z)) q := by
  unfold foot
  exact hy.sub (ht.smul ((floe_len hy hne).smul hv))

variable [Fintype ι]

theorem Cold.zoomed (h : Cold n A q) (hg : Global n (@A noon q))
    (hr : Floe n r q) (hp : 0 < @r noon q) :
    Cold n (fun z => zoom (A z) (r z)) q := by
  refine ⟨hg _ hp, h.e, h.d, fun y hy => ?_⟩
  dsimp only [zoom]
  est
  exact smul_ne_zero hp.ne' hy

@[est] theorem Cold.floe_packet (h : Cold (n+24) A q)
    (hg : Global (n+24) (@A noon q)) (ν p : Pt)
    (hr : Floe (n+24) r q) (hy : Floe (n+24) y q)
    (ht : Floe (n+24) t q) (hv : Floe (n+24) v q)
    (hp : 0 < @r noon q) (hne : @y noon q ≠ 0) :
    Floe n (fun z => packet (A z) ν p (r z) (y z) (t z) (v z)) q := by
  have := h.zoomed hg hr hp
  have hw := (floe_inv hr hp.ne').smul hy
  dsimp only [packet]
  est <;> exact smul_ne_zero (inv_ne_zero hp.ne') hne

theorem Cold.floe_amp₂ (h : Cold (n+24) A q)
    (hg : Global (n+24) (@A noon q)) (ν p : Pt)
    (hy : Floe (n+24) y q) (ht : Floe (n+24) t q) (hv : Floe (n+24) v q)
    (hne : @y noon q ≠ 0) :
    Floe n (fun z => amp (A z) ν p (y z) (t z) (v z)) q := by
  unfold amp
  have := floe_len hy hne
  have hr (s) : CAt (n+24) Real.exp s := Real.contDiff_exp.contDiffAt
  refine .integral strip_cpt (fun s _ => ?_)
  refine Cold.floe_packet (by est) (by exact hg) _ _ (by est) (by est) (by est) (by est)
    ?_ (by exact hne)
  exact mul_pos (len_pos.mpr hne) (Real.exp_pos s)

end

/-! ### The averaged equation -/

theorem Bears.scaled {g T : Pt → Ten} {f : Pt}
    (h : Bears (christ (fun y => g (r • y))) T x f)
    (hr : 0 < r) :
    Bears (christ g) (fun y => T (r⁻¹ • y)) (r • x) (r⁻¹ • f) := by
  have hx : r⁻¹ • (r • x) = x := inv_smul_smul₀ hr.ne' x
  have ht : CAt 1 T (r⁻¹ • (r • x)) := hx.symm ▸ h.reg
  refine ⟨by est, by simpa only [hx] using h.sym, ?_⟩
  have hp {G : Pt → Ten} {x : Pt} {r : ℝ} (i) :
      pd i (fun y => G (r • y)) x = r • pd i G (r • x) := by
    rw [pd, fderiv_comp_smul]; rfl
  have he : christ (fun y => g (r • y)) x = r • christ g (r • x) := by
    funext i j k
    simp only [christ, hp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  rw [← h.raw_eq]
  funext i
  simp [raw, hp, he, hx, mul_add, Finset.mul_sum, ← mul_assoc, hr.ne']

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsFiniteMeasureOnCompacts μ]

theorem reg_int {ι κ : Type} [Axes E ι] [Fintype ι] [Axes G κ] [Fintype κ]
    {s : Set G} (hs : IsCompact s) {x : E} {f : E → G → Ten}
    (hf : ∀ y, CAt 1 (fun p : E × G => f p.1 p.2) (x, y)) :
    CAt 1 (fun z => ∫ y in s, f z y ∂μ) x :=
  (intJet_compact hs (fun _ _ => hf _)).reg

variable [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology G]
  {ν : Measure E} [IsFiniteMeasureOnCompacts ν] [SFinite ν] [SFinite μ]

theorem swap_integrals {s : Set E} (hs : IsCompact s) {t : Set G} (ht : IsCompact t)
    {f : E → G → Ten} (hf : ∀ p, CAt 1 (fun q : E × G => f q.1 q.2) p) :
    (∫ x in s, ∫ y in t, f x y ∂μ ∂ν) = ∫ y in t, ∫ x in s, f x y ∂ν ∂μ := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  have hc := continuous_iff_continuousAt.mpr fun p => (hf p).continuousAt
  exact hc.continuousOn.integrableOn_compact (hs.prod ht)

end

section

variable (a : Anchor) (ν p : Pt) (f : Pt → ℝ)

def stitch (y : Pt) (s t : ℝ) (v : Pt) : Ten :=
  (len y)⁻¹ ^ 2 • f (foot y t v) • packet a ν p (Real.exp s) y t v

def sheet (y : Pt) (s : ℝ) : Ten :=
  ∫ t in unitInterval, ∫ v in wide, stitch a ν p f y s t v

def profile (f : Pt → ℝ) (r : ℝ) (x : Pt) := snip x * f (r • x)

end

section

variable (ha : Global 25 a) (hn : Lateral ν) (p : Pt) {f : Pt → ℝ} (hf : ∀ x, CAt 2 f x)
include ha hn

theorem stitch_vel (ht : t ∈ unitInterval) (h : stitch a ν p f y s t v ≠ 0) :
    v ∈ wide ∧ s - Real.log (len y) ∈ strip := by
  have he := (unsmul (unsmul h).2).2
  have hh := packet_supp ha hn (Real.exp_pos _) ht he
  rw [Real.log_exp] at hh
  exact ⟨hh.1.vel, hh.2.2⟩

theorem sheet_strip (h : sheet a ν p f y s ≠ 0) : s - Real.log (len y) ∈ strip := by
  obtain ⟨t, ht, h⟩ := int_ne measurableSet_Icc h
  obtain ⟨v, _, h⟩ := int_ne wide_cpt.measurableSet h
  exact (stitch_vel ha hn _ ht h).2

theorem sheet_scale (hy : y ≠ 0) (s : ℝ) :
    sheet a ν p f y s =
      ((Real.exp s)⁻¹)^2 •
        launchPatch (zoom a (Real.exp s)) ν p (profile f (Real.exp s)) ((Real.exp s)⁻¹ • y) := by
  let r := Real.exp s
  let w := r⁻¹ • y
  have hr : 0 < r := Real.exp_pos _
  have hw : 0 < len w := len_pos.mpr (smul_ne_zero (inv_ne_zero hr.ne') hy)
  unfold launchPatch sheet
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
  let P (u : Pt) := profile f r (w-t • u) • sail (zoom a r) ν p (w, t, u)
  change (∫ v in wide, _) = (r⁻¹)^2 • ∫ u in velocities, P u
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hv =>
      by_contra fun h => hv (stitch_vel ha hn p ht h).1),
    setIntegral_eq_integral_of_forall_compl_eq_zero,
    ← resize P hw, ← integral_smul, ← integral_smul]
  · refine integral_congr_ae (.of_forall fun v => ?_)
    unfold stitch packet P profile
    dsimp only
    have hy' : r • (w - t • len w • v) = foot y t v := by
      rw [← foot, ← foot_scale hr, show r • w = y by exact smul_inv_smul₀ hr.ne' y]
    rw [hy']
    unfold foot w r
    simp only [smul_smul]
    congr 1
    rw [len_smul, abs_of_pos (inv_pos.mpr (Real.exp_pos _))]
    field_simp
  · intro v hv
    by_contra h
    obtain ⟨h, h'⟩ := unsmul h
    exact hv (sail_supp (ha _ hr) hn (snip_mem (left_ne_zero_of_mul h)) ht h').2.2

include hf

theorem sheet_bears (hy : y ≠ 0) (s : ℝ) :
    Bears (christ a.g) (fun z => sheet a ν p f z s) y
      (bar.normed volume (Real.log (len y) - s) • (len y)⁻¹ ^ 3 • f y • p) := by
  let r := Real.exp s
  have hr : 0 < r := Real.exp_pos _
  have hl := launch_bears (ha r hr) hn p (f := profile f r)
    (by intro x; unfold profile; est)
    (by intro x hx; simp [profile, show snip x = 0 by exact by_contra fun h => hx (snip_mem h)])
    (r⁻¹ • y)
  have he := (Bears.scaled (g := a.g) hl hr).smul (r⁻¹ ^ 2)
  have hk : r⁻¹ ^ 2 • r⁻¹ • profile f r (r⁻¹ • y) • p =
      bar.normed volume (Real.log (len y) - s) • (len y)⁻¹ ^ 3 • f y • p := by
    unfold profile snip
    rw [smul_inv_smul₀ hr.ne', len_smul, abs_of_pos (inv_pos.mpr hr),
      Real.log_mul (inv_pos.mpr hr).ne' (len_pos.mpr hy).ne', Real.log_inv,
      show -Real.log r + Real.log (len y) = Real.log (len y) - s by
        unfold r; rw [Real.log_exp]; ring]
    simp only [smul_smul]
    congr 1
    field_simp
  rw [hk, smul_inv_smul₀ hr.ne'] at he
  refine he.congr ?_
  filter_upwards [eventually_ne_nhds hy] with z hz using sheet_scale ha hn p hz s

omit hn in
theorem stitch_reg {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] [Fintype ι] {q : E} {y : E → Pt} {s t : E → ℝ} {v : E → Pt}
    (hy : CAt 25 y q) (hs : CAt 25 s q) (ht : CAt 25 t q) (hv : CAt 25 v q)
    (hne : y q ≠ 0) :
    CAt 1 (fun z => stitch a ν p f (y z) (s z) (t z) (v z)) q := by
  have hr := (Cold.floe_packet (n := 1) (Cold.fixed ha.ready) ha ν p
    (r := fun z => Real.exp (s z)) (.fixed (Real.contDiff_exp.contDiffAt.comp q hs))
    (.fixed hy) (.fixed ht) (.fixed hv) (Real.exp_pos _) hne).reg
  have hℓ : CAt 25 (fun z => len (y z)) q := (contDiffAt_len hne).comp q hy
  unfold stitch foot; est
  exact len_ne_zero.mpr hne

theorem sheet_int (hy : y ≠ 0) : IntJet 1 volume (sheet a ν p f) y := by
  let u := Real.log (len y)
  apply intJet_compact_support
    (((isCompact_closedBall u 1).prod strip_cpt).image (continuous_fst.add continuous_snd))
  · intro s _
    unfold sheet Function.uncurry
    apply reg_int isCompact_Icc
    intro t
    apply reg_int wide_cpt
    intro v
    exact stitch_reg ha p hf (by est) (by est) (by est) (by est) (by exact hy)
  · have hc : ContinuousAt (fun y : Pt => Real.log (len y)) y :=
      continuous_len.continuousAt.log (len_ne_zero.mpr hy)
    filter_upwards [hc.eventually (closedBall_mem_nhds u zero_lt_one)] with z hz
    intro s hs
    exact ⟨(Real.log (len z), _), ⟨hz, sheet_strip ha hn p hs⟩, by simp⟩

theorem sheet_eq (hy : y ≠ 0) :
    (len y)⁻¹ ^ 2 • act (amp a ν p) f y = ∫ s, sheet a ν p f y s := by
  let u := Real.log (len y)
  symm
  rw [← integral_add_left_eq_self _ u, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := strip)]
  swap
  · intro s hs
    by_contra h
    apply hs
    have := sheet_strip ha hn p h
    rwa [show u + s - Real.log (len y) = s by unfold u; ring] at this
  unfold act sheet
  rw [swap_integrals strip_cpt isCompact_Icc, ← integral_smul]
  swap
  · intro q
    apply reg_int wide_cpt
    intro
    exact stitch_reg ha p hf (by est) (by est) (by est) (by est) (by exact hy)
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [swap_integrals strip_cpt wide_cpt, ← integral_smul]
  swap
  · intro q
    exact stitch_reg ha p hf (by est) (by est) (by est) (by est) (by exact hy)
  refine integral_congr_ae (.of_forall fun v => ?_)
  unfold stitch amp u
  dsimp only
  simp_rw [Real.exp_add, Real.exp_log (len_pos.mpr hy), integral_smul]

theorem act_bears_smooth (hy : y ≠ 0) :
    Bears (christ a.g) (fun z => (len z)⁻¹ ^ 2 • act (amp a ν p) f z) y
      ((len y)⁻¹ ^ 3 • f y • p) := by
  have h := Bears.integral (sheet_int ha hn p hf hy)
    (.of_forall (sheet_bears ha hn p hf hy))
  rw [integral_smul_const, integral_sub_left_eq_self, bar.integral_normed, one_smul] at h
  refine h.congr ?_
  filter_upwards [eventually_ne_nhds hy] with z hz using sheet_eq ha hn p hf hz

end

theorem act_bears (ha : Global 25 a) (hn : Lateral ν) (p : Pt) {f : Pt → ℝ}
    (hf : ∀ x, x ≠ 0 → CAt 2 f x) (hy : y ≠ 0) :
    Bears (christ a.g) (fun z => (len z)⁻¹ ^ 2 • act (amp a ν p) f z) y
      ((len y)⁻¹ ^ 3 • f y • p) := by
  obtain ⟨g, hg, he⟩ := plug hf hy
  rw [he.self_of_nhds y (by price only [len_nonneg y])]
  refine (act_bears_smooth ha hn p hg hy).congr ?_
  filter_upwards [he] with z hz
  congr 1
  exact act_local fun _ ht _ hv => hz _ (amp_supp ha hn ht hv).1.lower

theorem spread_bears (ha : Global 25 a) (hn : Lateral ν) {f : Vec}
    (hf : ∀ x, x ≠ 0 → CAt 2 f x) (hy : y ≠ 0) :
    Bears (christ a.g) (fun z => (len z)⁻¹ ^ 2 • spread a ν f z) y
      ((len y)⁻¹ ^ 3 • f y) := by
  rw [← expand (f y)]
  simp only [spread, Finset.smul_sum]
  refine Bears.sum fun i _ => act_bears ha hn _ (fun x hx => ?_) hy
  specialize hf x hx
  est

@[simp] theorem spread_zero (a ν f) : spread a ν f 0 = 0 := by simp [spread, act]

theorem spread_solves (ha : Global 25 a) (hn : Lateral ν) {f : Vec}
    (hf : ∀ x, x ≠ 0 → CAt 2 f x) (hz : f 0 = 0) :
    D a.g (spread a ν f) = f ∧ ∀ x, (spread a ν f x).Symm := by
  constructor
  · funext x
    by_cases hx : x = 0
    · subst x; simp [D, hz]
    · change _ • raw _ _ x = _
      rw [(spread_bears ha hn hf hx).raw_eq, inv_pow, smul_inv_smul₀]
      positivity
  · intro x i j
    by_cases hx : x = 0
    · subst x; simp
    · have hp : (len x)⁻¹^2 ≠ 0 := by positivity
      exact mul_left_cancel₀ hp ((spread_bears ha hn hf hx).sym i j)

theorem spread_reach (ha : Global 25 a) (hn : Lateral ν) {f : Vec}
    (hy : spread a ν f y ≠ 0) : ∃ x, f x ≠ 0 ∧ Reach a ν x y := by
  obtain ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨t, ht, h⟩ := int_ne measurableSet_Icc h
  obtain ⟨v, _, h⟩ := int_ne wide_cpt.measurableSet h
  exact ⟨_, fun he => (unsmul h).1 (congrFun he i), (amp_supp ha hn ht (unsmul h).2).2⟩

theorem spread_zoom (a ν f y) (hr : 0 < r) :
    spread (zoom a r) ν (fun z => f (r • z)) y = spread a ν f (r • y) := by
  simp only [spread, act, foot_scale hr, amp_zoom _ _ _ _ _ _ hr]

/-! ## Recipe -/

def east : Pt := unit 1

theorem east_ok : Lateral east := by simp [east, unit, Lateral]

def entry (a : Anchor) (i j k : IX) (y : Pt) (t : ℝ) (v : Pt) : ℝ :=
  amp a east (unit k) y t v i j

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge
