module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomCanals
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Euclidean routes

Three ingredients of the basin construction at raw, i.e. ordinary
real-space level.

* Symmetry.
* Stopped rides and route assembly.
* Grid-cell basins.

## Symmetry for raw waste regions

Axial symmetries preserve Euclidean distance. Invariant regions depend
only on cylindrical radius and absolute height.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

section

open Ax Ell

section

def rotation (z : ℝ) : V 4 ≃ₗ[ℝ] V 4 where
  toFun := rot z
  invFun := rot (-z)
  left_inv := rot_neg_rot z
  right_inv := rot_rot_neg z
  map_add' x y := by rw [← rotM_mulVec, Matrix.mulVec_add, rotM_mulVec, rotM_mulVec]
  map_smul' c x := by rw [← rotM_mulVec, Matrix.mulVec_smul, rotM_mulVec]; rfl

def reversal : V 4 ≃ₗ[ℝ] V 4 where
  toFun := rev
  invFun := rev
  left_inv := rev_rev
  right_inv := rev_rev
  map_add' x y := by rw [← revM_mulVec, Matrix.mulVec_add, revM_mulVec, revM_mulVec]
  map_smul' c x := by rw [← revM_mulVec, Matrix.mulVec_smul, revM_mulVec]; rfl

variable (z : ℝ) (x y : V 4)

theorem rad_sq4 : rad x ^ 2 = x 0 ^ 2 + srad x ^ 2 := by
  rw [rad_sq, srad, rad_sq, dotProduct, Fin.sum_univ_succ, sq]
  rfl

theorem rad_rot : rad (rot z x) = rad x := by
  rw [← sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _), rad_sq4, rad_sq4, srad_rot]
  rfl

theorem rad_rev : rad (rev x) = rad x := by
  rw [← sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _), rad_sq4, rad_sq4, srad_rev]
  simp [rev]

theorem rad_le_norm : rad x ≤ 2 * ‖x‖ := by
  apply (rad_le x).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

theorem coord_le_norm (i : Fin 4) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i

theorem coord_le_rad (i : Fin 4) : |x i| ≤ rad x :=
  (coord_le_norm x i).trans (norm_le_rad _)

theorem srad_le : srad x ≤ rad x := by
  rw [← sq_le_sq₀ (srad_nonneg _) (rad_nonneg _), rad_sq4]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem abs_srad_sub : |srad x - srad y| ≤ rad (x-y) :=
  (abs_rad_sub_rad_le (sp x) (sp y)).trans (srad_le (x-y))

theorem rad_triangle (z : V 4) : rad (x-z) ≤ rad (x-y) + rad (y-z) := by
  simpa only [sub_add_sub_cancel] using rad_add_le (x-y) (y-z)

private def plane (x : V 4) : V 2 := ![x 1, x 2]
private theorem cyl_plane : cylrad x = rad (plane x) := by
  simp [plane, cylrad, rad, dotProduct, Fin.sum_univ_two, sq]

theorem abs_cyl_sub : |cylrad x - cylrad y| ≤ rad (x-y) := by
  rw [cyl_plane, cyl_plane]
  refine (abs_rad_sub_rad_le ..).trans ?_
  rw [show _ - _ = plane (x-y) by ext i; fin_cases i <;> rfl, ← cyl_plane]

  exact (cylrad_le _).trans (srad_le _)

theorem abs_height_sub : abs (|x 3| - |y 3|) ≤ rad (x-y) :=
  (abs_abs_sub_abs_le_abs_sub _ _).trans (coord_le_rad (x-y) 3)

theorem srad_le_add : srad x ≤ cylrad x + |x 3| := by
  have c := cylrad_nonneg x
  rw [← sq_le_sq₀ (srad_nonneg _) (by positivity), srad_sq', add_sq, sq_abs]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

end

/-- A Euclidean isometry preserving each `Symm` region. -/
structure Spin where
  fn : V 4 ≃ V 4
  lin : V 4 ≃ₗ[ℝ] V 4
  add (x v) : fn (x+v) = fn x + lin v
  rad (v) : SmoothBranching.rad (lin v) = SmoothBranching.rad v
  cyl (x) : cylrad (fn x) = cylrad x
  height (x) : |fn x 3| = |x 3|
  mem {W} : Symm W → ∀ {x}, fn x ∈ W ↔ x ∈ W

namespace Spin
variable (a b : Spin)

def refl : Spin where
  fn := .refl _
  lin := .refl _ _
  add _ _ := rfl
  rad _ := rfl
  cyl _ := rfl
  height _ := rfl
  mem _ := .rfl

theorem srad_eq (x) : srad (a.fn x) = srad x := by
  rw [← sq_eq_sq₀ (srad_nonneg _) (srad_nonneg _), srad_sq', srad_sq', cyl,
    ← sq_abs (a.fn x 3), height, sq_abs]

theorem sub (x y) : a.fn x - a.fn y = a.lin (x-y) := by
  rw [sub_eq_iff_eq_add', ← add, add_sub_cancel]

theorem rad_sub (x y) : SmoothBranching.rad (a.fn x - a.fn y) = SmoothBranching.rad (x-y) := by rw [sub, rad]

def time (t : ℝ) : Spin where
  fn := ⟨shiftT t, shiftT (-t), fun _ => by rw [← shiftT_add, neg_add_cancel, shiftT_zero],
    fun _ => by rw [← shiftT_add, add_neg_cancel, shiftT_zero]⟩
  lin := .refl _ _
  add x v := by
    change shiftT _ _ = shiftT _ _ + v
    rw [shiftT_eq_add_smul, shiftT_eq_add_smul, add_right_comm]
  rad _ := rfl
  cyl _ := rfl
  height _ := rfl
  mem h := by
    intro x
    refine ⟨fun hx => ?_, fun hx => h.time t hx⟩
    have u : shiftT (-t) (shiftT t x) ∈ _ := h.time (-t) hx
    rwa [← shiftT_add, neg_add_cancel, shiftT_zero] at u

def axial (z : ℝ) : Spin where
  fn := (rotation z).toEquiv
  lin := rotation z
  add := map_add (rotation z)
  rad := rad_rot z
  cyl := cylrad_rot z
  height _ := rfl
  mem h := by
    intro x
    refine ⟨fun hx => ?_, fun hx => h.axial z hx⟩
    have u : rot (-z) (rot z x) ∈ _ := h.axial (-z) hx
    rwa [rot_neg_rot] at u

def turn : Spin where
  fn := reversal.toEquiv
  lin := reversal
  add := map_add reversal
  rad := rad_rev
  cyl := cylrad_rev
  height x := abs_neg (x 3)
  mem h := by
    intro x
    refine ⟨fun hx => ?_, fun hx => h.rev hx⟩
    have u : rev (rev x) ∈ _ := h.rev hx
    rwa [rev_rev] at u

end Spin

theorem symm_of_spin {W} (h : ∀ a : Spin, Set.MapsTo a.fn W W) : Symm W where
  time t := h (.time t)
  axial z := h (.axial z)
  rev := h .turn

def ray (r z : ℝ) : V 4 := vec4 0 r 0 z
def toe (x : V 4) : V 4 := ray (cylrad x) |x 3|

theorem ray_cyl {r : ℝ} (hr : 0 ≤ r) (z : ℝ) : cylrad (ray r z) = r := by
  simp [cylrad, ray, Real.sqrt_sq hr]

theorem toe_cyl (x) : cylrad (toe x) = cylrad x := ray_cyl (cylrad_nonneg x) _
theorem toe_height (x) : |toe x 3| = |x 3| := abs_abs _

theorem toe_srad (x) : srad (toe x) = srad x := by
  rw [← sq_eq_sq₀ (srad_nonneg _) (srad_nonneg _), srad_sq', srad_sq', toe_cyl,
    ← sq_abs (toe x 3), toe_height, sq_abs]

theorem present (x : V 4) : ∃ z, |z| ≤ Real.pi ∧
    shiftT (x 0) (rot z (ray (cylrad x) (x 3))) = x := by
  let c : ℂ := ⟨x 1, x 2⟩
  have h : cylrad x = ‖c‖ := by rw [Complex.norm_def, Complex.normSq_mk]; simp [cylrad, sq]
  refine ⟨c.arg, c.abs_arg_le_pi, ?_⟩
  apply ext4
  · exact zero_add _
  · change _ * cylrad x - _ * 0 = _
    rw [mul_zero, sub_zero, h, mul_comm, Complex.norm_mul_cos_arg]
  · change _ * cylrad x + _ * 0 = _
    rw [mul_zero, add_zero, h, mul_comm, Complex.norm_mul_sin_arg]
  · rfl

variable {W B : Set (V 4)}

theorem Symm.toe_mem (h : Symm W) {x} : toe x ∈ W ↔ x ∈ W := by
  obtain ⟨z, -, e⟩ := present x
  have u : shiftT (x 0) (rot z (ray (cylrad x) (x 3))) ∈ W ↔ ray _ _ ∈ W :=
    ((Spin.time (x 0)).mem h).trans ((Spin.axial z).mem h)
  rw [e] at u
  rw [u, toe]
  rcases le_total 0 (x 3) with p|p
  · rw [abs_of_nonneg p]
  · rw [abs_of_nonpos p, show ray _ _ = Ax.rev (ray (cylrad x) (x 3)) by simp [ray, Ax.rev]]
    exact Spin.turn.mem h

theorem Symm.compl (h : Symm W) : Symm Wᶜ :=
  symm_of_spin fun a _ hx h' => hx ((a.mem h).mp h')

theorem Symm.inter (h : Symm W) (g : Symm B) : Symm (W ∩ B) :=
  symm_of_spin fun a _ hx => ⟨(a.mem h).mpr hx.1, (a.mem g).mpr hx.2⟩

theorem Symm.region (h : Symm W)
    (p : ∀ x ∈ W, srad x ∈ Set.Icc 2.6 4) : Region W :=
  ⟨p, h.time, h.axial, h.rev⟩

theorem region_symm (h : Region W) : Symm W := ⟨h.time, h.axial, h.rev⟩

/-! ## Euclidean collars -/

def room (r : ℝ) (W : Set (V 4)) : Set (V 4) :=
  {x | ∀ y, rad (y-x) ≤ r → y ∈ W}

def swell (r : ℝ) (W : Set (V 4)) : Set (V 4) :=
  {x | ∃ y ∈ W, rad (y-x) < r}

theorem room_mono {r s : ℝ} (p : r ≤ s) (h : W ⊆ B) : room s W ⊆ room r B :=
  fun _ hx _ hy => h (hx _ (hy.trans p))

theorem room_sub {r : ℝ} (p : 0 ≤ r) : room r W ⊆ W :=
  fun x hx => hx _ (by simpa)

theorem room_inter (r : ℝ) : room r (W ∩ B) = room r W ∩ room r B :=
  Set.ext fun _ => ⟨fun h => ⟨fun _ p => (h _ p).1, fun _ p => (h _ p).2⟩,
    fun h _ p => ⟨h.1 _ p, h.2 _ p⟩⟩

theorem Symm.room (h : Symm W) (r) : Symm (room r W) := by
  refine symm_of_spin fun a x hx y => ?_
  obtain ⟨y, rfl⟩ := a.fn.surjective y
  rw [a.rad_sub, a.mem h]
  exact hx y

theorem Symm.swell (h : Symm W) (r) : Symm (swell r W) := by
  refine symm_of_spin fun a x hx => ?_
  obtain ⟨y, hy, d⟩ := hx
  exact ⟨a.fn y, (a.mem h).mpr hy, by rwa [a.rad_sub]⟩

theorem ray_close {r z s t a : ℝ} (hr : |r-s| ≤ a) (hz : |z-t| ≤ a) :
    rad (ray r z - ray s t) ≤ 2*a := by
  have p := (abs_nonneg _).trans hr
  apply (rad_le_norm _).trans
  gcongr
  rw [pi_norm_le_iff_of_nonneg p]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;> simpa [ray]

/-! ## The terminus -/

theorem terminus_subset (W) : terminus W ⊆ W :=
  fun _ hx => hx.2 _ rfl le_rfl

theorem terminal_terminus (h : Region W) : Terminal (terminus W) where
  toRegion :=
    have f : Symm (terminus W) := symm_of_spin fun a x hx =>
      ⟨by rw [a.height]; exact hx.1,
       by rw [a.height, a.srad_eq]; exact hx.2⟩
    f.region (fun _ hx => h.radial _ (terminus_subset _ hx))
  low _ hx := hx.1
  filled _ hx _ s d := ⟨d.trans hx.1, fun _ y z => hx.2 _ (y.trans s) (z.trans d)⟩

/-- Plenty of room at an equatorial point gives finish clearance. -/
theorem finish (h : Symm W) {x : V 4} (eq : x 3 = 0) {θ : ℝ} (p : θ ≤ 1/2)
    (hx : x ∈ room (10*θ) W) :
    Metric.closedBall x θ ⊆ terminus W := by
  have e : |x 3| = 0 := by simp [eq]
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have t := (norm_nonneg _).trans hy
  have u : |y 3| ≤ θ := by
    simpa [eq] using (coord_le_norm (y-x) 3).trans hy
  refine ⟨u.trans p, fun z hz vz => ?_⟩
  have v := vz.trans u
  have s : |srad z - srad x| ≤ 2*θ := by
    rw [hz]
    exact (abs_srad_sub y x).trans ((rad_le_norm _).trans (by gcongr))
  have c : |cylrad z - cylrad x| ≤ 3*θ := by
    rw [abs_le] at s ⊢
    constructor
    · linarith only [cylrad_le x, srad_le_add z, v, s]
    · linarith only [cylrad_le z, srad_le_add x, e, s, t]
  apply h.toe_mem.mp
  refine ((h.room _).toe_mem.mpr hx) _ ((ray_close c ?_).trans (by linarith only [t]))
  rw [e, sub_zero, abs_abs]
  linarith only [v, t]

end

/-!
# Routes from rides

A piece of a path stops at both ends, for easy concatenation.
A ride is such a piece, with speed constraints and through some region.
The cost is measured primarily in duration; velocity is allowed a
constant factor. We use Euclidean norms here for symmetry.

To launch a route with initial conical clearance we use a straight
segment, starting without a stop, and then follow a ride.
-/

section

open Ax Ell
open scoped Real

/-- A stopped path. -/
structure Link (x y : V 4) (L : ℝ) (f : ℝ → V 4) : Prop where
  dur : 0 < L
  cd : ContDiff ℝ 1 f
  before : ∀ {t}, t ≤ 0 → f t = x ∧ deriv f t = 0
  after : ∀ {t}, L ≤ t → f t = y ∧ deriv f t = 0

def splice (y : V 4) (L : ℝ) (f g : ℝ → V 4) (t : ℝ) : V 4 :=
  f t - y + g (t-L)

variable {x y z : V 4} {L M : ℝ} {f g : ℝ → V 4}

namespace Link

theorem has (p : Link x y L f) (t : ℝ) : HasDerivAt f (deriv f t) t :=
  (p.cd.differentiable one_ne_zero t).hasDerivAt

variable (p : Link x y L f) (q : Link y z M g)
include p q

theorem splice_deriv (t : ℝ) :
    deriv (splice y L f g) t = deriv f t + deriv g (t-L) := by
  have d := (q.has _).scomp_of_eq t ((hasDerivAt_id' t).sub_const L) rfl
  rw [one_smul] at d
  exact (((p.has t).sub_const y).add d).deriv

theorem splice_l {t : ℝ} (h : t ≤ L) :
    splice y L f g t = f t ∧ deriv (splice y L f g) t = deriv f t := by
  obtain ⟨a, b⟩ := q.before (sub_nonpos.mpr h)
  rw [p.splice_deriv q, splice, a, b, sub_add_cancel, add_zero]
  exact ⟨rfl, rfl⟩

theorem splice_r {t : ℝ} (h : L ≤ t) :
    splice y L f g t = g (t-L) ∧ deriv (splice y L f g) t = deriv g (t-L) := by
  obtain ⟨a, b⟩ := p.after h
  rw [p.splice_deriv q, splice, a, b, sub_self, zero_add, zero_add]
  exact ⟨rfl, rfl⟩

theorem chain : Link x z (L+M) (splice y L f g) where
  dur := add_pos p.dur q.dur
  cd := (p.cd.sub contDiff_const).add (q.cd.comp (contDiff_id.sub contDiff_const))
  before h := by
    obtain ⟨a, b⟩ := p.splice_l q (h.trans p.dur.le)
    rw [a, b]
    exact p.before h
  after h := by
    obtain ⟨a, b⟩ := p.splice_r q ((le_add_of_nonneg_right q.dur.le).trans h)
    rw [a, b]
    exact q.after (le_sub_iff_add_le'.mpr h)

end Link

/-! ## The ramp -/

namespace Ramp

def part (t : ℝ) := (max t 0)^2

theorem has_part (t) : HasDerivAt part (2 * max t 0) t := by
  have L (h : t ≤ 0) : HasDerivWithinAt part (2 * max t 0) (Set.Iic 0) t := by
    have e {x} (hx : x ≤ 0) : part x = 0 := by simp [part, max_eq_right hx]
    rw [max_eq_right h, mul_zero]
    exact (hasDerivWithinAt_const _ _ 0).congr (fun _ hx => e hx) (e h)
  have R (h : 0 ≤ t) : HasDerivWithinAt part (2 * max t 0) (Set.Ici 0) t := by
    have e {x} (hx : 0 ≤ x) : part x = x^2 := by simp [part, max_eq_left hx]
    rw [max_eq_left h]
    have d := hasDerivAt_pow 2 t
    norm_num at d
    exact d.hasDerivWithinAt.congr (fun _ hx => e hx) (e h)
  rcases lt_trichotomy t 0 with h|h|h
  · exact (L h.le).hasDerivAt (Iic_mem_nhds h)
  · simpa using (L h.le).union (R h.ge)
  · exact (R h.le).hasDerivAt (Ici_mem_nhds h)

theorem cd_part : ContDiff ℝ 1 part := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (has_part t).differentiableAt, ?_⟩
  rw [show deriv part = _ from funext fun t => (has_part t).deriv]
  fun_prop

def turn (t : ℝ) := 2 * part t - 4 * part (t-1/2) + 2 * part (t-1)
def kick (t : ℝ) := 1 - part (1-2*t)

theorem cd_turn : ContDiff ℝ 1 turn :=
  ((contDiff_const.mul cd_part).sub
    (contDiff_const.mul (cd_part.comp (contDiff_id.sub contDiff_const)))).add
    (contDiff_const.mul (cd_part.comp (contDiff_id.sub contDiff_const)))

theorem has_turn (t) : HasDerivAt turn (deriv turn t) t :=
  (cd_turn.differentiable one_ne_zero t).hasDerivAt

theorem d_turn (t) :
    deriv turn t = 4*max t 0 - 8*max (t-1/2) 0 + 4*max (t-1) 0 := by
  have H (c) := (has_part (t-c)).comp_of_eq t ((hasDerivAt_id' t).sub_const c) rfl
  exact ((((has_part t).const_mul 2).sub ((H _).const_mul 4)).add
    ((H _).const_mul 2)).deriv.trans (by ring)

theorem turn_zero {t} (h : t ≤ 0) : turn t = 0 ∧ deriv turn t = 0 := by
  rw [d_turn, turn, part, part, part, max_eq_right h,
      max_eq_right (by linarith), max_eq_right (by linarith)]
  norm_num

theorem turn_one {t} (h : 1 ≤ t) : turn t = 1 ∧ deriv turn t = 0 := by
  rw [d_turn, turn, part, part, part, max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]
  constructor <;> ring

theorem turn_bounds (t) : turn t ∈ Set.Icc 0 1 ∧ |deriv turn t| ≤ 2 := by
  rcases le_total t 0 with h|h
  · rw [(turn_zero h).1, (turn_zero h).2]
    norm_num
  rcases le_total 1 t with k|k
  · rw [(turn_one k).1, (turn_one k).2]
    norm_num
  rw [Set.mem_Icc, d_turn, turn, part, part, part, max_eq_left h,
      max_eq_right (sub_nonpos.mpr k), abs_le]
  rcases le_total t (1/2) with a|a
  · rw [max_eq_right (by linarith)]
    constructor
    · constructor <;> nlinarith
    · constructor <;> linarith
  · rw [max_eq_left (by linarith)]
    constructor
    · constructor <;> nlinarith [sq_nonneg (t-1)]
    · constructor <;> linarith

theorem cd_kick : ContDiff ℝ 1 kick :=
  contDiff_const.sub (cd_part.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem has_kick (t) : HasDerivAt kick (4*max (1-2*t) 0) t := by
  have h := ((has_part _).comp_of_eq t (((hasDerivAt_id' t).const_mul 2).const_sub 1) rfl).const_sub 1
  rw [show 4*max (1-2*t) 0 = -(2*max (1-2*t) 0 * -(2*1)) by ring]
  exact h

theorem kick_one {t} (h : 1/2 ≤ t) : kick t = 1 := by
  rw [kick, part, max_eq_right (by linarith)]
  norm_num

theorem kick_bound {t} (h : 0 ≤ t) (k : t ≤ 1/2) : kick t ∈ Set.Icc t 1 := by
  rw [kick, part, max_eq_left (by linarith)]
  exact ⟨by nlinarith, sub_le_self _ (sq_nonneg _)⟩

end Ramp

/-! ## Rides -/

def brake (h : ℝ) := √(√h)
def heat (x : V 4) := |srad x - 3| + |x 3|

def Cruise (h C : ℝ) (x v : V 4) : Prop :=
  rad v ≤ C ∧ (heat x ≤ √h → rad v ≤ C * brake h)

structure Ride (h C : ℝ) (W : Set (V 4)) (x y : V 4) (L : ℝ) (f : ℝ → V 4) : Prop
    extends Link x y L f where
  run : ∀ t, f t ∈ W ∧ Cruise h C (f t) (deriv f t)

variable {h C D : ℝ} {W V' : Set (V 4)}

theorem brake_nonneg (h : ℝ) : 0 ≤ brake h := Real.sqrt_nonneg _

theorem Cruise.mono {v} (p : Cruise h C x v) (le : C ≤ D) : Cruise h D x v :=
  ⟨p.1.trans le, fun a => (p.2 a).trans (mul_le_mul_of_nonneg_right le (brake_nonneg _))⟩

theorem Cruise.scale {v} (p : Cruise h C x v) (r : ℝ) : Cruise h (|r| *C) x (r • v) := by
  rw [Cruise, rad_smul, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left p.1 (abs_nonneg _), fun a =>
    mul_le_mul_of_nonneg_left (p.2 a) (abs_nonneg _)⟩

theorem Cruise.small {v} (p : brake h ≤ 1) (c : 0 ≤ C) (hv : rad v ≤ C * brake h) :
    Cruise h C x v :=
  ⟨hv.trans (mul_le_of_le_one_right c p), fun _ => hv⟩

namespace Ride

theorem mono (p : Ride h C W x y L f) (le : C ≤ D) (sub : Set.range f ⊆ V') :
    Ride h D V' x y L f :=
  ⟨p.toLink, fun t => ⟨sub ⟨_, rfl⟩, (p.run t).2.mono le⟩⟩

theorem range (p : Ride h C W x y L f) : Set.range f ⊆ W := by
  rintro _ ⟨t, rfl⟩
  exact (p.run t).1

theorem chain (p : Ride h C W x y L f) (q : Ride h C W y z M g) :
    Ride h C W x z (L+M) (splice y L f g) where
  toLink := p.toLink.chain q.toLink
  run t := by
    rcases le_total t L with u|u
    · obtain ⟨a, b⟩ := p.splice_l q.toLink u
      rw [a, b]
      exact p.run _
    · obtain ⟨a, b⟩ := p.splice_r q.toLink u
      rw [a, b]
      exact q.run _

open Ramp

theorem segment (ph : brake h ≤ 1) (c : 0 ≤ C)
    (d : 2 * rad (y-x) ≤ C * brake h)
    (m : ∀ t ∈ Set.Icc (0:ℝ) 1, x + t • (y-x) ∈ W) :
    ∃ f, Ride h C W x y 1 f := by
  let f t := x + turn t • (y-x)
  have de (t) : deriv f t = deriv turn t • (y-x) :=
    (((has_turn t).smul_const (y-x)).const_add x).deriv
  refine ⟨f, ⟨zero_lt_one,
    contDiff_const.add (cd_turn.smul contDiff_const), ?_, ?_⟩, fun t => ?_⟩
  · intro t ht
    obtain ⟨a, b⟩ := turn_zero ht
    rw [de, b]; simp [f, a]
  · intro t ht
    obtain ⟨a, b⟩ := turn_one ht
    rw [de, b]; simp [f, a]
  · obtain ⟨u, v⟩ := turn_bounds t
    refine ⟨m _ u, .small ph c ?_⟩
    rw [de, rad_smul]
    exact (mul_le_mul_of_nonneg_right v (rad_nonneg _)).trans d

/-- Start anywhere on the ride. -/
theorem suffix (p : Ride h C W x y L f) (s : ℝ) :
    ∃ g, Ride h (2*C) W (f s) y L g := by
  have c : 0 ≤ C := (rad_nonneg _).trans (p.run s).2.1
  obtain ⟨a, ap, eq⟩ : ∃ a, 0 ≤ a ∧ f s = f a := by
    rcases le_total 0 s with u|u
    · exact ⟨s, u, rfl⟩
    · exact ⟨0, le_rfl, (p.before u).1.trans (p.before le_rfl).1.symm⟩
  rw [eq]
  let w t := a + L * turn (t * L⁻¹)
  have dw (t) : HasDerivAt w (deriv turn (t*L⁻¹)) t := by
    have d := (((has_turn _).comp_of_eq t ((hasDerivAt_id' t).mul_const L⁻¹) rfl).const_mul L).const_add a
    rw [one_mul, mul_comm _ L⁻¹, ← mul_assoc, mul_inv_cancel₀ p.dur.ne', one_mul] at d
    exact d
  have de (t) : deriv (f ∘ w) t = deriv turn (t*L⁻¹) • deriv f (w t) :=
    ((p.has _).scomp t (dw t)).deriv
  refine ⟨_, ⟨p.dur, p.cd.comp (f:=w)
    (contDiff_const.add (contDiff_const.mul (cd_turn.comp (contDiff_id.mul contDiff_const)))),
    ?_, ?_⟩, fun t => ?_⟩
  · intro t ht
    obtain ⟨u, v⟩ := turn_zero (mul_nonpos_of_nonpos_of_nonneg ht (inv_nonneg.mpr p.dur.le))
    rw [de, v]; simp [w, u]
  · intro t ht
    obtain ⟨u, v⟩ := turn_one (show 1 ≤ t * L⁻¹ by rwa [← div_eq_mul_inv, one_le_div p.dur])
    rw [de, v, zero_smul]
    exact ⟨(p.after (by simp [w, u, ap])).1, rfl⟩
  · rw [de]
    exact ⟨(p.run _).1, ((p.run _).2.scale _).mono
      (mul_le_mul_of_nonneg_right (turn_bounds _).2 c)⟩

theorem spin (p : Ride h C W x y L f) (ws : Symm W) (a : Spin) :
    Ride h C W (a.fn x) (a.fn y) L (a.fn ∘ f) := by
  let A := a.lin.toContinuousLinearEquiv.toContinuousLinearMap
  have eq : a.fn ∘ f = fun t => a.fn 0 + A (f t) := by
    funext t; change a.fn (f t) = a.fn 0 + a.lin (f t)
    simpa only [zero_add] using a.add 0 (f t)
  have de (t) : deriv (a.fn ∘ f) t = a.lin (deriv f t) := by
    rw [eq]
    exact ((A.hasFDerivAt.comp_hasDerivAt t (p.has t)).const_add _).deriv
  refine ⟨⟨p.dur, ?_, ?_, ?_⟩, fun t => ?_⟩
  · rw [eq]; exact contDiff_const.add (A.contDiff.comp p.cd)
  · intro t ht
    rw [de, (p.before ht).2, Function.comp_apply, (p.before ht).1, map_zero]
    exact ⟨rfl, rfl⟩
  · intro t ht
    rw [de, (p.after ht).2, Function.comp_apply, (p.after ht).1, map_zero]
    exact ⟨rfl, rfl⟩
  · rw [de, Function.comp_apply, a.mem ws, Cruise, a.rad, heat, a.srad_eq, a.height]
    exact p.run t

end Ride

/-! ## Tiny scales -/

structure Tiny (h θ : ℝ) : Prop where
  hpos : 0 < h
  pos : 0 < θ
  small : θ ≤ h ^ 10
  log : 10^200 ≤ -Real.log h

def pace (h : ℝ) := |Real.log h| ^ (0.1:ℝ)
def duration (h : ℝ) := √(pace h)

variable {θ : ℝ}

namespace Tiny

variable (t : Tiny h θ)
include t

theorem hsmall : h ≤ 1 / 10^100 := by
  rw [le_div_iff₀' (by positivity), ← le_div_iff₀ t.hpos, one_div]
  have a := Real.log_le_sub_one_of_pos (inv_pos.mpr t.hpos)
  rw [Real.log_inv] at a
  exact ((show (10:ℝ)^100 ≤ 10^200 by norm_num).trans t.log).trans (a.trans (sub_le_self _ zero_le_one))

theorem hle : h ≤ 1 := t.hsmall.trans (by norm_num)

theorem le_h : θ ≤ h := t.small.trans (pow_le_of_le_one t.hpos.le t.hle (by decide))

theorem half : θ ≤ 1/2 := t.le_h.trans (t.hsmall.trans (by norm_num))

theorem brake_le : brake h ≤ 1 := Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr t.hle)

theorem pace_big : 10^20 ≤ pace h := by
  have k := Real.rpow_le_rpow (by positivity) (t.log.trans (neg_le_abs _))
    (show (0:ℝ) ≤ 0.1 by norm_num)
  rw [← Real.rpow_natCast_mul (by positivity),
    show ((200:ℕ):ℝ) * 0.1 = ((20:ℕ):ℝ) by norm_num, Real.rpow_natCast] at k
  exact k

theorem duration_big : 10^10 ≤ duration h :=
  Real.le_sqrt_of_sq_le ((by norm_num : ((10:ℝ)^10)^2 ≤ 10^20).trans t.pace_big)

theorem pays (l : L ≤ 1 + duration h) : 2 * L * 100 ≤ pace h := by
  have e : duration h ^ 2 = pace h := Real.sq_sqrt ((by positivity : (0:ℝ) ≤ 10^20).trans t.pace_big)
  nlinarith only [e, l, t.duration_big, sq_nonneg (duration h - 200)]

theorem slow : pace h * brake h ≤ h ^ (0.2:ℝ) := by
  have p := t.hpos
  have l : |Real.log h| ≤ √(h⁻¹) := by
    rw [abs_of_nonpos (Real.log_nonpos p.le t.hle)]
    have e := Real.log_le_sub_one_of_pos (show 0 < √(h⁻¹)/2 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by positivity), Real.log_inv] at e
    linarith only [e, Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) l (show (0:ℝ) ≤ 0.1 by norm_num)) (brake_nonneg h)).trans ?_
  rw [brake, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul p.le,
    Real.inv_rpow p.le, ← Real.rpow_neg p.le, ← Real.rpow_add p]
  norm_num

end Tiny

/-! ## Route assembly criterion -/

/-- Clearance during the straight prefix. -/
def Launch (θ : ℝ) (W : Set (V 4)) (x d : V 4) : Prop :=
  ∀ y ∈ W, rad (y-x) ≤ 2*θ →
    ∀ t ∈ Set.Icc (0:ℝ) 1, y + t • d ∈ room (2*t*θ) W

/-- Points ready for routing, with `B` specifying acceptable destinations. -/
def ready (h θ : ℝ) (W B : Set (V 4)) : Set (V 4) :=
  {x | ∃ d, rad d ≤ brake h ∧ Launch θ W x d ∧
    ∃ z ∈ room (10*θ) (W ∩ B), z 3 = 0 ∧
      ∃ L ≤ 1 + duration h, ∃ f,
        Ride h 100 (room (10*θ) W) (x+d) z L f}

variable {B : Set (V 4)}

theorem symm_ready (w : Symm W) (b : Symm B) : Symm (ready h θ W B) := by
  refine symm_of_spin fun a x hx => ?_
  obtain ⟨d, r, p, z, m, e, L, l, f, g⟩ := hx
  refine ⟨a.lin d, by rwa [a.rad], ?_, a.fn z, (a.mem ((w.inter b).room _)).mpr m,
    abs_eq_zero.mp (by rw [a.height, e, abs_zero]), L, l, a.fn ∘ f, ?_⟩
  · intro y
    obtain ⟨y, rfl⟩ := a.fn.surjective y
    rw [a.mem w, a.rad_sub]
    intro hy dy t ht
    rw [← map_smul, ← a.add, a.mem (w.room _)]
    exact p y hy dy t ht
  · rw [← a.add]
    exact g.spin (w.room _) a

open Ramp

theorem route_ready (t : Tiny h θ) (w : Symm (W ∩ B)) (p : x ∈ ready h θ W B) :
    ∃ ζ, Route h θ W (terminus (W ∩ B)) x ζ := by
  obtain ⟨d, r, a, z, m, e, L, l, f, g⟩ := p
  let q (s : ℝ) := 2*L*(s-1/2)
  let ζ (s : ℝ) := kick s • d - (x+d) + f (q s)
  have left (s) (hs : s ≤ 1/2) : q s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by have := g.dur; positivity) (sub_nonpos.mpr hs)
  have pleft (s) (hs : s ≤ 1/2) : ζ s = kick s • d := by
    unfold ζ; rw [(g.before (left s hs)).1, sub_add_cancel]
  have pright (s) (hs : 1/2 ≤ s) : x + ζ s = f (q s) := by
    unfold ζ; rw [kick_one hs, one_smul]; abel
  have dq (s) : HasDerivAt q (2*L) s := by
    simpa using (((hasDerivAt_id' s).sub_const (1/2)).const_mul (2*L))
  have de (s) : deriv ζ s =
      (4*max (1-2*s) 0) • d + (2*L) • deriv f (q s) :=
    ((((has_kick s).smul_const d).sub_const (x+d)).add ((g.has _).scomp s (dq s))).deriv

  have c : 4 ≤ pace h := le_trans (by norm_num) t.pace_big
  have cruise (s) (hs : 0 ≤ s) : Cruise h (pace h) (x + ζ s) (deriv ζ s) := by
    rw [de]
    rcases le_total s (1/2) with u|u
    · rw [(g.before (left s u)).2, smul_zero, add_zero]
      refine Cruise.small t.brake_le (by linarith only [c]) ?_
      rw [rad_smul, max_eq_left (by linarith only [u])]
      exact mul_le_mul (abs_le.mpr ⟨by linarith only [u, c], by linarith only [hs, c]⟩)
        r (rad_nonneg _) (by linarith only [c])
    · rw [pright s u, max_eq_right (by linarith only [u]), mul_zero, zero_smul, zero_add]
      refine (((g.run _).2).scale _).mono ?_
      rw [abs_of_pos (by have := g.dur; positivity)]
      exact t.pays l
  refine ⟨ζ, ?_, ?_, fun s hs => (norm_le_rad _).trans (cruise s hs.1).1,
    fun s hs u => (norm_le_rad _).trans (((cruise s hs.1).2 u).trans t.slow), ?_, ?_⟩
  · have qc : ContDiff ℝ 1 q := contDiff_const.mul (contDiff_id.sub contDiff_const)
    have cd : ContDiff ℝ 1 ζ :=
      ((cd_kick.smul contDiff_const).sub contDiff_const).add (g.cd.comp qc)
    exact fun _ _ => cd.contDiffAt
  · rw [pleft 0 (by norm_num)]
    norm_num [kick, part]

  · intro y hy dy s hs v dv
    rw [dist_eq_norm] at dy
    rw [Metric.mem_closedBall, dist_eq_norm] at dv
    have yx : rad (y-x) ≤ 2*θ := (rad_le_norm _).trans (by gcongr)
    have vy : rad (v - (y+ζ s)) ≤ 2*(s*θ) := (rad_le_norm _).trans (by gcongr)
    rcases le_total s (1/2) with u|u
    · have k := kick_bound hs.1 u
      refine a y hy yx _ ⟨hs.1.trans k.1, k.2⟩ v ?_
      rw [← pleft s u, mul_assoc]
      exact vy.trans (by gcongr; exact t.pos.le; exact k.1)
    · refine (g.run (q s)).1 v ?_
      rw [← pright s u]
      apply (rad_triangle v (y+ζ s) _).trans
      rw [add_sub_add_right_eq_sub]
      linarith only [yx, vy, t.pos, mul_le_of_le_one_left t.pos.le hs.2]
  · rw [pright 1 (by norm_num), show q 1 = L by unfold q; ring, (g.after le_rfl).1]
    exact finish w e t.half m

theorem basin_ready (t : Tiny h θ) (w : Region W) (b : Symm B)
    (sub : W ⊆ ready h θ W B) : Basin h θ W (terminus (W ∩ B)) :=
  have i := (region_symm w).inter b
  ⟨w, t.pos, t.small, terminal_terminus (i.region (fun _ h => w.radial _ h.1)),
    (terminus_subset _).trans Set.inter_subset_left, fun _ hx => route_ready t i (sub hx)⟩

end

/-!
# Grid-cell basins

Given permitted waste region `S` and permitted terminal reservoir
`B`, we carve a basin from grid cells in cylindrical radius and
absolute height.

Keep a cell when its central square visits a successful ride: one with
clearance in `S`, ending on the equator with clearance in `B`. Use
overlapping cells of adjustable size a little bigger than that square.
An elementary grid argument gives launch clearance in this basin,
even at a point belonging to multiple cells.
-/

namespace Grid

open Ax Ell

/-- Cell coordinates, with radius `r`. -/
def cell (s r : ℝ) (i j : ℤ) (x : V 4) : Prop :=
  |cylrad x - i*s| ≤ r ∧ abs (|x 3| - j*s) ≤ r

/-- Take the bigger cell whenever the central square meets the target set. -/
def grid (s r : ℝ) (U : Set (V 4)) : Set (V 4) :=
  {x | ∃ i j, cell s r i j x ∧ ∃ y ∈ U, cell s (s/2) i j y}

structure Sizes (s r : ℝ) : Prop where
  step : 0 < s
  lo : 0.7*s ≤ r
  hi : r ≤ 0.8*s

/-! ## One-dimensional step -/

/-- Shift to a more central coordinate in all cells close by.
Avoid shifting near zero. -/
private structure Bias (s x d : ℝ) : Prop where
  nonneg : 0 ≤ x+d
  size : |d| ≤ s
  moves : d ≠ 0 → 0.1*s ≤ x ∧ 0.1*s ≤ x+d
  center (i : ℤ) : |x-i*s| ≤ 0.81*s → |x+d-i*s| ≤ s/2

variable {s r : ℝ}

private theorem bias (ps : 0 < s) {x} (p : 0 ≤ x) : ∃ d, Bias s x d := by
  have gap {a b : ℤ} (h : a < b) : (a:ℝ)*s + s ≤ b*s := by
    have hr : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hr ps.le
  rcases le_total x (0.1*s) with h|h
  · refine ⟨0, by simpa, by simpa using ps.le, fun h => (h rfl).elim, ?_⟩
    intro i hi
    rw [abs_le] at hi ⊢
    rcases lt_trichotomy i 0 with u|u|u
    · have v := gap u
      push_cast at v
      linarith
    · subst i; push_cast; constructor <;> linarith
    · have v := gap u
      push_cast at v
      linarith
  · let k : ℤ := ⌊x/s⌋
    have l : (k:ℝ)*s ≤ x := (le_div_iff₀ ps).mp (Int.floor_le _)
    have u : x < ((k:ℝ)+1)*s := (div_lt_iff₀ ps).mp (Int.lt_floor_add_one _)
    have pk : 0 ≤ (k:ℝ) := by unfold k; positivity
    have m := mul_nonneg pk ps.le
    refine ⟨k*s+s/2-x, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
      fun _ => ⟨h, by linarith⟩, fun i hi => ?_⟩
    rw [abs_le] at hi ⊢
    constructor
    · have w : i ≤ k+1 := by
        by_contra! a
        have v := gap a
        push_cast at v
        linarith

      have wr : (i:ℝ) ≤ k+1 := by exact_mod_cast w
      linarith only [mul_le_mul_of_nonneg_right wr ps.le]
    · have w : k ≤ i := by
        by_contra! a
        linarith [gap a]
      have wr : (k:ℝ) ≤ i := by exact_mod_cast w
      linarith only [mul_le_mul_of_nonneg_right wr ps.le]

private theorem affine_lower {x d b t : ℝ} (l : b ≤ x) (u : b ≤ x+d)
    (p : t ∈ Set.Icc (0:ℝ) 1) : b ≤ x+t*d := by
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr p.2),
    mul_le_mul_of_nonneg_left u p.1]

private theorem affine_gap {x y a b t : ℝ} (l : |x| ≤ a) (u : |y| ≤ b)
    (p : t ∈ Set.Icc (0:ℝ) 1) :
    |(1-t)*x+t*y| ≤ (1-t)*a+t*b := by
  have n := sub_nonneg.mpr p.2
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg p.1, abs_of_nonneg n]
  exact add_le_add (mul_le_mul_of_nonneg_left l n) (mul_le_mul_of_nonneg_left u p.1)

/-- Robustness of the central shift, even starting a little off the
canonical half-plane. Here x is the coordinate at the canonical
point; before moving we're close, with radius u and projection p.
Adding t times the shift gives radius v. -/
private theorem Bias.move {x d t u p v : ℝ} {i : ℤ} (b : Bias s x d)
    (h : Sizes s r) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ux : |u-x| ≤ 0.001*s) (px : |p-x| ≤ 0.001*s)
    (eq : v^2 = u^2 + 2*p*(t*d)+(t*d)^2) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (ui : |u-i*s| ≤ r) :
    |v-i*s| ≤ r - t*(0.1*s) := by
  have err : |v-(u+t*d)| ≤ t*(0.05*s) := by
    by_cases e : d = 0
    · subst d
      have eqn : v = u := (sq_eq_sq₀ v0 u0).mp (by simpa using eq)
      simpa [eqn] using (mul_nonneg ht.1 (by have := h.step; positivity : (0:ℝ) ≤ 0.05*s))
    have ppos := h.step
    have den : 0.08*s ≤ v + (u+t*d) := by
      have m := b.moves e
      linarith only [(abs_le.mp ux).1, affine_lower m.1 m.2 ht, v0, ppos]
    have prod : (v-(u+t*d)) * (v+(u+t*d)) = 2*t*d*(p-u) := by
      linear_combination eq
    have pu : |p-u| ≤ 0.002*s :=
      (abs_sub_le p x u).trans (by rw [abs_sub_comm x]; linarith only [px, ux])

    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 0.08*s)
    apply (mul_le_mul_of_nonneg_left (den.trans (le_abs_self _)) (abs_nonneg _)).trans
    have := ht.1
    rw [← abs_mul, prod, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*t),
        show t*(0.05*s)*(0.08*s) = 2*t*s*(0.002*s) by ring]
    gcongr
    exact b.size
  have hit : |x-i*s| ≤ 0.81*s :=
    (abs_sub_le x u _).trans (by rw [abs_sub_comm x]; linarith only [ux, ui, h.hi, h.step])
  have c : |u+d-i*s| ≤ 0.55*s :=
    (abs_sub_le _ (x+d) _).trans (by
      rw [add_sub_add_right_eq_sub]
      linarith only [ux, b.center i hit, h.step])
  have m := affine_gap ui c ht
  rw [show (1-t)*(u-i*s)+t*(u+d-i*s) = u+t*d-i*s by ring] at m
  exact (abs_sub_le _ (u+t*d) _).trans
    (by linarith only [err, m, mul_le_mul_of_nonneg_left h.lo ht.1])

variable {x y : V 4} {i j : ℤ} {U S B : Set (V 4)}

theorem cell.near {a r'} (c : cell s r i j x) (hy : rad (y-x) ≤ a)
    (le : a+r ≤ r') : cell s r' i j y :=
  ⟨(abs_sub_le _ (cylrad x) _).trans
      ((add_le_add ((abs_cyl_sub y x).trans hy) c.1).trans le),
   (abs_sub_le _ |x 3| _).trans
      ((add_le_add ((abs_height_sub y x).trans hy) c.2).trans le)⟩

theorem cell.toe (c : cell s r i j x) : cell s r i j (toe x) := by
  rwa [cell, toe_cyl, toe_height]

def Flat (x : V 4) : Prop := toe x = x

theorem flat_toe (x) : Flat (toe x) := by
  change ray _ _ = toe x
  rw [toe_cyl, toe_height]
  rfl

theorem Flat.first (h : Flat x) : x 1 = cylrad x := by
  conv_lhs => rw [← h]
  rfl

theorem Flat.last (h : Flat x) : x 3 = |x 3| := by
  conv_lhs => rw [← h]
  rfl

private theorem flat_ray {u v : ℝ} (pu : 0 ≤ u) (pv : 0 ≤ v) :
    Flat (ray u v) := by
  change ray (cylrad (ray _ _)) |v| = _
  rw [ray_cyl pu, abs_of_nonneg pv]

theorem cell.close {r'} (c : cell s r i j x) (c' : cell s r' i j y)
    (fx : Flat x) (fy : Flat y) : rad (x-y) ≤ 2*(r+r') := by
  rw [← fx, ← fy]
  refine ray_close ?_ ?_
  · exact (abs_sub_le _ _ _).trans (add_le_add c.1 (by rw [abs_sub_comm]; exact c'.1))
  · exact (abs_sub_le _ _ _).trans (add_le_add c.2 (by rw [abs_sub_comm]; exact c'.2))

private theorem ray_add {u v a b t : ℝ} :
    ray u v + t • ray a b = ray (u+t*a) (v+t*b) := by
  apply ext4 <;> simp [ray]

private theorem cell_ray {u v} (pu : 0 ≤ u) (pv : 0 ≤ v)
    (cu : |u - i*s| ≤ r) (cv : |v - j*s| ≤ r) : cell s r i j (ray u v) := by
  rw [cell, ray_cyl pu, show ray u v 3 = v from rfl, abs_of_nonneg pv]
  exact ⟨cu, cv⟩

theorem cell.segment (c : cell s r i j x) (c' : cell s r i j y)
    (fx : Flat x) (fy : Flat y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    cell s r i j (x + t • (y-x)) := by
  rw [← fx, ← fy, Canals.toe, Canals.toe,
    show ray (cylrad y) _ - ray (cylrad x) _ = ray (cylrad y - cylrad x) (|y 3|-|x 3|)
      by apply ext4 <;> simp [ray], ray_add]
  have pos {u v : ℝ} (p : 0 ≤ u) (q : 0 ≤ v) : 0 ≤ u+t*(v-u) :=
    affine_lower p (by rwa [add_sub_cancel]) ht
  have gap {u v a : ℝ} (p : |u-a| ≤ r) (q : |v-a| ≤ r) : |u+t*(v-u)-a| ≤ r := by
    rw [show u+t*(v-u)-a=(1-t)*(u-a)+t*(v-a) by ring]
    exact (affine_gap p q ht).trans (by linarith only)
  exact cell_ray (pos (cylrad_nonneg _) (cylrad_nonneg _)) (pos (abs_nonneg _) (abs_nonneg _))
    (gap c.1 c'.1) (gap c.2 c'.2)

variable {θ : ℝ}

private theorem launch_step (h : Sizes s r) (th : 2*θ ≤ 0.001*s)
    (fx : Flat x) (c : cell s r i j x) : ∃ d,
      rad d ≤ 2*s ∧ Flat (x+d) ∧ cell s (s/2) i j (x+d) ∧ Launch θ (grid s r U) x d := by
  obtain ⟨a, ca⟩ := bias h.step (cylrad_nonneg x)
  obtain ⟨b, cb⟩ := bias h.step (abs_nonneg (x 3))
  have e : x + ray a b = ray (cylrad x+a) (|x 3|+b) := by
    conv_lhs => rw [← fx]
    simpa [toe] using ray_add (u:=cylrad x) (v:=|x 3|) (a:=a) (b:=b) (t:=1)
  refine ⟨ray a b, ?_, ?_⟩
  · have d := ray_close (s:=0) (t:=0) (by simpa using ca.size) (by simpa using cb.size)
    rwa [show ray 0 0 = 0 by exact ext4 rfl rfl rfl rfl, sub_zero] at d
  rw [e]
  have w : r ≤ 0.81*s := by linarith only [h.hi, h.step]
  refine ⟨flat_ray ca.nonneg cb.nonneg, cell_ray ca.nonneg cb.nonneg
    (ca.center i (c.1.trans w)) (cb.center j (c.2.trans w)), ?_⟩
  rintro y ⟨k, n, g, p⟩ yx t ht z dz
  have l := yx.trans th
  have l' (q) := (coord_le_rad (y-x) q).trans l
  suffices g' : cell s (r-t*(0.1*s)) k n (y+t • ray a b) by
    refine ⟨k, n, g'.near dz ?_, p⟩
    linarith only [mul_le_mul_of_nonneg_left th ht.1, mul_nonneg ht.1 h.step.le]
  constructor
  · refine ca.move (p:=y 1) h ht ((abs_cyl_sub y x).trans l)
      (by rw [← fx.first]; exact l' _) ?_ (cylrad_nonneg _) (cylrad_nonneg _) g.1
    rw [cylrad_sq, cylrad_sq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ray, vec4_1, vec4_2]
    ring
  · refine cb.move (p:=y 3) h ht ((abs_height_sub y x).trans l)
      (by rw [← fx.last]; exact l' _) ?_ (abs_nonneg _) (abs_nonneg _) g.2
    rw [sq_abs, sq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ray, vec4_3]
    ring

theorem grid_symm : Symm (grid s r U) := by
  refine symm_of_spin ?_
  rintro a x ⟨i, j, g, p⟩
  exact ⟨i, j, by rwa [cell, a.cyl, a.height], p⟩

theorem grid_gap {a r'} (hx : x ∈ grid s r U) (h : U ⊆ S) (le : a+r ≤ r') :
    x ∈ room a (grid s r' S) :=
  let ⟨i, j, c, y, m, g⟩ := hx
  fun _ d => ⟨i, j, c.near d le, y, h m, g⟩

theorem capture (h : Sizes s r) {a} (le : a ≤ 0.1*s) : U ⊆ room a (grid s r U) := by
  have nearest (x : ℝ) : |x-round (x/s)*s| ≤ s/2 := by
    have p := mul_le_mul_of_nonneg_right (abs_sub_round (x/s)) (abs_nonneg s)
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ h.step.ne', abs_of_pos h.step] at p
    exact p.trans (by linarith only)
  intro x hx
  have c : cell s (s/2) _ _ x := ⟨nearest _, nearest _⟩
  exact grid_gap ⟨_, _, c, _, hx, c⟩ (Set.Subset.refl _) (by linarith only [le, h.lo, h.step])

/-- Points visited by rides into the terminal reservoir, with clearance.
Duration bound is large. -/
def core (h s : ℝ) (S B : Set (V 4)) : Set (V 4) :=
  {x | ∃ z ∈ room (10*s) B, z 3 = 0 ∧ ∃ L ≤ duration h, ∃ y f,
    Ride h 50 (room (10*s) S) y z L f ∧ x ∈ Set.range f}

def carved (h s r : ℝ) (S B : Set (V 4)) : Set (V 4) := grid s r (core h s S B)

variable {h : ℝ}

theorem core_symm (u : Symm S) (b : Symm B) : Symm (core h s S B) := by
  refine symm_of_spin ?_
  rintro a x ⟨z, m, e, L, l, y, f, g, t, rfl⟩
  exact ⟨_, (a.mem (b.room _)).mpr m,
    abs_eq_zero.mp (by rw [a.height, e, abs_zero]), _, l, _, _, g.spin (u.room _) a, t, rfl⟩

theorem core_mono (p : S ⊆ U) : core h s S B ⊆ core h s U B := by
  rintro x ⟨z, m, e, L, l, y, f, g, v⟩
  exact ⟨z, m, e, L, l, y, f, g.mono le_rfl (g.range.trans (room_mono le_rfl p)), v⟩

theorem core_room : core h s S B ⊆ room (10*s) S := by
  rintro x ⟨z, m, e, L, l, y, f, g, v⟩
  exact g.range v

theorem carved_subset (k : Sizes s r) (u : Symm S) (b : Symm B) :
    carved h s r S B ⊆ S := by
  rintro x ⟨i, j, c, y, m, g⟩
  apply u.toe_mem.mp
  exact core_room ((core_symm u b).toe_mem.mpr m) _
    ((c.toe.close g.toe (flat_toe _) (flat_toe _)).trans (by linarith only [k.hi, k.step]))

theorem basin (t : Tiny h θ) (k : Sizes s r) (sm : 2*s ≤ brake h)
    (th : 2*θ ≤ 0.001*s) (u : Region S) (b : Symm B) :
    Basin h θ (carved h s r S B) (terminus (carved h s r S B ∩ B)) := by
  let C := core h s S B
  let W := carved h s r S B
  have us := region_symm u
  have ws : Symm W := grid_symm
  apply basin_ready t (ws.region (fun _ hx => u.radial _ (carved_subset k us b hx))) b
  intro x₀ hx₀
  apply (symm_ready ws b).toe_mem.mp
  let x := toe x₀
  obtain ⟨i, j, c, y, m, g₀⟩ : x ∈ grid s r C := ws.toe_mem.mpr hx₀

  obtain ⟨d, small, fd, cd, launch⟩ := launch_step (U:=C) k th (flat_toe _) c
  have connector : ∃ f, Ride h 100 (room (10*θ) W) (x+d) (toe y) 1 f := by
    refine Ride.segment t.brake_le (by norm_num) ?_ ?_
    · linarith only [g₀.toe.close cd (flat_toe _) fd, sm, k.step]
    · intro t ht v hv
      exact ⟨i, j, (cd.segment g₀.toe fd (flat_toe _) ht).near hv
        (by linarith only [th, k.lo, k.step]), y, m, g₀⟩
  obtain ⟨_, ride⟩ := connector
  obtain ⟨z, mz, ez, L, l, y₀, f, g, a, ea⟩ := (core_symm us b).toe_mem.mpr m
  have better : Ride h 50 (room (10*θ) W) y₀ z L f :=
    g.mono le_rfl (Set.Subset.trans (show Set.range f ⊆ C from
      fun _ v => ⟨z, mz, ez, L, l, y₀, f, g, v⟩) (capture k (by linarith only [th, k.step])))
  obtain ⟨_, suffix⟩ := better.suffix a
  rw [ea, show (2:ℝ)*50 = 100 by norm_num] at suffix
  refine ⟨d, small.trans sm, launch, z, ?_, ez, _, add_le_add_right l 1, _, ride.chain suffix⟩
  rw [room_inter]
  exact ⟨better.range ⟨_, (better.after le_rfl).1⟩, room_mono (by linarith only [th, k.step])
    (Set.Subset.refl B) mz⟩

end Grid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals
