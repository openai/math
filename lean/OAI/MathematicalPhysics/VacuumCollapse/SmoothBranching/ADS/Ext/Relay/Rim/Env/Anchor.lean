module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Env.Shoal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Navigation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RGeometryGlideGlacierKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.ExtraSmall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Passport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# At anchor

Geometry of the mouth neighborhoods (ADS rgeo). These are charts
in which we probe with *runs* — initially very nearly level courses
used for delimiting the caps. Here we anchor the neighborhoods in the
ambient geometry and carry out the runs.

* They are neighborhoods of four **distinct** centers, and the
  pocket charts on them are univalent up to the longitude deck.
  The metric used to shoot descends, whether or not we are idle.
* Sliding the chart is exact; ratios of pocket momentum
  components (longitude, time) directly measure the ambient peg.
* Quantitative coastline and lift estimates. These include coherent
  pullback to course coordinates, in a whole neighborhood of a
  launch. See `Anchor`, `Anchor.coast`, `Anchor.moored`.
* `Boat` and `Boat.safe`: a ride condition, and the resulting runs.
  We go from launch to tube estimates for a geodesic flow in Cartesian
  coordinates. This gives both (a) geodesic analytics as usual, with
  price widths, in particular `Geod.Guide.Ready`; (b) `Ride.Sails` —
  all that is needed to start the analysis in pocket coordinates.
  Then `Boat.bearing` locates headings and pegs.
* We apply all this to the years of the relay. Results
  `environment` and `navigation`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Env

open scoped KSize KSolve

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc ZoomCalc.Cart ZoomCalc.BigZ Filter T.Glide Geod DSL
open scoped Matrix Short ZoomCalc.Fast.Table ZoomCalc.Fast

variable [Zoom]

/-! ### Four centers -/

private theorem full : Turn (2*K.pi) := by
  rw [Turn, div_self (mul_pos (by norm_num) K.pi_pos).ne']; exact IntK.one

private theorem same {u v : K} (hu : |u| < K.pi) (hv : |v| < K.pi)
    (t : Turn (u-v)) : u = v := by
  have d := mul_pos (show (0 : K) < 2 by norm_num) K.pi_pos
  rw [abs_lt] at hu hv
  apply sub_eq_zero.mp
  rcases lt_trichotomy (u-v) 0 with h | h | h
  · have e := IntK.add_one_le t IntK.zero (div_neg_of_neg_of_pos h d)
    ksolve [d, e, hu, hv]
  · exact h
  · have e := IntK.add_one_le IntK.zero t (div_pos h d)
    ksolve [d, e, hu, hv]

private theorem two_le : (2 : K) ≤ K.pi := by
  simpa only [K.pi, map_ofNat] using! K.real_strictMono.monotone Real.two_le_pi

private theorem flip_band {b : Spine K} {q} (h : q ∈ b.band) :
    T.Glide.flip q ∈ b.band :=
  h

namespace Shoal
variable [Request] [Design] [Block]
variable {p : Park} {c : ℝ} (a : Shoal p c) {i j : Site K}
include a

private theorem beside (h : p.Near i) :
    |p.b.pocket i.u 3 - p.b.center (centerIndex i.gate)| ≤ p.b.door / 4 := by
  have r := h.z
  rw [Stone.z, center] at r
  let z := p.b.center (centerIndex i.gate)
  change |(i.u 3 - p.b.a * z) / p.L| ≤ 100 at r
  change |i.u 3 / p.b.a - z| ≤ _
  rw [div_sub' a.regular.a.pos.ne']
  ks p [r, a.depth, a.door]

private theorem half (h : p.Near i) :
    0 < p.b.pocket i.u 3 ∧ |p.b.pocket i.u 3| < K.pi ∧
    i.gate = if p.b.pocket i.u 3 < 1 then .east else .west := by
  have d := a.beside h
  have pos := a.regular.door.pos
  generalize p.b.pocket i.u 3 = y at *
  generalize i.gate = g at *
  cases g with
  | east =>
    change |y - p.b.offR| ≤ _ at d
    obtain ⟨p0, p1, r⟩ : 0 < y ∧ |y| < K.pi ∧ y < 1 := by
      ksolve [two_le, pos, d, a.regular.offR]
    exact ⟨p0, p1, by rw [ite_eq_left r]⟩
  | west =>
    change |y - (K.pi - p.b.offL)| ≤ _ at d
    obtain ⟨p0, p1, r⟩ : 0 < y ∧ |y| < K.pi ∧ 1 ≤ y := by
      ksolve [two_le, pos, d, a.regular.offL]
    exact ⟨p0, p1, by rw [ite_eq_right (not_lt.mpr r)]⟩

variable [GenericTheory]

private theorem hemispheres (hi : p.Near i) (hj : p.Near j) :
    p.m.chart false i.u ≠ p.m.chart true j.u := by
  have bj := a.band (sea_bay hj.sea)
  intro h
  change p.b.chart (p.b.pocket i.u) = turn true (p.b.chart (p.b.pocket j.u)) at h
  rw [turn_rev, ← a.regular.chart_flip bj] at h
  have d := (a.regular.chart_eq (a.band (sea_bay hi.sea)) (flip_band bj)).mp h
  have y := same (v := -p.b.pocket j.u 3) (a.half hi).2.1
    (by rw [abs_neg]; exact (a.half hj).2.1) d.2.2.2
  exact ((neg_neg_of_pos (a.half hj).1).trans (a.half hi).1).ne y.symm

theorem only [AxK.Theory] (hi : p.Near i) (hj : p.Near j)
    (h : p.m.point i = p.m.point j) :
    i.gate = j.gate ∧ i.south = j.south ∧ ∃ z, p.Deck z ∧ i.u = j.u + Pi.single 1 z := by
  unfold Stone.point at h
  have e : i.south = j.south := by
    generalize i.south = b at *
    generalize j.south = d at *
    cases b <;> cases d
    · rfl
    · exact (a.hemispheres hi hj h).elim
    · exact (a.hemispheres hj hi h.symm).elim
    · rfl
  rw [e, Stone.chart, Stone.chart, (Function.LeftInverse.injective
    (turn_twice j.south)).eq_iff] at h
  obtain ⟨t, z, d, y⟩ := (a.regular.chart_eq
    (a.band (sea_bay hi.sea)) (a.band (sea_bay hj.sea))).mp h
  obtain ⟨_, ai, gi⟩ := a.half hi
  obtain ⟨_, aj, gj⟩ := a.half hj
  have r := same ai aj y
  refine ⟨by rw [gi, gj, r], e, i.u 1 - j.u 1, ?_, ?_⟩
  · rw [Park.Deck, Park.longitude, sub_mul, sub_div]; exact z
  apply (Function.LeftInverse.injective a.regular.unpocket_pocket)
  have t' : p.b.pocket i.u 0 = p.b.pocket j.u 0 := sub_eq_zero.mp t
  have d' : p.b.pocket i.u 2 = p.b.pocket j.u 2 := sub_eq_zero.mp d
  ext k
  fin_cases k
  · simpa [Ann.pocket] using t'
  · simp [Ann.pocket]
  · simpa [Ann.pocket] using d'
  · simpa [Ann.pocket] using r

theorem placement (hi : p.Near i) :
    ∃ q ∈ p.b.band, p.b.chart q = p.m.point i ∧
      ∃ j, |q 3 - p.b.center j| ≤ p.b.door / 4 := by
  have b := a.band (sea_bay hi.sea)
  unfold Stone.point
  cases i.south
  · exact ⟨_, b, rfl, _, a.beside hi⟩
  let q := T.Glide.flip (p.b.pocket i.u)
  have hq : q ∈ p.b.band := flip_band b
  have x : p.b.chart q = p.m.chart true i.u := by
    rw [Stone.chart, turn_rev]
    exact a.regular.chart_flip b
  let v : K4 := ![0, 0, 0, 2*K.pi]
  have b' : q + v ∈ p.b.band := by
    change p.b.Wide (q 2 + 0); rw [add_zero]; exact hq
  refine ⟨_, b', Eq.trans ((a.regular.chart_eq b' hq).mpr ?_) x, ?_⟩
  · rw [add_sub_cancel_left]
    exact ⟨rfl, turn_zero, rfl, full⟩
  have mir (g : Gate) : ∃ j, p.b.center j = 2*K.pi - p.b.center (centerIndex g) := by
    cases g
    · exact ⟨3, rfl⟩
    refine ⟨2, ?_⟩
    change K.pi + p.b.offL = _ - (K.pi - p.b.offL)
    ring
  obtain ⟨j, r⟩ := mir i.gate
  use j
  rw [r]
  change |-p.b.pocket i.u 3 + 2*K.pi - _| ≤ _
  rw [show ∀ a b c : K, -a + b - (b-c) = -(a-c) by intros; ring, abs_neg]
  exact a.beside hi

end Shoal

/-! ### Decks and slides -/

private theorem jac_shift [ArcTheory] {f g : K4 → K4} {x v : K4}
    (h : HolAt f (x + v)) (eqn : ∀ᶠ y in nhdsZ x, f (y + v) = g y) :
    T.Glide.jac f (x + v) = T.Glide.jac g x := by
  have e := jac_congr (F := f ∘ (fun y => y + v)) eqn
  have hv : HolAt (fun y => y + v) x := .add .id (.const _)
  rw [jac_comp (G := fun y => y+v) h hv] at e
  have := jac_affine v 1 x
  simp only [Matrix.one_mulVec, add_comm v] at this
  rw [this, mul_one] at e
  exact e

variable [Request] [Design] [Block]
variable {p : Park} {c : ℝ} {u : K4}

private theorem bay_add (hu : u ∈ bay p c) {v : K4} (d : v 2 = 0) :
    u + v ∈ bay p c := by
  obtain ⟨x, hx, h⟩ := hu
  exact ⟨x + v, by rw [Pi.add_apply, d, add_zero]; exact hx,
    show High c (_ - _) by rw [add_sub_add_right_eq_sub]; exact h⟩

namespace Shoal
variable [GenericTheory] (a : Shoal p c) (e : Bool)
include a

theorem shift (hu : u ∈ bay p c) {z} (hz : p.Deck z) :
    p.m.chart e (u + Pi.single 1 z) = p.m.chart e u := by
  have v := bay_add hu (v := Pi.single 1 z) (by simp)
  apply congrArg (turn e)
  apply (a.regular.chart_eq (a.band v) (a.band hu)).mpr
  rw [pocket_slide _ _ _ (by simp) (by simp), T.Glide.slide, add_sub_cancel_left]
  refine ⟨?_, ?_, rfl, turn_zero⟩
  · simp
  · simpa using! hz

variable [AxK.Theory]

private theorem slide_ax (hu : u ∈ bay p c) {v : K4} (d : v 2 = 0) (y : v 3 = 0) :
    p.m.chart e (u + v) =
      AxK.shiftT (Wing.sign e * (v 0 * p.b.pocketUnit * p.b.red))
        (AxK.rot (Wing.sign e * p.longitude (v 1)) (p.m.chart e u)) := by
  change turn e (p.b.chart (p.b.pocket _)) = _
  rw [pocket_slide _ _ _ d y, a.regular.chart_slide (a.band hu)]
  cases e
  · simp only [Wing.sign, one_mul]; rfl
  simp only [Wing.sign, neg_one_mul, Stone.chart, turn_rev, AxK.rev_shiftT, AxK.rev_rot]
  rfl

theorem slide (t z) (hu : u ∈ bay p c) :
    p.m.chart e (u + p.slideBy e t z) =
      AxK.shiftT t (AxK.rot z (p.m.chart e u)) := by
  have unit := a.regular.pocketUnit_pos.ne'
  have red := a.regular.red_pos.ne'
  have i : Wing.sign e * ((p.slideBy e t z) 0 * p.b.pocketUnit * p.b.red) = t := by
    cases e <;> simp [Park.slideBy, Wing.sign] <;> field_simp
  have j : Wing.sign e * p.longitude ((p.slideBy e t z) 1) = z := by
    cases e <;> simp [Park.slideBy, Wing.sign, Park.longitude] <;> field_simp
  rw [a.slide_ax e hu rfl rfl, i, j]

variable [ArcTheory]

theorem slide_jac (t z) (hu : u ∈ bay p c) :
    p.m.J e (u + p.slideBy e t z) = AxK.rotM z * p.m.J e u := by
  let f := fun x => t • AxK.dt + AxK.rotM z *ᵥ x
  have hf : HolAt f (p.m.chart e u) := .add (.const _) (.linear .id (AxK.rotM z).mulVecLin)
  have hj : T.Glide.jac f (p.m.chart e u) = AxK.rotM z := jac_affine ..
  calc
    _ = T.Glide.jac (f ∘ p.m.chart e) u := by
      apply jac_shift (a.chart_hol e (bay_add hu rfl))
      filter_upwards [bay_near hu] with v hv
      rw [a.slide e t z hv, AxK.shiftT_eq_add_smul, add_comm, ← AxK.rotM_mulVec]; rfl
    _ = _ := by rw [jac_comp hf (a.chart_hol e hu), hj]; rfl

private theorem shift_metric (hu : u ∈ bay p c) {z} (hz : p.Deck z) (g) :
    p.m.metric e g (u + Pi.single 1 z) = p.m.metric e g u := by
  have j : p.m.J e (u + Pi.single 1 z) = p.m.J e u :=
    jac_shift (a.chart_hol e (bay_add hu (by simp)))
      ((bay_near hu).mono fun _ h => a.shift e h hz)
  unfold Stone.metric
  rw [j, a.shift e hu hz]

theorem deck_jet (hu : p.Sea u) {z} (hz : p.Deck z)
    {i : Seat} {r : Ride p i} {b} (h : Current p b r.g) :
    r.jet (u + Pi.single 1 z) = r.jet u :=
  gauge_shift (a.metric_at i.south h (bay_add (sea_bay hu) (by simp)))
    ((bay_near (sea_bay hu)).mono fun _ hv => a.shift_metric _ hv hz _)

/-! ### Peg in the ambient frame -/

omit [AxK.Theory] [ArcTheory] in
theorem time (hu : u ∈ bay p c) :
    p.m.chart e u 0 = Wing.sign e * (p.b.pocketUnit * p.b.red) * u 0 := by
  have h := a.regular.time (a.band hu)
  have r : p.b.pocket u 0 = p.b.pocketUnit * p.b.red * u 0 := by
    simp only [Ann.pocket, Matrix.cons_val_zero]
    ring
  cases e
  · simpa only [Wing.sign, one_mul] using! h.trans r
  simpa only [Wing.sign, one_mul, neg_mul] using! congrArg Neg.neg (h.trans r)

private theorem energy (hu : u ∈ bay p c) :
    p.m.J e u *ᵥ Pi.single 0 1 =
      (Wing.sign e * (p.b.pocketUnit * p.b.red)) • AxK.dt := by
  refine (jac_mulVec (a.chart_hol e hu) (Pi.single 0 1)).trans ?_
  apply HasDifZ.difZ
  refine fun r => ⟨0, fun t _ ht => ?_⟩
  rw [a.slide_ax e hu (by simp) (by simp)]
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0), mul_zero,
    Park.longitude, zero_mul, zero_div, AxK.rot_zero,
    AxK.shiftT_eq_add_smul, add_sub_cancel_left, smul_smul]
  have s (d w z : K) : t⁻¹ * (d * (t*w*z)) = d*(w*z) := by field_simp
  rw [s, sub_self]
  exact Price.zero

private theorem axial (hu : u ∈ bay p c) :
    p.m.J e u *ᵥ Pi.single 1 1 =
      (Wing.sign e * (p.b.pocketUnit/3)) • AxK.axis (p.m.chart e u) := by
  have col : (T.Glide.jac p.b.pocketChart u).col 1 =
      (p.b.pocketUnit/3) • AxK.axis (p.b.pocketChart u) :=
    by funext i; exact a.regular.pocket_axis (u := u) (a.band hu) i
  have f (x : K4) : turn e (AxK.axis x) = Wing.sign (A := K) e • AxK.axis (turn e x) := by
    cases e
    · rw [Wing.sign, one_smul]; rfl
    rw [Wing.sign, neg_one_smul]
    ext i; fin_cases i <;> simp [turn, AxK.axis]
  rw [a.J_turn e hu, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, col,
    Matrix.mulVec_smul, turnM_mulVec, f, smul_smul, mul_comm]; rfl

theorem clock (hu : u ∈ bay p c) (v : K4) :
    (p.m.J e u *ᵥ v) 0 = Wing.sign e * (p.b.pocketUnit * p.b.red) * v 0 := by
  rw [a.J_turn e hu, ← Matrix.mulVec_mulVec, turnM_mulVec]
  have t (x : K4) : turn e x 0 = Wing.sign e * x 0 := by
    cases e <;> simp [turn, Wing.sign]
  rw [t, Matrix.mulVec, a.regular.pocket_time (u := u) (a.band hu), single_dotProduct,
    mul_assoc (Wing.sign e)]

/-- The ambient peg reads off the ratio of pocket momentum components. -/
theorem peg (hu : u ∈ bay p c) (g : Mat4 K) (v : K4) {m}
    (hm : m = (p.b.pocketUnit^2)⁻¹ • ((p.m.J e u)ᵀ *ᵥ (g *ᵥ v))) :
    Heng.peg (p.m.chart e u) g v = 3*p.b.red * (m 1 / m 0) := by
  have h (i) : m i = (p.b.pocketUnit^2)⁻¹ * ((p.m.J e u *ᵥ Pi.single i 1) ⬝ᵥ (g *ᵥ v)) := by
    rw [hm, Pi.smul_apply, smul_eq_mul, ← Matrix.vecMul_transpose (p.m.J e u),
      ← Matrix.dotProduct_mulVec, single_dotProduct, one_mul]
  have dot (x z : K4) : AxK.axis x ⬝ᵥ z = x 1 * z 2 - x 2 * z 1 := by
    simp [AxK.axis, dotProduct, Fin.sum_univ_four]; ring
  have d : Wing.sign (A := K) e ≠ 0 := by cases e <;> simp [Wing.sign]
  have red := a.regular.red_pos.ne'
  have unit := a.regular.pocketUnit_pos.ne'
  simp only [Heng.peg, h, a.axial e hu, a.energy e hu, smul_dotProduct, dot,
    AxK.dt_dotProduct, smul_eq_mul]
  field_simp

end Shoal

/-! ### Coastline -/

/-- In addition to `Shoal` data we have shallow kinematics,
giving lift with control of the change in coordinates. -/
structure Anchor (p : Park) (c : ℝ) : Prop extends Shoal p c where
  k : p.b.Kinematics p.d

namespace Anchor
variable [GenericTheory] (a : Anchor p c) (e : Bool)
include a

theorem abs_time (hu : u ∈ bay p c) :
    |p.m.chart e u 0| = |u 0| * (p.b.pocketUnit * p.b.red) := by
  have sign : |Wing.sign e| = (1 : K) := by cases e <;> simp [Wing.sign]
  rw [a.time e hu, abs_mul, abs_mul, sign, one_mul,
    abs_of_pos (mul_pos a.regular.pocketUnit_pos a.regular.red_pos), mul_comm]

variable [AxK.Theory]

theorem space (hu : u ∈ bay p c) :
    size (Fin.tail (p.m.chart e u)) ≤ 5 := by
  obtain ⟨r, z⟩ := a.regular.locus (a.tube e hu)
  have s := AxK.cylrad_sq (p.m.chart e u)
  apply size_vector_le_iff.mpr
  intro i
  fin_cases i
  · change |p.m.chart e u 1| ≤ _
    ksolve [r, s]
  · change |p.m.chart e u 2| ≤ _
    ksolve [r, s]
  · exact z.le.trans (by norm_num)

theorem lip {v} (hu : p.Sea u) (hv : p.Sea v) :
    size (p.m.chart e u - p.m.chart e v) ≤ p.M 602 * size (u-v) := by
  rw [Stone.chart, Stone.chart, ← turn_sub, turn_size]
  apply (a.k.chart_lip (p := u) (q := v) (a.band (sea_bay hu))
    (a.band (sea_bay hv))).trans
  kv p []

theorem onto (hu : p.Sea u) {x} (h : size (x - p.m.chart e u) ≤ p.ε 602) :
    ∃ v, p.m.chart e v = x ∧ size (v-u) ≤ p.M 602 * size (x - p.m.chart e u) := by
  have d : size (turn e x - p.b.pocketChart u) = size (x - p.m.chart e u) := by
    rw [← turn_size e, turn_sub, turn_twice]; rfl
  obtain ⟨v, _, hv, b⟩ := a.k.lift (hu.trans (by ks p [])) (d.trans_le h)
  refine ⟨v, ?_, b.trans ?_⟩
  · change turn e (p.b.pocketChart _) = _
    rw [hv, turn_twice]
  · rw [d]; kv p []

variable [ArcTheory]

omit [AxK.Theory] in
theorem level_hol (hu : u ∈ bay p c) :
    HolAt p.b.level (p.m.chart e u) :=
  (a.level_shade (a.tube e hu)).hol.at_disc mem_disc_self

theorem level_rate (hu : u ∈ bay p c) (v : K4) :
    difZ p.b.level (p.m.chart e u) (difZ (p.m.chart e) u v) = v 2 := by
  have h : (fun z => p.b.level (p.m.chart e z)) =ᶠ[nhdsZ u] fun z => z 2 :=
    (bay_near hu).mono fun _ hv => a.level e hv
  rw [← (a.level_hol e hu).difZ_comp (a.chart_hol e hu), difZ_congr h]
  exact ((HasDifZ.id (x := u) (v := v)).apply 2).difZ

theorem det (hu : u ∈ bay p c) : (p.m.J e u).det ≠ 0 := by
  rw [a.J_turn e hu, Matrix.det_mul]
  refine mul_ne_zero ?_ (a.k.jac_inv (p := u) (a.band hu))
  cases e <;> simp [turnM, AxK.det_revM]

theorem size_J (hu : u ∈ bay p c) : size (p.m.J e u) ≤ p.M 601.1 := by
  rw [a.J_turn e hu]
  kv p [turnM_size e, a.k.jac_size (p := u) (a.band hu)]

theorem size_inv (hu : u ∈ bay p c) : size (p.m.J e u)⁻¹ ≤ p.M 601.1 := by
  have t : (turnM e)⁻¹ = turnM e := by
    apply Matrix.inv_eq_left_inv
    cases e <;> simp [turnM, AxK.revM_mul_self]
  rw [a.J_turn e hu, Matrix.mul_inv_rev, t]
  kv p [turnM_size e, a.k.jac_inv_size (p := u) (a.band hu)]

theorem J_lip {v} (hu : u ∈ bay p c) (hv : v ∈ bay p c) :
    size (p.m.J e u - p.m.J e v) ≤ p.M 602 * size (u-v) := by
  rw [a.J_turn e hu, a.J_turn e hv, ← mul_sub]
  kv p [turnM_size e, a.k.jac_lip (p := u) (q := v) (a.band hu) (a.band hv)]

theorem coast : p.Coastline where
  unit := ⟨by ks p [a.unit], by ks p [a.unit]⟩
  red := a.red
  sea e _ hu :=
    let h := sea_bay (c := c) hu
    { band := a.band h
      tube := a.tube e h
      time := a.abs_time e h
      space := a.space e h
      level := a.level e h
      hol := a.chart_hol e h
      hol_level := a.level_hol e h
      level_rate := a.level_rate e h
      unit := a.det e h
      J := (a.size_J e h).trans (by ks p [])
      inv := (a.size_inv e h).trans (by ks p []) }
  lip e _ _ hu hv := a.lip e hu hv
  d_lip e _ _ hu hv := a.J_lip e (sea_bay hu) (sea_bay hv)
  onto e _ hu _ h := a.onto e hu (h.trans (by ks p []))
  shift e _ hu _ hz := a.shift e (sea_bay hu) hz
  only := a.only

end Anchor

/-! ### Branches at launch -/

/-- Launches well within the sea. -/
@[expose] def Shallow (p : Park) (u : K4) := |u 2| ≤ p.ε 609

theorem Shallow.sea (h : Shallow p u) : p.Sea u := h.trans (by ks p [])

variable {l : Launch K}

theorem crop (hl : p.Label l) : p.m.crop pen 115 120 l = l := by
  unfold Park.Label at hl
  have h : |l 2 / p.L^2| ≤ 110 := by ks p [hl]
  have r {z} (hz : |z| ≤ 110) : pen.rise 120 115 z = 1 :=
    K.smoothTransition.one_of_one_le (by ksolve [hz])
  unfold Stone.crop Kit.band
  rw [show p.m.L = p.L from rfl, r h, r ((abs_neg _).trans_le h),
    one_mul, one_mul, Function.update_eq_self]

theorem shallow (p : Park) (i : Seat) (l : Launch K) :
    Shallow p (p.m.embed pen i l) := by
  change |p.m.crop pen 115 120 l 2| ≤ _
  rw [Stone.crop, Function.update_self]
  change |pen.band _ _ (l 2 / p.L^2) * _| ≤ _
  by_cases h : pen.band 115 120 (l 2 / p.L^2) = 0
  · rw [h]; ks p []
  have b := band_support (by norm_num) h
  have g (z : K) : 0 ≤ pen.rise 120 115 z ∧ pen.rise 120 115 z ≤ 1 :=
    ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩
  unfold Kit.band
  ks p [b, g (l 2 / p.L^2), g (-(l 2 / p.L^2))]

/-- At the lift determined by the branch selected by `u`. -/
structure Moored (p : Park) (e : Bool) (u x : K4) : Prop where
  branch :
    let q := p.b.pocket u
    ((q 1, q 3), turn e x) ∈ p.b.branches
  sea : p.Sea (p.m.back e u x)
  chart : p.m.chart e (p.m.back e u x) = x
  diff : size (p.m.back e u x - u) ≤ p.M 602 * size (x - p.m.chart e u)

namespace Anchor
variable [GenericTheory] [AxK.Theory] (a : Anchor p c) (e : Bool) {x : K4}
include a

theorem moored (hu : Shallow p u) (h : size (x - p.m.chart e u) ≤ p.ε 603.1) :
    Moored p e u x := by
  obtain ⟨v, rfl, d⟩ := a.onto e hu.sea (h.trans (by ks p []))
  have s : p.Sea v := by
    have k : |v 2 - u 2| ≤ size (v-u) := abs_apply_le_size (v-u) 2
    unfold Park.Sea; unfold Shallow at hu
    kv p [k, hu, d, h]
  have b := a.band (sea_bay s)
  have f (i) : |p.b.pocket v i - p.b.pocket u i| < 2 := by
    apply (abs_apply_le_size (p.b.pocket v - p.b.pocket u) i).trans_lt
    kv p [a.toShoal.pocket_lip v u, d, h]
  have q : turn e (p.m.chart e v) = p.b.chart (p.b.pocket v) := turn_twice _ _
  have g : p.m.back e u (p.m.chart e v) = v := by
    change p.b.unpocket (p.b.unchart (p.b.pocket u 1, p.b.pocket u 3) _) = _
    rw [q, a.regular.unchart_chart (c := (p.b.pocket u 1, p.b.pocket u 3))
      b (f 1) (f 3), a.regular.unpocket_pocket]
  constructor
  · exact ⟨_, b, f 1, f 3, q.symm⟩
  · rwa [g]
  · rw [g]
  · rwa [g]

theorem back (hu : Shallow p u) : p.m.back e u (p.m.chart e u) = u := by
  have h := (a.moored e hu (x := p.m.chart e u)
    (by rw [sub_self]; kv p [])).diff
  rw [sub_self] at h
  apply sub_eq_zero.mp
  rw [← size_eq_zero]
  ksize [h]

variable [ArcTheory]

omit [GenericTheory] in
theorem hol_back (h : Moored p e u x) :
    HolAt (Function.uncurry (p.m.back e)) (u, x) := by
  have ht : HolAt (fun z : K4 × K4 => turn e z.2) (u, x) :=
    (show HolAt (turn e) _ from ⟨0, (turn_hol e).mono (Set.subset_univ _)⟩).comp HolAt.id.snd
  have hp : HolAt (fun z : K4 × K4 => p.b.pocket z.1) (u, x) :=
    (pocket_at ..).comp HolAt.id.fst
  have f := (a.regular.unchart_reg.hol _ h.branch).at_disc mem_disc_self
  have g := HolAt.comp (g := Function.uncurry p.b.unchart) (hf :=
    ((hp.apply 1).pair (hp.apply 3)).pair ht)
  exact (unpocket_at ..).comp (g f)

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

theorem charts {b} (hb : 2*c ≤ b) : p.m.Charts b where
  hol e i l := ((a.chart_shade e (sea_bay (shallow p i l).sea)).mono hb).hol
  band i l _ h :=
    a.band (bay_disc (sea_bay (shallow p i l).sea) <|
      disc_anti (show c ≤ b by linarith [a.nonneg]) h)
  pilot e i l := a.tube e (sea_bay (shallow p i l).sea)
  close i := (a.calibrated.mild i).toClose

end Anchor

/-! ### Short trips

A constant comparison through all runs, starting at a launch. This is
not the precision used in mapping out the caps: for that we switch to
pocket coordinates and compare the courses with one another. The point
is (i) establishing the geodesic tube and pricing all the scales for
readiness; (ii) locating the course along with its momentum roughly,
so one knows the comparison will work there.
-/

open Ultra
variable {i : Seat}

/-- Bounds in the ambient metric, needed irrespective of units. -/
structure Hull (g : Mat4 K) : Prop where
  det : g.det ≠ 0
  val : size g ≤ 100
  inv : size g⁻¹ ≤ 100

/-- Everything to embark on runs for a fixed ride.
The fee `b` includes both static costs (for charts, scales and
the baseline metric) and costs from the current year. -/
structure Boat (c b : ℝ) (r : Ride p i) : Prop extends Anchor p c where
  fee : 1000*c ≤ b
  current : Current p b r.g
  train : r.Trained
  link : ∃ M, p.m.Link M
  small : ∃ C, Stability 100 C ∧ K.real C ≤ p.M 607
  hull {u : K4} : p.Sea u → Hull (r.g (p.m.chart i.south u))

/-- Units for testing the short geodesic tube. -/
@[expose] def units (p : Park) : Scale :=
  ⟨p.ε 604, p.M 603⟩

/-- Launch phase point in ambient coordinates. -/
@[expose] def bow (r : Ride p i) (l : Launch K) : Phase K :=
  (p.m.chart i.south (r.f.begin l), (r.f.socket l).root)

private theorem duration {t} (ht : p.Time t) :
    |(units p).time t| ≤ p.ε 609 := by
  unfold Park.Time at ht
  change |p.M 603 / p.ε 604 * t| ≤ _
  kv p [ht]

variable [GenericTheory] [ArcTheory]

private theorem hull_bounds {g : Background K} {x : K4} (h : Hull (g x))
    (d : Bound g x (p.M 600.1)) : Geod.Bounds (units p) 100 1 g x where
  det_ne := h.det
  val := h.val
  inv := h.inv
  grad := size_pi_le_iff.mpr fun i => by
    change size (p.ε 604 • difZ g x (Pi.single i 1)) ≤ _
    kv p [d.first (Pi.single i 1)]
  hess := by
    apply size_pi_le_iff.mpr
    intro i
    apply size_pi_le_iff.mpr
    intro j
    have eq (v) : difZ (gradG (units p) g) x v =
        fun k => p.ε 604 • second g x v (Pi.single k 1) :=
      HasDifZ.difZ (hasDifZ_pi_iff.mpr fun k =>
        ((d.hol.holAt_difZ_const (Pi.single k 1)).hasDifZ v).const_smul _)
    rw [hessG, eq, Pi.smul_apply]
    change size (p.ε 604 • _) ≤ _
    kv p [d.next (Pi.single i 1) (Pi.single j 1)]

namespace Boat
variable [AxK.Theory] {b : ℝ} {r : Ride p i}
variable (h : Boat c b r) {t : K} {x : K4}

omit [GenericTheory] [ArcTheory] [AxK.Theory] in
theorem shallow_begin (r : Ride p i) (l) : Shallow p (r.f.begin l) := shallow p i l

include h

private theorem ready (hl : p.Label l) : r.f.Ready l :=
  let s := shallow_begin r l
  let q := sea_bay (c := c) s.sea
  { chart := h.chart_hol _ q
    J := isUnit_iff_ne_zero.mpr (h.det i.south q)
    metric := isUnit_iff_ne_zero.mpr (h.hull s.sea).det
    unit := h.regular.pocketUnit_pos.ne'
    crop := hl.near.mono (fun _ => crop)
    back := h.back _ s }

omit [ArcTheory] in
private theorem near (d : size (x - (bow r l).1) ≤ p.ε 603.1) :
    Moored p i.south (r.f.begin l) x :=
  h.moored i.south (shallow_begin r l) d

private theorem bounds (d : size (x - (bow r l).1) ≤ p.ε 603.1) :
    Geod.Bounds (units p) 100 1 r.g x := by
  have m := h.near d
  rw [← m.chart]
  exact hull_bounds (h.hull m.sea) (h.cart_bound _ h.current m.sea)

omit [ArcTheory] in
private theorem halo (d : size (x - (bow r l).1) ≤ p.ε 604) :
    disc b x ⊆ p.b.tube := by
  intro y hy
  have e := Shoal.small h.toAnchor.toShoal
    (disc_anti (show c ≤ b by linarith [h.fee, h.nonneg]) hy)
  have m := h.near (show size (y - (bow r l).1) ≤ p.ε 603.1 by
    rw [← sub_add_sub_cancel y x]
    kv p [d, e])
  rw [← m.chart]
  exact h.tube _ (sea_bay m.sea)

omit [ArcTheory] in
private theorem breathes (l) :
    Breathes r.g (Geod.tube (units p) 1 (fun _ => bow r l)) := by
  have sub (x) (hx : x ∈ Geod.tube (units p) 1 (fun _ => bow r l)) :
      disc b x ⊆ p.b.tube := by
    obtain ⟨_, _, e⟩ := hx
    rw [one_mul] at e
    exact h.halo e
  refine ⟨b, h.current.lifts.mono ?_, fun x hx =>
    h.current.hol x (sub x hx mem_disc_self)⟩
  rintro _ ⟨_, hx, d⟩
  exact sub _ hx d

variable [D.Geo.MeridianTheory]

theorem launches (hl : p.Label l) : r.Launches l :=
  h.train.launches hl (h.ready hl)

theorem ballast (hl : p.Label l) : size (bow r l).2 ≤ p.M 602 := by
  change size (r.f.socket l).root ≤ _
  rw [(h.ready hl).fits.root]
  have j : size (r.f.J (r.f.begin l))⁻¹ ≤ p.M 601.1 :=
    h.size_inv i.south (sea_bay (shallow_begin r l).sea)
  have u : p.ε 600 ≤ r.f.m.b.pocketUnit ∧ r.f.m.b.pocketUnit ≤ p.M 600 := h.unit
  kv p [j, u, (h.launches hl).tuned.key_size]

private theorem tank (hl : p.Label l) (ht : p.Time t) :
    Tank (units p) 100 1 (fun _ => 1) r.g (fun _ => bow r l) t where
  pos_x := p.pos 604
  pos_p := inv_pos.mpr (p.pos 603)
  one_le := by norm_num
  pos_r := by norm_num
  le_one := le_rfl
  major _ := le_rfl
  lifts_major := .const _
  budget := by norm_num [integralZ_const_boxZ, Cart.content_k]
  lifts := .const _
  time := (duration ht).trans (by ks p [])
  momentum _ := (h.ballast hl).trans (by change _ ≤ _ * p.M 603; ks p [])
  breathes := h.breathes l
  bounds _ d := h.bounds (d.trans (by change 1 * p.ε 604 ≤ _; ks p []))

omit h [ArcTheory] [AxK.Theory] [D.Geo.MeridianTheory] in
private theorem peer (ht : p.Time t) (z : Phase K) (g : Background K) :
    Peer (units p) g (fun _ => z) z t g 0 (p.ε 609) where
  solves :=
    ⟨.const _, .const _, by intros; simp⟩
  dt := by simpa [Scale.time] using duration ht
  init := by
    simpa [Scale.un, ← Prod.zero_eq_mk, size_zero] using (p.pos 609).le
  metric _ _ := by rw [sub_self, size_zero]; exact (p.pos _).le
  grad _ _ := by rw [sub_self, size_zero]; exact (p.pos _).le

private theorem success (hl : p.Label l) (ht : p.Time t) :
    Success (units p) r.g (fun _ => bow r l) (bow r l) t (p.ε 608) := by
  obtain ⟨C, k, s⟩ := h.small
  have tank' := h.tank hl ht
  rw [← map_ofNat K.real] at tank'
  have f := k.peer tank' (peer ht _ _) (by ks p [s])
  exact ⟨f.reach, fun s' d => (f.close s' d).trans (by ks p [s])⟩

private theorem close (hl : p.Label l) (ht : p.Time t)
    {s} (hs : s ∈ Set.Icc (0 : K) 1) :
    size (track r.g (bow r l) t s - bow r l) ≤ p.ε 607 := by
  have d := (h.success hl ht).close s hs
  generalize track r.g (bow r l) t s - bow r l = z at *
  change size ((p.ε 604)⁻¹ • z.1, (p.M 603)⁻¹ • z.2) ≤ _ at d
  rw [size_prod, max_le_iff, size_smul, size_smul] at d
  apply size_prod_le
  · kv p [d.1]
  · kv p [d.2]

theorem drift {a} (ha : p.Box a) :
    size (r.f.train.ride a - bow r a.1) ≤ p.ε 607 := by
  have d := h.close ha.label ha.time (Set.right_mem_Icc.mpr (by norm_num))
  rw [track_one] at d
  exact d

theorem halo_track (hl : p.Label l) (ht : p.Time t)
    {s} (hs : s ∈ Set.Icc (0 : K) 1) :
    disc b (track r.g (bow r l) t s).1 ⊆ p.b.tube :=
  h.halo (((size_fst_le _).trans (h.close hl ht hs)).trans (by ks p []))

theorem halo_run {a} (ha : p.Box a) :
    disc b (r.f.Z a) ⊆ p.b.tube :=
  h.halo (((size_fst_le _).trans (h.drift ha)).trans (by ks p []))

section
omit [D.Geo.MeridianTheory] [ArcTheory] [AxK.Theory]

omit [GenericTheory] in
theorem pay : c ≤ b := by linarith [h.fee, h.nonneg]

private theorem pays {e} (he : c ≤ e) : (units p).Pays e where
  price_x := (h.price (by change size (p.ε 604) ≤ _; kv p [])).mono (by linarith)
  price_p := (h.price (by change size (p.M 603) ≤ _; kv p [])).mono (by linarith)
  low_x := (h.low (by change _ ≤ p.ε 604; ks p [])).mono he
  low_p := (h.low (by change _ ≤ p.M 603; ks p [])).mono he

end

theorem run_safe [StabilityAPI] (hl : p.Label l) (ht : p.Time t) {e} (he : b ≤ e) :
    Safe e (units p) r.g (bow r l) t where
  nonneg := h.current.nonneg.trans he
  pays := h.pays (h.pay.trans he)
  reach := (h.success hl ht).reach
  tank := by
    refine ⟨100+1, 1/2, fun _ => 1, ?_, ?_, ?_⟩
    · rw [map_add, map_ofNat, map_one]
      exact (h.tank hl ht).recenter (h.success hl ht) (by ks p [])
    · intro s _
      rw [map_add, map_ofNat, map_one]
      norm_num [integralZ_const_boxZ, Cart.content_k]
    · exact (h.low (by change _ ≤ 1/2 * p.ε 604; ks p [])).mono (h.pay.trans he)
  hol _ hs := (h.current.hol _ (h.halo_track hl ht hs mem_disc_self)).mono (disc_anti he)

variable {a : Coord K}

theorem returned (ha : p.Box a) :
    Moored p i.south (r.f.begin a.1) (r.f.Z a) :=
  h.near (((size_fst_le _).trans (h.drift ha)).trans (by ks p []))

theorem sea (ha : p.Box a) : p.Sea (r.f.pos a) :=
  (h.returned ha).sea

theorem map (ha : p.Box a) : p.m.chart i.south (r.f.pos a) = r.f.Z a :=
  (h.returned ha).chart

omit h [ArcTheory] [AxK.Theory] [D.Geo.MeridianTheory] in
private theorem cot_diff (p : Park) {j k : Mat4 K} {x y : K4} {w : K}
    (jp : size j ≤ p.M 601.1) (jd : size (j-k) ≤ p.ε 605)
    (weight : |w| ≤ p.M 601) (s : size (x-y) ≤ p.ε 607)
    (b : size y ≤ p.M 602) :
    size (w • (jᵀ *ᵥ x) - w • (kᵀ *ᵥ y)) ≤ p.ε 604 := by
  kv p [jp, jd, weight, s, b]

private theorem mom_close (ha : p.Box a) :
    size (r.f.mom a - r.f.mom (a.1, 0)) ≤ p.ε 604 := by
  have su := sea_bay (c := c) (h.sea ha)
  have q : size (r.f.Z a - (bow r a.1).1) ≤ p.ε 607 :=
    (size_fst_le (r.f.train.ride a - bow r a.1)).trans (h.drift ha)
  have d : size (r.f.pos a - r.f.begin a.1) ≤ p.ε 606 :=
    (h.returned ha).diff.trans (by
      change p.M 602 * size (r.f.Z a - (bow r a.1).1) ≤ _
      kv p [q])
  have jp : size (r.f.J (r.f.pos a)) ≤ p.M 601.1 := h.size_J i.south su
  have jd : size (r.f.J (r.f.pos a) - r.f.J (r.f.begin a.1)) ≤ p.ε 605 :=
    (h.J_lip i.south su (sea_bay (shallow_begin r a.1).sea)).trans (by kv p [d])
  have ride : r.f.train.ride (a.1, 0) = bow r a.1 := r.f.ride_zero _
  have s : size ((r.f.train.ride a).2 - (bow r a.1).2) ≤ p.ε 607 :=
    (size_snd_le (r.f.train.ride a - bow r a.1)).trans (h.drift ha)
  have weight : |r.f.weight| ≤ p.M 601 := by
    change |(p.b.pocketUnit^2)⁻¹| ≤ _
    ks p [h.unit]
  rw [Flight.mom, Flight.mom, ride, (h.ready ha.label).pos]
  exact cot_diff p jp jd weight s (h.ballast ha.label)

private theorem light (ha : p.Box a) :
    size (r.f.mom a) ≤ 3 := by
  have z : size (r.f.mom (a.1, 0)) ≤ 2 :=
    (size_le_size_sub_add _ r.h).trans (by
      kv p [(h.launches ha.label).mom, h.train.setup.target.val])
  exact (size_le_size_sub_add _ (r.f.mom (a.1, 0))).trans (by kv p [z, h.mom_close ha])

/-! ### Readiness -/

theorem start {e} (he : 2*c ≤ e) : p.m.Start e i r.t := by
  have hc : c ≤ e := by linarith [h.nonneg]
  have unit : Price (-e) p.m.b.pocketUnit :=
    (h.price (by change size p.b.pocketUnit ≤ _; kv p [h.unit])).mono (neg_le_neg hc)
  exact
    { nonneg := h.nonneg.trans hc
      L := Price.one.of_le (p.L_pos).le (by change p.L ≤ _; ks p [])
      L_low := (h.low (by change _ ≤ p.L; ks p [])).mono hc
      unit := unit
      H := (h.price (by change size p.H ≤ _; kv p [])).mono (neg_le_neg hc)
      aim := by
        apply price_size.mp
        exact (Price.ofNat 2).of_le (size_nonneg _) (h.train.setup.target.val.trans (by norm_num))
      chart l := (h.chart_shade _ (sea_bay (shallow p i l).sea)).mono he }

omit [D.Geo.MeridianTheory] in
private theorem margin (l : Launch K) :
    Low b (r.f.J (r.f.begin l)).det := by
  have s := sea_bay (c := c) (shallow_begin r l).sea
  have z := (h.price ((h.size_inv i.south s).trans (by ks p []))).detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at z
  have e := z.inv (inv_ne_zero (h.det i.south s))
  rw [inv_inv] at e
  exact e.mono (by simp; linarith [h.fee, h.nonneg])

variable [ElemTheory]

theorem probe {X : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] {x : X}
    {j : X → Launch K} (s : Shade 0 x j) (d : p.Label (j x)) :
    FairZ b x (fun y => r.f.train.probe (r.f.train.q (j x)) (j y)) := by
  have hx : Price 0 (j x 2) := by
    unfold Park.Label at d
    exact Price.one.of_abs_le (by ks p [d])
  exact ((h.start le_rfl).probe s r.g hx).mono (by linarith [h.fee, h.nonneg])

variable [StabilityAPI]

theorem launch (ha : p.Box a) {e} (he : b ≤ e) :
    r.f.train.Ready e (units p) a where
  wide := (h.probe (.id _) ha.label).mono he
  margin := (h.launches ha.label).margin (h.current.nonneg.trans he) ((h.margin _).mono he)
  safe := h.run_safe ha.label ha.time he
  symm _ hs x d := h.current.symm x
    (h.halo_track ha.label ha.time hs (disc_anti he d))

variable [ShootAPI]

private theorem afloat (ha : p.Box a) : r.f.Afloat a := by
  have s := sea_bay (c := c) (h.sea ha)
  have k := h.launch ha le_rfl
  refine {
    chart := h.map ha
    hol_pos := ?_
    map := h.chart_hol _ s
    det := h.det _ s
    weight := inv_ne_zero (pow_ne_zero _ h.regular.pocketUnit_pos.ne')
    regular := by rw [← h.map ha]; exact (h.hull (h.sea ha)).det
    hol_g := (h.current.hol _ (h.halo_run ha mem_disc_self)).at_disc mem_disc_self
    ready := ⟨_, _, k⟩ }
  have embed : HolAt (fun y : Coord K => r.f.begin y.1) a :=
    ((h.start le_rfl).embed (Shade.id a).fst i).hol.at_disc mem_disc_self
  have t : HolAt r.f.train.ride a := by
    simpa only [Guide.report, sub_add_cancel] using
      k.ride_fair.holAt.fst.add (HolAt.const (r.f.train.Z a, 0))
  have n := HolAt.comp (g := Function.uncurry (p.m.back i.south)) (hf := embed.pair t.fst)
  exact n (h.hol_back _ (h.returned ha))

/-! ### Lifts for the cruise estimates -/

variable [TransferTheory] [FilterTheory] [IntegrationTheory]

private theorem raw_lifts :
    LiftsOn r.f.train.ride {a | p.Box a} ∧ LiftsOn r.f.pos {a | p.Box a} := by
  obtain ⟨m, k⟩ := h.link
  obtain ⟨g, s⟩ := h.current.lifts
  let τ : Hy ℝ := stepR (b+1)
  let layer : Layer K := ⟨r.t, r.g, 0⟩
  let data : Hy (Layer ℝ) := ⟨rep r.t, g, rep (0 : K)⟩
  let pane : Hy (Pane ℝ) := data.pane m (colors τ) i
  have copy : Pane.Copy b τ (layer.pane p.m paint i) pane := by
    refine Pane.copy (E := data) k ⟨.rep _, s, .rep _⟩ (h.charts ?_) ?_ i
    · linarith [h.fee, h.nonneg]
    · exact ⟨b+1, _, .mon _, .mon _, by linarith [h.current.nonneg], by linarith⟩
  have rr : ModelsOn r.f.train.ride (Geod.Raw.ride τ pane.guide) {a | p.Box a} := by
    intro a ha
    exact fun _ d => copy.ride ⟨⟨_, h.launch ha le_rfl⟩,
      fun _ s => h.halo_track ha.label ha.time s⟩ d
  refine ⟨⟨_, rr⟩, (show LiftsOn _ _ from ⟨fun x => m.back i.south
    (m.embed (raw τ) i x.1) (Geod.Raw.ride τ pane.guide x).1, ?_⟩)⟩
  intro a ha _ d
  exact k.back _ (k.embed τ i trivial d.fst) (rr ha d).fst (h.returned ha).branch

variable [ConformalAPI]

/-- Cruises in the pocket chart. -/
theorem sails : r.Sails := by
  let U := {a | p.Box a}
  obtain ⟨ride, pos⟩ := h.raw_lifts
  have f : Set.MapsTo r.f.pos U (bay p c) := fun _ ha => sea_bay (h.sea ha)
  have jac := (h.J_lifts i.south).comp pos f
  have jt : LiftsOn (fun a => (r.f.J (r.f.pos a))ᵀ) U :=
    jac.linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap
  have mom : LiftsOn r.f.mom U := by
    have n := (LiftsOn.const r.f.weight).smul (jt.mulVec ride.snd)
    exact n
  have cruise {a} (ha : p.Box a) := Flight.cruising (ha.near.mono fun _ => h.afloat)
  refine {
    toTrained := h.train
    launch := fun hl => h.launches hl
    cruises hl ht := cruise ⟨hl, ht⟩
    sea hl ht := h.sea ⟨hl, ht⟩
    small hl ht := h.light ⟨hl, ht⟩
    lift_phase := pos.pair mom
    lift_vel := ?_ }
  have metric : LiftsOn (fun a => r.f.metric (r.f.pos a)) U :=
    (h.metric_lifts i.south h.current.lifts).comp pos f
  have inv : LiftsOn (fun a => (r.f.metric (r.f.pos a))⁻¹) U := by
    obtain ⟨g, read⟩ := metric
    exact ⟨fun a => (g a)⁻¹, fun _ ha _ d => (read ha d).inv_mat (cruise ha).det_metric⟩
  exact (inv.mulVec mom).neg

/-! ### Heading and the ambient peg -/

theorem heading (ha : p.Box a) :
    r.f.train.heading a = p.m.J i.south (r.f.pos a) *ᵥ r.f.vel a := by
  have l : r.f.Cruising a := h.sails.cruises ha.label ha.time
  rw [← l.speed]
  exact (l.dchart _).symm

theorem heading_size (ha : p.Box a) : size (r.f.train.heading a) ≤ p.M 602 := by
  rw [h.heading ha]
  have v : size (r.f.vel a) ≤ 1.02 := h.sails.vel_bound ha.label ha.time
  kv p [v, h.size_J i.south (sea_bay (h.sea ha))]

theorem clock_pos (ha : p.Box a) :
    p.ε 603 ≤ Wing.sign i.south * r.f.train.heading a 0 := by
  have v : |r.v 0 - 1| ≤ 0.01 :=
    (abs_apply_le_size (r.v - D.Geo.Meridian.stdRay false) 0).trans h.train.setup.target.ray
  have t : |r.f.vel a 0 - r.v 0| ≤ p.ε 609 :=
    (abs_apply_le_size (r.f.vel a - r.v) 0).trans (h.sails.vel_close ha.label ha.time)
  have s : Wing.sign (A := K) i.south * Wing.sign i.south = 1 := by
    cases i.south <;> simp [Wing.sign]
  rw [h.heading ha, h.clock _ (sea_bay (h.sea ha)), ← mul_assoc, ← mul_assoc, s]
  ks p [v, t, h.unit, h.red]

theorem clock_abs (ha : p.Box a) : p.ε 603 ≤ |r.f.train.heading a 0| :=
  (h.clock_pos ha).trans (by
    cases i.south
    · simpa [Wing.sign] using le_abs_self _
    · simpa [Wing.sign] using neg_le_abs _)

/-- Bearing when measured against a frame. -/
theorem bearing {s} (ha : p.Box a)
    (f : Heng.Frame s (r.f.Z a) (r.g (r.f.Z a))) :
    Heng.Ray (r.g (r.f.Z a)) (r.f.train.heading a) ∧
    Heng.peg (r.f.Z a) (r.g (r.f.Z a)) (r.f.train.heading a) =
      3 * p.b.red * r.ratio a ∧
    0 < Wing.sign i.south * r.f.train.heading a 0 := by
  have l := h.launch ha le_rfl
  have n := h.afloat ha
  have v : r.f.train.heading a = Geod.vel r.g (r.f.train.ride a) :=
    (n.hol_ride.difZ_fst (0, 1)).trans (congrArg Prod.fst l.ride_time)
  refine ⟨⟨abs_pos.mp ((p.pos 603).trans_le (h.clock_abs ha)), ?_⟩, ?_,
    (p.pos 603).trans_le (h.clock_pos ha)⟩
  · rw [v]
    exact Heng.Frame.null_vel (z := r.f.train.ride a) (G := r.g) f
      (l.fire_laws _ mem_disc_self).null
  have lower : r.g (r.f.Z a) *ᵥ r.f.train.heading a = -(r.f.train.ride a).2 := by
    have d : IsUnit (r.g (r.f.Z a)).det := isUnit_iff_ne_zero.mpr n.regular
    rw [v, Geod.vel, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    change -((r.g (r.f.Z a) * (r.g (r.f.Z a))⁻¹) *ᵥ _) = _
    rw [Matrix.mul_nonsing_inv _ d, Matrix.one_mulVec]
  have q := h.peg i.south (sea_bay (h.sea ha)) (r.g (r.f.Z a)) (r.f.train.heading a)
    (m := -r.f.mom a) (by rw [lower, Matrix.mulVec_neg, smul_neg]; rfl)
  rwa [h.map ha, Pi.neg_apply, Pi.neg_apply, neg_div_neg_eq] at q

/-- The boat passes all the ordinary tests for shooting. -/
theorem safe : r.Safe b where
  toSails := h.sails
  start d := h.start (by linarith [h.fee, h.nonneg])
  ready ha _ d := ⟨_, h.launch ha d⟩
  tube ha := h.halo_run ha
  speed ha := ⟨h.clock_abs ha, h.heading_size ha⟩
  branch ha := by
    rw [← (h.launches ha.label).begin]
    exact (h.returned ha).branch

end Boat

end
end

noncomputable section

/-! ## Passages

Obtaining the entire environment for runs and passages of years. First
a few helpers accounting for the widths and prices; then we apply the
echo geometry to set the anchor, and use control on nominations to get
the boats.
-/

open ZoomCalc ZoomCalc.Cart ZoomCalc.BigZ T.Glide Geod Silo
open scoped Matrix Short ZoomCalc.Fast.Table ZoomCalc.Fast

variable [Request] [Design] [Forecast] [Block]

section
variable [Zoom] [Desk] [Calendar]

abbrev uplift (q : ℚ) : ℝ := Calendar.dw * s q

theorem echo_fee : Calendar.dw * annWidth .main ≤ uplift 612 := by
  simp only [uplift, annWidth]
  eprice [Calendar.dw_nonneg]

theorem uplift_jump : 1000 * uplift 612 ≤ uplift 650 := by
  unfold uplift
  eprice [Calendar.dw_nonneg]

theorem uplift_nonneg (q) : 0 ≤ uplift q :=
  mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)

theorem uplift_fare {w} (hw : 0 ≤ w) :
    uplift 650 ≤ fare w ∧ w ≤ fare w := by
  change _ ≤ 10 * (uplift 650 + w) ∧ w ≤ 10 * (uplift 650 + w)
  constructor <;> linarith [uplift_nonneg 650]

end

section
omit [Block]
variable [Zoom]

theorem fee_bound (y : Slip) {q : ℝ} (hq : 1 ≤ q) {z : K}
    (hz : Price (y.x * q) z) :
    z ≤ y.dial.Δ ^ 6 := by
  have h : Low (↑(6 : ℕ) * y.dialPrices.Δ) (y.dial.Δ ^ 6) :=
    (ExactPrice.mon _).low.pow 6
  have hi := hz.high (show ↑(6 : ℕ) * y.dialPrices.Δ < y.x * q by
    change _ * (y.x * (1 / (y.oldPage.v 244.8 : ℝ))) < _
    eprice [y.pos, hq])
  exact (le_abs_self _).trans ((hi.abs_lt h).le.trans_eq (abs_of_pos (pow_pos (mon_pos _) _)))

end

omit [Request] [Design] [Forecast] [Block] in
theorem frame_hull [Zoom] [GenericTheory] {s : K} {x g} (f : Heng.Frame s x g)
    {m : Mat4 K} (hm : size (g - m) ≤ 0.001) : Hull m := by
  have inv : size (1 - g⁻¹*m) ≤ 0.02 := by
    rw [← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr f.det_ne), ← mul_sub]
    ksize [hm, f.inv]
  have card : (Fintype.card (Fin 4) : K) = 4 := by norm_num
  have b : Fintype.card (Fin 4) * size (1 - g⁻¹*m) < 1 := by rw [card]; ksolve [inv]
  refine ⟨(unit_of_approx_inverse b).ne_zero, by ksize [f.norm, hm], (size_inv_le b).trans ?_⟩
  rw [card]
  ksolve [f.inv, inv]

omit [Forecast] in
theorem ε_le [Zoom] (p : Park) : p.ε 295 ≤ p.d :=
  (pow_le_pow_of_le_one p.small.1.le (by ksolve [p.small.2])
    (show 1 ≤ s 295 by eprice [])).trans_eq (pow_one _)

theorem room [Grain] [Margin] [ExtraSmall] [Zoom] {p : Park}
    (h : p.d ≤ K.real Margin.ceiling) :
    ∃ C, Stability 100 C ∧ K.real C ≤ p.M 607 := by
  obtain ⟨C, s, m⟩ := ExtraSmall.stability
  have m' := K.real_strictMono.monotone m
  rw [map_mul, map_one] at m'
  exact ⟨C, s, by ks p [h, m', ε_le p]⟩

variable [T.Ridge] [Loop] [Cap] [Aperture] [Vista] [T.Bridge.Outlook] [Bell] [RoundTheory]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

structure Visit (p : Ground) (j : ℤ) (y : Brochure) (w : ℝ) : Prop where
  data : Event p.toProvince j y w
  depot : p.Depot
  steps : p.hall.h ≤ p.hall.s ∧ p.hall.s ≤ 1
  small : ∃ C, Stability 100 C ∧ K.real C ≤ p.park.M 607
  stamp q : ExactPrice (uplift q) (p.park.ε q)
  delta : 0 < y.slip.dial.Δ ∧ y.slip.dial.Δ ≤ p.park.ε 650
  link : p.park.Coastline → ∃ M, p.park.m.Link M

namespace Visit
variable {p : Ground} {j : ℤ} {y : Brochure} {w : ℝ} (h : Visit p j y w)
include h

theorem fee : 1000 * uplift 612 ≤ fare w :=
  uplift_jump.trans (uplift_fare h.data.nonneg).1

theorem pay : uplift 612 ≤ fare w := by
  linarith only [uplift_nonneg 612, h.fee]

variable [GenericTheory] [ArcTheory] [KinematicsTheory]

/-- Parameters of the static chart estimates. -/
theorem anchor : Anchor p.park (uplift 612) := by
  obtain ⟨_, echo⟩ := h.depot.echo
  have d : season.pow 1 = p.park.d := season.one.trans h.depot.d_eq.symm
  have m : p.park.M 600 = major season := by
    apply inv_eq_of_mul_eq_one_left
    unfold major
    nth_rw 1 [show p.park.ε 600 = _ from (h.depot.pow_d (s 600)).symm]
    rw [← season.add, neg_add_cancel, season.zero]
  refine ⟨⟨(h.stamp _).low, echo.regular.mono echo_fee, ?_, ?_, ?_⟩, ?_⟩
  · rw [m]; exact echo.coarse
  · rw [m]; exact echo.slim.der_chart
  · intro x hx
    refine ⟨Slope.of_iter ?_ ?_, ?_⟩
    · exact (echo.regular.cart_reg.hol x hx).at_disc mem_disc_self
    · intro j hj hj' v hv
      rw [m]
      exact echo.slim.der_cart x hx j hj (hj'.trans (by decide)) v hv
    · have g := echo.slim.cart hx 0 (by decide) Fin.elim0 (fun i => Fin.elim0 i)
      rw [pow_zero, one_mul, iterZ_zero] at g
      refine g.trans ?_
      ks p.park [show T.Glide.Cap.limit * p.park.d ≤ 1 from h.depot.cap, ε_le p.park]
  · rw [← d]
    apply echo.kinematics h.depot.mag
    exact d ▸ p.small.2

theorem h_low : p.park.ε 603 ≤ p.hall.h :=
  le_trans (by ks p.park [h.anchor.coarse.len.1]) (show p.park.b.len ≤ _ from h.depot.short)

theorem s_low : p.park.ε 603 ≤ p.hall.s := h.h_low.trans h.steps.1

variable {u : K4}

theorem level (e : Bool) (hu : p.park.Sea u) :
    |p.hall.level (p.park.m.chart e u)| ≤ p.park.ε 603 :=
  (congrArg abs (h.anchor.level e (sea_bay hu))).trans_le hu

theorem tiny (e : Bool) (hu : p.park.Sea u) :
    p.hall.R (p.park.m.chart e u) ∈ Set.Icc 0.004 0.006 ∧
    p.hall.off (p.park.m.chart e u) ≤ -1 := by
  obtain ⟨r, -, o⟩ := h.depot.main_tiny' (le_trans ((le_abs_self _).trans (h.level e hu)) (by
    show _ ≤ 2 * p.park.ε 603; ks p.park []))
  exact ⟨⟨by ksolve [r], by ksolve [r]⟩, o⟩

theorem band (e : Bool) (hu : p.park.Sea u) :
    p.park.m.chart e u ∈ Round.band := by
  change |Hall.radius (p.park.m.chart e u) - 3| ≤ 0.01
  have a := (h.tiny e hu).1
  unfold Hall.R at a
  ks p.park [a.1, a.2, h.s_low, h.steps.2]

theorem location {a} (ha : p.park.Near a) : p.Location (p.park.m.point a) where
  radius := (h.tiny _ ha.sea).1
  off := (h.tiny _ ha.sea).2
  axial :=
    (h.anchor.regular.locus (h.anchor.tube _ (sea_bay ha.sea))).2.le.trans (by norm_num)
  chart := h.anchor.placement ha

theorem frame (e : Bool) (v) (hu : p.park.Sea u) :
    let x := p.park.m.chart e u
    Heng.Frame p.hall.s x (y.nom v x) := by
  have P := h.depot.round h.data.taut v
  exact Heng.of_slate
    (P.s_hi.trans <| (pow_le_of_le_one P.m_pos.le (P.loss_lo.trans P.loss_hi) (by decide)).trans
      (P.loss_lo.trans (by change p.park.ε 295 ≤ _; ks p.park [])))
    (h.band e hu) (h.data.taut.symm _ _) ((h.depot.service P).slate _ (h.band e hu))

/-! ### Currents -/

omit [GenericTheory] [ArcTheory] [KinematicsTheory] in
theorem lifts (v S) : LiftsOn (y.nom v) S :=
  h.data.taut.width.lifts.comp ((LiftsOn.const v).pair .id) (fun _ _ => Set.mem_univ _)

theorem joint_error (v e) (hu : p.park.Sea u) :
    Bound (fun z : K × K4 => y.nom z.1 z.2 - p.park.b.gCart z.2)
      (v, p.park.m.chart e u) (p.park.ε 649) :=
  Bound.of_iter
    (((h.data.taut.width.hol _).at_disc mem_disc_self).sub <|
      (h.anchor.pilot (h.anchor.tube e (sea_bay hu))).hol.comp
        (x := (v, p.park.m.chart e u)) (f := Prod.snd) HolAt.id.snd)
    (fun n hn => h.depot.near h.data.taut _ (h.level e hu) n (hn.trans (by decide)))

theorem current (v) : Current p.park (fare w) (y.nom v) where
  nonneg := (uplift_nonneg _).trans h.pay
  lifts := h.lifts _ _
  hol x _ := (h.data.taut.width.hol (v, x)).comp ((Hol.const v).pair .id) (by
    rw [disc_prod]
    exact fun _ hy => ⟨mem_disc_self, disc_anti (uplift_fare h.data.nonneg).2 hy⟩)
  symm _ _ := h.data.taut.symm _ _
  error e _ hu := ((h.joint_error v e hu).comp (Slope.pair_left v)).mono (by ks p.park [])

theorem still : Current p.park (fare w) p.park.b.gCart :=
  have c := h.anchor.static
  { c with
    nonneg := c.nonneg.trans h.pay
    hol := fun _ hx => (c.hol _ hx).mono (disc_anti h.pay) }

variable [AxK.Theory]

theorem jet {j' z w'} (k : Visit p j' z w') (i v v') (hu : p.park.Sea u)
    {m : K} (d : Round.jetClose (y.nom v) (z.nom v') m) :
    ((p.ride y i v).jet u).Diff ((p.ride z i v').jet u) (m * p.park.M 600.5) := by
  refine h.anchor.metric_diff i.south (h.current v) (k.current v') (sea_bay hu)
    (Bound.of_iter ?_ (fun n hn a ha => d _ (h.band _ hu) n hn a (size_pi_le zero_le_one ha)))
  have t := h.anchor.tube i.south (sea_bay hu)
  exact (((h.current v).hol _ t).at_disc mem_disc_self).sub
    (((k.current v').hol _ t).at_disc mem_disc_self)

theorem sway (i v v') (hu : p.park.Sea u) :
    ((p.ride y i v).jet u).Diff ((p.ride y i v').jet u) (p.park.ε 643 * |v-v'|) := by
  rcases le_total |v-v'| 1 with b | b
  · apply (h.jet h i _ _ hu (h.depot.jet_sway h.data.taut (abs_sub_comm _ _).le b)).mono
    change p.park.ε 649 * _ * _ ≤ _
    ks p.park []
  · apply (h.jet h i _ _ hu (h.depot.jet h.data.taut h.data.taut v v')).mono
    change p.park.ε 649 * _ ≤ _
    ks p.park [b]

omit h in
theorem passage (a : Visit p 0 y w) {z w'} (b : Visit p 1 z w') (c : Change y z) :
    p.Passage y z where
  nom v x :=
    (fee_bound y.slip (by eprice []) (price_size.mpr (c.price v x))).trans
      (pow_le_pow_of_le_one a.delta.1.le (by ks p.park [a.delta]) (by decide))
  jet i v _ hu := by
    apply (a.jet b i _ _ hu (a.depot.jet_change a.data b.data c v)).mono
    refine (mul_le_mul_of_nonneg_right (fee_bound y.slip (by eprice []) (Price.mon _))
      (inv_nonneg.mpr (p.park.pos _).le)).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_of_le_one_right (pow_nonneg a.delta.1.le _) (by ks p.park [a.delta])

/-! ### Fitting the boats -/

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

theorem idle (i) : Boat (uplift 612) (fare w) (p.idle i) where
  toAnchor := h.anchor
  fee := h.fee
  current := h.still
  train := h.anchor.trained h.still (by change |(0 : K)| ≤ _; ks p.park [])
  link := h.link h.anchor.coast
  small := h.small
  hull hu := frame_hull (h.frame _ 0 hu)
    (((h.current 0).error _ hu).val.trans (by ks p.park []))

theorem ride (i v) : Boat (uplift 612) (fare w) (p.ride y i v) where
  toAnchor := h.anchor
  fee := h.fee
  current := h.current v
  train := h.anchor.trained (h.current v) (by
    change |y.slip.dial.Δ ^ 2| ≤ _
    ks p.park [h.delta])
  link := h.link h.anchor.coast
  small := h.small
  hull hu := frame_hull (h.frame _ v hu) (by
    change size (_ - y.nom v _) ≤ _
    rw [sub_self, size_zero]; norm_num)

variable [ElemTheory]

theorem joint (i v) {a} (ha : p.park.Box a) {e} (ne : fare w ≤ e) :
    Guide.Joint e (fun u => (p.ride y i u).f.train) v a where
  launch := ((h.ride i v).probe (x := (v, a.1)) (Shade.id _).snd ha.1).mono ne
  metric := {
    fair := fun _ _ => {
      nonneg := h.data.nonneg.trans ((uplift_fare h.data.nonneg).2.trans ne)
      hol := (h.data.taut.width.hol _).mono (disc_anti ((uplift_fare h.data.nonneg).2.trans ne))
      bound := by
        intro z _
        have d := h.depot.coarse h.data.taut z.1 z.2 0 (by decide)
          Fin.elim0 (size_pi_le zero_le_one (fun i => Fin.elim0 i))
        rw [iterZ_zero] at d
        exact price_size.mp (((h.stamp 650).low.inv.of_le (size_nonneg _) d).mono
          (neg_le_neg ((uplift_fare h.data.nonneg).1.trans ne)))
    }
    lifts := fun _ _ => h.lifts _ _ }

variable [Geod.Theory] [ScreenTheory]

theorem bearings : p.Bearings y where
  regular := h.anchor.regular.mono (by
    change _ ≤ uplift 650; linarith only [uplift_jump, uplift_nonneg 612])
  level_lifts := h.anchor.k.level_lifts
  s := h.s_low
  h := h.h_low
  door := by
    change _ ≤ p.park.b.a * p.park.b.door
    ks p.park [h.anchor.door, h.anchor.depth]
  location := h.location
  slide e t z _ hu := h.anchor.slide e t z (mem_bay hu)
  slide_jac e t z _ hu := h.anchor.slide_jac e t z (mem_bay hu)
  deck_jet i v _ hu _ hz := h.anchor.deck_jet hu hz (h.current v)
  ray i v _ ha := by
    have b := h.ride i v
    have f := h.frame i.south v (b.sea ha)
    rw [b.map ha] at f
    exact ⟨f, b.bearing ha f⟩

theorem weather : p.Weather y w :=
  have pay : 2 * uplift 612 ≤ fare w := by linarith only [h.fee, uplift_nonneg 612]
  { coast := h.anchor.coast
    level := fun hx => (h.anchor.level_shade hx).mono pay
    charts := fun he => h.anchor.charts (pay.trans he)
    idle := fun i => (h.idle i).safe
    safe := fun i v => (h.ride i v).safe
    joint := h.joint
    sway := fun _ _ _ {_} hu => h.sway _ _ _ hu }

end Visit
end

variable [Grain] [Margin] [Rider] [Province.Trust] [ExtraSmall] [Cash]

theorem visit [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Ground} {j y w}
    (hp : p.OK) (h : Event p.toProvince j y w) : Visit p j y w :=
  have l := Ground.lives hp h
  ⟨h, hp.depot, ⟨hp.conditions.h_le_s, hp.conditions.s_le_one⟩, room hp.margin,
    l.stamp, l.Δ, fun r => ⟨_, l.link r⟩⟩

variable [KinematicsTheory] [D.Geo.MeridianTheory] [Geod.Theory] [ScreenTheory]
  [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
  [AxK.Theory] [ElemTheory]

public theorem environment : Environment where
  weather hp h := (visit hp h).weather

public theorem navigation : Navigation where
  bearings hp h := (visit hp h).bearings
  passage hp a b := (visit hp a).passage (visit hp b)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Rim.Env.environment SmoothBranching.ADS.Ext.Relay.Rim.Env.navigation

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Env
