module

public import OAI.MathematicalPhysics.NewtonianGravity.BasisLeg
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic

/-!
# Straight transfer on scalar rows

Paper I §B. Straight transfer and the site coordinate operations act independently
on each row (axis). Row-wise formulas, symplectic identities, scaling and reversal.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed FastBox RealInnerProductSpace

variable {κ : Type} {d : ℕ}

/-! ### Scalar rows and one-dimensional sites -/

namespace SiteRow

lemma oneDim_apply (x : SiteRow κ) (i : Fin 1) : oneDim x i = x := rfl

lemma oneDim_injective : Function.Injective (oneDim (κ := κ)) :=
  fun _ _ h => congrFun h 0

lemma oneDim_zero_row (y : Y κ 1) : oneDim (y 0) = y := by
  funext i
  rw [Subsingleton.elim i 0, oneDim_apply]

private lemma oneDim_clm {ι : Type} (L : Y κ 1 →L[ℝ] Y ι 1) (x : SiteRow κ) :
    L (oneDim x) =
      oneDim (((ContinuousLinearMap.proj (0 : Fin 1)).comp (L.comp oneDim)) x) :=
  (oneDim_zero_row (L (oneDim x))).symm

lemma scalar_apply (f : Y κ 1 →L[ℝ] V 1) (x : SiteRow κ) :
    scalar f x = f (oneDim x) 0 := rfl

@[simp] lemma gap_none (x : SiteRow κ) : gap none x = 0 := rfl

lemma gap_some (i : κ) (x : SiteRow κ) : gap (some i) x = x.1 i := rfl

lemma inner_oneDim (x y : V 1) : ⟪x,y⟫ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply]

lemma norm_sq_oneDim (x : V 1) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_oneDim, sq]

end SiteRow

namespace Y

/-- All that is needed to project to one axis. -/
@[expose] noncomputable def toAxis (a : Fin d) : V d →L[ℝ] V 1 :=
  euc fun _ => EuclideanSpace.proj a

lemma act_toAxis (a : Fin d) (y : Y κ d) :
    act (toAxis a) y = SiteRow.oneDim (y a) := rfl

lemma gap_row (i : Option κ) (y : Y κ d) (a : Fin d) :
    gap i y a = SiteRow.gap i (y a) := by
  cases i <;> rfl

end Y

variable [Fintype κ]

namespace Y

private lemma axis {x : V d} {z : V 1} {a : Fin d} (h : z = toAxis a x) :
    x a = z 0 := h.symm ▸ rfl

lemma mom_row (i : Option κ) (y : Y κ d) (a : Fin d) :
    mom i y a = SiteRow.mom i (y a) :=
  axis (mom_act (toAxis a) y i)

variable (m : Mass (Option κ))

lemma pos_row (y : Y κ d) (i : Option κ) (a : Fin d) :
    pos m y i a = SiteRow.pos m i (y a) :=
  axis (pos_act m (toAxis a) y i)

lemma vel_row (y : Y κ d) (i : Option κ) (a : Fin d) :
    vel m y i a = SiteRow.vel m i (y a) :=
  axis (vel_act m (toAxis a) y i)

omit [Fintype κ] in
lemma relPos_row (i : Option κ) (y : Y κ d) (j : κ) (a : Fin d) :
    relPos i y j a = SiteRow.relPos i j (y a) := by
  rw [relPos_apply, PiLp.sub_apply, gap_row, gap_row]
  rfl

lemma relVel_row (i : Option κ) (y : Y κ d) (j : κ) (a : Fin d) :
    relVel m i y j a = SiteRow.relVel m i j (y a) := by
  rw [relVel_apply, PiLp.sub_apply, vel_row, vel_row]
  rfl

lemma omega_oneDim (x y : SiteRow κ) :
    omega κ 1 (SiteRow.oneDim x) (SiteRow.oneDim y) = SiteRow.omega κ x y := by
  rw [omega_apply, Fin.sum_univ_one, SiteRow.oneDim_apply, SiteRow.oneDim_apply]

lemma pairing_oneDim (x y : SiteRow κ) :
    pairing κ 1 (SiteRow.oneDim x) (SiteRow.oneDim y) = ⟪x.1, y.2⟫ := by
  rw [pairing_rows, Fin.sum_univ_one, SiteRow.oneDim_apply, SiteRow.oneDim_apply]

end Y

namespace SiteRow

lemma scale_same (a : ℝ) (x : SiteRow κ) : scale a a x = a • x := rfl

lemma rev_scale (a b : ℝ) (x : SiteRow κ) :
    rev (scale a b x) = scale a b (rev x) := by
  rw [rev, scale_scale, scale_scale, one_mul, mul_one, neg_one_mul, mul_neg_one]

lemma oneDim_scale (a b : ℝ) (x : SiteRow κ) :
    oneDim (scale a b x) = Y.scale a b (oneDim x) := rfl

lemma oneDim_rev (x : SiteRow κ) :
    oneDim (rev x) = Y.rev (oneDim x) := rfl

lemma mom_some (i : κ) (x : SiteRow κ) : mom (some i) x = x.2 i := rfl

lemma mom_none (x : SiteRow κ) : mom none x = -∑ i : κ, x.2 i := by
  change (EuclideanSpace.proj (0 : Fin 1)) (Y.mom none (oneDim x)) = _
  rw [Y.mom_none, map_neg, map_sum]
  rfl

variable (m : Mass (Option κ)) (i : Option κ)

private lemma atZero {x y : V 1} (h : x = y) : x 0 = y 0 := h ▸ rfl

lemma pos_sub (j : Option κ) (x : SiteRow κ) :
    pos m i x - pos m j x = gap i x - gap j x :=
  atZero (Y.pos_sub m (oneDim x) i j)

lemma vel_apply (x : SiteRow κ) :
    vel m i x = (m i)⁻¹ * mom i x := rfl

lemma mul_vel {m : Mass (Option κ)} (hm : m.Pos) (j : Option κ) (x : SiteRow κ) :
    m j * vel m j x = mom j x := by
  rw [vel_apply, mul_inv_cancel_left₀ (hm _).ne']

omit [Fintype κ] in
lemma relPos_apply (j : κ) (x : SiteRow κ) :
    relPos i j x = gap (Y.other i j) x - gap i x := rfl

lemma relVel_apply (j : κ) (x : SiteRow κ) :
    relVel m i j x = vel m (Y.other i j) x - vel m i x := rfl

lemma gap_scale (a b : ℝ) (x : SiteRow κ) : gap i (scale a b x) = a * gap i x :=
  atZero (Y.gap_scale a b (oneDim x) i)

lemma mom_scale (a b : ℝ) (x : SiteRow κ) : mom i (scale a b x) = b * mom i x :=
  atZero (Y.mom_scale a b (oneDim x) i)

lemma pos_scale (a b : ℝ) (x : SiteRow κ) : pos m i (scale a b x) = a * pos m i x :=
  atZero (congrFun (Y.pos_scale m a b (oneDim x)) i)

lemma vel_scale (a b : ℝ) (x : SiteRow κ) : vel m i (scale a b x) = b * vel m i x :=
  atZero (congrFun (Y.vel_scale m a b (oneDim x)) i)

lemma relPos_scale (j : κ) (a b : ℝ) (x : SiteRow κ) :
    relPos i j (scale a b x) = a * relPos i j x := by
  rw [relPos_apply, gap_scale, gap_scale, relPos_apply, mul_sub]

lemma relVel_scale (j : κ) (a b : ℝ) (x : SiteRow κ) :
    relVel m i j (scale a b x) = b * relVel m i j x := by
  rw [relVel_apply, vel_scale, vel_scale, relVel_apply, mul_sub]

lemma kinetic_eq (x : SiteRow κ) :
    kinetic m x = (∑ i, m i * vel m i x ^ 2) / 2 := by
  simp only [kinetic, Y.kinetic, m.K_apply, norm_sq_oneDim, Y.vel_row, oneDim_apply]

lemma kinetic_scale (a b : ℝ) (x : SiteRow κ) :
    kinetic m (scale a b x) = b ^ 2 * kinetic m x := by
  rw [kinetic, oneDim_scale, Y.kinetic_scale, kinetic]

lemma kinetic_smul (a : ℝ) (x : SiteRow κ) :
    kinetic m (a • x) = a ^ 2 * kinetic m x :=
  kinetic_scale m a a x

end SiteRow

lemma Y.kinetic_rows (m : Mass (Option κ)) (y : Y κ d) :
    Y.kinetic m y = ∑ a, SiteRow.kinetic m (y a) := by
  simp only [kinetic, m.K_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    Finset.mul_sum, vel_row, SiteRow.kinetic_eq, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma Y.kinetic_nonneg {m : Mass (Option κ)} (hm : m.Pos) (y : Y κ d) :
    0 ≤ Y.kinetic m y :=
  hm.K_nonneg _

lemma Y.kinetic_eq_zero {m : Mass (Option κ)} (hm : m.Pos) (y : Y κ d) :
    Y.kinetic m y = 0 ↔ Y.vel m y = 0 := by
  constructor
  · intro h
    by_contra hv
    exact (div_pos (hm.inertia_pos hv) zero_lt_two).ne' h
  · intro h
    rw [kinetic, h, Mass.K, Mass.inertia, map_zero, zero_div]

/-! ### Scalar legs -/

namespace One.Leg
open SiteRow
open Y (station traveler joined collapse)

variable {p : ℕ} (l : Leg p)

local notation "Row" => SiteRow (Fin p)

section
variable (m : Mass (SplitIx p)) (t : ℝ)

lemma endV_oneDim (x : Row) : l.endV t (oneDim x) 0 = l.endVS t x := rfl

lemma splitV_oneDim (x : Row) : l.splitV m t (oneDim x) 0 = l.splitVS m t x := rfl

lemma depart_oneDim (x : Row) :
    l.depart m t (oneDim x) = oneDim (l.departS m t x) :=
  oneDim_clm ..

lemma arrive_oneDim (x : Row) :
    l.arrive m t (oneDim x) = oneDim (l.arriveS m t x) :=
  oneDim_clm ..

lemma transfer_oneDim (x : Row) :
    l.transfer m t (oneDim x) = oneDim (l.S m t x) :=
  oneDim_clm ..

lemma endV_row (y : Y (Fin p) d) (a : Fin d) :
    l.endV t y a = l.endVS t (y a) :=
  Y.axis (l.endV_act (Y.toAxis a) t y)

lemma splitV_row (y : Y (Fin p) d) (a : Fin d) :
    l.splitV m t y a = l.splitVS m t (y a) :=
  Y.axis (l.splitV_act m (Y.toAxis a) t y)

lemma endVS_apply (x : Row) : l.endVS t x = l.sign / t * x.1 l.leaf :=
  atZero (l.endV_eq t (oneDim x))

lemma splitVS_apply (x : Row) :
    l.splitVS m t x = l.recoil m * (l.endVS t x +
      (vel (joined m l.src) l.dst x - vel (joined m l.src) l.src x)) :=
  atZero (l.splitV_apply m t (oneDim x))

lemma stepS_apply (g : Gain) (x : Row) :
    l.stepS m g t x = scale g.1⁻¹ g.2⁻¹ (l.S m t x) := rfl

lemma step_oneDim (g : Gain) (x : Row) :
    l.step m g t (oneDim x) = oneDim (l.stepS m g t x) := by
  rw [step_apply, transfer_oneDim, stepS_apply, oneDim_scale]

lemma stepS_one (x : Row) :
    l.stepS m 1 t x = l.S m t x := by
  change scale (1:ℝ)⁻¹ (1:ℝ)⁻¹ (l.S m t x) = _
  rw [inv_one, scale_same, one_smul]

lemma flightK_oneDim (x : Row) :
    l.flightK m t (oneDim x) = kinetic m (l.departS m t x) := by
  rw [flightK, depart_oneDim, kinetic]

end

variable {m : Mass (SplitIx p)} (hm : m.Pos)
include hm

lemma depart_row (t : ℝ) (y : Y (Fin p) d) (a : Fin d) :
    l.depart m t y a = l.departS m t (y a) := by
  apply oneDim_injective
  rw [← Y.act_toAxis, ← l.depart_act hm, Y.act_toAxis, depart_oneDim]

lemma arrive_row (t : ℝ) (y : Y (Fin p) d) (a : Fin d) :
    l.arrive m t y a = l.arriveS m t (y a) := by
  apply oneDim_injective
  rw [← Y.act_toAxis, ← l.arrive_act hm, Y.act_toAxis, arrive_oneDim]

lemma transfer_row (t : ℝ) (y : Y (Fin p) d) (a : Fin d) :
    l.transfer m t y a = l.S m t (y a) := by
  apply oneDim_injective
  rw [← Y.act_toAxis, ← l.transfer_act hm, Y.act_toAxis, transfer_oneDim]

lemma step_row (g : Gain) (t : ℝ) (y : Y (Fin p) d) (a : Fin d) :
    l.step m g t y a = l.stepS m g t (y a) := by
  rw [step_apply, Y.scale_row, l.transfer_row hm, stepS_apply]

lemma flightK_rows (t : ℝ) (y : Y (Fin p) d) :
    l.flightK m t y = ∑ a, l.flightK m t (oneDim (y a)) := by
  simp only [flightK_oneDim]
  simp only [flightK, Y.kinetic_rows, l.depart_row hm]

section
variable {a b t s : ℝ} (h : Gain.Rescale a b t s)
include h

omit hm in
lemma endVS_scale (x : Row) :
    l.endVS s (scale a b x) = b * l.endVS t x :=
  atZero (l.endV_scale h (oneDim x))

omit hm in
lemma splitVS_scale (x : Row) :
    l.splitVS m s (scale a b x) = b * l.splitVS m t x :=
  atZero (l.splitV_scale m h (oneDim x))

lemma departS_scale (x : Row) :
    l.departS m s (scale a b x) = scale a b (l.departS m t x) := by
  apply oneDim_injective
  rw [← depart_oneDim, oneDim_scale, l.depart_scale hm h, depart_oneDim, oneDim_scale]

lemma arriveS_scale (x : Row) :
    l.arriveS m s (scale a b x) = scale a b (l.arriveS m t x) := by
  apply oneDim_injective
  rw [← arrive_oneDim, oneDim_scale, l.arrive_scale hm h, arrive_oneDim, oneDim_scale]

lemma S_scale (x : Row) :
    l.S m s (scale a b x) = scale a b (l.S m t x) := by
  apply oneDim_injective
  rw [← transfer_oneDim, oneDim_scale, l.transfer_scale hm h, transfer_oneDim, oneDim_scale]
end

section
variable {t : ℝ} (ht : 0 < t)
include ht

lemma omega_S (x y : Row) :
    SiteRow.omega (Fin p) (l.S m t x) (l.S m t y) = SiteRow.omega (Fin p) x y := by
  rw [← Y.omega_oneDim, ← transfer_oneDim, ← transfer_oneDim,
    l.omega_transfer hm ht, Y.omega_oneDim]

lemma omega_stepS (g : Gain) (x y : Row) :
    SiteRow.omega (Fin p) (l.stepS m g t x) (l.stepS m g t y) =
      g.multiplier * SiteRow.omega (Fin p) x y := by
  rw [stepS_apply, stepS_apply, omega_scale, l.omega_S hm ht, Gain.multiplier]

/-- Mixed action of a step along one-dimensional sites. -/
lemma pairing_S (x : Row) :
    ⟪(l.S m t x).1, (l.S m t x).2⟫ = ⟪x.1, x.2⟫ +
      t * (2 * l.flightK m t (oneDim x)) := by
  rw [← Y.pairing_oneDim, ← transfer_oneDim, l.pairing_transfer hm ht ht,
    Y.pairing_oneDim, flightK, Y.kinetic, Mass.two_mul_K, Mass.inertia]

lemma endVS_reverse (x : Row) :
    l.reverse.endVS t (rev (l.S m t x)) = -l.splitVS m t x := by
  rw [← endV_oneDim, oneDim_rev, ← transfer_oneDim, l.endV_reverse hm ht,
    PiLp.neg_apply, splitV_oneDim]

lemma splitVS_reverse (x : Row) :
    l.reverse.splitVS m t (rev (l.S m t x)) = -l.endVS t x := by
  rw [← splitV_oneDim, oneDim_rev, ← transfer_oneDim, l.splitV_reverse hm ht,
    PiLp.neg_apply, endV_oneDim]

lemma splitVS_eq (x : Row) :
    l.splitVS m t x = l.sign / t * (l.S m t x).1 l.leaf := by
  have h := l.endVS_reverse hm ht x
  rw [endVS_apply, reverse_sign, neg_div, neg_mul, reverse_leaf, rev_apply] at h
  exact neg_injective h.symm

lemma departS_reverse (x : Row) :
    l.reverse.departS m t (rev (l.S m t x)) = rev (l.arriveS m t x) := by
  apply oneDim_injective
  rw [← depart_oneDim, oneDim_rev, ← transfer_oneDim, l.depart_reverse hm ht,
    arrive_oneDim, oneDim_rev]

lemma S_reverse (x : Row) :
    l.reverse.S m t (rev (l.S m t x)) = rev x := by
  apply oneDim_injective
  rw [← transfer_oneDim, oneDim_rev, ← transfer_oneDim, l.transfer_reverse hm ht, oneDim_rev]

lemma stepS_reverse {g : Gain} (hg : g.Pos) (x : Row) :
    l.reverse.stepS m g⁻¹ (t/g.time) (rev (l.stepS m g t x)) = rev x := by
  apply oneDim_injective
  rw [← step_oneDim, oneDim_rev, ← step_oneDim, l.step_reverse hm hg ht, oneDim_rev]

end

/-! ### Formulas for momentum transfer and motion -/

lemma gap_departS (t : ℝ) (x : Row) (i : SplitIx p) :
    gap i (l.departS m t x) = gap (collapse l.src i) x := by
  have h := atZero (l.gap_depart hm t (oneDim x) i)
  simpa only [depart_oneDim, Y.gap_row, oneDim_apply] using h

lemma gap_arriveS {t : ℝ} (ht : 0 < t) (x : Row) (i : SplitIx p) :
    gap i (l.arriveS m t x) = gap (collapse l.dst i) (l.S m t x) := by
  have h := atZero (l.gap_arrive hm ht (oneDim x) i)
  simpa only [arrive_oneDim, transfer_oneDim, Y.gap_row, oneDim_apply] using h

variable (t : ℝ)

omit hm in
private lemma motion (l : Leg p) (m : Mass (SplitIx p)) (s : ℝ) (x : Row) :
    oneDim (l.arriveS m s x) = Y.free m s (oneDim (l.departS m s x)) := by
  rw [← arrive_oneDim, arrive_apply, depart_oneDim]

lemma pos_motion (x : Row) (i : SplitIx p) :
    pos m i (l.arriveS m t x) = pos m i (l.departS m t x) + t * vel m i (l.departS m t x) := by
  have h := atZero (congrFun (Y.pos_free hm t (oneDim (l.departS m t x))) i)
  rw [← motion, Y.pos_row, oneDim_apply] at h
  exact h

omit hm in
lemma gap_motion (x : Row) (i : SplitIx p) :
    gap i (l.arriveS m t x) = gap i (l.departS m t x) +
      t * (vel m i (l.departS m t x) - vel m none (l.departS m t x)) := by
  have h := atZero (Y.gap_free m t (oneDim (l.departS m t x)) i)
  rw [← motion, Y.gap_row, oneDim_apply] at h
  exact h

omit hm in
lemma mom_motion (x : Row) (i : SplitIx p) :
    mom i (l.arriveS m t x) = mom i (l.departS m t x) := by
  have h := atZero (Y.mom_free m t (oneDim (l.departS m t x)) i)
  rw [← motion, Y.mom_row, oneDim_apply] at h
  exact h

omit hm in
lemma vel_motion (x : Row) (i : SplitIx p) :
    vel m i (l.arriveS m t x) = vel m i (l.departS m t x) := by
  rw [vel_apply, vel_apply, mom_motion]

lemma vel_src (x : Row) :
    vel m traveler (l.departS m t x) - vel m (station l.src) (l.departS m t x) =
      l.splitVS m t x := by
  have h : Y.offsetVel m l.src (l.depart m t (oneDim x)) = l.splitV m t (oneDim x) := by
    rw [depart_apply, Y.offsetVel_split hm]
  rw [depart_oneDim, Y.offsetVel_apply] at h
  exact atZero h

lemma vel_dst (x : Row) :
    vel m traveler (l.departS m t x) - vel m (station l.dst) (l.departS m t x) =
      l.endVS t x := by
  have h := l.offsetVel_depart hm t (oneDim x)
  rw [depart_oneDim, Y.offsetVel_apply] at h
  exact atZero h

lemma gap_S {t' : ℝ} (ht : 0 < t') (x : Row) (i : StationIx p) :
    gap i (l.S m t' x) = gap i x +
      t' * (vel m (station i) (l.departS m t' x) - vel m none (l.departS m t' x)) := by
  have h := l.gap_motion (m := m) t' x (station i)
  rw [l.gap_arriveS hm ht, l.gap_departS hm, Y.collapse_station, Y.collapse_station] at h
  exact h

private lemma contact_src (x : Row) :
    Y.join m l.src (oneDim (l.departS m t x)) = oneDim x := by
  rw [← depart_oneDim, depart_apply, Y.join_split hm]

omit hm in
private lemma contact_dst (x : Row) :
    Y.join m l.dst (oneDim (l.arriveS m t x)) = oneDim (l.S m t x) := by
  rw [← arrive_oneDim, ← transfer_oneDim, transfer_apply]

lemma mom_src (x : Row) :
    mom l.src x =
      mom (station l.src) (l.departS m t x) + mom traveler (l.departS m t x) := by
  have h := Y.mom_join_same hm l.src (oneDim (l.departS m t x))
  rw [l.contact_src hm] at h
  exact atZero h

lemma mom_start (x : Row) {i : StationIx p} (hi : i ≠ l.src) :
    mom i x = mom (station i) (l.departS m t x) := by
  have h := Y.mom_join_other hm l.src (oneDim (l.departS m t x)) hi
  rw [l.contact_src hm] at h
  exact atZero h

lemma mom_dst (x : Row) :
    mom l.dst (l.S m t x) = mom l.dst x + mom traveler (l.departS m t x) := by
  rw [l.mom_start hm t x l.dst_ne_src, ← mom_motion, ← l.mom_motion _ _ traveler]
  have h := Y.mom_join_same hm l.dst (oneDim (l.arriveS m t x))
  rw [contact_dst] at h
  exact atZero h

lemma mom_end (x : Row) {i : StationIx p} (hi : i ≠ l.dst) :
    mom i (l.S m t x) = mom (station i) (l.departS m t x) := by
  rw [← mom_motion]
  have h := Y.mom_join_other hm l.dst (oneDim (l.arriveS m t x)) hi
  rw [contact_dst] at h
  exact atZero h

end One.Leg

/-! ### Smooth dependence on parameters -/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : WithTop ℕ∞} {x : P}

local notation:50 "C " f:51 => ContDiffAt ℝ n f x

namespace SiteRow
variable {m : P → Mass (Option κ)} {r : P → SiteRow κ}
  (i : Option κ)

private lemma cd_coord_zero {v : P → V 1} (hv : C v) :
    C (fun y => v y 0) :=
  Y.cd_map (EuclideanSpace.proj (0 : Fin 1)) hv

lemma cd_pos (hm : C m) (hr : C r) (hp : (m x).Pos) :
    C (fun y => pos (m y) i (r y)) := by
  simpa only [Y.pos_row, oneDim_apply] using
    cd_coord_zero (Y.cd_eval (Y.cd_pos hm (Y.cd_map oneDim hr) hp) i)

lemma cd_vel (hm : C m) (hr : C r) (hp : (m x).Pos) :
    C (fun y => vel (m y) i (r y)) := by
  simpa only [Y.vel_row, oneDim_apply] using
    cd_coord_zero (Y.cd_eval (Y.cd_vel hm (Y.cd_map oneDim hr) hp) i)

lemma cd_relVel (j : κ) (hm : C m) (hr : C r) (hp : (m x).Pos) :
    C (fun y => relVel (m y) i j (r y)) := by
  simp only [relVel_apply]
  exact (cd_vel (Y.other i j) hm hr hp).sub (cd_vel i hm hr hp)

lemma cd_kinetic (hm : C m) (hr : C r) (hp : (m x).Pos) :
    C (fun y => kinetic (m y) (r y)) :=
  Y.cd_kinetic hm (Y.cd_map oneDim hr) hp

end SiteRow

namespace One.Leg
open SiteRow

variable {p : ℕ} (l : Leg p) {m : P → Mass (SplitIx p)} {t : P → ℝ} {r : P → SiteRow (Fin p)}

lemma cd_endVS (ht : C t) (hr : C r) (hs : 0 < t x) :
    C (fun y => l.endVS (t y) (r y)) := by
  simpa only [endV_oneDim] using
    cd_coord_zero (l.cd_endV ht (Y.cd_map oneDim hr) hs)

lemma cd_splitVS (hm : C m) (ht : C t) (hr : C r) (hp : (m x).Pos) (hs : 0 < t x) :
    C (fun y => l.splitVS (m y) (t y) (r y)) := by
  simpa only [splitV_oneDim] using
    cd_coord_zero (l.cd_splitV hm ht (Y.cd_map oneDim hr) hp hs)

lemma cd_departS (hm : C m) (ht : C t) (hr : C r) (hp : (m x).Pos) (hs : 0 < t x) :
    C (fun y => l.departS (m y) (t y) (r y)) := by
  simpa only [depart_oneDim, oneDim_apply] using
    Y.cd_eval (l.cd_depart hm ht (Y.cd_map oneDim hr) hp hs) 0

lemma cd_arriveS (hm : C m) (ht : C t) (hr : C r) (hp : (m x).Pos) (hs : 0 < t x) :
    C (fun y => l.arriveS (m y) (t y) (r y)) := by
  simpa only [arrive_oneDim, oneDim_apply] using
    Y.cd_eval (l.cd_arrive hm ht (Y.cd_map oneDim hr) hp hs) 0

lemma cd_S (hm : C m) (ht : C t) (hr : C r) (hp : (m x).Pos) (hs : 0 < t x) :
    C (fun y => l.S (m y) (t y) (r y)) := by
  simpa only [transfer_oneDim, oneDim_apply] using
    Y.cd_eval (l.cd_transfer hm ht (Y.cd_map oneDim hr) hp hs) 0

lemma cd_stepS {g : P → Gain} (hm : C m) (hg : C g) (ht : C t) (hr : C r)
    (hp : (m x).Pos) (hg' : (g x).Pos) (hs : 0 < t x) :
    C (fun y => l.stepS (m y) (g y) (t y) (r y)) := by
  simpa only [step_oneDim, oneDim_apply] using
    Y.cd_eval (l.cd_step hm hg ht (Y.cd_map oneDim hr) hp hg' hs) 0

end One.Leg
end OAI.MathematicalPhysics.NewtonianGravity
