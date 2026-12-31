module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.RadialAmplitudes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.CylinderSelfPotential
import OAI.Analysis.AsymptoticField.Scalar

/-!
# A single cylinder harmonic

This file constructs potential and velocity for each single angular
harmonic on the bore and exterior cylinder. Through tracking we obtain
the Cartesian identities at positive radius and hence everywhere. The
representation of bore velocity is particularly explicit. In mode zero
(especially in the bore), to reconstruct a potential we use an additional datum at the wall:
a primitive of axial velocity.

First we form canonical profiles without axial integration. They give
potentials in non-bore-mean sectors; for bore mean (stream) they give
potentials for the transverse motion, primitive normalized at the axis.
There an additional axial velocity (the bias) runs through the column.
Later we add axial terms when also given the wall potential itself.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalExtension

open Analysis.AsymptoticField Set Filter TrigonometricField
open scoped Topology FastCol FastPack
open SpaceNotation

/-! ## The profile convention -/

section

variable [Scale]

/-- Differentiate the mean. -/
def flux (m : ℤ) : TrigonometricField zTile →L[𝓒] TrigonometricField zTile :=
  if m = 0 then pd 1 else ContinuousLinearMap.id ..

lemma flux_apply (m : ℤ) (f : TrigonometricField zTile) :
    flux m f = if m = 0 then pd 1 f else f := by
  rw [flux]; split <;> rfl

/-- Converts relaxed boundary data to input for the profile operator.
Outer modes want the physical normal datum; inner non-mean too (where
relaxed datum is physical already); stream wants relaxed datum. -/
def feed : Side → ℤ → TrigonometricField zTile →L[𝓒] TrigonometricField zTile
  | .inner, _ => ContinuousLinearMap.id ..
  | .outer, m => flux m

lemma feed_apply {m : ℤ} (hm : m ≠ 0) (s : Side) (f : TrigonometricField zTile) : feed s m f = f := by
  cases s with
  | inner => rfl
  | outer => rw [feed, flux_apply, ite_eq_right hm]

lemma feed_star (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    feed s (-m) (star f) = star (feed s m f) := by
  cases s with
  | inner => rfl
  | outer => by_cases hm : m = 0 <;> simp [feed, flux_apply, pd_star, hm]

lemma feed_liftable (s : Side) (m : ℤ) : Liftable (feed s m) := by
  cases s with
  | inner => exact .id
  | outer =>
    rw [feed, flux]
    split
    · exact .pd _
    · exact .id

variable [ExRad] {s : Side}

lemma half_mem (s : Side) (z : 𝓡) : (z, 1 / 2) ∈ (ringTile s).dom := ⟨trivial, half_mem_strip _⟩

omit [Scale] [ExRad] in
lemma sq_natAbs {R : Type*} [Ring R] (m : ℤ) : (m.natAbs : R) ^ 2 = (m : R) ^ 2 := by
  have h : (m.natAbs : ℤ) ^ 2 = m ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  simpa only [Int.cast_pow, Int.cast_natCast] using congrArg (fun z : ℤ => (z : R)) h

/-! ## Elementary radial calculus -/

/-- Primitive from the axis, in the bore. -/
def boreAxis : Axis (ringTile .inner) :=
  (Axis.base (areaTile .inner) (ordConnected_strip .inner) ⟨_, fun _ hy => norm_mem_inner hy⟩ (by
    intro v hv t ht
    change ‖t * v‖ ≤ depth
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hv)).right zTile

abbrev primitive := boreAxis.prim (0)

lemma boreZero : (0 : 𝓡) ∈ boreAxis.span := zero_strip

set_option backward.isDefEq.respectTransparency false in
lemma primitive_apply (a : TrigonometricField (ringTile .inner)) {y} (hy : y ∈ strip .inner) (z : 𝓡) :
    primitive a (z, y) = intervalIntegral (0) y (fun r => a (z, r)) := by
  rw [primitive, boreAxis.prim_apply boreZero a (show (z, y) ∈ (ringTile .inner).dom from
    ⟨trivial, hy⟩)]
  simp only [boreAxis, Axis.right_set, Axis.base_set]
  rfl

lemma norm_primitive (a : TrigonometricField (ringTile .inner)) : ‖primitive a‖ ≤ ‖a‖ := by
  rw [← one_mul ‖a‖]
  exact boreAxis.norm_prim_le boreZero _ (fun t ht => by rw [sub_zero]; exact norm_mem_inner ht)

lemma dz_primitive (a : TrigonometricField (ringTile .inner)) : Dz (primitive a) = primitive (Dz a) :=
  boreAxis.pd_prim_perp boreZero _ rfl

lemma slice_here {y} (hy : y ∈ strip s) (a : TrigonometricField (ringTile s)) (z : 𝓡) :
    slice y a z = a (z, y) := slice_apply a hy trivial

lemma slice_liftable (y : 𝓡) :
    Liftable (slice y : TrigonometricField (ringTile s) →L[𝓒] TrigonometricField zTile) := by
  unfold slice
  exact .pull _

set_option backward.isDefEq.respectTransparency false in
lemma primitive_dρ (a : TrigonometricField (ringTile .inner)) :
    primitive (Dρ a) = a - fst (slice 0 a) := by
  refine (boreAxis.prim_pd boreZero a).trans (congrArg (a - ·) ?_)
  refine TrigonometricField.ext fun (z, y) hp => ?_
  rw [pull_apply _ _ hp, fst_apply _ hp, slice_here zero_strip, boreAxis,
      Axis.right_set, Axis.base_set]

lemma dρ_nat (n : ℕ) : Dρ (n : TrigonometricField (ringTile s)) = 0 := pd_const _ _

lemma dρ_two : Dρ (2 : TrigonometricField (ringTile s)) = 0 := pd_const _ _

lemma euler_zero (a : TrigonometricField (ringTile s)) : euler 0 a = 2 * rho * Dρ a := by
  have : power s 0 = 0 := by cases s <;> rfl
  rw [euler, this, Nat.cast_zero, zero_mul, add_zero]

lemma euler_half (m : ℤ) (a : TrigonometricField (ringTile s)) (z : 𝓡) :
    euler m a (z, 1 / 2) = Dρ a (z, 1 / 2) + (power s m : 𝓒) * a (z, 1 / 2) := by
  rw [euler, TrigonometricField.add_apply, TrigonometricField.mul_apply,
    TrigonometricField.mul_apply, rho_apply (half_mem s z)]
  simp [map_ofNat]

private lemma euler_twice (m : ℤ) (a : TrigonometricField (ringTile s)) :
    euler m (euler m a) =
      2 * rho * (2 * rho * Dρ (Dρ a) + 2 *
        ((power s m : TrigonometricField (ringTile s)) + 1) * Dρ a) +
      (power s m : TrigonometricField (ringTile s)) ^ 2 * a := by
  rw [euler, euler, map_add, pd_mul, pd_mul, pd_mul, dρ_nat, dρ_two, dρ_rho]
  ring

variable {m : ℤ}

/-- Canonical potential profile, given normal data (axial integral for stream). -/
@[no_expose] def profile : (s : Side) → ℤ →
    TrigonometricField zTile →L[𝓒] TrigonometricField (ringTile s)
  | .inner, m => if m = 0 then primitive ∘L ((-(1 / 2) : 𝓒) • (Dz ∘L amp .inner 0))
      else amp .inner m
  | .outer, m => amp .outer m

/-- Additive adjustment to axial velocity. -/
def bias (s : Side) (m : ℤ) : TrigonometricField zTile →L[𝓒] TrigonometricField zTile :=
  if Stream s m then slice 0 ∘L amp .inner 0 else 0

lemma profile_eq (h : ¬ Stream s m) : profile s m = amp s m := by
  cases s with
  | inner => rw [profile, ite_eq_right (fun hm => h ⟨rfl, hm⟩)]
  | outer => rfl

lemma profile_stream (f : TrigonometricField zTile) :
    profile .inner 0 f = primitive ((-(1 / 2) : 𝓒) • Dz (amp .inner 0 f)) := by rfl

lemma bias_eq (h : ¬ Stream s m) (f : TrigonometricField zTile) : bias s m f = 0 := by
  rw [bias, ite_eq_right h]; rfl

lemma bias_stream (f : TrigonometricField zTile) : bias .inner 0 f = slice 0 (amp .inner 0 f) := rfl

lemma bias_liftable (s : Side) (m : ℤ) : Liftable (bias s m) := by
  rw [bias]
  split
  · exact (slice_liftable 0).comp (amp_liftable _ _)
  · exact .const _

lemma profile_liftable (s : Side) (m : ℤ) : Liftable (profile s m) := by
  by_cases h : Stream s m
  · obtain ⟨rfl, rfl⟩ := h
    exact (Liftable.prim _ boreZero).comp
      (((Liftable.pd _).comp (amp_liftable _ _)).const_smul _)
  · rw [profile_eq h]
    exact amp_liftable _ _

lemma profile_star (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    profile s (-m) (star f) = star (profile s m f) ∧
      bias s (-m) (star f) = star (bias s m f) := by
  have ha := amp_star s m f
  by_cases h : Stream s m
  · obtain ⟨rfl, rfl⟩ := h
    rw [neg_zero] at ha ⊢
    rw [profile_stream, profile_stream, bias_stream, bias_stream, ha, pd_star, primitive,
      ← boreAxis.prim_star boreZero, star_smul]
    exact ⟨by simp, rfl⟩
  · have hg : ¬ Stream s (-m) := by simpa [Stream] using h
    rw [profile_eq h, profile_eq hg, bias_eq h, bias_eq hg, star_zero]
    exact ⟨ha, rfl⟩

variable (f : TrigonometricField zTile)

lemma dρ_profile_stream :
    Dρ (profile .inner 0 f) = (-(1 / 2) : 𝓒) • Dz (amp .inner 0 f) := by
  rw [profile_stream]
  exact boreAxis.pd_prim boreZero _

/-! ## Divergence identity -/

/-- Profile of axial velocity. -/
def vertical (s : Side) (m : ℤ) (f : TrigonometricField zTile) : TrigonometricField (ringTile s) :=
  Dz (profile s m f) + fst (bias s m f)

lemma vertical_eq (h : ¬ Stream s m) : vertical s m f = Dz (amp s m f) := by
  rw [vertical, profile_eq h, bias_eq h, map_zero, add_zero]

/-- Expected axial velocity profile for stream. -/
def current : TrigonometricField (ringTile .inner) := amp .inner 0 f + rho * Dρ (amp .inner 0 f)

lemma slice_current_zero :
    slice 0 (current f) = slice 0 (amp .inner 0 f) := by
  refine TrigonometricField.ext fun z hz => ?_
  have hp : (z, 0) ∈ (ringTile .inner).dom := ⟨hz, zero_strip⟩
  rw [slice_apply _ zero_strip hz, slice_apply _ zero_strip hz, current, TrigonometricField.add_apply,
      TrigonometricField.mul_apply, rho_apply hp]
  simp

private lemma neg_twice (a : TrigonometricField (ringTile s)) :
    2 * ((-(1 / 2) : 𝓒) • a) = -a := by
  rw [two_mul, ← two_smul 𝓒, smul_smul, one_div, mul_neg,
      mul_inv_cancel₀ (by norm_num : (2 : 𝓒) ≠ 0), neg_one_smul]

private lemma dρ_current :
    Dρ (current f) = (-(1 / 2) : 𝓒) • Dz (Dz (amp .inner 0 f)) := by
  have h := amp_pde_inner 0 f
  simp only [Flat.index, ↓reduceIte, Nat.cast_one] at h
  have hd : Dz (Dz (amp .inner 0 f)) = -(2 * Dρ (current f)) := by
    rw [current, map_add, pd_mul, dρ_rho, one_mul]
    linear_combination h
  rw [hd, smul_neg, ← mul_smul_comm, neg_twice, neg_neg]

/-- Reconcile transverse-potential and stream-function definitions. -/
lemma vertical_stream : vertical .inner 0 f = current f := by
  rw [vertical, profile_stream, dz_primitive, map_smul, ← dρ_current, primitive_dρ,
      bias_stream, slice_current_zero]
  exact sub_add_cancel ..

lemma euler_stream :
    euler 0 (profile .inner 0 f) = -(rho * Dz (amp .inner 0 f)) := by
  rw [euler_zero, dρ_profile_stream, mul_comm 2 rho, mul_assoc, neg_twice, mul_neg]

private lemma radial_stream :
    euler 0 (euler 0 (profile .inner 0 f)) + 2 * rho * Dz (vertical .inner 0 f) = 0 := by
  rw [euler_stream, euler_zero, map_neg, vertical_stream, current, pd_mul, dρ_rho,
      one_mul, map_add, pd_mul, dz_rho, zero_mul, zero_add, pd_comm, mul_neg,
      neg_add_cancel]

lemma divergence (s : Side) (m : ℤ) :
    euler m (euler m (profile s m f)) - (m : TrigonometricField (ringTile s)) ^ 2 * profile s m f +
      2 * rho * Dz (vertical s m f) = 0 := by
  by_cases h : Stream s m
  · obtain ⟨rfl, rfl⟩ := h
    rw [Int.cast_zero, zero_pow (by decide), zero_mul, sub_zero, radial_stream]
  rw [profile_eq h, vertical_eq f h, euler_twice]
  cases s with
  | inner =>
    have hm : m ≠ 0 := fun hm => h ⟨rfl, hm⟩
    rw [power, sq_natAbs, add_sub_cancel_right, ← mul_add,
        ← show Flat.index m = m.natAbs from ite_eq_right hm, amp_pde_inner, mul_zero]
  | outer =>
    rw [power, Nat.cast_zero, zero_add, mul_one, zero_pow (by decide), zero_mul, add_zero,
        sub_add_eq_add_sub, ← mul_add, amp_pde_outer, sub_self]

/-! ## Wall identities -/

lemma euler_normal (s : Side) (m : ℤ) (z : 𝓡) :
    euler m (profile s m (feed s m f)) (z, 1 / 2) = flux m f z := by
  rw [euler_half]
  cases s with
  | outer =>
    rw [power, Nat.cast_zero, zero_mul, add_zero, profile_eq (by simp [Stream]), feed,
      amp_normal_outer]
  | inner =>
    rw [feed, ContinuousLinearMap.id_apply, flux_apply, power]
    split
    · subst m
      rw [Int.natAbs_zero, Nat.cast_zero, zero_mul, add_zero, dρ_profile_stream,
          dz_amp, TrigonometricField.smul_apply, smul_eq_mul, amp_normal_stream, ← mul_assoc]
      norm_num
    · rename_i hm
      rw [profile_eq (by simp [Stream, hm])]
      exact amp_normal_inner hm f z

/-- Gap between requested potential value and canonical profile at the wall. -/
def gap (s : Side) (m : ℤ) (f p : TrigonometricField zTile) :=
  p - slice (1 / 2) (profile s m (feed s m f))

/-- Hypothesis on a wall potential trace given a (possibly integrated) normal flux. -/
def Joined (s : Side) (m : ℤ) (f p : TrigonometricField zTile) : Prop :=
  ⇑(flux m p) = cmul (symWall s m) f

variable {f} {p : TrigonometricField zTile}

lemma Joined.fit (h : Joined s m f p) (hm : m ≠ 0) : gap s m f p = 0 := by
  rw [gap, sub_eq_zero, profile_eq (by simp [Stream, hm]), feed_apply hm]
  rw [Joined, flux_apply, ite_eq_right hm] at h
  exact TrigonometricField.ext fun z _ => by rw [slice_here
    (half_mem_strip _), h, amp_wall_nonzero _ hm]

/-- Compatibility ensures the gap accounts exactly for the throughflow. -/
lemma Joined.integral (h : Joined s m f p) :
    pd 1 (gap s m f p) = bias s m (feed s m f) := by
  by_cases hm : m ≠ 0
  · rw [h.fit hm, map_zero, bias_eq (by simp [Stream, hm])]
  obtain rfl := not_ne_iff.mp hm
  rw [gap, map_sub, pd_slice, sub_eq_iff_eq_add',
    ← slice_fst (b := areaTile s) (bias s 0 _) (1 / 2), ← map_add, ← vertical]
  refine TrigonometricField.ext fun z _ => ?_
  rw [Joined, flux_apply, ite_eq_left rfl] at h
  rw [h, slice_here (half_mem_strip _)]
  cases s with
  | outer =>
    rw [vertical_eq _ (by simp [Stream]), feed, flux_apply, ite_eq_left rfl, ← dz_amp, amp_wall_outer]
  | inner =>
    rw [vertical_stream, current, TrigonometricField.add_apply,
      TrigonometricField.mul_apply, rho_apply (half_mem _ z),
      map_div₀, map_one, map_ofNat, feed, ContinuousLinearMap.id_apply]
    exact (amp_wall_stream f z).symm

end

/-! ## Axial additions in Cartesian coordinates -/

variable [Scale] [ExRad]
variable {s : Side}

/-- Pull axial term into Cartesian space. -/
def line (s : Side) : TrigonometricField zTile →L[𝓒] TrigonometricField (cartTile s) :=
  pull (axial_maps s)

lemma line_apply (f : TrigonometricField zTile) {x}
    (hx : x ∈ (cartTile s).dom) : line s f x = f (x 2) :=
  pull_apply _ _ hx

lemma pd_line (s : Side) (v : AsymptoticVector3) (f : TrigonometricField zTile) :
    pd v (line s f) = line s (pd (v 2) f) :=
  pd_pull _ _ _ _ (fun _ _ => (HasRegularDerivAlongAt.id.apply 2).eqn)

lemma transverse (s : Side) (f : TrigonometricField zTile) {i : Fin 3} (hi : i ≠ 2) :
    pd (asymptoticUnitVec i) (line s f) = 0 := by
  rw [pd_line, show asymptoticUnitVec i 2 =
    0 by simp [asymptoticUnitVec, Ne.symm hi], pd_zero_dir, map_zero]

lemma line_tracks (s : Side) (m : ℤ) (f : TrigonometricField zTile) (h : m ≠ 0 → f = 0) :
    Tracks m (line s f) (fst f) := by
  intro q hq hp
  have hx : point q ∈ (cartTile s).dom := polar_mem hq hp.le ..
  by_cases hm : m ≠ 0
  · rw [h hm, map_zero, map_zero, TrigonometricField.zero_apply,
      TrigonometricField.zero_apply, mul_zero]
  obtain rfl := not_ne_iff.mp hm
  rw [line_apply _ hx, factorAt_zero, one_mul,
      fst_apply f (show (_, _) ∈ (ringTile s).dom from ⟨trivial, hq⟩)]
  rfl

lemma line_liftable (s : Side) : Liftable (line s) := Liftable.pull _

lemma line_star (s : Side) (f : TrigonometricField zTile) : line s (star f) = star (line s f) := rfl

/-! ## Construct the Cartesian fields -/

def base (m : ℤ) : TrigonometricField (cartTile s) :=
  X + (if 0 ≤ m then cI else -cI) • Y

lemma base_apply (m : ℤ) {x} (hx : x ∈ (cartTile s).dom) :
    base (s := s) m x = spinBase m x := by
  rw [base, TrigonometricField.add_apply, X_apply hx, TrigonometricField.smul_apply, Y_apply hx]
  rfl

omit [ExRad] in
lemma spin_point (m : ℤ) (q : Orbit) : spin m (point q) = factorAt .inner m q := by
  let θ := if 0 ≤ m then q.1.2 else -q.1.2
  have he : (m.natAbs : 𝓡) * θ = m * q.1.2 := by
    by_cases hm : 0 ≤ m
    · have hn : (m.natAbs : 𝓡) = m := by
        rw [← Int.cast_natCast, show (m.natAbs : ℤ) = m by omega]
      rw [hn, show θ = _ from ite_eq_left hm]
    · have hn : (m.natAbs : 𝓡) = -(m : 𝓡) := by
        rw [← Int.cast_natCast, show (m.natAbs : ℤ) = -m by omega, Int.cast_neg]
      rw [hn, show θ = _ from ite_eq_right hm, neg_mul_neg]
  have hb : spinBase m (point q) = wave θ * Polar.rad q.2 := by
    rw [spinBase, point, polar_zero, polar_one, wave_trig, Polar.rad, map_mul, map_mul]
    unfold θ
    split
    · ring
    · rw [ccos_neg, csin_neg, map_neg]
      ring
  rw [spin, hb, mul_pow, ← wave_nat_mul, he, factorAt, power]

private lemma inv_radius_fit :
    (cartTile .outer).Fits (fun x => ((Polar.rad (area x))⁻¹ : 𝓡)) := by
  have h {x} (hx : x ∈ (cartTile .outer).dom) := half_before_pos hx.1
  have hp {x} (hx : x ∈ (cartTile .outer).dom) := (Polar.rad_pos (h hx)).ne'
  have hr : RegularOn (fun x => Polar.rad (area x)) (cartTile .outer).dom :=
    ((RegularOn.const 2).mul (Asymptotic.RegOn.area RegularOn.id)).csqrt
      fun _ hx => mul_pos zero_lt_two (h hx)
  refine ⟨(hr.inv (fun _ => hp)).ofReal, 1, fun x hx => ?_⟩
  have ha : 1 ≤ ‖area x‖ := norm_ge_of_half_before hx.1
  have hj := (area_jet x).mono (show swing (area x) ≤ ‖area x‖ by
    rw [swing, max_eq_right ha]
    exact mul_le_of_le_one_left (norm_nonneg _) depth_lt.le)
  refine (((Asymptotic.CJet.rad (hj.cjet le_rfl) (h hx)).inv (hp hx) le_rfl).mono ?_).ofReal
  rw [Polar.norm_rad (h hx).le]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ha)

private def invRadius : TrigonometricField (cartTile .outer) := of _ inv_radius_fit

private def outerPhase (m : ℤ) : TrigonometricField (cartTile .outer) :=
  base m ^ m.natAbs * invRadius ^ m.natAbs

private lemma outer_phase (m : ℤ) (q : Orbit) (hq : q.2 ∈ strip .outer) (hp : 0 < q.2) :
    outerPhase m (point q) = factorAt .outer m q := by
  have hx : point q ∈ (cartTile .outer).dom := polar_mem hq hp.le ..
  rw [outerPhase, TrigonometricField.mul_apply, TrigonometricField.pow_apply,
    TrigonometricField.pow_apply, base_apply m hx,
      invRadius, of_apply _ _ hx, area_point q hp.le, ← spin, spin_point,
      factorAt, power, factorAt, power, pow_zero, mul_assoc, ← mul_pow, ← map_mul]
  rw [mul_inv_cancel₀ (Polar.rad_pos hp).ne', map_one, one_pow]

/-- Area substitution in the bore. -/
def fillBore : TrigonometricField (ringTile .inner) →L[𝓒] TrigonometricField (cartTile .inner) :=
  pull (.prodMk (axial_maps _) area_maps)

lemma fillBore_apply (a : TrigonometricField (ringTile .inner)) {x} (hx : x ∈ (cartTile .inner).dom) :
    fillBore a x = a (x 2, area x) := pull_apply _ _ hx

lemma pd_fillBore (a : TrigonometricField (ringTile .inner)) (v : AsymptoticVector3)
    {x} (hx : x ∈ (cartTile .inner).dom) :
    pd v (fillBore a) x = pd (v 2, dArea x v) a (x 2, area x) := by
  rw [fillBore, pd_pull_apply _ _ _ hx,
    ((HasRegularDerivAlongAt.id.apply 2).prod (Asymptotic.CDAt.area HasRegularDerivAlongAt.id)).eqn]

lemma dz_fill (a : TrigonometricField (ringTile .inner)) : DZ (fillBore a) = fillBore (Dz a) := by
  refine TrigonometricField.ext fun x hx => ?_
  rw [pd_fillBore a _ hx, fillBore_apply _ hx]
  simp [dArea, asymptoticUnitVec]

lemma transverse_fill (a : TrigonometricField (ringTile .inner)) {i : Fin 3} (hi : i ≠ 2) {x}
    (hx : x ∈ (cartTile .inner).dom) :
    pd (asymptoticUnitVec i) (fillBore a) x = Dρ a (x 2, area x) * x i := by
  have he : (asymptoticUnitVec i 2, dArea x (asymptoticUnitVec i)) = x i • ((0, 1) : 𝓡 × 𝓡) := by
    fin_cases i
    · ext <;> simp [dArea, asymptoticUnitVec]
    · ext <;> simp [dArea, asymptoticUnitVec]
    · contradiction
  rw [pd_fillBore _ _ hx, he, pd_smul_dir, TrigonometricField.smul_apply, Algebra.smul_def, mul_comm]

/-- Canonical potential; add throughflow in the stream sector for velocity. -/
@[no_expose] def single : (s : Side) → ℤ →
    TrigonometricField zTile →L[𝓒] TrigonometricField (cartTile s)
  | .inner, m => ContinuousLinearMap.mul 𝓒 _ (base m ^ m.natAbs) ∘L fillBore ∘L profile .inner m
  | .outer, m => ContinuousLinearMap.mul 𝓒 _ (outerPhase m) ∘L (cartSampler .outer m).readout

lemma single_bore (m : ℤ) (f : TrigonometricField zTile) :
    single .inner m f = base m ^ m.natAbs * fillBore (profile .inner m f) := by rfl

lemma single_stream (f : TrigonometricField zTile) :
    single .inner 0 f = fillBore (profile .inner 0 f) := by
  rw [single_bore, Int.natAbs_zero, pow_zero, one_mul]

lemma single_liftable (s : Side) (m : ℤ) : Liftable (single s m) := by
  cases s with
  | inner =>
    have h : Liftable fillBore := Liftable.pull _
    exact (h.comp (profile_liftable _ m)).const_mul _
  | outer => exact (cartSampler .outer m).liftable.const_mul _

lemma single_point (m : ℤ) (f : TrigonometricField zTile)
    (q : Orbit) (hq : q.2 ∈ strip s) (hp : 0 ≤ q.2) :
    single s m f (point q) = factorAt s m q * profile s m f (q.1.1, q.2) := by
  cases s with
  | inner =>
    have hx : point q ∈ (cartTile .inner).dom := polar_mem hq hp ..
    rw [single_bore, TrigonometricField.mul_apply,
      TrigonometricField.pow_apply, base_apply m hx, fillBore_apply _ hx,
        ← spin, spin_point, area_point q hp]
    rfl
  | outer =>
    have hx : point q ∈ (cartTile .outer).dom := polar_mem hq hp ..
    change (outerPhase m * (cartSampler .outer m).readout f) (point q) = _
    rw [TrigonometricField.mul_apply, outer_phase m q hq (half_before_pos hq.1), cart_amp _ _ hx,
      area_point q hp, profile_eq (by simp [Stream])]
    rfl

lemma single_tracks (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    Tracks m (single s m f) (profile s m f) :=
  fun q hq hp => single_point _ _ q hq hp.le

lemma single_star (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    single s (-m) (star f) = star (single s m f) := by
  have h := single_tracks s (-m) (star f)
  rw [(profile_star ..).1] at h
  exact h.unique (single_tracks s m f).star

/-! ## Div-curl fields -/

/-- Canonical velocity component. Input: normal datum, integrated for stream. -/
def speed (s : Side) (m : ℤ) (i : Fin 3) :
    TrigonometricField zTile →L[𝓒] TrigonometricField (cartTile s) :=
  pd (asymptoticUnitVec i) ∘L single s m + (if i = 2 then line s ∘L bias s m else 0)

lemma speed_liftable (s : Side) (m : ℤ) (i : Fin 3) : Liftable (speed s m i) := by
  have h := (Liftable.pd (asymptoticUnitVec i)).comp (single_liftable s m)
  rw [speed]
  split
  · exact h.add ((line_liftable _).comp (bias_liftable s m))
  · rw [add_zero]
    exact h

lemma speed_eq (s : Side) (m : ℤ) (i : Fin 3) (f : TrigonometricField zTile) :
    speed s m i f = pd (asymptoticUnitVec i) (single s m f) +
      (if i = 2 then line s (bias s m f) else 0) := by
  rw [speed]
  split <;> rfl

lemma speed_star_field (s : Side) (m : ℤ) (i : Fin 3) (f : TrigonometricField zTile) :
    speed s (-m) i (star f) = star (speed s m i f) := by
  rw [speed_eq, speed_eq, single_star, pd_star, (profile_star ..).2, line_star, star_add]
  split
  · rfl
  · rw [star_zero]

lemma speed_nonzero (s : Side) {m : ℤ} (hm : m ≠ 0) (i : Fin 3) (f : TrigonometricField zTile) :
    speed s m i f = pd (asymptoticUnitVec i) (single s m f) := by
  rw [speed_eq, bias_eq (by simp [Stream, hm]), map_zero, ite_self, add_zero]

lemma speed_X (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    speed s m 0 f = DX (single s m f) := by
  rw [speed_eq, ite_eq_right (by decide), add_zero]

lemma speed_Y (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    speed s m 1 f = DY (single s m f) := by
  rw [speed_eq, ite_eq_right (by decide), add_zero]

lemma vertical_tracks (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    Tracks m (speed s m 2 f) (vertical s m f) := by
  rw [speed_eq, ite_eq_left rfl, vertical]
  exact (single_tracks s m f).axial_deriv.add (line_tracks _ _ _ fun hm =>
    bias_eq (by simp [Stream, hm]) f)

lemma single_div (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    DX (speed s m 0 f) + DY (speed s m 1 f) + DZ (speed s m 2 f) = 0 := by
  rw [speed_X, speed_Y]
  exact (single_tracks s m f).divergence (vertical_tracks s m f) (divergence ..)

lemma single_curl (s : Side) (m : ℤ) (i j : Fin 3) (f : TrigonometricField zTile) :
    pd (asymptoticUnitVec i) (speed s m j f) = pd (asymptoticUnitVec j) (speed s m i f) := by
  by_cases he : i = j
  · rw [he]
  rw [speed_eq, speed_eq, map_add, map_add, pd_comm]
  split
  · rename_i hj
    have hi : i ≠ 2 := hj ▸ he
    rw [ite_eq_right hi, transverse _ _ hi, map_zero]
  · rename_i hj
    rw [map_zero]
    split
    · rw [transverse _ _ hj]
    · rw [map_zero]

/-! ## Velocity shape in bore -/

lemma speed_stream (f : TrigonometricField zTile) :
    speed .inner 0 2 f = fillBore (current f) := by
  have h := vertical_tracks .inner 0 f
  rw [vertical_stream] at h
  refine h.unique (fun q hq hp => ?_)
  have hx : point q ∈ (cartTile .inner).dom := polar_mem hq hp.le ..
  rw [fillBore_apply _ hx, area_point q hp.le, factorAt_zero, one_mul]
  rfl

private lemma shape_stream (f : TrigonometricField zTile) {x} (hx : x ∈ (cartTile .inner).dom)
    (i : Fin 3) :
    speed .inner 0 i f x = shapeVel 0 (shapeH 0 f) x i := by
  let a := amp .inner 0 f
  have hp : (x 2, area x) ∈ (ringTile .inner).dom := ⟨trivial, hx⟩
  have he : a =ᶠ[𝓝 (x 2, area x)] shapeH 0 f := by
    filter_upwards [(ringTile .inner).isOpen.mem_nhds hp] with p hp
    exact amp_apply _ _ hp.2 p.1
  have hd (v) : dirDerivWithin univ v (shapeH 0 f) (x 2, area x) = pd v a (x 2, area x) :=
    (pd_germ hp he v).symm
  rw [shapeVel, ite_eq_left rfl]
  rw [hd, hd, ← he.self_of_nhds]
  have hs : Dρ (profile .inner 0 f) (x 2, area x) = -Dz a (x 2, area x) / 2 := by
    rw [dρ_profile_stream, TrigonometricField.smul_apply, smul_eq_mul]
    dsimp only [a]
    ring
  fin_cases i
  · change speed _ _ 0 _ _ = _
    rw [speed_X, single_stream, transverse_fill _ (by decide) hx, hs]
    rfl
  · change speed _ _ 1 _ _ = _
    rw [speed_Y, single_stream, transverse_fill _ (by decide) hx, hs]
    rfl
  · change speed _ _ 2 _ _ = _
    rw [speed_stream, fillBore_apply _ hx, current,
      TrigonometricField.add_apply, TrigonometricField.mul_apply, rho_apply hp]
    rfl

lemma single_shape (m : ℤ) (f : TrigonometricField zTile)
    {x} (hx : x ∈ (cartTile .inner).dom) (i : Fin 3) :
    speed .inner m i f x = shapeVel m (shapeH m f) x i := by
  by_cases hm : m = 0
  · subst m
    exact shape_stream f hx i
  have he : single .inner m f =ᶠ[𝓝 x] (fun y => spin m y * shapeH m f (y 2, area y)) := by
    filter_upwards [(cartTile .inner).isOpen.mem_nhds hx] with y hy
    rw [single_bore, TrigonometricField.mul_apply,
      TrigonometricField.pow_apply, base_apply m hy, fillBore_apply _ hy,
        profile_eq (by simp [Stream, hm]), amp_apply m f hy]
    rfl
  rw [speed_nonzero _ hm, shapeVel, ite_eq_right hm, cgrad_eq _ hx he]

/-! ## Potential when given both traces -/

/-- Portion of the potential constructed from relaxed normal data. -/
@[no_expose] def relative (s : Side) (m : ℤ) :
    TrigonometricField zTile →L[𝓒] TrigonometricField (cartTile s) :=
  (single s m - line s ∘L slice (1 / 2) ∘L profile s m) ∘L feed s m

lemma relative_eq (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    relative s m f = single s m (feed s m f) - line s (slice (1 / 2) (profile s m (feed s m f))) := by
  rfl

lemma relative_star (s : Side) (m : ℤ) (f : TrigonometricField zTile) :
    relative s (-m) (star f) = star (relative s m f) := by
  rw [relative_eq, relative_eq, feed_star, single_star, (profile_star ..).1, star_sub]
  rfl

lemma relative_liftable (s : Side) (m : ℤ) : Liftable (relative s m) :=
  ((single_liftable s m).sub ((line_liftable _).comp
    ((slice_liftable _).comp (profile_liftable s m)))).comp (feed_liftable _ _)

/-- Full potential. -/
def total (s : Side) (m : ℤ) (f p : TrigonometricField zTile) :=
  relative s m f + line s p

lemma total_eq (s : Side) (m : ℤ) (f p : TrigonometricField zTile) :
    total s m f p = single s m (feed s m f) + line s (gap s m f p) := by
  rw [total, relative_eq, gap, map_sub, sub_add_eq_add_sub, add_sub_assoc]

variable {m : ℤ} {f p : TrigonometricField zTile}

lemma Joined.grad (h : Joined s m f p) (i : Fin 3) :
    pd (asymptoticUnitVec i) (total s m f p) = speed s m i (feed s m f) := by
  rw [total_eq, map_add, speed_eq]
  split
  · rename_i hi; subst i
    rw [pd_line, show asymptoticUnitVec 2 (2 : Fin 3) = 1 from rfl, h.integral]
  · rw [transverse _ _ ‹_›]

lemma Joined.lap_zero (h : Joined s m f p) : lap (total s m f p) = 0 := by
  rw [lap_eq, h.grad, h.grad, h.grad, single_div]

lemma Joined.dirichlet (h : Joined s m f p) (z θ : 𝓡) :
    total s m f p (polar z θ (1 / 2)) = wave (m * θ) * p z := by
  rw [total_eq, TrigonometricField.add_apply,
    (single_tracks _ _ _).half, (line_tracks _ _ _ h.fit).half,
    fst_apply _ (half_mem _ z), ← mul_add, gap,
      TrigonometricField.sub_apply, slice_here (half_mem_strip _),
    add_sub_cancel]

lemma total_neumann (s : Side) (m : ℤ) (f p : TrigonometricField zTile) (z θ : 𝓡) :
    dilation (total s m f p) (polar z θ (1 / 2)) = wave (m * θ) * flux m f z := by
  rw [total_eq, dilation, map_add, map_add,
      transverse _ _ (by decide), transverse _ _ (by decide), add_zero, add_zero,
      ← dilation, (single_tracks _ _ _).radial_deriv.half, euler_normal]

end HarmonicTransfer.PhysicalExtension

end

end OAI.MathematicalPhysics.NavierStokes
