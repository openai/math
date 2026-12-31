module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Axle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Flight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heng
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Cellar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Velocity of unit gliders

We estimate velocity of the gliding pencils in the nominal
metric of a year. Control of momentum is recorded in the
interface for the glider flights. We need velocity too,
especially to check orientation, aperture and elapsed times
in the incidence argument.

* `Tack`: extract some geodesic controls. `Sight`: aperture.
* `Bearing`: compare momentum and velocity to references in
  the stationary geometry. Time in particular can be tested
  very directly there.
* `Aligned`: calibrate a trajectory; have quantitative
  preservation of sight.
* In particular this verifies `Axle`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

set_option autoImplicit false

public section
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast
noncomputable section
open scoped KArith

/-!
# The unit rides from the launch tables

Reading geodesic estimates on the glider tables in ordinary
launch coordinates with no modulation. In particular,
liftability along a single label and joint stability in a
family of nominal metrics.
-/

section

open ZoomCalc Set Geod DSL T.Glide

variable [Zoom]

namespace Tack

section
variable [ShootAPI]
variable {p : ℝ} {w : Scale} {d : Guide K} {a : Coord K}

theorem hol (ha : d.Ready p w a) :
    Hol d.ride (disc (Geod.fee p) a) := by
  have h : Hol (fun x => d.ride x - (d.Z a, 0)) (disc (Geod.fee p) a) :=
    ha.ride_fair.fst.hol
  simpa only [sub_add_cancel] using h.add (Hol.const (d.Z a, 0))

theorem atZ (ha : d.Ready p w a) : HolAt d.ride a := ⟨_, hol ha⟩

theorem null (ha : d.Ready p w a) :
    (d.ride a).2 ⬝ᵥ d.heading a = 0 :=
  (ha.ride_pull (0, 1)).trans (dotProduct_zero _)

variable [ArcTheory]

theorem heading (ha : d.Ready p w a) :
    d.heading a = Geod.vel d.g (d.ride a) :=
  (((atZ ha).hasDifZ _).congr_value ha.ride_time).fst.difZ

end

theorem lifts {p : ℝ} {w : Scale} {d : Guide K} {l : Launch K} {T : K} (hT : 0 ≤ T)
    (ha : d.Ready p w (l, -T)) (hb : d.Ready p w (l, T)) :
    LiftsOn (fun t => d.ride (l, t)) (Icc (-T) T) := by
  let f t := d.ride (l, t)
  have fa : LiftsOn f (uIcc 0 (-T)) := ha.safe.reach.lifts
  have fb : LiftsOn f (uIcc 0 T) := hb.safe.reach.lifts
  rw [uIcc_of_ge (neg_nonpos.mpr hT)] at fa
  have lo : LiftsOn (fun t => f (min t 0)) (Icc (-T) T) :=
    fa.comp (LiftsOn.id.min (.const _))
      (fun _ ht => ⟨le_min ht.1 (neg_nonpos.mpr hT), min_le_right ..⟩)
  have hi : LiftsOn (fun t => f (max t 0)) (Icc (-T) T) :=
    fb.comp (LiftsOn.id.max (.const _))
      (fun _ ht => Icc_subset_uIcc ⟨le_max_right .., max_le ht.2 hT⟩)
  refine ((lo.add hi).sub (.const (f 0))).congr (fun t _ => ?_)
  change f _ + f _ - _ = f t
  rcases le_total t 0 with h|h
  · rw [min_eq_left h, max_eq_right h, add_sub_cancel_right]
  · rw [min_eq_right h, max_eq_left h, add_sub_cancel_left]

variable [Request] [Design] [Block]
variable {p dw : ℝ} {h : Hall K} {m : Model} {b : Table K} {a : Coord K}

theorem unit {g : Background K} (e) (ho : Operates h dw m b)
    (hg : Air h p g) (hp : 0 ≤ p) (hf : 100 * fare dw ≤ p)
    (ha : Base h a.1) (ht : |a.2| ≤ 10) :
    (b.unit h e g).Ready p (scale h) a := by
  have hb : Board h dw g 1 p a :=
    { fare := hf
      base := ha
      time := ht
      air := hg
      smooth := FairZ.one.mono (by positivity)
      norm := show (1 : K) ∈ _ from ⟨by norm_num, by norm_num⟩ }
  exact (ho.shoot e hb).ready

variable {g : K → Background K} {e : Bool} {v : K}

omit [Request] [Design] [Block]

theorem joint (ha : (b.unit h e (g v)).Ready p (scale h) a)
    (lift : Lifts (Function.uncurry g))
    (fair : ∀ x, FairZ p x (Function.uncurry g)) :
    Guide.Joint p (fun z => b.unit h e (g z)) v a where
  launch := ha.wide.pull (g := Prod.snd) Hol.id.snd (fun _ hx => (mem_disc.mp hx).snd)
  metric := {
    fair := fun _ _ => fair _
    lifts := fun v' _ => lift.comp ((LiftsOn.const v').pair LiftsOn.id) (mapsTo_univ ..)
  }

theorem compare [ShootAPI] [ArcTheory]
    (ha : (b.unit h e (g v)).Ready p (scale h) a)
    (lift : Lifts (Function.uncurry g))
    (fair : ∀ x, FairZ p x (Function.uncurry g))
    {v' a'} {q : ℝ} (hq : Geod.fee p < q)
    (hv : Price q (v' - v)) (hd : Price q (a' - a)) :
    Price (q - 2 * Geod.fee p)
      ((b.unit h e (g v')).ride a' - (b.unit h e (g v)).ride a) := by
  have hf := ha.ride_joint (d := fun z => b.unit h e (g z)) (joint ha lift fair)
  have he := hf.fst.price_sub (y := (v', a')) ((hv.pair hd).high hq) (hv.pair hd)
  simpa only [Guide.report, sub_sub_sub_cancel_right] using he

end Tack

end

/-!
# Stability of the glider direction tests

We specialize to the glider aperture, here with the momentum
sign giving inclination near +1. Perturbations through flights
must preserve the tests. The input here is proximity to a
reference direction as well as the tests for that direction.
-/

section
open ZoomCalc ZoomCalc.Cart
open Set Hall

variable [Zoom]
variable {h : Hall K} {x y : K4} {ξ ζ : KV 3}

/-! ## Size facts -/

section
variable [GenericTheory]
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem size_symm (x y : A) : size (x-y) = size (y-x) := by
  rw [← neg_sub, size_neg]

theorem size_triangle (x y z : A) : size (x-z) ≤ size (x-y) + size (y-z) :=
  sub_add_sub_cancel x y z ▸ size_add_le ..

theorem size_apply {n} (x : KV n) (i : Fin n) : |x i| ≤ size x := by
  have h := abs_coord_le_size x
  exact h ⟨i, ()⟩

theorem size_of {n} {x : KV n} {r} (hr : 0 ≤ r) (hx : ∀ i, |x i| ≤ r) :
    size x ≤ r :=
  size_le_iff.mpr ⟨hr, fun i => hx i.1⟩

theorem size_ksp (x : K4) : size (ksp x) ≤ size x :=
  size_of (size_nonneg _) (fun i => size_apply _ i.succ)

theorem size_le_krad {n} (x : KV n) : size x ≤ krad x :=
  size_of (krad_nonneg _) (abs_le_krad _)

theorem krad_le (ξ : KV 3) : krad ξ ≤ 2 * size ξ := by
  refine le_of_sq_le_sq ?_ (by karith [size_nonneg ξ])
  rw [krad_sq, dotProduct, Fin.sum_univ_three]
  have g i := sq_le_sq.mpr ((size_apply ξ i).trans (le_abs_self _))
  karith [g 0, g 1, g 2, sq_nonneg (size ξ)]

theorem yaw_size (ξ : KV 3) : size (yaw ξ) ≤ 1 := by
  by_cases h : ξ = 0
  · rw [h, yaw, smul_zero, size_zero]
    exact zero_le_one
  exact (size_le_krad _).trans_eq (krad_yaw h)

theorem yaw_est (ξ ζ : KV 3) : krad ξ * size (yaw ξ - yaw ζ) ≤ 3 * size (ξ-ζ) := by
  rw [← abs_of_nonneg (krad_nonneg ξ), ← size_smul, smul_sub, unyaw]
  refine (size_triangle _ ζ _).trans ?_
  have e : ζ - krad ξ • yaw ζ = (krad ζ - krad ξ) • yaw ζ := by rw [sub_smul, unyaw]
  rw [e, size_smul, abs_sub_comm]
  karith [mul_le_of_le_one_right (abs_nonneg (krad ξ-krad ζ)) (yaw_size ζ),
    (abs_krad_sub_krad_le ξ ζ).trans (krad_le _)]

end

/-! ## Test coordinates -/

theorem length_eq (ξ : KV 3) : length ξ = krad ξ := (krad_def _).symm

theorem radius_eq (x : K4) : radius x = krad (ksp x) := length_eq _

theorem radius_lip [GenericTheory] (x y : K4) : |radius x - radius y| ≤ 2 * size (x-y) := by
  rw [radius_eq, radius_eq]
  exact ((abs_krad_sub_krad_le _ _).trans (krad_le _)).trans
    (mul_le_mul_of_nonneg_left (size_ksp (x-y)) (by karith))

private def wedge (ξ ζ : KV 3) := ξ 1 * ζ 0 - ξ 0 * ζ 1

private theorem radial_eq (x : K4) (ξ) : radial x ξ = yaw (ksp x) ⬝ᵥ yaw ξ := by
  rw [radial, yaw, yaw, radius_eq, length_eq, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  change ((ksp x ⬝ᵥ ξ) * _) = _
  karith

private theorem inc_eq (x : K4) (ξ) : inclination x ξ = wedge (yaw (ksp x)) (yaw ξ) := by
  rw [inclination, wedge, yaw, yaw, radius_eq, length_eq, div_eq_mul_inv, mul_inv_rev]
  simp only [Pi.smul_apply, smul_eq_mul]
  change (- (ksp x 0 * ξ 1 - ksp x 1 * ξ 0) * _) = _
  karith

theorem yaw_neg (ξ : KV 3) : yaw (-ξ) = -yaw ξ := by
  rw [yaw, yaw, krad_neg, smul_neg]

theorem radial_neg (x : K4) (ξ) : radial x (-ξ) = -radial x ξ := by
  rw [radial_eq, yaw_neg, dotProduct_neg, radial_eq]

theorem inc_neg (x : K4) (ξ) : inclination x (-ξ) = -inclination x ξ := by
  rw [inc_eq, yaw_neg, inc_eq, wedge, wedge, Pi.neg_apply, Pi.neg_apply]
  karith

theorem angular_lip [GenericTheory] {r : K} (hr : 1 ≤ radius x)
    (hx : size (x-y) ≤ r) (hd : size (yaw ξ - yaw ζ) ≤ r) :
    |radial x ξ - radial y ζ| ≤ 12*r ∧
      |inclination x ξ - inclination y ζ| ≤ 12*r := by
  rw [radial_eq, radial_eq, inc_eq, inc_eq]
  rw [radius_eq] at hr
  have hy : size (yaw (ksp x) - yaw (ksp y)) ≤ 3*r :=
    ((le_mul_of_one_le_left (size_nonneg _) hr).trans (yaw_est _ _)).trans
      (mul_le_mul_of_nonneg_left ((size_ksp (x-y)).trans hx) (by karith))
  generalize ksp x = a, ksp y = b at *
  have t (i j) : |yaw a i * yaw ξ j - yaw b i * yaw ζ j| ≤ 4*r := by
    refine (abs_sub_le _ (yaw b i * yaw ξ j) _).trans ?_
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    refine (add_le_add ?_ ?_).trans (show 3*r + r ≤ 4*r from by karith)
    · exact (mul_le_of_le_one_right (abs_nonneg _)
        ((size_apply _ j).trans (yaw_size ξ))).trans ((size_apply _ i).trans hy)
    · exact (mul_le_of_le_one_left (abs_nonneg _)
        ((size_apply _ i).trans (yaw_size b))).trans ((size_apply _ j).trans hd)
  constructor
  · rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib, Fin.sum_univ_three]
    refine (abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add (t ..) (t ..))) (t ..) |>.trans (by karith))
  · rw [wedge, wedge, sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (t ..) (t ..)).trans
      (by karith [(size_nonneg _).trans hx]))

/-- Both ridge radius and angles as in the glider scanner tests,
specifying even the orientation. -/
structure Sight (h : Hall K) (x : K4) (ξ : KV 3) (b : K) : Prop where
  ridge : |h.R x - 0.005| ≤ b
  radial : |radial x ξ| / h.s ≤ b
  inc : |inclination x ξ - 1| ≤ b

namespace Sight

variable {b c : K}

theorem weaken (g : Sight h x ξ b) (e : b ≤ c) : Sight h x ξ c :=
  ⟨g.ridge.trans e, g.radial.trans e, g.inc.trans e⟩

theorem radius_close (hr : |h.R x - 0.005| ≤ b) (hb : b ≤ 0.001)
    (hs : 0 < h.s) (hs₁ : h.s ≤ 1) :
    radius x ∈ Icc 3 3.006 := by
  obtain ⟨lo, hi⟩ := abs_le.mp (hr.trans hb)
  have h₁ : 0 ≤ h.R x := by karith [lo]
  have h₂ : h.R x ≤ 0.006 := by karith [hi]
  rw [R, le_div_iff₀ hs] at h₁
  rw [R, div_le_iff₀ hs] at h₂
  exact ⟨by karith [h₁], by karith [h₂, hs₁]⟩

theorem nearby [GenericTheory] (g : Sight h x ξ b) (hb : b ≤ 0.001)
    (hs : 0 < h.s) (hs₁ : h.s ≤ 1) {r : K} (hx : size (x-y) ≤ h.s*r)
    (hd : size (yaw ξ - yaw ζ) ≤ h.s*r)
    (hc : b + 12*r ≤ c) : Sight h y ζ c := by
  have ha := (radius_close g.ridge hb hs hs₁).1
  obtain ⟨u, v⟩ := angular_lip ((show (1 : K) ≤ 3 from by karith).trans ha) hx hd
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right ((size_nonneg _).trans hx) hs
  constructor
  · refine (abs_sub_le _ (h.R x) _).trans ?_
    rw [abs_sub_comm]
    have : |h.R x - h.R y| ≤ 2*r := by
      rw [R, R, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hs, div_le_iff₀ hs]
      karith [radius_lip x y, hx]
    karith [this, g.ridge, hr, hc]
  · rw [div_le_iff₀ hs]
    have k := abs_abs_sub_abs_le_abs_sub (Hall.radial x ξ) (Hall.radial y ζ)
    karith [(abs_le.mp (k.trans u)).1, (div_le_iff₀ hs).mp g.radial,
      mul_le_mul_of_nonneg_right hc hs.le]
  · refine (abs_sub_le _ (inclination x ξ) _).trans ?_
    rw [abs_sub_comm]
    karith [v, mul_le_of_le_one_left hr hs₁, g.inc, hc]

theorem cone (g : Sight h x (-ξ) b) (e : b ≤ c) (hne : ξ ≠ 0) : h.Cone c x ξ := by
  have u := g.radial
  have v := g.inc
  rw [radial_neg, abs_neg] at u
  rw [inc_neg] at v
  refine ⟨hne, max_le (u.trans e) ((min_le_right ..).trans (max_le ?_ ?_))⟩
  · rw [show (1:K)/200 = 0.005 from by karith]
    exact g.ridge.trans e
  · karith [(abs_le.mp v).1, neg_le_abs (inclination x ξ), e]

theorem dot_small (g : Sight h x ξ b) (hb : b ≤ 0.001)
    (hs : 0 < h.s) (hs₁ : h.s ≤ 1) (hne : ξ ≠ 0) :
    |ksp x ⬝ᵥ ξ| ≤ 0.01 * krad ξ := by
  have hr := radius_close g.ridge hb hs hs₁
  have hp : 0 < radius x := by karith [hr.1]
  have hξ := krad_pos_iff.mpr hne
  have hrad := (div_le_iff₀ hs).mp (g.radial.trans hb)
  have u : |Hall.radial x ξ| ≤ 0.001 := by karith [hrad, hs₁]
  rw [Hall.radial, abs_div, length_eq, abs_of_pos (mul_pos hp hξ),
    div_le_iff₀ (mul_pos hp hξ)] at u
  refine u.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by karith [hr.2]) hξ.le

theorem peg (g : Sight h x ξ b) (hb : b ≤ 0.001)
    (hs : 0 < h.s) (hs₁ : h.s ≤ 1) {p : K} (hp : 0 < p)
    (lo : 0.54 * krad ξ ≤ p) (hi : p ≤ 0.61 * krad ξ) :
    pPhi x ξ / p ∈ Icc (-6) (-4) := by
  obtain ⟨r₁, r₂⟩ := radius_close g.ridge hb hs hs₁
  have hr : 0 < radius x := by karith [r₁]
  have hξ : 0 < krad ξ := by karith [hi, hp]
  obtain ⟨i, j⟩ := abs_le.mp (g.inc.trans hb)
  have u : 0.999 ≤ inclination x ξ := by karith [i]
  have v : inclination x ξ ≤ 1.001 := by karith [j]
  rw [inclination, length_eq, le_div_iff₀ (mul_pos hr hξ)] at u
  rw [inclination, length_eq, div_le_iff₀ (mul_pos hr hξ)] at v
  refine ⟨(le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · karith [v, r₂*hξ, hξ, lo]
  · karith [u, r₁*hξ, hξ, hi]

end Sight
end

/-! ## Flight bearings -/

section
open scoped ZoomCalc.KGrow

open ZoomCalc ZoomCalc.Cart Geod Set DSL Silo T.Glide
open scoped Matrix

variable [Zoom]

/-! ## Elementary estimates -/

section
variable [GenericTheory]

section
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
theorem size_pair {x : A × B} {r} :
    size x ≤ r ↔ size x.1 ≤ r ∧ size x.2 ≤ r := by
  rw [size_le_iff, size_le_iff, size_le_iff]
  constructor
  · exact fun h => ⟨⟨h.1, fun i => h.2 (.inl i)⟩, ⟨h.1, fun i => h.2 (.inr i)⟩⟩
  · rintro ⟨h, k⟩
    refine ⟨h.1, ?_⟩
    rintro (i|i)
    exact h.2 i
    exact k.2 i
end

theorem size_mv (A : KMat 4 4) (x : K4) : size (A *ᵥ x) ≤ 4*(size A*size x) := by
  have h := abs_coord_le_size A
  refine size_of (mul_nonneg (by karith) (mul_nonneg (size_nonneg _) (size_nonneg _)))
    (fun i => ?_)
  change |∑ j, A i j * x j| ≤ _
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have b (j) : |A i j * x j| ≤ size A * size x := by
    rw [abs_mul]
    exact mul_le_mul (h ⟨i, j, ()⟩) (size_apply _ _) (abs_nonneg _) (size_nonneg _)
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => b j))

theorem transfer {A B : KMat 4 4} (h : A.det ≠ 0) (w v : K4) :
    size (w-v) ≤ 4 * (size A⁻¹ *
      (size (A *ᵥ w - B *ᵥ v) + 4 * (size (B-A) * size v))) := by
  have e : A⁻¹ *ᵥ (A *ᵥ w - B *ᵥ v + (B-A) *ᵥ v) = w-v := by
    rw [Matrix.sub_mulVec, sub_add_sub_cancel, ← Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  rw [← e]
  refine (size_mv ..).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((size_add_le ..).trans (add_le_add le_rfl (size_mv ..))) (size_nonneg _)) (by karith))

theorem lip_metric [IntegrationTheory] [ArcTheory] {g : Background K}
    {x y : K4} {C r : K}
    (hl : Lifts g) (hd : ∀ z, HolAt g z)
    (hr : 0 < r) (h : size (x-y) ≤ r) (hc : 0 ≤ C)
    (hb : ∀ z, size (z-y) ≤ r → ∀ v, size v ≤ 1 → size (difZ g z v) ≤ C) :
    size (g x - g y) ≤ C*r := by
  let v := r⁻¹ • (x-y)
  have hv : size v ≤ 1 := by
    rw [show v = _ from rfl, size_smul, abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left h (inv_pos.mpr hr).le).trans_eq
      (inv_mul_cancel₀ hr.ne')
  let f (t : K) := y + t • v
  have df t : HasDifZ f t 1 v :=
    ((HasDifZ.const y).add (HasDifZ.id.smul (.const v))).congr_value (by simp)
  have lf : LiftsOn (fun t => g (f t)) (Icc 0 r) :=
    hl.comp ((.const y : LiftsOn _ _).add (.smul .id (.const v))) (mapsTo_univ ..)
  refine size_le_iff.mpr ⟨mul_nonneg hc hr.le, ?_⟩
  rintro ⟨i, j, _⟩
  change |g x i j - g y i j| ≤ _
  obtain ⟨t, ht, e⟩ := mean_valueZ hr ((lf.apply i).apply j)
    (f' := fun t => difZ g (f t) v i j)
    (fun t _ => (((df t).comp (hd _)).apply i).apply j)
  have ft : size (f t - y) ≤ r := by
    dsimp only [f]
    rw [add_sub_cancel_left, size_smul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_right ht.1.le hv).trans ht.2.le
  rw [sub_zero, show f 0 = y by simp [f], show f r = x by simp [f, v, smul_inv_smul₀ hr.ne']] at e
  rw [e, abs_mul, abs_of_pos hr]
  have c := abs_coord_le_size (difZ g (f t) v)
  exact mul_le_mul_of_nonneg_right ((c ⟨i, j, ()⟩).trans (hb _ ft _ hv)) hr.le

end

/-! ## The reference direction -/

section

@[expose] def tangent (b : Spine K) (q : KV 4) :=
  difZ b.chart q (b.vel q)

variable [ArcTheory]
variable {b : Spine K} {w : ℝ} (h : b.Regular w) {q : KV 4} (hq : q ∈ b.band)
include h hq

theorem test_eq : b.testCov q = ksp (-(b.gCart (b.chart q) *ᵥ tangent b q)) := by
  rw [Spine.testCov, T.Glide.jac_mulVec (show HolAt b.chart q from ⟨_, h.chart_reg.hol _ hq⟩)]
  rfl

theorem tangent_time : tangent b q 0 = b.vel q 0 := by
  let f (t : K) := q + t • b.vel q
  have f0 : f 0 = q := by simp [f]
  have df : HasDifZ f 0 1 (b.vel q) :=
    ((HasDifZ.const q).add (HasDifZ.id.smul (.const _))).congr_value (by simp)
  have d := df.comp (show HolAt b.chart (f 0) from f0.symm ▸
    (show HolAt b.chart q from ⟨_, h.chart_reg.hol _ hq⟩))
  rw [f0] at d
  rw [tangent, ← (d.apply 0).difZ]
  have e : (fun t => b.chart (f t) 0) = fun t => f t 0 := by
    funext t
    apply h.time
    change b.Wide (q 2 + t * b.vel q 2)
    rw [h.vel_p hq, mul_zero, add_zero]
    exact hq
  rw [e]
  exact (df.apply 0).difZ

end

/-! ## Persistent parameters -/

variable [Request] [Design] [Forecast] [Block]
variable [Cap] [Desk] [Calendar]

@[expose] def stride (h : Hall K) := h.ann.len / h.h

/-- The parameters used for the basic comparisons. -/
structure Hub (h : Hall K) : Prop where
  reg : h.ann.Regular (Calendar.dw * annWidth .main)
  slim : h.ann.toSpine.Slim season Cap.limit
  signal : h.ann.toSpine.Signal season
  d_pos : 0 < h.d
  small : h.d ≤ 1e-100
  d_eq : h.d = Calendar.scale
  s_eq : h.s = season.s
  h_eq : h.h = season.h
  quiet : h.d ^ s 603 * 1000 ≤ h.ann.a * h.ann.quiet
  short : h.ann.len ≤ h.h
  len : h.d ^ s 600 ≤ h.ann.len
  cap : Cap.limit * h.d ≤ 1

namespace Hub

theorem of_depot [T.Ridge] [Loop] [Aperture] [Vista] [T.Bridge.Outlook] [Bell]
    [RoundTheory] [AlmanacTables] {p : Province} (hp : p.Depot) :
    Hub p.hall := by
  obtain ⟨_, v⟩ := hp.echo
  refine ⟨v.regular, v.slim, v.signal, hp.d_pos, hp.d_small, hp.d_eq, hp.s_eq, hp.h_eq,
    hp.quiet, hp.short, ?_, hp.cap⟩
  rw [← hp.pow_d]
  refine (season.anti ?_).trans hp.len.1
  unfold T.hVal
  eprice []

variable {h : Hall K} (g : Hub h)
include g

theorem pow (n : ℕ) : season.pow n = h.d ^ n :=
  (season.nat n).trans (by rw [g.d_eq])

theorem minor_eq : minor season = h.d ^ s 290 := g.pow _

theorem slim_line : h.d ^ s 400 ≤ h.s ∧ h.s ≤ h.d := by
  rw [← g.pow, g.s_eq, T.Magnitude.s, g.d_eq, ← season.one]
  constructor <;> apply season.anti <;> unfold T.sVal T.hVal T.εVal <;> eprice []

theorem s_pos : 0 < h.s := by rw [g.s_eq]; exact season.pos _
theorem s_one : h.s ≤ 1 := g.slim_line.2.trans (g.small.trans (by karith))
theorem h_pos : 0 < h.h := by rw [g.h_eq]; exact season.pos _
theorem h_one : h.h ≤ 1 := by
  rw [g.h_eq, T.Magnitude.h, ← season.zero]
  exact season.anti (Nat.cast_nonneg _)

theorem stride_pos : 0 < stride h := div_pos g.reg.len.pos g.h_pos

theorem stride_lo : h.d ^ s 600 ≤ stride h :=
  g.len.trans ((le_div_iff₀ g.h_pos).mpr (mul_le_of_le_one_right g.reg.len.pos.le g.h_one))

theorem stride_hi : stride h ≤ 1 := (div_le_one g.h_pos).mpr g.short

theorem wide {p : K} (hp : |h.ann.x p| ≤ 100 * tip h) : h.ann.toSpine.Wide p := by
  rw [Ann.x, abs_mul, abs_of_pos g.reg.a.pos] at hp
  have h₁ : |p - h.ann.pdag| ≤ h.ann.quiet := by
    refine le_of_mul_le_mul_left (hp.trans (le_trans ?_ g.quiet)) g.reg.a.pos
    unfold tip
    kgrow [g.d_pos, g.small]
  exact (abs_sub_le _ h.ann.pdag _).trans_lt
    (by karith [g.reg.pdag, h₁, g.reg.quiet_small, g.reg.quiet.pos, g.reg.near_small])

theorem tube {x} (hx : |h.level x| ≤ 100 * tip h) : x ∈ h.ann.toSpine.tube :=
  g.wide hx

theorem soft [ArcTheory] [GenericTheory] {w f}
    (ha : Air h w f) {x} (hx : |h.level x| ≤ 100 * tip h)
    (n) (hn : n ≤ 2) (v : Fin n → K4) (hv : size v ≤ 1) :
    stride h ^ n * size (iterZ n f x v) ≤ Cap.limit + 1 := by
  have ht := g.tube hx
  have hi i : size (v i) ≤ 1 :=
    size_le_iff.mpr ⟨zero_le_one, fun j => (size_le_iff.mp hv).2 ⟨i, j⟩⟩
  have b : size (iterZ n (fun z => f z - h.ann.gCart z) x v) ≤ h.d ^ s 649 :=
    ha.drift _ hn hx v hi
  have hol : HolAt f x := ⟨_, ha.width.hol _⟩
  rw [hol.iterZ_sub ⟨_, g.reg.cart_reg.hol _ ht⟩] at b
  have k : size (iterZ n f x v) ≤ size (iterZ n h.ann.gCart x v) + 1 := by
    rw [← add_sub_cancel (iterZ n h.ann.gCart x v) (iterZ n f x v)]
    exact (size_add_le ..).trans (add_le_add le_rfl
      (b.trans (pow_le_one₀ g.d_pos.le (g.small.trans (by karith)))))
  refine (mul_le_mul_of_nonneg_left k (pow_nonneg g.stride_pos.le _)).trans ?_
  rw [mul_add, mul_one]
  have c := g.slim.cart ht _ hn _ hi
  rw [← g.h_eq] at c
  exact add_le_add c (pow_le_one₀ g.stride_pos.le g.stride_hi)

theorem sight {q} (hq : q ∈ h.ann.band) :
    Sight h (h.ann.chart q) (h.ann.testCov q) (minor season) := by
  have hx : h.ann.chart q ∈ h.ann.tube := by
    change h.ann.toSpine.Wide _
    rw [g.reg.pitch_chart hq]
    exact hq
  refine ⟨?_, ?_, g.signal.inclination hq⟩
  · rw [show (0.005 : K) = 1/200 by karith]
    exact g.signal.radius hx _ g.s_eq
  · rw [g.s_eq]
    exact g.signal.radial hq

theorem band [GenericTheory] {q} (hq : q ∈ h.ann.band) {x}
    (hx : size (x - h.ann.chart q) ≤ h.d ^ s 641) :
    x ∈ Geod.Round.band := by
  have hr := Sight.radius_close (g.sight hq).ridge
    (g.signal.small.trans (by karith)) g.s_pos g.s_one
  have e : h.d ^ s 641 ≤ 0.001 := by kgrow [g.d_pos, g.small]
  change |Hall.radius x - 3| ≤ 0.01
  obtain ⟨l, r⟩ := abs_le.mp (radius_lip x (h.ann.chart q))
  exact abs_le.mpr ⟨by karith [l, hx, e, hr.1], by karith [r, hx, e, hr.2]⟩

theorem track {a : Coord K} (ha : Base h a.1) (b : Table K) (e c) :
    b.track h.ann e c a ∈ h.ann.band ∧
      |h.level (h.ann.chart (b.track h.ann e c a))| ≤ 100 * tip h := by
  let q := b.track h.ann e c a
  have ht : 0 ≤ tip h := pow_nonneg g.d_pos.le _
  have k : |h.ann.x (q 2)| ≤ 100 * tip h :=
    le_trans (show _ ≤ 5 * tip h from ha) (by karith [ht])
  have hq : q ∈ h.ann.band := g.wide k
  refine ⟨hq, ?_⟩
  rw [Hall.level, Ann.level, g.reg.pitch_chart hq]
  exact k

end Hub

/-! ## Aiming at the reference direction -/

variable [RoundTheory]

structure Bay (h : Hall K) (w : ℝ) (f : Background K) : Prop where
  hub : Hub h
  air : Air h w f
  fare : 100 * fare Calendar.dw ≤ w
  small : K.real roundC * h.d ≤ 1
  slate : ∀ x ∈ Geod.Round.band, Geod.Round.Slate (K.real roundC) season_mh h.s f x

/-- Aim with sign adjusted at momentum (minus future). -/
@[expose] def vector (e : Bool) (p : K4) := ksp ((Wing.sign e : K) • p)

structure Bearing (h : Hall K) (e : Bool) (f : Background K) (z : Phase K) (v : K4) : Prop where
  veq : v = Geod.vel f z
  null : z.2 ⬝ᵥ v = 0
  momentum : z.2 = -(f z.1 *ᵥ v)
  band : z.1 ∈ Geod.Round.band
  bound : size v ≤ toll h
  lo : stride h ≤ (2 * Cap.limit) * (Wing.sign e * v 0)
  hi : Wing.sign e * v 0 ≤ (2 * Cap.limit) * stride h
  sights : ∃ x ξ, Sight h x ξ (minor season) ∧
    size (z.1 - x) ≤ h.d ^ s 641 ∧ size (vector e z.2 - ξ) ≤ h.d ^ s 641

omit [Request] [Design] [Forecast] [Block] [Cap] [Desk] [Calendar] [RoundTheory] in
theorem abs_sign (e) : |(Wing.sign e : K)| = 1 := by cases e <;> simp [Wing.sign]

namespace Bay

theorem of_depot [T.Ridge] [Loop] [Aperture] [Vista] [T.Bridge.Outlook] [Bell]
    [AlmanacTables] {p : Province} (hp : p.Depot)
    {w G} (ht : Taut w p.hall p.venue G) {v w'}
    (ha : Air p.hall w' (G v)) (hf : 100 * Fly.fare Calendar.dw ≤ w') :
    Bay p.hall w' (G v) :=
  ⟨Hub.of_depot hp, ha, hf, hp.small, (hp.service (hp.round ht _)).slate⟩

variable {h : Hall K} {w} {f : Background K} (b : Bay h w f)
include b

theorem momentum {z : Phase K} (hz : z.1 ∈ Geod.Round.band) :
    z.2 = -(f z.1 *ᵥ Geod.vel f z) := by
  have u : (f z.1).det ≠ 0 := by karith [(abs_le.mp (b.slate _ hz).det).2]
  rw [Geod.vel, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr u), Matrix.one_mulVec]

variable [GenericTheory] [ArcTheory] [IntegrationTheory]

theorem metric {q} (hq : q ∈ h.ann.band)
    (hy : |h.level (h.ann.chart q)| ≤ 100 * tip h)
    {x} (hx : size (x - h.ann.chart q) ≤ h.d ^ s 641) :
    size (f x - h.ann.gCart (h.ann.chart q)) ≤ h.d ^ s 640 := by
  have hd := b.air.drift 0 (by decide) hy 0 (fun i => i.elim0)
  rw [iterZ_zero, Pi.sub_apply] at hd
  have hc : 0 ≤ K.real roundC := by kgrow [roundC_lower]
  have hm := lip_metric b.air.width.lifts (fun _ => ⟨_, b.air.width.hol _⟩)
    (pow_pos b.hub.d_pos _) hx hc
    (fun z hz => (b.slate _ (b.hub.band hq hz)).diff)
  refine (size_triangle _ (f (h.ann.chart q)) _).trans ((add_le_add hm hd).trans ?_)
  kgrow [hc, b.small, b.hub.d_pos, b.hub.small]

theorem speed {q} (hq : q ∈ h.ann.band)
    (hy : |h.level (h.ann.chart q)| ≤ 100 * tip h)
    {x} (hx : size (x - h.ann.chart q) ≤ h.d ^ s 641)
    {v} (hv : size v ≤ toll h)
    (hp : size (h.ann.gCart (h.ann.chart q) *ᵥ tangent h.ann.toSpine q - f x *ᵥ v)
      ≤ h.d ^ s 641) :
    |h.ann.vel q 0 - v 0| ≤ h.d ^ s 639 := by
  have ht := b.hub.tube hy
  rw [← tangent_time b.hub.reg.toRegular hq]
  refine (size_apply (tangent h.ann.toSpine q - v) 0).trans
    ((transfer (B := f x) (b.hub.reg.cart_det ht).ne _ _).trans ?_)
  have hm := b.metric hq hy hx
  have hk := mul_le_mul hm hv (size_nonneg _) ((size_nonneg _).trans hm)
  have h4 : (0:K) ≤ 4 := by karith
  have hc : 0 ≤ Cap.limit := zero_le_one.trans b.hub.slim.constant
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (b.hub.slim.inv ht)
    (add_le_add hp (mul_le_mul_of_nonneg_left hk h4))
    (add_nonneg (size_nonneg _) (mul_nonneg h4 (mul_nonneg (size_nonneg _) (size_nonneg _)))) hc)
    h4).trans ?_
  unfold toll
  kgrow [hc, b.hub.cap, b.hub.d_pos, b.hub.small]

omit [GenericTheory] [ArcTheory] [IntegrationTheory] in
theorem span {q} (hq : q ∈ h.ann.band)
    {t} (ht : |h.ann.vel q 0 - t| ≤ h.d ^ s 639) :
    stride h ≤ (2 * Cap.limit) * t ∧ t ≤ (2 * Cap.limit) * stride h := by
  have hv : Between Cap.limit (h.ann.vel q 0 / stride h) := by
    rw [stride, div_div_eq_mul_div, b.hub.h_eq]
    exact b.hub.slim.vel_t hq
  have hc := b.hub.slim.constant
  have cp := zero_lt_one.trans_le hc
  have hlo := (div_le_div_iff₀ cp b.hub.stride_pos).mp hv.1
  have hhi := (div_le_iff₀ b.hub.stride_pos).mp hv.2
  have small : 2 * (Cap.limit * h.d ^ s 639) ≤ stride h :=
    le_trans (by kgrow [hc, b.hub.d_pos, b.hub.small, b.hub.cap]) b.hub.stride_lo
  obtain ⟨l, r⟩ := abs_le.mp ht
  constructor
  · karith [hlo, r*cp, small]
  · have le := le_mul_of_one_le_left b.hub.stride_pos.le hc
    have le' := le_mul_of_one_le_left (pow_nonneg b.hub.d_pos.le (s 639)) hc
    karith [l, le', small, hhi, le, b.hub.stride_pos]

theorem of_close {q} (hq : q ∈ h.ann.band)
    (hy : |h.level (h.ann.chart q)| ≤ 100 * tip h)
    {e z v} (he : v = Geod.vel f z)
    (hn : z.2 ⬝ᵥ v = 0) (hv : size v ≤ toll h)
    (hx : size (z.1 - h.ann.chart q) ≤ h.d ^ s 641)
    (hp : size (z.2 - h.ann.gCart (h.ann.chart q) *ᵥ
      ((-Wing.sign e : K) • tangent h.ann.toSpine q)) ≤ h.d ^ s 641) :
    Bearing h e f z v := by
  have hz := b.hub.band hq hx
  have hm : z.2 = -(f z.1 *ᵥ v) := by rw [he]; exact b.momentum hz
  rw [Matrix.mulVec_smul] at hp
  have n (u) : size ((Wing.sign e : K) • (u : K4)) = size u := by
    rw [size_smul, abs_sign, one_mul]
  rw [← n, smul_sub, smul_smul, show Wing.sign e * (-Wing.sign e : K) = -1 by
    cases e <;> simp [Wing.sign], neg_one_smul] at hp
  have sp := b.speed hq hy hx (le_trans (n v).le hv) (by
    rw [hm, smul_neg, ← Matrix.mulVec_smul, neg_sub_neg] at hp
    exact hp)
  obtain ⟨lo, hi⟩ := b.span hq sp
  refine ⟨he, hn, hm, hz, hv, lo, hi, _, _, b.hub.sight hq, hx, ?_⟩
  rw [test_eq b.hub.reg.toRegular hq, vector]
  exact (size_ksp ((Wing.sign e : K) • z.2 - _)).trans hp

theorem bearing [ShootAPI] {m p} (ho : Operates h Calendar.dw m p) (e)
    {a : Coord K} (ha : Base h a.1) (ht : |a.2| ≤ 10) :
    let d := p.unit h e f
    Bearing h e f (d.ride a) (d.heading a) := by
  intro d
  have h₀ : 0 ≤ Fly.fare Calendar.dw := mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _)
  have hp := b.fare
  have hd := Tack.unit e ho b.air (by linarith) hp ha ht
  have c := ho.cruise e b.air (by linarith) ha (ht.trans (by karith))
  obtain ⟨qx, qy⟩ := b.hub.track ha p e (m.leg e).hinge
  obtain ⟨rx, ry⟩ := size_pair.mp c.small
  refine b.of_close qx qy (Tack.heading hd) (Tack.null hd) ?_ rx ry
  have v := c.speed (0, 1) (by simp only [size_pair, size_zero, size_k, abs_one]; exact ⟨zero_le_one, le_rfl⟩)
  have k : d.heading a = (difZ d.ride a (0, 1)).1 :=
    ((Tack.atZ hd).hasDifZ _).fst.difZ
  exact k ▸ (size_pair.mp v).1

end Bay

/-! ## Heading checks -/

structure Aligned (h : Hall K) (e : Bool) (f : Background K) (z : Phase K) (v : K4) : Prop
    extends Bearing h e f z v where
  frame : Heng.Frame h.s z.1 (f z.1)
  hub : Hub h

variable {h : Hall K} {e : Bool} {f : Background K} {z : Phase K} {v : K4}

theorem Bay.aligned {w} (b : Bay h w f) (r : Bearing h e f z v) :
    Aligned h e f z v :=
  ⟨r, Heng.of_slate (b.hub.slim_line.2.trans (b.hub.small.trans (by karith))) r.band
    (b.air.symm _) (b.slate _ r.band), b.hub⟩

namespace Aligned

omit [RoundTheory]

variable (a : Aligned h e f z v)
include a

theorem time : h.d ^ s 604 ≤ Wing.sign e * v 0 := by
  have c := a.hub.slim.constant
  refine le_of_mul_le_mul_left ((le_trans ?_ a.hub.stride_lo).trans a.lo)
    (by karith [c])
  kgrow [c, a.hub.d_pos, a.hub.small, a.hub.cap]

theorem time_pos : 0 < Wing.sign e * v 0 :=
  (pow_pos a.hub.d_pos _).trans_le a.time

theorem abs_time : |v 0| = Wing.sign e * v 0 := by
  rw [← abs_of_pos a.time_pos, abs_mul, abs_sign, one_mul]

theorem ray : Heng.Ray (f z.1) v := by
  refine ⟨right_ne_zero_of_mul a.time_pos.ne', ?_⟩
  rw [Geod.bil, dotProduct_comm]
  have n := a.null
  rwa [a.momentum, neg_dotProduct, neg_eq_zero] at n

theorem dual_null : Geod.bil (f z.1)⁻¹ z.2 z.2 = 0 := by
  have n := a.null
  rwa [a.veq, Geod.vel, dotProduct_neg, neg_eq_zero] at n

variable [GenericTheory]

theorem speed : size v ≤ 2 * |v 0| :=
  a.frame.speed a.ray.null

theorem energy_ratio : z.2 0 / v 0 ∈ Icc 0.2 0.5 := by
  rw [a.momentum, Pi.neg_apply, neg_div]
  obtain ⟨l, r⟩ := a.frame.energy_ratio a.ray
  exact ⟨by karith [r], by karith [l]⟩

theorem energy_lo : 0.2 * |v 0| ≤ Wing.sign e * z.2 0 := by
  rw [a.abs_time, ← le_div_iff₀ a.time_pos, mul_div_mul_left _ _
    (left_ne_zero_of_mul a.time_pos.ne')]
  exact a.energy_ratio.1

theorem energy_pos : 0 < Wing.sign e * z.2 0 :=
  (mul_pos (by karith) (abs_pos.mpr a.ray.time)).trans_le a.energy_lo

theorem size_mom_hi : size z.2 ≤ 40 * |v 0| := by
  rw [a.momentum, size_neg]
  karith [size_mv (f z.1) v, mul_le_mul a.frame.norm a.speed (size_nonneg _) (by karith)]

theorem size_mom_lo : |v 0| ≤ 30 * size (ksp z.2) := by
  have hp := a.energy_lo.trans (le_abs_self _)
  rw [abs_mul, abs_sign, one_mul] at hp
  have k : |z.2 0| * |v 0| ≤ 3 * (size (ksp z.2) * (2 * |v 0|)) := by
    have n := a.null
    rw [dotProduct, Fin.sum_univ_succ] at n
    rw [← abs_mul, eq_neg_of_add_eq_zero_left n, abs_neg]
    have b i : |z.2 (Fin.succ i) * v i.succ| ≤ size (ksp z.2) * (2 * |v 0|) := by
      rw [abs_mul]
      exact mul_le_mul (size_apply (ksp z.2) i) ((size_apply ..).trans a.speed)
        (abs_nonneg _) (size_nonneg _)
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => b i)
  have p := abs_pos.mpr a.ray.time
  exact le_of_mul_le_mul_right (by karith [hp*p, k]) p

theorem vector_lo : h.d ^ s 604 ≤ 30 * krad (vector e z.2) := by
  refine ((a.time.trans (a.abs_time.ge.trans a.size_mom_lo))).trans ?_
  change _ ≤ 30 * krad ((Wing.sign e : K) • ksp z.2)
  rw [krad_smul, abs_sign, one_mul]
  exact mul_le_mul_of_nonneg_left (size_le_krad _) (by karith)

theorem vector_pos : 0 < krad (vector e z.2) := by
  karith [a.vector_lo, pow_pos a.hub.d_pos (s 604)]

/-- Sight, robust under small displacements through the scanner. -/
theorem sight {y ξ}
    (hx : size (y - z.1) ≤ h.d ^ s 610)
    (hd : size (yaw ξ - yaw (vector e z.2)) ≤ h.d ^ s 610) :
    Sight h y ξ h.d := by
  obtain ⟨x, p, i, u, v⟩ := a.sights
  have d := a.hub.d_pos
  have s₀ := a.hub.small
  have k : size (yaw (vector e z.2) - yaw p) ≤ h.d ^ s 610 := by
    refine le_of_mul_le_mul_left ((yaw_est ..).trans
      ((mul_le_mul_of_nonneg_left v (by karith)).trans ?_)) a.vector_pos
    kgrow [d, s₀, a.vector_lo]
  let r := h.d ^ s 603
  have t : h.d ^ s 610 + h.d ^ s 610 ≤ h.s * r := by
    unfold r
    kgrow [d, s₀, a.hub.slim_line.1]
  refine i.nearby (r := r) (a.hub.signal.small.trans (by karith)) a.hub.s_pos a.hub.s_one ?_ ?_ ?_
  · rw [size_symm]
    exact (size_triangle _ _ _).trans ((add_le_add hx (u.trans (by kgrow [d, s₀]))).trans t)
  · rw [size_symm]
    exact (size_triangle _ _ _).trans ((add_le_add hd k).trans t)
  rw [a.hub.minor_eq]
  unfold r
  kgrow [d, s₀]

omit [GenericTheory] in
theorem null_smul (c : K) : Geod.bil (f z.1)⁻¹ (c • z.2) (c • z.2) = 0 := by
  rw [Geod.bil, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    ← Geod.bil, a.dual_null, smul_zero, smul_zero]

theorem peg :
    Hall.pPhi z.1 (Hall.spatialPart z.2) / z.2 0 ∈ Icc (-6) (-4) := by
  have sm := a.hub.small.trans (show _ ≤ (0.001 : K) from by karith)
  have sg : Sight h z.1 (vector e z.2) h.d := by
    apply a.sight <;> rw [sub_self, size_zero] <;> exact pow_nonneg a.hub.d_pos.le _
  have g := sg.dot_small sm a.hub.s_pos a.hub.s_one (krad_pos_iff.mp a.vector_pos)
  rw [krad_def] at g
  have n := a.null_smul (Wing.sign e)
  rw [← ktx_ksp ((Wing.sign e : K) • z.2)] at n
  obtain ⟨l, r⟩ := a.frame.tangent n g
  rw [Pi.smul_apply, smul_eq_mul, abs_of_pos a.energy_pos, ← krad_def] at l r
  have k := sg.peg sm a.hub.s_pos a.hub.s_one a.energy_pos l r
  have u : Hall.pPhi z.1 (vector e z.2) =
      Wing.sign e * Hall.pPhi z.1 (Hall.spatialPart z.2) := by
    change Hall.pPhi _ ((Wing.sign e : K) • Hall.spatialPart z.2) = _
    simp only [Hall.pPhi, Pi.smul_apply, smul_eq_mul]
    karith
  rwa [u, mul_div_mul_left _ _ (left_ne_zero_of_mul a.energy_pos.ne')] at k

theorem wheel : Wheel h e f z v where
  time := a.time
  bound := by
    refine (mul_le_mul_of_nonneg_left a.bound (pow_nonneg a.hub.d_pos.le _)).trans ?_
    unfold toll
    kgrow [a.hub.d_pos, a.hub.small]
  speed := by karith [a.speed, abs_nonneg (v 0)]
  momentum := a.momentum
  null := a.null
  energy := a.energy_ratio
  peg := a.peg

theorem calibrated :
    Calibration f (Wing.sign e) (stride h) (K.real (100 * Cap.C)) z := by
  rw [map_mul, map_ofNat]
  change Calibration _ _ _ (100 * Cap.limit) _
  have c := zero_lt_one.trans_le a.hub.slim.constant
  have pos : 0 < 100 * Cap.limit := by karith [c]
  have l := a.size_mom_lo
  have r := (size_ksp _).trans a.size_mom_hi
  rw [a.abs_time] at l r
  have p := mul_pos c a.time_pos
  have q := mul_pos c a.hub.stride_pos
  refine ⟨?_, ⟨(div_le_iff₀ pos).mpr ?_, ?_⟩, a.dual_null⟩
  · rw [← a.veq]
    exact ⟨(div_le_iff₀ pos).mpr (by karith [a.lo, p]), by karith [a.hi, q]⟩
  · karith [a.lo, l*c, p]
  · karith [a.hi, r, q]

end Aligned

/-- Unit trajectory, parametrized by signed angle displacement
from the hinge (thus increasing in Y). -/
@[expose] def legRun (h : Hall K) (p : Table K) (e : Bool) (f : Background K)
    (l : Launch K) (r : K) :=
  (p.unit h e f).ride (l, Wing.sign e * r)

variable {w : ℝ} {m : Model} {p : Table K}

theorem Bay.w_pos (b : Bay h w f) : 0 ≤ w :=
  (mul_nonneg (by positivity)
    (mul_nonneg Calendar.dw_nonneg (Nat.cast_nonneg _))).trans b.fare

theorem Bay.ready (b : Bay h w f) (ho : Operates h Calendar.dw m p) (e)
    {a : Coord K} (ha : Base h a.1) (ht : |a.2| ≤ 10) :
    (p.unit h e f).Ready w (scale h) a :=
  Tack.unit e ho b.air b.w_pos b.fare ha ht

theorem Bay.run [GenericTheory] [IntegrationTheory] [ArcTheory] [ShootAPI]
    (b : Bay h w f) (ho : Operates h Calendar.dw m p) (e)
    {l} (hl : Base h l) {x y : K} (hx : -10 ≤ x) (hy : y ≤ 10) (le : x ≤ y) :
    Run f (Wing.sign e) (stride h) (100 * Cap.C) (legRun h p e f l) x y := by
  have t {r} (hr : r ∈ Icc x y) : |Wing.sign e * r| ≤ 10 := by
    rw [abs_mul, abs_sign, one_mul]
    exact abs_le.mpr (Icc_subset_Icc hx hy hr)
  have ready {r} (h : |r| ≤ 10) := b.ready ho e (a := (l, r)) hl h
  refine ⟨b.hub.stride_pos, by linarith only [Cap.one_le], le, by karith [hx, hy], ?_, ?_,
    fun {r} hr => (b.aligned (b.bearing ho e (a := (l, _)) hl (t hr))).calibrated⟩
  · have lift := Tack.lifts (T := 10) (by karith) (ready (by norm_num)) (ready (by norm_num))
    exact lift.comp ((LiftsOn.const (Wing.sign e)).mul .id) (fun _ hr => abs_le.mp (t hr))
  intro r hr
  have d : HasDifZ (fun r => (l, Wing.sign e*r)) r 1 ((Wing.sign e : K) • (0, 1)) :=
    ((HasDifZ.const l).pair ((HasDifZ.const (Wing.sign e)).mul .id)).congr_value
      (by ext <;> simp)
  have h := ready (t hr)
  refine (d.comp (Tack.atZ h)).congr_value ?_
  rw [(Tack.atZ h).difZ_dir_smul, h.ride_time]
  rfl

end

/-! ## Installation -/

section
open ZoomCalc Geod T.Glide Silo

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap]
variable [Aperture] [Vista] [T.Bridge.Outlook] [Bell]
variable [FlightTheory] [Cinema] [RoundTheory]
variable [Ceiling] [Margin] [Rider]

theorem flight_station [Funded] [Small] [Province.Trust]
    [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} (hp : p.OK) :
    Station p.hall Calendar.dw FlightTheory.threshold := by
  have d := hp.depot
  obtain ⟨_, v⟩ := d.echo
  refine ⟨hp.margin.trans (K.real_strictMono.monotone (Small.bound.trans Funded.flight)),
    d.lane, season, _, _, d.mag, season.one.trans d.d_eq.symm, d.h_eq.symm, ?_, v⟩
  exact mul_le_mul_of_nonneg_left (by rw [annWidth]; eprice []) Calendar.dw_nonneg

theorem axle [Funded] [Small] [Province.Trust]
    [Geod.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] : Axle where
  rolls hp ht _ _ ha hf m e _ he hk :=
    let bay := Bay.of_depot hp.depot ht ha hf
    let ho := FlightTheory.operates (flight_station hp) m
    (bay.aligned (bay.bearing ho e he hk)).wheel

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Fly.Armor.axle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor
