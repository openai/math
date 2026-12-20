module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Model
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.KbI
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.ValDense
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Theta
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.SpreadCurve
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Model

/-!
# Good model and norms for width sections

* `Curve.width_exists_extend_iff`: integral iff pointwise size at most one.
* `Curve.width_size_extend`: size computed at the model point.
* `Curve.width_modeled`: metric agrees with the model metric.

For injectivity of generic restriction use
`(E.dense_powX_val ...).extend_eq_iff`, for lifting points use
`X.mapValue_bijective v.V` (import also `OAI.NumberTheory.BSD.RADCOM.EC.Metric.Extend` for
the instance of ValProper).

Arbitrarily many axes, arbitrary width index, assuming `[E.Smooth v.V]`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open CategoryTheory AG AG.Space

variable (E : Curve) {p : Nat.Primes} (v : Abs (some p)) [E.Smooth v.V]
local notation "φ" => v.V.subtype

include v in
theorem good_of_smooth_V : E.Good p := by
  have h2 := (v.V_nat_unit 2).mp (by norm_num; exact Smooth.two E)
  have h3 := (v.V_nat_unit 3).mp (by norm_num; exact Smooth.three E)
  refine ⟨?_, (v.V_int_unit _).mp Smooth.discr⟩
  have hp := p.property
  have hp2 := hp.two_le
  rcases hp.eq_two_or_odd with he|ho
  · exact (h2 (dvd_of_eq he)).elim
  have hne : p.val ≠ 3 := fun e => h3 (dvd_of_eq e)
  omega

theorem theta_modeled : (E.theta v.V).Modeled where
  canonical := E.theta_canonical
  weight x := by
    obtain ⟨P,rfl⟩ := (E.liftV v).surjective x
    change v.abs (((E.liftV v P).factor φ)⁻¹ : KBˣ) *
      (E.theta KB).gauge v ((E.liftV v P).map φ) = 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, E.map_liftV,
      E.abs_factor_liftV v (E.good_of_smooth_V v), E.gauge_theta]
    exact inv_mul_cancel₀ (E.greenV_pos _ _).ne'

theorem poincare_modeled {Y : Space v.V} [Y.Group] [Y.ProperConnected] [Y.ValProper]
    {x y : Y ⟶ E.X v.V} (hx : x.Additive) (hy : y.Additive) :
    (E.poincare x y).Modeled :=
  ((E.theta_modeled v).pull (hx.add hy)).sub
    (((E.theta_modeled v).pull hx).add ((E.theta_modeled v).pull hy))

variable {ι : Type}

theorem axisLine_modeled (c : ι → Color) (i : ι) : (E.axisLine v.V c i).Modeled :=
  (((c i).curve E).theta_modeled v).pull (E.axis_additive v.V c i)

theorem width_modeled (I : OptI v.V) (c : ι → Color) (W : HMat ι) :
    (E.width I c W).Modeled := by
  rw [width_def]
  refine .finsum fun i => .finsum fun j => ?_
  rw [widthTerm]
  split
  · exact (E.axisLine_modeled v c i).zsmul _
  unfold cross
  have hi := E.axis_additive v.V c i
  have hj := (E.axis_additive v.V c j).comp (E.colorId_additive v.V (c i) (c j))
  exact .add (.zsmul (((c i).curve E).poincare_modeled v hi hj) _)
    (.zsmul (((c i).curve E).poincare_modeled v hi (hj.comp (E.colorI_additive I _))) _)

variable (I : OptI KB) (c : ι → Color) (W : HMat ι)
local notation "J" => I.valRestrict v.V
local notation "Y" => E.powX v.V c
local notation "Z" => E.powX KB c

private theorem baseWidth :
    (E.width J c W).base φ = E.width I c W :=
  E.base_width J c W φ

/-- Metric factor at a model-valued point. -/
theorem width_gauge_mapValue (x : (Y) (.self v.V)) :
    v.abs ((E.width J c W).mapAct φ x) *
      (E.width I c W).gauge v ((Y).mapValue φ x) = 1 := by
  rw [← baseWidth E v]
  exact (E.width_modeled ..).weight x

theorem width_size_extend {s : (Y).Fn} (hs : s ∈ (E.width J c W).sects)
    (x : (Y) (.self v.V)) :
    (E.width I c W).size v ((Y).extend φ s) ((Y).mapValue φ x) =
      v.abs (φ (s x)) := by
  rw [← baseWidth E v]
  exact (E.width_modeled ..).size_extend hs x

theorem width_exists_extend_iff {s : (Z).Fn} (hs : s ∈ (E.width I c W).sects) :
    (∃ t ∈ (E.width J c W).sects, (Y).extend φ t = s) ↔
      ∀ x, (E.width I c W).size v s x ≤ 1 := by
  rw [← baseWidth E v] at hs ⊢
  exact (E.width_modeled ..).exists_extend_iff
    (E.width_spread J c W (fun _ => dense_val _ _) v.V.subtype_injective) hs

theorem theta_exists_extend_iff (n : ℕ) {s : (E.X KB).Fn}
    (hs : s ∈ (n • E.theta KB).sects) :
    (∃ t ∈ (n • E.theta v.V).sects, (E.X v.V).extend φ t = s) ↔
      ∀ x, (n • E.theta KB).size v s x ≤ 1 := by
  have e : (n • E.theta v.V).base φ = n • E.theta KB := Line.base_nsmul ..
  rw [← e] at hs ⊢
  exact ((E.theta_modeled v).nsmul n).exists_extend_iff
    (E.spread (E.dense_val _) v.V.subtype_injective _) hs

end OAI.NumberTheory.BSD.RADCOM.Curve
