module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Room
import Mathlib.RingTheory.Localization.BaseChange

/-! # Grounding integral charges -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}

namespace Mulch

structure Layer (P : Pre (o k) (o k) s) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module k V]
  act (i) : (P.S i).R →ₛₗ[algebraMap (o k) k] Module.End k V
  law (i x y) : act i (x * y) = act i x * act i y
  commute {i j} (ij : i ≠ j) (x y) : Commute (act i x) (act j y)
  u : V
  t : V →ₗ[k] V →ₗ[k] V
  map : P.V →ₛₗ[algebraMap (o k) k] V
  map_act (i a x) : map (P.act i a x) = act i a (map x)
  map_u : map P.u = u
  map_t (x y) : map (P.t x y) = t (map x) (map y)
  clear (x : V) : ∃ (a : o k) (_ : (a : k) ≠ 0) (y : P.V), map y = (a : k) • x

attribute [instance] Layer.add Layer.mod

variable {P : Pre (o k) (o k) s}

abbrev Layer.base (L : Layer P) : Base (o k) k s where
  S := P.S
  V := L.V
  act := L.act
  law := L.law
  commute := L.commute
  u := L.u
  t := L.t

abbrev Layer.pre (L : Layer P) (h : L.base.Valid) : Pre (o k) k s :=
  ⟨L.base, h, P.frame⟩

end Mulch

structure Ground (P : Pre (o k) (o k) s) (q : Charge P) (w : ℝ)
    extends Mulch.Layer P where
  valid : toLayer.base.Valid
  charge : Charge (toLayer.pre valid)
  norm (a : k) (x) : charge.h (a • x) = ‖a‖ * charge.h x
  pay (x : P.V) : charge.h (map x) = (q.h x) ^ w
  separates {x y : P.V} : map x = map y → ∃ a : o k, (a : k) ≠ 0 ∧ a • x = a • y

namespace Ground
variable {P : Pre (o k) (o k) s} {q : Charge P} {w : ℝ} (g : Ground P q w)

def room : Room k s := ⟨_, g.charge, g.norm⟩

def lift : P.V →ₛₗ[algebraMap (o k) k] g.room.V := g.map

theorem lift_act (i a x) : g.lift (P.act i a x) = g.room.act i a (g.lift x) :=
  g.map_act ..

theorem lift_t (x y) : g.lift (P.t x y) = g.room.t (g.lift x) (g.lift y) :=
  g.map_t ..

theorem lift_u : g.lift P.u = g.room.u := g.map_u

theorem h (x : P.V) : g.room.h (g.lift x) = (q.h x) ^ w := g.pay x

end Ground

end OAI.NumberTheory.Langlands.BlochKato.Price

end
end

noncomputable section

/-! ## Homogeneous extension -/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Mulch
variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}

namespace Layer
variable {P : Pre (o k) (o k) s} (L : Layer P)

theorem map_scale (a : o k) (x) : L.map (a • x) = (a : k) • L.map x :=
  L.map.map_smulₛₗ ..

theorem rep (x) : ∃ (y : P.V) (a : k), x = a • L.map y := by
  obtain ⟨a, ha, y, e⟩ := L.clear x
  exact ⟨y, (a : k)⁻¹, by rw [e, inv_smul_smul₀ ha]⟩

lemma calibrate (c : P.V → ℝ)
    (hc : ∀ (a : o k) x, c (a • x) = ‖(a : k)‖ * c x)
    (sep : ∀ {x y}, L.map x = L.map y → ∃ a : o k, (a : k) ≠ 0 ∧ a • x = a • y)
    (a b : k) (x y) (e : a • L.map x = b • L.map y) :
    ‖a‖ * c x = ‖b‖ * c y := by
  wlog h : ‖a‖ ≤ ‖b‖ generalizing a b x y
  · exact (this b a y x e.symm (le_of_not_ge h)).symm
  by_cases hb : b = 0
  · rw [hb, norm_zero] at h ⊢
    rw [le_antisymm h (norm_nonneg a), zero_mul, zero_mul]
  have t : ‖a / b‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hb)).mpr h
  let r : o k := ⟨_, t⟩
  have hr : b * (r : k) = a := mul_div_cancel₀ _ hb
  have g : L.map (r • x) = L.map y := by
    apply smul_right_injective _ hb
    change b • L.map _ = b • _
    rw [L.map_scale, ← mul_smul, hr, e]
  obtain ⟨s, hs, hg⟩ := sep g
  rw [← hr, norm_mul, mul_assoc, ← hc]
  have k := congrArg c hg
  rw [hc, hc s] at k
  rw [mul_left_cancel₀ (norm_ne_zero_iff.mpr hs) k]

theorem extend (c : P.V → ℝ)
    (hc : ∀ (a : o k) x, c (a • x) = ‖(a : k)‖ * c x)
    (sep : ∀ {x y}, L.map x = L.map y → ∃ a : o k, (a : k) ≠ 0 ∧ a • x = a • y) :
    ∃ h : L.V → ℝ, (∀ x, h (L.map x) = c x) ∧
      (∀ (a : k) x, h (a • x) = ‖a‖ * h x) := by
  choose y b eq using L.rep
  let h x := ‖b x‖ * c (y x)
  have calc_h (a : k) (v) : h (a • L.map v) = ‖a‖ * c v :=
    L.calibrate c hc sep _ _ _ _ (eq _).symm
  refine ⟨h, fun x => by simpa using calc_h 1 x, ?_⟩
  intro a x
  obtain ⟨v, t, rfl⟩ := L.rep x
  rw [← mul_smul, calc_h, calc_h, norm_mul, mul_assoc]

end Layer
end OAI.NumberTheory.Langlands.BlochKato.Price.Mulch

/-! ## Lifting operations to the localized layer -/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Mulch
variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}

namespace Layer
open scoped Classical
variable {P : Pre (o k) (o k) s} (L : Layer P)

lemma shave_aux (p : Set s) (x) (hx : L.base.On p x) (z) (e : L.map z = x)
    (q : Finset s) (h : ∀ i ∉ p, i ∉ q → P.act i (P.S i).e z = z) :
    ∃ y, L.map y = x ∧ P.toBase.On p y := by
  induction q using Finset.induction_on generalizing z with
  | empty => exact ⟨z, e, fun i hi => h i hi (by simp)⟩
  | @insert i q hi ih =>
    by_cases t : i ∈ p
    · exact ih z e (fun j hj hj' => h j hj (by simp [show j ≠ i from by rintro rfl; contradiction, hj']))
    · apply ih (P.act i (P.S i).e z)
      · rw [L.map_act, e]
        exact hx i t
      intro j hj hj'
      by_cases k : j = i
      · subst j
        rw [← Module.End.mul_apply, ← P.law, (P.S i).idem (P.S i).obj_e]
      · rw [← Module.End.mul_apply, (P.commute k _ _).eq, Module.End.mul_apply, h j hj (by simp [k, hj'])]

lemma shave (p : Set s) (x) (hx : L.base.On p x) (z) (e : L.map z = x) :
    ∃ y, L.map y = x ∧ P.toBase.On p y := by
  obtain ⟨q, h⟩ := P.valid.localize z
  exact L.shave_aux p x hx z e q (fun i _ hi => h i hi)

lemma rep_on {p : Set s} {x} (hx : L.base.On p x) :
    ∃ y, P.toBase.On p y ∧ ∃ a : k, x = a • L.map y := by
  obtain ⟨a, ha, z, e⟩ := L.clear x
  obtain ⟨y, h, hy⟩ := L.shave p _ (fun i hi => by rw [map_smul, hx i hi]) z e
  exact ⟨y, hy, (a : k)⁻¹, by rw [h, inv_smul_smul₀ ha]⟩

lemma act_map (i a x) : L.base.act i a (L.map x) = L.map (P.act i a x) :=
  (L.map_act ..).symm

lemma t_map (x y) : L.base.t (L.map x) (L.map y) = L.map (P.t x y) :=
  (L.map_t ..).symm

lemma u_map : L.base.u = L.map P.u := L.map_u.symm

set_option backward.isDefEq.respectTransparency.types false in
lemma op_map (p a x) :
    L.base.op p a (L.map x) = L.map (P.toBase.op p a x) := by
  unfold Base.op
  induction p using Finset.induction_on with
  | empty => simp
  | @insert i p hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      Finset.noncommProd_insert_of_notMem _ _ _ _ hi,
      Module.End.mul_apply, Module.End.mul_apply, ih, act_map]

theorem valid : L.base.Valid where
  localize x := by
    obtain ⟨v, c, rfl⟩ := L.rep x
    obtain ⟨p, h⟩ := P.valid.localize v
    exact ⟨p, fun i hi => by rw [map_smul, act_map, h i hi]⟩
  support i x := by
    obtain ⟨v, c, rfl⟩ := L.rep x
    obtain ⟨y, h, hy⟩ := P.valid.support i v
    exact ⟨y, h, by rw [map_smul, act_map, hy]⟩
  eu i := by rw [u_map, act_map, P.valid.eu]
  nat i a b x y := by
    obtain ⟨v, c, rfl⟩ := L.rep x
    obtain ⟨w, d, rfl⟩ := L.rep y
    simp only [map_smul, LinearMap.smul_apply, ← map_act, ← map_t, P.valid.nat]
  left p a {x} hx := by
    obtain ⟨v, hv, c, rfl⟩ := L.rep_on hx
    rw [u_map, map_smul, t_map, map_smul, map_smul, op_map, op_map, P.valid.left p _ hv]
  right p a {x} hx := by
    obtain ⟨v, hv, c, rfl⟩ := L.rep_on hx
    rw [u_map, map_smul, LinearMap.smul_apply, t_map, map_smul, map_smul, op_map, op_map,
      P.valid.right p _ hv]
  braid p a b {x y} hx hy := by
    obtain ⟨v, hv, c, rfl⟩ := L.rep_on hx
    obtain ⟨w, hw, d, rfl⟩ := L.rep_on hy
    simp only [map_smul, LinearMap.smul_apply, ← map_t]
    rw [op_map, op_map, op_map, ← map_t, P.valid.braid p a b hv hw, smul_comm]
  assoc p a b c {x y z} hx hy hz := by
    obtain ⟨r, hr, d, rfl⟩ := L.rep_on hx
    obtain ⟨s, hs, e, rfl⟩ := L.rep_on hy
    obtain ⟨t, ht, f, rfl⟩ := L.rep_on hz
    simp only [map_smul, LinearMap.smul_apply, ← map_t]
    rw [op_map, op_map, op_map, op_map, ← map_t, ← map_t, P.valid.assoc p a b c hr hs ht]

lemma rep2 {p : Set s} {x y} (hx : L.base.On p x) (hy : L.base.On p y) :
    ∃ v w, P.toBase.On p v ∧ P.toBase.On p w ∧
      ∃ a : k, x = a • L.map v ∧ y = a • L.map w := by
  obtain ⟨a, ha, v, e⟩ := L.clear x
  obtain ⟨b, hb, w, f⟩ := L.clear y
  let c := (b : k) * (a : k)
  have hc := mul_ne_zero hb ha
  obtain ⟨r, h, hr⟩ := L.shave p (c • x) (fun i hi => by rw [map_smul, hx i hi]) (b • v)
    (by rw [map_scale, e, ← mul_smul])
  obtain ⟨t, g, ht⟩ := L.shave p (c • y) (fun i hi => by rw [map_smul, hy i hi]) (a • w)
    (by rw [map_scale, f, ← mul_smul, mul_comm])
  exact ⟨r, t, hr, ht, c⁻¹, by rw [h, inv_smul_smul₀ hc], by rw [g, inv_smul_smul₀ hc]⟩

lemma mark (m) : (L.pre L.valid).mark m = L.map (P.mark m) := by
  unfold Pre.mark
  change L.base.op _ _ L.base.u = _
  rw [u_map, op_map]

lemma tag (p j x) : (L.pre L.valid).tag p j (L.map x) = L.map (P.tag p j x) := by
  unfold Pre.tag Pre.label
  rw [L.mark]
  exact t_map ..

lemma pair (p) (a : k) (x y) :
    (L.pre L.valid).pair p (a • L.map x) (a • L.map y) = a • L.map (P.pair p x y) := by
  unfold Pre.pair
  rw [map_smul, map_smul, L.tag, L.tag, map_add, smul_add]

end Layer
end OAI.NumberTheory.Langlands.BlochKato.Price.Mulch

/-! ## Localized coupon module -/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Mulch
variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}

def nz (k : Type) [NormedField k] [IsUltrametricDist k] : Submonoid (o k) where
  carrier := {a | (a : k) ≠ 0}
  one_mem' := (one_ne_zero : (1:k) ≠ 0)
  mul_mem' := mul_ne_zero

theorem loc : IsLocalization (nz k) k := by
  rw [isLocalization_iff]
  refine ⟨fun a => isUnit_iff_ne_zero.mpr a.2, ?_, fun {x y} h => ⟨1, by rw [Subtype.ext h]⟩⟩
  intro z
  by_cases hz : ‖z‖ ≤ 1
  · exact ⟨(⟨z, hz⟩, 1), mul_one _⟩
  push Not at hz
  have h0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hi : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hz.le
  exact ⟨(1, ⟨⟨z⁻¹, hi⟩, inv_ne_zero h0⟩), mul_inv_cancel₀ h0⟩

open scoped TensorProduct

variable (P : Pre (o k) (o k) s)

abbrev expand := k ⊗[o k] P.V
abbrev incl := TensorProduct.mk (o k) k P.V 1
abbrev induce := Module.End.baseChangeHom (o k) k P.V

lemma induce_incl (f : Module.End (o k) P.V) (x) :
    induce P f (incl P x) = incl P (f x) :=
  f.baseChange_tmul 1 x

lemma alg_smul (a : o k) (x : expand P) :
    (a : k) • x = a • x := algebraMap_smul k a x

def action (i : s) : (P.S i).R →ₛₗ[algebraMap (o k) k] Module.End k (expand P) where
  toFun x := induce P (P.act i x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by
    rw [(P.act i).map_smulₛₗ]
    change induce P (a • _) = _
    rw [map_smul, algebraMap_smul]

def render : Layer P where
  V := expand P
  act := action P
  law i x y := show induce P _ = _ from by rw [P.law, map_mul]; rfl
  commute h x y := (P.commute h x y).map (induce P)
  u := incl P P.u
  t := ((induce P).toLinearMap.comp P.t).liftBaseChange k
  map := {
    toFun := incl P
    map_add' := map_add _
    map_smul' := fun a x => ((incl P).map_smul a x).trans (alg_smul P ..).symm
  }
  map_act i a x := (induce_incl ..).symm
  map_u := rfl
  map_t x y := by
    erw [LinearMap.liftBaseChange_one_tmul]
    exact (induce_incl ..).symm
  clear x := by
    let := loc (k := k)
    obtain ⟨⟨y, a⟩, h⟩ := IsLocalizedModule.surj (nz k) (incl P) x
    exact ⟨a.1, a.2, y, ((alg_smul P a.1 x).trans h).symm⟩

theorem separation {x y} (h : (render P).map x = (render P).map y) :
    ∃ a : o k, (a : k) ≠ 0 ∧ a • x = a • y := by
  let := loc (k := k)
  obtain ⟨a, ha⟩ := IsLocalizedModule.exists_of_eq (S := nz k) (f := incl P) h
  exact ⟨a.1, a.2, ha⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Mulch

/-! ## Price on localized coupons -/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Mulch
variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}

lemma soft_scale {d w x y c : ℝ} (hd : 0 ≤ d) (hw : 0 < w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    soft (d * w) (c * x^w) (c * y^w) = c * (soft d x y)^w := by
  rcases hd.eq_or_lt with h|h
  · subst d
    simp only [zero_mul, soft, ite_eq_left]
    rcases le_total x y with e|e
    · rw [max_eq_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx e hw.le) hc), max_eq_right e]
    · rw [max_eq_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy e hw.le) hc), max_eq_left e]
  · have hw' : w * (d * w)⁻¹ = d⁻¹ := by rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
    have hn := (mul_pos h hw).ne'
    rw [soft, soft, ite_eq_right hn, ite_eq_right h.ne',
      Real.mul_rpow hc (by positivity), Real.mul_rpow hc (by positivity),
      ← Real.rpow_mul hx, ← Real.rpow_mul hy, hw',
      ← mul_add, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hc, inv_mul_cancel₀ hn, Real.rpow_one,
      Real.rpow_mul (by positivity)]

theorem ready {P : Pre (o k) (o k) s} (L : Layer P)
    (sep : ∀ {x y}, L.map x = L.map y → ∃ a : o k, (a : k) ≠ 0 ∧ a • x = a • y)
    (q : Charge P) {w : ℝ} (hw : 0 < w)
    (hq : ∀ (a : o k) x, q.h (a • x) = ‖(a : k)‖ ^ w⁻¹ * q.h x) :
    Nonempty (Ground P q w) := by
  have hc (a : o k) x : (q.h (a • x)) ^ w = ‖(a : k)‖ * (q.h x) ^ w := by
    rw [hq, Real.mul_rpow (by positivity) (q.nn _), ← Real.rpow_mul (norm_nonneg _),
      inv_mul_cancel₀ hw.ne', Real.rpow_one]
  obtain ⟨h, g, n⟩ := L.extend (fun x => q.h x ^ w) hc sep
  let q' : Charge (L.pre L.valid) :=
    { h := h
      nn := fun x => by
        obtain ⟨v, a, rfl⟩ := L.rep x
        rw [n, g]
        exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (q.nn _) _)
      zero := by
        rw [← map_zero L.map, g, q.zero, Real.zero_rpow hw.ne']
      unit := by
        change h L.base.u = _
        rw [L.u_map, g, q.unit, Real.one_rpow]
      prod := fun x y => by
        obtain ⟨v, a, rfl⟩ := L.rep x
        obtain ⟨t, b, rfl⟩ := L.rep y
        change h (L.base.t _ _) = _
        rw [map_smul, map_smul, LinearMap.smul_apply, L.t_map, n, n, n, n, g, g, g, q.prod,
          Real.mul_rpow (q.nn _) (q.nn _)]
        ac_rfl
      act := fun i b x => by
        obtain ⟨v, a, rfl⟩ := L.rep x
        change h (L.base.act _ _ _) ≤ _
        rw [map_smul, L.act_map, n, n, g, g]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (q.nn _) (q.act ..) hw.le) (norm_nonneg _)
      tag := by
        intro p hp
        obtain ⟨d, hd, e⟩ := q.tag hp
        refine ⟨d*w, mul_nonneg hd hw.le, ?_⟩
        intro x y hx hy
        obtain ⟨v, t, hv, ht, a, rfl, rfl⟩ := L.rep2 hx hy
        rw [L.pair, n, n, n, g, g, g, e _ _ hv ht, soft_scale hd hw (q.nn _) (q.nn _) (norm_nonneg _)] }
  exact ⟨⟨L, L.valid, q', n, g, sep⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Mulch

namespace OAI.NumberTheory.Langlands.BlochKato.Price

public theorem Charge.ground {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
    {P : Pre (o k) (o k) s} (q : Charge P) {w : ℝ} (hw : 0 < w)
    (hq : ∀ (a : o k) x, q.h (a • x) = ‖(a : k)‖ ^ w⁻¹ * q.h x) :
    Nonempty (Ground P q w) :=
  Mulch.ready (Mulch.render _) (Mulch.separation _) q hw hq

end OAI.NumberTheory.Langlands.BlochKato.Price
