module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bay.Milestone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Street

/-!
# At the side of the bridge

Passing to Cartesian coordinates, including velocities of radius and
latitude, in the relevant angular range.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Silo
open scoped Matrix

variable [Zoom]

structure Portside (s : K) (x : KV 4) : Prop where
  spin : s ≠ 0
  r : 2 < 3 + s * x 2
  y : |x 3| ≤ 0.97

namespace Portside
open scoped KArith TrigBox

variable {s : K} {x : KV 4} {a : Hall K} {e : Bool}

private lemma pos (h : Portside s x) : 0 < 3 + s * x 2 :=
  lt_trans (by norm_num) h.r

open scoped ZoomCalc.Ferry in
private lemma angle : (0.97 : K) < K.pi / 2 := by
  have : (3 : K) ≤ K.pi := by
    unfold K.pi
    ferry []
    trigbox []
  karith [this]

lemma dom (h : Portside s x) : physical s x ∈ AxK.polarDom :=
  ⟨h.pos, h.y.trans_lt angle⟩

private lemma vertical (s : K) (x : KV 4) :
    cart s x 3 = (3 + s * x 2) * K.sin (x 3) := rfl

variable [AxK.Theory]

private lemma rad_dom {s : K} {x : KV 4} (hx : physical s x ∈ AxK.polarDom) :
    Hall.radius (cart s x) = 3 + s * x 2 :=
  AxK.srad_polar hx

lemma rad (h : Portside s x) : Hall.radius (cart s x) = 3 + s * x 2 := rad_dom h.dom

lemma R (h : Portside a.s x) : a.R (cart a.s x) = x 2 := by
  rw [Hall.R, h.rad, add_sub_cancel_left, mul_div_cancel_left₀ _ h.spin]

lemma lat (h : Portside s x) : Zinc.lat (cart s x) = K.sin (x 3) := by
  rw [Zinc.lat, vertical, h.rad, max_eq_right h.r.le, mul_div_cancel_left₀ _ h.pos.ne']

lemma crown (h : Portside s x) (hy : |x 3| ≤ 0.96) : Bay.y (cart s x) = |x 3| := by
  have bound : |x 3| ≤ K.pi / 2 := (h.y.trans_lt angle).le
  have nn := K.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg (x 3))
    (bound.trans (half_le_self K.pi_pos.le))
  have e : |K.sin (x 3)| = K.sin |x 3| := by
    rw [← abs_of_nonneg nn]
    rcases abs_choice (x 3) with hx | hx <;> simp [hx]
  have absin : K.sin |x 3| ≤ K.sin 0.96 :=
    K.strictMonoOn_sin.monotoneOn
      (abs_le.mp (by rwa [abs_abs]))
      (abs_le.mp (le_trans (by norm_num) angle.le)) hy
  rw [Bay.y, crownYK, h.lat, e, min_eq_right absin, K.arcsin_sin (by rwa [abs_abs])]

lemma lat_pos (h : Portside s x) (he : 0 < Wing.sign e * x 3) :
    0 < Wing.sign e * Zinc.lat (cart s x) := by
  have b := abs_le.mp (h.y.trans_lt angle).le
  have z : (0 : K) ∈ Set.Icc (-(K.pi / 2)) (K.pi / 2) :=
    abs_le.mp (by rw [abs_zero]; exact (half_pos K.pi_pos).le)
  rw [h.lat]
  cases e <;> simp [Wing.sign] at he ⊢
  · simpa using K.strictMonoOn_sin z b he
  · simpa using K.strictMonoOn_sin b z he

lemma south (h : Portside s x) (he : 0 < Wing.sign e * x 3) :
    Bay.south (cart s x) = e := by
  have := h.lat_pos he
  cases e <;> simp [Wing.sign, Bay.south] at this ⊢
  · exact this.le
  · exact this

variable [ArcTheory]

omit [AxK.Theory] in
private lemma locally {f : KV 4 → K} (hf : HolAt f x) (h : 0 < f x) :
    ∀ᶠ y in nhdsZ x, 0 < f y := by
  obtain ⟨p, hp⟩ := exists_low h.ne'
  filter_upwards [hf.contAtZ.tendsto.eventually (eventually_high_nhdsZ p)] with y hy
  have d := hy.abs_lt hp
  rw [abs_of_pos h] at d
  karith [(abs_lt.mp d).1]

omit [AxK.Theory] in
private lemma dom_local (h : Portside s x) :
    ∀ᶠ y in nhdsZ x, physical s y ∈ AxK.polarDom := by
  obtain ⟨lo, hi⟩ := abs_lt.mp (h.y.trans_lt angle)
  filter_upwards [
    locally ((HolAt.const 3).add ((HolAt.const s).mul (HolAt.id.apply 2))) h.pos,
    locally ((HolAt.id.apply 3).sub (HolAt.const _)) (sub_pos.mpr lo),
    locally ((HolAt.const _).sub (HolAt.id.apply 3)) (sub_pos.mpr hi)]
    with y p l u using ⟨p, abs_lt.mpr ⟨sub_pos.mp l, sub_pos.mp u⟩⟩

omit [ArcTheory] in
private lemma above (h : Portside s x) : 2 < Hall.radius (cart s x) := h.rad.symm ▸ h.r

omit [ArcTheory] in
private lemma hol (h : Portside s x) : HolAt Hall.radius (cart s x) :=
  let ⟨_, w⟩ := exists_low (lt_trans (by norm_num) h.above).ne'
  ⟨_, AxK.hol_srad w⟩

private lemma radial (h : Portside s x) (v : KV 4) :
    HasDifZ Hall.radius (cart s x) (tangent s x v) (s * v 2) := by
  apply (h.hol.hasDifZ _).congr_value
  rw [← ((cart_tangent s x v).comp h.hol).difZ]
  apply HasDifZ.difZ
  have n : HasDifZ (fun x => 3 + s * x 2) x v (s * v 2) :=
    ((HasDifZ.const 3).add (((HasDifZ.id (X := KV 4)).apply 2).const_smul s)).congr_value (zero_add _)
  exact n.congr (h.dom_local.mono fun _ hy => (rad_dom hy).symm)

lemma dR (h : Portside a.s x) (v : KV 4) :
    Bay.dR a (cart a.s x) (tangent a.s x v) = v 2 := by
  apply HasDifZ.difZ
  apply (((h.radial v).sub (HasDifZ.const 3)).div (HasDifZ.const a.s) h.spin).congr_value
  field_simp [h.spin]
  ring

omit [AxK.Theory] [ArcTheory] in
private lemma velocity (s : K) (x v : KV 4) :
    tangent s x v 3 =
      K.sin (x 3) * (s * v 2) + (3 + s * x 2) * K.cos (x 3) * v 3 := by
  rw [tangent, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  show 0 * _ + 0 * _ + _ + _ = _
  rw [zero_mul, zero_mul, zero_add, zero_add]
  rfl

lemma dz (h : Portside s x) (he : 0 < Wing.sign e * x 3) (v : KV 4) :
    Bay.dz (cart s x) (tangent s x v) = K.cos (x 3) * (Wing.sign e * v 3) := by
  have nr : Hall.radius (cart s x) ≠ 0 := (lt_trans (by norm_num) h.above).ne'
  let f := fun y : KV 4 => Wing.sign e * (y 3 / Hall.radius y)
  have speed : HasDifZ f (cart s x) (tangent s x v) (K.cos (x 3) * (Wing.sign e * v 3)) := by
    apply ((((HasDifZ.id (X := KV 4)).apply 3).div (h.radial v) nr).const_smul (Wing.sign e : K)).congr_value
    rw [h.rad, vertical, velocity, smul_eq_mul]
    field_simp [h.pos.ne']
    ring
  have hf : HolAt f (cart s x) :=
    (HolAt.const _).mul ((HolAt.id.apply 3).div h.hol nr)
  have p : 0 < f (cart s x) := by
    simpa only [Zinc.lat, max_eq_right h.above.le] using h.lat_pos he
  apply HasDifZ.difZ
  apply speed.congr
  filter_upwards [locally hf p, locally (h.hol.sub (.const 2)) (sub_pos.mpr h.above)] with y hy r
  rw [Bay.z, Zinc.lat, max_eq_right (sub_pos.mp r).le, ← abs_of_pos hy]
  have sgn : |(Wing.sign e : K)| = 1 := by cases e <;> simp [Wing.sign]
  change |Wing.sign e * _| = _
  rw [abs_mul, sgn, one_mul]

end Portside

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
