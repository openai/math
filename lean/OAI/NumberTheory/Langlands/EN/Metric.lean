module

public import OAI.NumberTheory.Langlands.EN.Em.Complete
public import OAI.Geometry.Langlands.BTCone.ConeDefs
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Emitter metric structure

The CAT(0) and cone conclusions use only the geometry and basic
emission calculations.

`EmMetricTheorem` gives in addition (assuming control and splitting)
the identification with the metric of the BT lattice. See P7,
wave-entropy, `Wflag:prop:EN2-metric`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} {G : Geo K} {A : ALab K}

namespace Em

open Geometry.Langlands Langlands

private theorem emits_mix {x y u v : State G A.lab} (hx : Emits A x u) (hy : Emits A y v)
    (t : ℝ) : Emits A (interp x y t) (interp u v t) := by
  rw [Emits, Emit, ← interp_tens, push_interp, hx.eq, hy.eq]

private theorem mix_capped (x y : Em G A) (t : ℝ) :
    Capped A (interp x.state y.state t) := by
  obtain ⟨a, b, hx⟩ := x.capped
  obtain ⟨c, d, hy⟩ := y.capped
  replace hx := hx.mono (min_le_left a c) (le_max_left b d)
  replace hy := hy.mono (min_le_right a c) (le_max_right b d)
  have hl := emits_mix hx.low.emit hy.low.emit t
  have hu := emits_mix hx.high.emit hy.high.emit t
  rw [interp_self] at hl hu
  exact ⟨_, _, hx.le, hl, hu⟩

instance : CAT0 (Em G A) where
  comparison x y t ht ht' :=
    ⟨⟨_, mix_capped x y t, emits_mix x.emits y.emits t⟩,
      fun z => comparison_interp x.state y.state ht ht' z.state⟩

@[simp] theorem state_interp (x y : Em G A) (t : ℝ) :
    (interp x y t).state = interp x.state y.state t :=
  isometry_state.interp ..

theorem interp_mono {x y u v : Em G A} (hx : x ≤ u) (hy : y ≤ v) (t : ℝ) :
    interp x y t ≤ interp u v t := by
  rw [le_def, state_interp, state_interp]
  exact emits_mix hx hy t

variable [IsCone G]

theorem emit_dilation {J : Lab K} {f : Lab.Map J A.lab}
    {x : State G J} {y : State G A.lab} (h : Emit A f x y) (s : ℝ) :
    Emit A f (dilate s x) (dilate s y) := by
  rw [Emit, ← dilate_tens, push_dilate, h.eq]

instance : CAT0Cone (Em G A) where
  similar x y t ht ht' := by
    rw [← dist_state, state_interp, state_interp, state_zero]
    exact CAT0Cone.similar x.state y.state t ht ht'
  radial x r hr := by
    refine ⟨⟨dilate r x.state, ?_, emit_dilation x.emits _⟩, isRadialPoint_dilate x.state hr⟩
    obtain ⟨_, _, h⟩ := x.capped
    have hl := emit_dilation h.low.emit r
    have hu := emit_dilation h.high.emit r
    rw [dilate_anchor _ _ _ hr] at hl hu
    exact ⟨_, _, mul_le_mul_of_nonneg_left h.le hr, hl, hu⟩

@[simp] theorem state_dilate (s : ℝ) (x : Em G A) :
    (dilate s x).state = dilate s x.state := by
  rw [← dilate_clamp s x, ← dilate_clamp s x.state]
  exact IsRadialPoint.eq (isRadialPoint_dilate x (le_max_right ..)) (le_max_right ..)

instance [EmCore G] : BTCone (Em G A) where
  dilate_mono r _ _ h := by
    rw [le_def, state_dilate, state_dilate]
    exact emit_dilation h r

end Em

/-- The state metric agrees with that of the BT structure (total units). -/
class EmMetricTheorem : Prop extends EmCoreTheorem where
  metric {K : LabelKit} (G : Geo K) [Control G] [Split G] (A : ALab K) :
    BTMetric (Em G A)

attribute [instance] EmMetricTheorem.metric

end OAI.NumberTheory.Langlands.EN
