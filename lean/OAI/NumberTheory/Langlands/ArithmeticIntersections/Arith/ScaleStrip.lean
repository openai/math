module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleLat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CanSpecContinuous
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge

/-! # Rational strips by form acceptance; scaling -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {R : Arith}

def Admits {P : R.G} (U V : Form P) (X : Sb P) : Prop :=
  ∀ B f, U.accepts B f → f.range ≤ X → V.accepts B f

lemma admits_iff (A : R.Bundle) {V : Form A.gen} (h : V ≤ A.form)
    {X} (hx : A.Rational X) :
    Admits A.form V X ↔ A.sat X ≤ A.shadow V := by
  have eq (B : R.Bundle) (f : Mor B.obj A.obj) : (B.map A f).range ≤ X ↔ f.range ≤ A.sat X := by
    rw [hx.le_sat_iff,B.fiber_range]
  have shadow (B : R.Bundle) (f : Mor B.obj A.obj) :
      V.accepts B (B.map A f) ↔ f.range ≤ A.shadow V := by
    rw [V.accepts_iff,A.range_le_shadow_iff h]
  constructor
  · intro t
    let B := Bundle.of (A.sat X).obj
    have k : (A.sat X).incl.range ≤ A.shadow V :=
      (shadow B _).mp (t B _ ⟨_,rfl⟩ ((eq B _).mpr (by simp)))
    simpa using k
  · rintro k B _ ⟨f,rfl⟩ hf
    exact (shadow B f).mpr (((eq B f).mp hf).trans k)

namespace Place
variable [Full R] {v : R.Place} {A : R.Bundle} {a b : ℝ} {X : A.Cut}

lemma strip_le_iff (hx : A.Rational X) (hab : a ≤ b)
    {y : v.Lat A} (hy : y ≤ v.scalarLat A b) :
    v.canSpec.strip a b A X ≤ y ↔
      Admits (v.scalarLat A b).form y.form X ∧ v.scalarLat A a ≤ y := by
  have h₁ := v.canSpec.strip_upper a b A X
  have h₂ := v.canSpec.strip_lower a b A X
  rw [min_eq_left hab] at h₂
  have e : (v.scalarLat A b).form = _ := A.shift_form v b
  have le : y.form ≤ (v.scalarLat A b).form := hy
  rw [e] at le
  rw [← Lat.part_le_part h₁ hy, -- part strip formula as CanSpecGood
    Specialization.strip,part_grow,v.canSpec_rat a b hx,← v.proj_push_sat a b hx,
    Mor.pull_push,ker_proj_part,min_eq_left hab, sup_le_iff,
    Lat.part_le_part (h₂.trans h₁) hy, e, admits_iff _ le (hx.shift ..)]
  rfl

namespace Scales
variable {c d : {x : ℝ // 0 < x}}
    {w : (R.scale c).Place} (h : v.Scales w d)

omit [Full R] in
lemma scalar (A : R.Bundle) (t) :
    h.lat (v.scalarLat A t) = w.scalarLat (A.scale c) (d*t) :=
  Lat.ext (h.scale_shift A.form t)

lemma strip_rat [Full (R.scale c)] (hx : A.Rational X) (hab : a ≤ b) :
    h.lat (v.canSpec.strip a b A X) = w.canSpec.strip (d*a) (d*b) (A.scale c) X := by
  let z := w.canSpec.strip (d*a) (d*b) (A.scale c) X
  have hz := w.canSpec.strip_upper (d*a) (d*b) (A.scale c) X
  have hr : (A.scale c).Rational X := hx
  have main (y) (hy : y ≤ v.scalarLat A b) :
      h.lat (v.canSpec.strip a b A X) ≤ h.lat y ↔ z ≤ h.lat y := by
    unfold z
    rw [h.lat.le_iff_le, strip_le_iff hx hab hy,
      strip_le_iff hr (mul_le_mul_of_nonneg_left hab d.prop.le)
        (by rw [← h.scalar,h.lat.le_iff_le]; exact hy),
      ← h.scalar A b, ← h.scalar A a,h.lat.le_iff_le]
    exact and_congr_left' ⟨fun t B => t B.unscale,fun t B => t (B.scale c)⟩
  change _ = z
  refine le_antisymm ?_ ((main _ (v.canSpec.strip_upper a b A X)).mp le_rfl)
  have hy : h.lat.symm z ≤ v.scalarLat A b := by
    rw [← h.lat.le_iff_le,h.lat.apply_symm_apply,h.scalar]
    exact hz
  simpa using (main _ hy).mpr (by simp)

end Scales
end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
