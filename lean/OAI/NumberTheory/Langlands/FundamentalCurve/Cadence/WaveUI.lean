module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleStrong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-! # Varying scales: uniform integrability -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

open Filter Topology

structure Wave {I : Type} (U : UFrame I) where
  c : I → {x : ℝ // 0 < x}
  r : {x : ℝ // 0 < x}
  converges : Tendsto (fun i => (c i : ℝ)) U.f (𝓝 (r : ℝ))

theorem scale_escape {T : Arith} [T.Coherent] (A : T.Bundle) (r : {x : ℝ // 0 < x})
    (t : ℝ) : (A.scale r).escape (r * t) = r * A.escape t := by
  have plus (x : ℝ) : (A.scale r).dPlus (r * x) = r * A.dPlus x := by
    have z : (A.scale r).tiltSup [] (r * x) = ↑(r : ℝ) * A.tiltSup [] x :=
      A.scaleTiltList_tiltSup r [] x
    rwa [Bundle.tiltSup_nil, Bundle.tiltSup_nil, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at z
  simp only [Bundle.escape, Bundle.dNeg, ← mul_neg, plus, Bundle.scale_deg, Bundle.scale_rank]
  ring

namespace Wave

variable {I : Type} {U : UFrame I} {R S : I → Arith} [∀ i, Coherent (R i)]
  {A : ∀ i, (R i).Bundle} (w : Wave U)

abbrev modulate (R : I → Arith) (i : I) := (R i).scale (w.c i)

def inverse : Wave U where
  c i := ⟨(w.c i : ℝ)⁻¹, inv_pos.mpr (w.c i).property⟩
  r := ⟨(w.r : ℝ)⁻¹, inv_pos.mpr w.r.property⟩
  converges := w.converges.inv₀ w.r.property.ne'

theorem transfer [∀ i, Coherent (S i)] {B : ∀ i, (S i).Bundle} (u : UI U A)
    (hr : ∀ i, (B i).rank = (A i).rank)
    (he : ∀ i t, (B i).escape (w.c i * t) = w.c i * (A i).escape t) :
    UI U B := by
  refine UI.of_escape (by simpa [hr] using u.rank) ?_
  intro ε hε
  obtain ⟨C, hC⟩ := exists_gt (w.r : ℝ)
  have hCp := w.r.property.trans hC
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop 0).and
    (u.eventually_escape _ (div_pos hε hCp))).exists
  refine ⟨C * t, ?_⟩
  filter_upwards [w.converges.eventually_le_const hC, h] with i hci hi
  refine ((B i).escape_anti (mul_le_mul_of_nonneg_right hci ht)).trans ?_
  rw [he]
  exact (mul_le_mul hci hi ((A i).escape_nonneg _) hCp.le).trans
    (mul_div_cancel₀ _ hCp.ne').le

theorem up (u : UI U A) : UI U (fun i => (A i).scale (w.c i)) :=
  w.transfer u (fun _ => rfl) (fun _ _ => scale_escape ..)

theorem down {B : ∀ i, (w.modulate R i).Bundle} (u : UI U B) :
    UI U (fun i => (B i).unscale) := by
  refine w.inverse.transfer u (fun _ => rfl) ?_
  intro i t
  have hp := (w.c i).property.ne'
  apply mul_left_cancel₀ hp
  rw [← scale_escape (B i).unscale (w.c i)]
  simp only [inverse, mul_inv_cancel_left₀ hp, Bundle.scale_unscale]

end Wave
end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
