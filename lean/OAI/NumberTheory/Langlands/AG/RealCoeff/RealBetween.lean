module

public import OAI.NumberTheory.Langlands.AG.RealCoeff
public import OAI.LinearAlgebra.Langlands.PointedCone.ConeInterior
import Mathlib.Tactic.Module
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Rational points of algebraically open sets -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.RealCoeff

open LinearAlgebra.Langlands
open Set TensorProduct PointedCone

variable {M : Type*} [AddCommGroup M]

theorem exists_rational_open (S : Set (RealCoeff M)) (ne : S.Nonempty)
    (h : ∀ a ∈ S, ∀ v, ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Ioo 0 r, a + s • v ∈ S) :
    ∃ a, Rational a ∧ a ∈ S := by
  suffices k : ∀ x y : RealCoeff M, y+x ∈ S → ∃ a, Rational a ∧ y+a ∈ S by
    obtain ⟨x,hx⟩ := ne
    simpa only [zero_add] using k x 0 (by simpa)
  intro x
  induction x using TensorProduct.inductionOn with
  | add x z ix iz =>
    intro y hy
    obtain ⟨a, ra, ha⟩ := iz (y + x) (by rwa [add_assoc])
    obtain ⟨b, rb, hb⟩ := ix (y + a) (by rwa [add_right_comm])
    exact ⟨_, ra.add rb, by rwa [← add_assoc]⟩
  | tmul r m =>
    rw [show r ⊗ₜ[ℤ] m = r • of m from by
      rw [show of m = 1 ⊗ₜ[ℤ] m from rfl, smul_tmul', smul_eq_mul, mul_one]]
    intro y hy
    obtain ⟨d, hd, h⟩ := h _ hy (of m)
    obtain ⟨q, l, u⟩ := exists_rat_btwn (lt_add_of_pos_right r hd)
    specialize h (q-r) ⟨sub_pos.mpr l, by rwa [sub_lt_iff_lt_add, add_comm]⟩
    refine ⟨_, (rational_of m).smul q, ?_⟩
    simpa [add_assoc, ← add_smul, Rat.cast_smul_eq_qsmul] using h

private lemma small {C : PointedCone ℝ (RealCoeff M)} {x} (hx : x ∈ C.algInterior)
    (v : RealCoeff M) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Ioo 0 r, x + s • v ∈ C.algInterior := by
  obtain ⟨r,hr,h⟩ := hx v
  refine ⟨r⁻¹, inv_pos.mpr hr, fun s hs => ?_⟩
  have h' := absorb_strict hx h ((lt_inv_comm₀ hs.1 hr).mp hs.2)
  simpa [smul_add, hs.1.ne'] using C.algInterior.smul_mem hs.1 h'

/-- Any open interval contains a rational. -/
theorem exists_rational_between {C : PointedCone ℝ (RealCoeff M)} {x y}
    (h : y - x ∈ C.algInterior) :
    ∃ a, Rational a ∧ a - x ∈ C.algInterior ∧ y - a ∈ C.algInterior := by
  refine exists_rational_open {a | a-x ∈ C.algInterior ∧ y-a ∈ C.algInterior} ?_ ?_
  · have hh := C.algInterior.smul_mem (inv_pos.mpr zero_lt_two) h
    refine ⟨(2⁻¹:ℝ) • (x+y), ?_, ?_⟩ <;> convert hh using 1 <;> module
  · intro a ha v
    obtain ⟨p,hp,l⟩ := small ha.1 v
    obtain ⟨q,hq,u⟩ := small ha.2 (-v)
    refine ⟨_,lt_min hp hq,fun s hs => ⟨?_, ?_⟩⟩
    · rw [add_sub_right_comm]
      exact l s ⟨hs.1, (lt_min_iff.mp hs.2).1⟩
    · rw [← sub_sub, sub_eq_add_neg _ (s • v), ← smul_neg]
      exact u s ⟨hs.1, (lt_min_iff.mp hs.2).2⟩

end OAI.NumberTheory.Langlands.AG.RealCoeff
