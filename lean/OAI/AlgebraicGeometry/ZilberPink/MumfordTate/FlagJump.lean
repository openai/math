module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ExpressionBounds
import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarExtension

/-!
# Slot flag
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

variable {I : Type} [DecidableEq I] [Fintype I] {K : Type} [Field K] {i j : I} (d : i ≠ j) {B : ℕ}

def leap (z : K) : GL I K :=
  ⟨transvection i j z, transvection i j (-z),
    by rw [transvection_mul_transvection_same _ _ d, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same _ _ d, neg_add_cancel, transvection_zero]⟩

def crest (B : ℕ) (i : I) (a : I) : ℤ := if a = i then B else B + 1

def flagDifference (B : ℕ) (z : K) : ModuleFlag K I := framed (leap d z).val (crest B i)

lemma flagDifference_fits (z : K) : Fits (B+1) (flagDifference d B z) :=
  InScale.fits (by intro a; unfold crest; split <;> omega) |>.push (Units.isUnit _)

lemma flagDifference_scale {K' : Type} [Field K'] (z : K) (σ : K →+* K') :
    (flagDifference d B z).vecScale σ = flagDifference d B (σ z) := by
  have u : Shows (flagDifference d B z) (crest B i) (leap d z).val := ⟨Units.isUnit _,rfl⟩
  have t := (shows_scale σ u).2
  have e : (leap d z).val.map σ = (leap d (σ z)).val := by
    ext; simp [leap,transvection,Matrix.single_apply,one_apply]
    split <;> simp
  rw [e] at t; exact t.symm

lemma flagDifference_top (z : K) {p : ℤ} (h : p ≤ B) : flagDifference d B z p = ⊤ := by
  apply top_unique
  intro x _
  apply mem_framed.mpr
  refine ⟨(leap d z)⁻¹.val *ᵥ x,?_, by rw [mulVec_mulVec,Units.mul_inv,one_mulVec]⟩
  intro a lo; unfold crest at lo; split at lo <;> omega

open Grid
lemma flagDifference_high [M : World] [Arith M] {X : InternalSystem} {e : ★TensorExpr} [Finite (X.track e).E]
    {i j : (X.track e).E} (d : i ≠ j) [CharZero K] (f : K →+* ★ℂ) (x)
    {w} (h : InScale B w) (z : K) :
    High X e f x w (flagDifference d B z) := by
  have w := flagDifference_fits (B:=B) d z
  constructor
  · exact ⟨w.anti,⟨_,w.lo⟩,⟨_,w.hi⟩⟩
  · intro p
    rcases le_or_gt p (B : ℤ) with hp|hp
    · rw [flagDifference_top _ _ hp]; exact le_top
    rw [h.fits.bot hp]; exact bot_le
  intro A _ D p v hv
  by_cases g : p-1 ≤ (B : ℤ)
  · rw [flagDifference_top _ _ g];trivial
  rw [w.bot (by omega),Submodule.mem_bot] at hv
  rw [hv,_root_.map_zero]
  exact zero_mem _

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
