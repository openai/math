module

public import OAI.NumberTheory.Langlands.LocalArcExists
public import OAI.NumberTheory.Langlands.MotionIndex
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Real place complexifies along degree two arc
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

open InfinitePlace Langlands.NumberField.InfinitePlace QuadraticAlgebra

private lemma real_no_i {E : Type} [Field E] [NumberField E]
    {w : InfinitePlace E} (h : w.IsReal) (z : E) (e : z^2 = -1) : False := by
  let emb := embedding_of_isReal h
  have he : (emb z)^2 = -1 := by rw [← map_pow,e,map_neg,map_one]
  linarith [sq_nonneg (emb z)]

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} (P : Prolong K ι v)

lemma quadratic_arc (rv : absDegree v.Comp = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι' : ClosureHom ℚ E)
      (w : InfinitePlace E) (Q : Prolong K ι' w) (b : LocalArc P Q),
      absDegree w.Comp = 2 ∧ b.a.f.base.degree = 2 := by
  have hr := v.isReal_or_isComplex.resolve_right fun hc => by
    have := v.absDegree_comp.trans (mult_isComplex ⟨_,hc⟩)
    omega
  let E := QuadraticAlgebra F (-1) 0
  have : Fact (∀ r : F, r ^ 2 ≠ -1 + 0 * r) :=
    ⟨fun r e => real_no_i hr r (by simpa using e)⟩
  have : NumberField E := NumberField.of_module_finite F E
  let f := ClosureHom.of (algebraMap F E)
  obtain ⟨a,ha⟩ := MotionArc.exists_arc K ι (f.comp ι) f
  obtain ⟨w,Q,b,hb,-⟩ := LocalArc.exists_above_inf P a
  refine ⟨E,_,_,_,w,Q,b,?_,?_⟩
  · have ei : (ω:E)^2 = -1 := by rw [sq, omega_mul_omega_eq_add]; simp
    have hc := w.isReal_or_isComplex.resolve_left fun h => real_no_i h _ ei
    exact w.absDegree_comp.trans (mult_isComplex ⟨_,hc⟩)
  · rw [hb,ha]
    change (algebraMap F E).degree = _
    rw [RingHom.degree_algebraMap]
    apply QuadraticAlgebra.finrank_eq_two

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
