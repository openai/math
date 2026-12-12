module

public import OAI.AlgebraicGeometry.ZilberPink.AG.CPBasis
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineLocal

/-!
# Fraction characterization of regular functions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace

variable {I : Type} [Finite I]
variable {X : Type} [Var X]

open MvPolynomial Filter

variable {j : X → CP I} {f : X → ℂ} {x : X}

/-- Fraction presentation in homogeneous coordinates with denominator
nonvanishing at x. -/
def AsFraction (R : Type) [CommSemiring R] [Algebra R ℂ] (j : X → CP I) (f : X → ℂ) (x : X) : Prop :=
  ∃ (p q : MvPolynomial I R) (d : ℕ), 0 < d ∧ p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
    j x ∈ cpD q ∧ ∀ y v, Rep (j y) v → aeval v p = f y * aeval v q

section
omit [Var X] [Finite I]

lemma AsFraction.mk {R : Type} [CommSemiring R] [Algebra R ℂ]
    {p q : MvPolynomial I R} {d : ℕ} (hd : 0 < d)
    (hp : p.IsHomogeneous d) (hq : q.IsHomogeneous d) (hx : j x ∈ cpD q)
    (h : ∀ y, j y ∈ cpD q → cpFrac p q (j y) = f y) : AsFraction R j f x := by
  refine ⟨_,_,_,add_pos hd hd,hp.mul hq,hq.mul hq,by rw [cpD_mul hq]; exact ⟨hx,hx⟩,fun y v hv => ?_⟩
  rw [map_mul,map_mul]
  by_cases k : aeval v q = 0
  · simp [k]
  · rw [← h _ ((mem_cpD hq hv).mpr k), cpFrac_eq hp hq hv, ← mul_assoc, div_mul_cancel₀ _ k]

lemma AsFraction.frac {R : Type} [CommSemiring R] [Algebra R ℂ] (h : AsFraction R j f x) :
    ∃ (p q : MvPolynomial I R) (d : ℕ), p.IsHomogeneous d ∧ q.IsHomogeneous d ∧
      j x ∈ cpD q ∧ ∀ y, j y ∈ cpD q → cpFrac p q (j y) = f y := by
  obtain ⟨p,q,d,_,hp,hq,hx,h⟩ := h
  refine ⟨_,_,_,hp,hq,hx,fun y hy => ?_⟩
  obtain ⟨v,hv⟩ := exists_rep (j y)
  rw [cpFrac_eq hp hq hv,h _ _ hv,mul_div_cancel_right₀ _ ((mem_cpD hq hv).mp hy)]

private lemma AsFraction.aux {R : Type} [CommSemiring R] [Algebra R ℂ] {i : I}
    (hi : j x ∈ patch i)
    (h : ∃ p q : MvPolynomial I R, aeval (patchMap j i ⟨x,hi⟩) q ≠ 0 ∧
      ∀ y, aeval (patchMap j i y) q ≠ 0 →
        f y = aeval (patchMap j i y) p / aeval (patchMap j i y) q) :
    AsFraction R j f x := by
  obtain ⟨p,q,hx,h⟩ := h
  have dp := le_max_left p.totalDegree q.totalDegree
  have dq := le_max_right p.totalDegree q.totalDegree
  refine AsFraction.mk (by simp) (homog_cpLift i dp) (homog_cpLift i dq)
    ((mem_cpD_cpLift dq).mpr ⟨hi,hx⟩) (fun y hy => ?_)
  obtain ⟨hi,hn⟩ := (mem_cpD_cpLift dq).mp hy
  rw [cpFrac_cpLift dp dq hi]
  exact (h ⟨y,hi⟩ hn).symm

end

lemma Imm.asFraction_iff (hj : Imm j) : AsFraction ℂ j f x ↔ MorphAt f x := by
  constructor
  · intro h
    obtain ⟨p,q,d,hp,hq,hx,h⟩ := h.frac
    refine ((morphAt_cpFrac hp hq hx).comp (hj.morph.morphAt x)).congr ?_
    exact eventually_of_mem (((zo_cpD q).preimage hj.morph).mem_znhds hx) h
  · intro h
    obtain ⟨i,hi⟩ := exists_inChart (j x)
    have : Fact (ZLC (j ⁻¹' patch i)) := ⟨(hj.morph.zo_patch i).zlc⟩
    have h1 : MorphAt (fun y : j ⁻¹' patch i => f y) ⟨x,hi⟩ :=
      MorphAt.comp_morph (f := Subtype.val) (x := ⟨x,hi⟩) h morph_val
    have h2 := (hj.patchMap (i := i)).morphAt_iff.mp h1
    exact AsFraction.aux (i := i) hi h2

lemma Imm.asFraction_q_iff [QForm X] (hj : Imm j) (qj : QMorph j) :
    AsFraction qbar j f x ↔ QMorphAt f x := by
  constructor
  · intro h
    obtain ⟨p,q,d,hp,hq,hx,h⟩ := h.frac
    refine ((qmorphAt_cpFrac hp hq hx).comp (qj.qmorphAt x)).congr ?_
    exact eventually_of_mem (((zo_cpD q).preimage hj.morph).mem_qnhds
      ((defined_cpD q).preimage qj) hx) h
  · intro h
    obtain ⟨i,hi⟩ := exists_inChart (j x)
    have : Fact (ZLC (j ⁻¹' patch i)) := ⟨(hj.morph.zo_patch i).zlc⟩
    have : Fact (Defined (j ⁻¹' patch i)) := ⟨qj.defined_patch i⟩
    have h1 : QMorphAt (fun y : j ⁻¹' patch i => f y) ⟨x,hi⟩ :=
      QMorphAt.comp_qmorph (f := Subtype.val) (x := ⟨x,hi⟩) h qmorph_val
    have h2 := ((hj.patchMap (i := i)).qmorphAt_iff qj.patchMap).mp h1
    exact AsFraction.aux (i := i) hi h2

end OAI.AlgebraicGeometry.ZilberPink.AG
