module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Locus
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Reflection
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Field
import all OAI.NumberTheory.Transcendence.IteratedPeriods.MeromorphicTrace
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Twins

Neighbors in the tiny locus give the same external type.
For the automorphism, as in OAI.NumberTheory.Transcendence.IteratedPeriods.Flight
(using that work for `embed`).
-/

public section
namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard MvPolynomial

theorem tiny_translate :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ P : MvPolynomial i.E (tinyField u),
        ∃ p : MP i, MPay (.tiny u) p ∧
          ∀ x : Space i, aeval (atIdx x) P = p.eval x := by
  eventually M =>
  have := ‡evalWorld
  intro i hi u hu P
  have g := strongTiny hu
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_,‡MPay.const g ((‡tinyField_mem hu).mp a.property), fun x => ?_⟩
    rw [aeval_C,EvalWorld.eval_C]
    rfl
  | add P Q hp hq =>
    obtain ⟨_,pay,e⟩ := hp
    obtain ⟨_,pay',e'⟩ := hq
    refine ⟨_,‡MPay.add g pay pay',fun x => ?_⟩
    rw [map_add,e,e',EvalWorld.eval_add]
  | mul_X P j hp =>
    obtain ⟨_,pay,e⟩ := hp
    refine ⟨_,‡MPay.mul g hi pay (‡MPay.var g j),fun x => ?_⟩
    rw [map_mul,aeval_X,e,EvalWorld.eval_mul,EvalWorld.eval_X]

open OAI.NumberTheory.Transcendence in
theorem Captures.twin :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {x : Space i} {r}, Captures (.tiny u) r x →
        ∀ {y : Space i}, ☆(y ∈ r.hull x) → Reflects (.low u) x y → MatchedSample u x y := by
  eventually M =>
  have := ‡indexWorld
  intro i hi u hu x r cap y hy ref
  have := Ix.finite hi
  have h (P : MvPolynomial i.E (tinyField u)) :
      aeval (atIdx x) P = 0 ↔ aeval (atIdx y) P = 0 := by
    obtain ⟨p,pay,e⟩ := ‡tiny_translate hi hu P
    rw [e,e]
    refine ⟨fun zero => ?_,ref p (‡MPay.step (tiny_low hu) pay)⟩
    have w := ‡Captures.generic hi (strongTiny hu) cap pay zero
    transfer [hy,w]; exact w _ hy
  obtain ⟨f,e⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.exists_adjoinFieldHom_of_aeval_eq_zero_iff h
  obtain ⟨a,w⟩ := Fields.exists_extend_adjoin (Set.finite_range _) f
  exact ⟨a,fun j => (w _).trans (e j)⟩

theorem twins :
    ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
      ∀ {x : Space i} {r}, Captures (.tiny u) r x → Pays (.poly u) x →
        ∃ s : ★ ℝ, 0 < s ∧ ∀ y : Space i, ☆(y ∈ r.hull x ∧ dist y x < s) → MatchedSample u x y := by
  eventually M =>
  intro i hi u hu x r cap pay
  obtain ⟨D,-,-,ref,-⟩ := ‡reflection hi hu pay
  refine ⟨_,RealAPI.exp_pos (-D),fun y hy => ‡Captures.twin hi hu cap ?_ (ref _ ?_)⟩
  · transfer [hy]; exact hy.1
  · transfer [hy]; exact hy.2.le

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
