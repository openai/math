module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Sea
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Glow
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowField
public import OAI.NumberTheory.Langlands.DiffusePencil
import OAI.NumberTheory.Langlands.Cocountable

/-!
# The stage scalar ocean
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ArithmeticIntersections FundamentalCurve ArithmeticGeometry.Langlands.Script Sea
open scoped Ac

attribute [local instance] scriptScalar

@[instance_reducible] def stageSea {B : Base} [B.Valid] [HaveManyScalars] : Sea B.R.G where
  k := B.R.k
  alg := (B.R.kEnd.symm.toRingHom.comp B.integralUnit).toAlgebra
  map := B.R.ηT.mapUnitHom.comp B.R.kEnd.toRingHom
  compat _ _ := rfl

variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C] [Abel C] [Measured C] [HaveDiffuse]

lemma rare {D : C} (t : Tide D) (n : ℕ) (u : Fin n → t.R)
    (h : Ideal.span (Set.range u) = ⊤) :
    {c : k C | ¬ IsUnit (∑ i, c ^ i.val • u i)}.Countable := by
  refine (cocountable_primitive (k := k C) t.op.toRingHom n u h).mono ?_
  intro _ hn hu
  exact hn (IsLocalHom.map_nonunit (f := t.op) _ hu)

lemma openSea : OpenSea C where
  many t n u h := by
    intro f
    apply Set.not_countable_univ (α := k C)
    rw [← Set.union_compl_self {c : k C | IsUnit (∑ i, c ^ i.val • u i)}]
    exact f.countable.union (rare t n u h)
  pivot {_} t {x y} h := by
    have s : Ideal.span (Set.range (![x,y])) = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      obtain ⟨r,s,h⟩ := h
      rw [← h]
      exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0,rfl⟩))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1,rfl⟩))
    simpa [Fin.sum_univ_two] using rare t 2 _ s

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
