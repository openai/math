module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PositiveGroup

/-!
# Density in a real form
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealApproximation

variable {V : Type} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

lemma approx (c : V →ₗ⋆[ℂ] V) (A : AddSubgroup V)
    (q : ∀ (t : ℚ) {x}, x ∈ A → (t : ℝ) • x ∈ A)
    (r : ∀ x ∈ A, c x = x) {x} (hx : c x = x)
    (s : x ∈ Submodule.span ℂ (SetLike.coe A)) :
    x ∈ closure (SetLike.coe A) := by
  suffices ∀ a : ℂ, re c (a • x) ∈ A.topologicalClosure by
    simpa only [one_smul,re_of_mem c _ hx] using! this 1
  clear hx
  induction s using Submodule.span_induction with
  | mem x hx =>
      intro a
      have e : re c (a • x) = a.re • x := by
        rw [re_eq,map_smulₛₗ,r x hx,← add_smul,Complex.add_conj,smul_smul]
        rw [← complex_smul]; push_cast; module
      rw [e]
      exact Rat.denseRange_cast.induction_on a.re
        (A.isClosed_topologicalClosure.preimage (continuous_id.smul continuous_const))
        (fun t => A.le_topologicalClosure (q t hx))
  | zero => intro a; simp
  | add _ _ _ _ i j => intro a; rw [smul_add,map_add]; exact add_mem (i _) (j _)
  | smul _ _ _ i => intro a; rw [smul_smul]; exact i _

end RealApproximation

lemma RealApproximation.matrix_approx {n m : Type} [Fintype n] [Fintype m]
    (S : Submodule ℂ (Matrix n m ℂ)) (d : DefinedOver ℚ (SetLike.coe S))
    {x} (hx : x ∈ S) (r : twist cc x = x) :
    x ∈ closure {y | y ∈ S ∧ IsRationalPoint ℚ y} := by
  let c : Matrix n m ℂ →ₗ⋆[ℂ] Matrix n m ℂ :=
    ⟨⟨twist cc,twist_add cc⟩,twist_smul cc⟩
  let A : AddSubgroup (Matrix n m ℂ) :=
    { carrier := {y | y ∈ S ∧ IsRationalPoint ℚ y}
      zero_mem' := ⟨S.zero_mem,fun _ _ => twist_zero _⟩
      add_mem' := fun a b => ⟨S.add_mem a.1 b.1,a.2.add b.2⟩
      neg_mem' := fun a => ⟨S.neg_mem a.1,a.2.neg⟩ }
  refine RealApproximation.approx c A ?_ (fun _ h => h.2 cc (Fixes.rat cc)) r
    (d.span_rat_matrix.symm ▸ hx)
  intro t x h
  rw [← RealApproximation.complex_smul,Complex.ofReal_ratCast]
  refine ⟨S.smul_mem _ h.1,fun σ hs => ?_⟩
  rw [twist_smul,h.2 σ hs,twist_complex,map_ratCast]

lemma QGrp.lie_approx (G : QGrp) {X} (hx : X ∈ G.clear) :
    X ∈ closure {Y : G.lie | IsRationalPoint ℚ Y.val} := by
  rw [closure_subtype]
  refine closure_mono ?_
    (RealApproximation.matrix_approx G.lie.toSubmodule G.rational.lieOf X.property (congrArg Subtype.val hx))
  exact fun _ h => ⟨⟨_,h.1⟩,h.2,rfl⟩
