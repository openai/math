module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Expressions
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-!
# Mirroring internal reindexing
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

section
variable [M : World] [Arith M]

/-- An external reindexing backed by an internal one. -/
structure Mirror (I J : Type) [FrameIx I] [FrameIx J] where
  eqv : I ≃ J
  inside : ★((⬡(ixOf I)).α ≃ (⬡(ixOf J)).α)
  same (x : I) : ☆(inside ⬡(toIx I x) = ⬡(toIx J (eqv x)))

end

lemma mirrored : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J]
    (e : ★((⬡(ixOf I)).α ≃ (⬡(ixOf J)).α)),
    ∃ m : Mirror I J, m.inside = e := by
  eventually M =>
  intro I J _ _ e
  have ex : ∀ x : (ixOf I).E, ∃ y : (ixOf J).E, ☆(e x = y) := by transfer; simp
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro x y h; transfer [h, hf x, hf y]; apply e.injective; grind
    · intro y
      obtain ⟨x,h⟩ : ∃ x : (ixOf I).E, ☆(e x = y) := by transfer; exact e.surjective _
      exact ⟨x, by transfer [h,hf x]; grind⟩
  let e' := Equiv.ofBijective f bij
  refine ⟨⟨(toIx I).trans (e'.trans (toIx J).symm),e,?_⟩,rfl⟩
  intro x
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  exact hf _

lemma Mirror.vec (K : Type) [Nonempty K] : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J]
    (m : Mirror I J) (v : iVec K J),
    asVec K J v ∘ m.eqv = asVec K I ✧(v ∘ ⬡(m.inside)) := by
  eventually M =>
  intro I J _ _ m v
  funext i
  rw [Function.comp_apply]
  lin_transfer [m.same i]
  simp; grind
lin_rule Mirror.vec

lemma Mirror.mat (K : Type) [CommRing K] : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J]
    (m : Mirror I J) (A : iMat K J J),
    (asMat K J J A).submatrix m.eqv m.eqv =
      asMat K I I ✧(A.submatrix ⬡(m.inside) ⬡(m.inside)) := by
  eventually M =>
  intro I J _ _ m A
  ext i j
  rw [submatrix_apply]
  lin_transfer [m.same i,m.same j]
  simp; grind
lin_rule Mirror.mat

lemma Mirror.gl (K : Type) [CommRing K] : ∀ᵂ M, ∀ [HasCommRing M K]
    (I J : Type) [FrameIx I] [FrameIx J]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (m : Mirror I J) (g : iGL K J),
    glReindex m.eqv.symm (asGL K J g) =
      asGL K I ✧(glReindex (⬡(m.inside)).symm g) := by
  eventually M =>
  intros
  apply Units.ext
  rw [glReindex_val,reindex_apply,Equiv.symm_symm]
  lin_transfer
  simp [glReindex_val]
lin_rule Mirror.gl

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
