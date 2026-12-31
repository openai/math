module

public import OAI.NumberTheory.Langlands.AG.DimensionScene
import OAI.NumberTheory.Langlands.AG.ConstructibleClosure
import OAI.NumberTheory.Langlands.AG.Trdeg
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.T0
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # SceneAPI over algebraically closed fields (closure) -/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] [IsAlgClosed k]

public lemma rational_of_closed {X : Space k}
    (h : LocallyFiniteExpansion (toPt X)) {x : X.Pt} (hx : IsClosed {x}) :
    ∃ y, ratPt y = x := by
  have := h.scheme
  have h0 := dimCl_eq_zero.mpr (isMax_iff_closed.mpr hx)
  rw [h.dimCl_eq_trdeg, Cardinal.toENat_eq_zero, trdeg_eq_zero_iff] at h0
  let f : residue x ⟶ .of k k := CommAlgCat.ofHom (IsAlgClosed.lift : residue x →ₐ[k] k)
  exact ⟨X.map f (residuePoint x), by rw [ratPt_map, point_residuePoint]⟩

variable (k) in
public theorem sceneAPI : SceneAPI k := by
  have := fiberDimAPI
  constructor
  · intro X _ a ha ne
    obtain ⟨x,hx,c⟩ := FiberDimAPI.exists_closed Scene.expansion ha ne
    obtain ⟨y,rfl⟩ := rational_of_closed Scene.expansion c
    exact ⟨y,hx⟩
  · exact fun f _ ha => (FiberDimAPI.law Scene.expansion Scene.expansion f ha).image
  · intro X Y _ _ f a ha d h
    have l := FiberDimAPI.law Scene.expansion Scene.expansion f ha
    apply le_antisymm (l.upper d ?_) (l.lower d ?_) <;>
      intro y hy c <;>
      obtain ⟨z,rfl⟩ := rational_of_closed Scene.expansion c <;>
      rw [h z hy]

end OAI.NumberTheory.Langlands.AG
