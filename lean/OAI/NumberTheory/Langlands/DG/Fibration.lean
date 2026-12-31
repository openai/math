module

public import OAI.NumberTheory.Langlands.DG.Pointwise
public import OAI.NumberTheory.Langlands.DG.Weak
import OAI.NumberTheory.Langlands.DG.Cell.Fib
import OAI.NumberTheory.Langlands.DG.Cell.QFFPost
import OAI.NumberTheory.Langlands.DG.Cell.QFFLift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-! Basic invariance and lifting properties of diagrams. -/

universe u v
open CategoryTheory

variable {K L : Shape} {C : DGCat.{u}} {D : DGCat.{v}}

/-- Restriction along an embedding of shapes is a fibration. -/
theorem Shape.Hom.pull_fib (r : K.Hom L) (h : r.Mono) (D : DGCat) :
    (r.pull D).Fib :=
  Cell.pull_fib h D

namespace Strict

variable {F : Strict C D}

theorem Fib.post (h : F.Fib) (K : Shape) : (F.post K).Fib :=
  Cell.post_fib h K

theorem QFF.post (h : F.QFF) (K : Shape) : (F.post K).QFF :=
  Cell.qff_post h K

/-- A quasi-fully-faithful functor lifts a diagram in its essential image,
with freedom to specify lifts at vertices (including isomorphisms). -/
theorem QFF.lift (h : F.QFF) (g : Diag K D) (X : K.Obj → C.Obj)
    (e : ∀ i, F.obj (X i) ≅ g.ob i) :
    ∃ (f : Diag K C) (u : (F.post K).obj f ≅ g),
      f.ob = X ∧ ∀ i, atV u.hom i ≍ (e i).hom :=
  Cell.qff_lift h g X e

theorem QEquiv.post (h : F.QEquiv) (K : Shape) : (F.post K).QEquiv := by
  refine ⟨h.1.post K, ⟨fun g => ?_⟩⟩
  have := h.2
  obtain ⟨f,u,_⟩ := h.1.lift g _ (fun i => F.h.objObjPreimageIso (g.ob i))
  exact ⟨f,⟨u⟩⟩

theorem TrivFib.post (h : F.TrivFib) (K : Shape) : (F.post K).TrivFib :=
  ⟨h.1.post K,h.2.post K⟩

end Strict

/-- Change vertex representatives on the nose. -/
theorem Diag.with_objs (g : Diag K D) (X : K.Obj → D.Obj)
    (e : ∀ i, X i ≅ g.ob i) :
    ∃ (f : Diag K D) (u : f ≅ g), f.ob = X ∧ ∀ i, atV u.hom i ≍ (e i).hom := by
  have h : (Strict.id D).QFF := by
    intro x y n
    have p : (@(Strict.id D).map x y).homology n = LinearMap.id := by
      apply LinearMap.ext
      intro z
      obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective _ z
      rfl
    rw [p]
    exact Function.bijective_id
  have t := h.lift g X e
  rw [Strict.id_post] at t
  exact t

end OAI.NumberTheory.Langlands.DG
