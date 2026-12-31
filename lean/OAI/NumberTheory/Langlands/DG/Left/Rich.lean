module

public import OAI.NumberTheory.Langlands.DG.Left.Kan
public import OAI.NumberTheory.Langlands.DG.Left.ProjectVec
public import OAI.NumberTheory.Langlands.DG.Strict.Swap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}

/-- Enough Kan extensions and their computation on bars. -/
structure Rich (D : DGCat) : Prop where
  vertex {K : Shape} (i : K.Obj) : (vert D i).Both
  pull {K L : Shape} (r : K.Hom L) : (r.pull D).Both
  projects {C : DGCat.{0}} {i j} {I : Type} {n : I → ℤ}
    {b : ∀ a, C.Ext i j (n a)} : Spans b → Projects D b

theorem rich_vec : Rich vec where
  vertex i := ⟨reflect i,coreflect i⟩
  pull r := ⟨reflect_pull r,coreflect_pull r⟩
  projects := projects_vec

variable {D : DGCat}

private theorem Projects.after {C : DGCat.{0}} {i j} {I : Type} {n : I → ℤ}
    {b : ∀ a, C.Ext i j (n a)} (p : Projects D b)
    {E : DGCat} (F : Strict E D)
    (q : Strict.Pointwise (vert E (K := C.bar) j) (vert D (K := C.bar) j)
      (F.post C.bar) F)
    (R : Enh C E) (Y : E.Obj) (v : R.ob j ⟶ Y)
    (r : (vert E (K := C.bar) j).Coreflects (Y := R) v) :
    GProds (fun a => F.extMap ((R.extMap (b a)).post v)) := by
  have z := p ((F.post C.bar).obj R) (F.obj Y) (F.h.map v)
    (q.right (X := Y) (Y := R) v (F.h.map v) r (heq_of_eq rfl))
  have eq : (fun a => F.extMap ((R.extMap (b a)).post v)) =
      fun a => (((F.post C.bar).obj R).extMap (b a)).post (F.h.map v) := by
    funext a
    rw [F.extMap_post,R.post_extMap]
  rw [eq]
  exact z

theorem Rich.diag [Stable D] [HasProducts.{0} D.Obj] (h : Rich D) (K : Shape) :
    Rich (K ⤇ D) where
  vertex i := (h.vertex i).vert i K
  pull r := (h.pull r).swap_pull r K
  projects {C i j I n b} s R Y v r := by
    rw [gprods_vertex]
    intro k
    exact (h.projects s).after (vert D k)
      ((h.vertex (K := C.bar) j).pointwise (K := C.bar) j k) R Y v r

end Left
end OAI.NumberTheory.Langlands.DG
