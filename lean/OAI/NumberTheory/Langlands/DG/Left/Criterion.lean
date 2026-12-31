module

public import OAI.NumberTheory.Langlands.DG.Left.RepPull
public import OAI.NumberTheory.Langlands.DG.Strict.Ess
public import OAI.NumberTheory.Langlands.DG.Diag.VertexTest
public import OAI.NumberTheory.Langlands.DG.Hull
public import OAI.NumberTheory.Langlands.DG.DGCat.YonedaRep
public import OAI.NumberTheory.Langlands.DG.SwapDiag
public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.TriCat.StableImage

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}

variable {L : Shape}

/-- Generation condition on shape vertices: stable membership in a diagram
can be checked on the images of vertices. -/
def Builds (r : K.Hom L) : Prop :=
  ∀ {C : DGCat.{1}} [Stable C] {p : C.Obj → Prop}, C.triCat.Stable p →
    ∀ f : Diag L C, (∀ i, p (f.ob (r.obj i))) → ∀ j, p (f.ob j)

theorem builds_generates {B : DGCat.{0}} [Stable B] (r : K.Hom B.bar)
    (h : B.Generates r.obj) : Builds r :=
  fun {_} _ {_} s f => h (s.comap f.exact)

theorem builds_covers {B : DGCat.{0}} (r : K.Hom B.bar)
    (h : ∀ j : B.Obj, ∃ i, Nonempty ((r.obj i : B.Obj) ≅ j)) : Builds r := by
  intro C _ p s f g j
  obtain ⟨i,⟨e⟩⟩ := h j
  exact s.via_iso (f.h.mapIso e) (g i)

variable {r : K.Hom L}

theorem modules_equiv (p : RepPull r) (h : Builds r) : (r.pull vec).QEquiv := by
  apply Strict.equiv_of_coreflect (coreflect_pull r) (fun z => p.iso z)
  intro Y hy
  apply Diag.isZero_of_ob
  apply h vec.triCat.stable_zero Y
  intro i
  exact (vert vec i).exact.isZero hy

theorem modules_pull {D : DGCat} [Stable D] (q : (r.pull D).QEquiv) (B : Shape) :
    (r.pull (B ⤇ D)).QEquiv := by
  have swap (K) : (swapDiag K B D).QEquiv :=
    Strict.qEquiv_of_cancel _ (swapDiag_swapDiag ..) (swapDiag_swapDiag ..)
  exact Strict.QEquiv.inner (by rw [swap_pull_left]; exact (q.post B).comp (swap L)) (swap K)

theorem pull_descend {D : DGCat} {E : DGCat.{1}} [Stable D] [Stable E]
    (J : Strict D E) (j : J.QFF) (q : (r.pull E).QEquiv) (h : Builds r) :
    (r.pull D).QEquiv := by
  have := j.full
  refine q.descend (j.post L) (j.post K) ?_ ?_
  · exact J.post_pull r
  · rintro Y ⟨X,⟨e⟩⟩
    apply Diag.lift_image j
    exact h J.exact.stable_essImage Y (fun i => ⟨X.ob i, ⟨(vert E i).h.mapIso e⟩⟩)

/-- Morita criterion via (left) modules. -/
theorem criterion (p : RepPull r) (h : Builds r) : r.Morita :=
  fun D _ => pull_descend D.J D.J_qff (modules_pull (modules_equiv p h) D.op.bar) h

end Left
end OAI.NumberTheory.Langlands.DG
