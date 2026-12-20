module

public import OAI.NumberTheory.EllipticRank.IPC.Tile

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Press
variable {K I : Shape P.g} {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}

variable (A : D.Press a img n)

lemma rotate (f : Equiv.Perm (Fin n)) (π : E.Perm)
    (r : ∀ i j, (A.x.nth i).sig j ∘ π.act = (A.x.nth (f i)).sig j) :
    A.cut.freeze.pull π.act = A.cut.freeze ∧
      ∀ i, A.out i ∘ π.act = A.out (f i) := by
  have h (i) : A.src i ∘ π.act = A.src (f i) :=
    Draw.read_pull (c := a.ctx) (r i)
  constructor
  · simp only [cut,Test.sum_pull]
    refine Fintype.sum_equiv f _ _ fun i => ?_
    cases img
    · exact congrArg (fun x => tap (right x) 1) (h i)
    · exact congrArg (tap · (-1)) (h i)
  intro i; cases img
  · exact congrArg left (h i)
  · exact congrArg right (h i)

lemma stable (π : E.Perm) (fix : ∀ x ∈ A.cut.take, x.sig ∘ π.act = x.sig) :
    A.cut.freeze.pull π.act = A.cut.freeze ∧
      ∀ x ∈ A.cut.give, x.sig ∘ π.act = x.sig := by
  obtain ⟨l,r⟩ := A.rotate 1 π (fun i j => fix _ (A.x.mem ⟨i,j⟩))
  refine ⟨l, fun _ m => ?_⟩
  obtain ⟨i,rfl⟩ := A.mem_iff.mp m; exact r i

variable {A} {T : D.Stage}

lemma Fit.swap (h : A.Fit T) (i j : Fin n) :
    ∃ π, (A.post T).Switch (A.tag i) (A.tag j) π := by
  let f := Equiv.swap i j
  obtain ⟨π,u⟩ := h.g.symm.draw h.sub
    (show (A.x.slice f.toEmbedding).box ⊆ _ from (A.x.perm_box f).symm ▸ h.sub)
  obtain ⟨l,r⟩ := A.rotate f π (fun i k => u.sig ⟨i,k⟩)
  refine ⟨π,Cut.motion u.toMotion (π.push_fixed (by simp [cut])) l,?_,?_,?_⟩
  · have e := r i
    rw [show f i = j from Equiv.swap_apply_left _ _] at e; exact e
  · have e := r j
    rw [show f j = i from Equiv.swap_apply_right _ _] at e; exact e
  intro x m p q
  rcases Finset.mem_union.mp m with v|v
  · obtain ⟨v,w⟩ := Finset.mem_sdiff.mp v
    exact u.fixed x v w (by rw [A.x.perm_box]; exact w)
  obtain ⟨k,rfl⟩ := A.mem_iff.mp v
  have e := r k
  rw [show f k = k from Equiv.swap_apply_of_ne_of_ne
    (by rintro rfl; exact p rfl) (by rintro rfl; exact q rfl)] at e
  exact e

end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
