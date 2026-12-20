module
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Group
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Operations
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Transport

/-!
# Grid integrality, including grouping
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {α Λ : Type}

namespace Grid.Integral

variable {X : C.Ob} {β M : Type}
variable {g : Grid W α Λ} {c : Chart W.columnShell ℝ}
variable {g' : Grid X β M} {e : β ≃ α} {b : Λ ≃ M}

theorem rebase (hg : g.Integral c) (eq : W = X)
    (p : g.Reindex g' e b X.id) : g'.Integral (c.rebase eq) := by
  subst X
  constructor
  · intro f
    have h := p.B f
    simp at h
    exact h ▸ hg.B _
  · intro a
    have h := p.σ' a
    simp at h
    exact h.symm ▸ hg.σ _

theorem repart (hg : g.Integral c) (hc : c.Law) (hc' : c.Columns)
    {u : C.Arr} (t : u :ₒ W ⟶ X) (hi : u.Iso)
    (p : g.Reindex g' e b u.inv) : g'.Integral (c.repart t hi) := by
  rw [eq_transport t hi p]
  have h := hc'.isom_repart hc t hi
  exact ⟨fun f => (c.restriction_repart t hi).integral.mp
      (h.toIntegral.comp hc ((hg.B _).comp hc (h.inv hc).toIntegral)),
    fun a => (c.restriction_repart t hi).integral.mp
      (h.toIntegral.comp hc ((hg.σ _).comp hc (h.inv hc).toIntegral))⟩

end Grid.Integral

namespace WordGrid

variable [C.Tensor] {U : Type} {g : WordGrid W α Λ} {d : Words W U}

theorem Valid.integral (hg : g.Valid)
    (h : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (x : I → U),
      (g.word I).Integral (d.chart x)) : g.Integral d :=
  ⟨fun x => (h fun _ => x).rebase W.word_unary hg.unary, h⟩

theorem Integral.pull (h : g.Integral d) {V : Type} (f : V → U) :
    g.Integral (d.pull f) :=
  ⟨fun x => h.letter (f x), fun x => h.word (f ∘ x)⟩

theorem Integral.group [C.Rectangle] [C.Length] (h : g.Integral d) (hg : g.Valid) (hd : d.Law)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    (g.group J).Integral (d.group J) :=
  (hg.group J).integral fun x =>
    (h.word (Function.uncurry x)).repart (hd.law _) (hd.columns _) _ _ (g.reindex_group J _)

end WordGrid
end OAI.NumberTheory.BSD.RADCOM.C11
