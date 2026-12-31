module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardLink

/-!
# Board transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED Poles
open scoped Scalar

variable {α P V : Type} [AddCommGroup P] [Lattice P]
variable {C : Ac.{0}} [Abel C]
variable {β : Type} {D : Ac.{0}} [Abel D]

namespace Board

def map (b : Board C α P V) (F : AF C D) (h : F.Exact) : Board D α P V where
  grid := b.grid.map F h
  lane k l p := F.columns (b.lane k l p)

variable [Scalar C] [Measured C] [Scalar D] [Measured D]
variable {E : Ac.{0}} [Abel E] [Scalar E] [Measured E]
variable {r : ℝ}

theorem linked_map (b : Board C α P V) (F : AF C D)
    (hf : F.Scales r) (hs : Scalar.Pres F) :
    b.Linked (b.map F hf.exact) id id r :=
  ⟨F, hf, hs, b.grid.viewMap F hf.exact, fun _ _ _ => F.colVia_refl _⟩

variable {b : Board C α P V} {c : Board D β P V}

theorem Linked.trans {γ : Type} {d : Board E γ P V} {s : ℝ}
    {i : α → β} {i' : β → γ} {j : (α → P) → β → P} {j' : (β → P) → γ → P}
    (h : b.Linked c i j r) (h' : c.Linked d i' j' s) :
    b.Linked d (i' ∘ i) (j' ∘ j) (r * s) := by
  obtain ⟨F, hf, hs, v, hv⟩ := h
  obtain ⟨G, hg, hs', w, hw⟩ := h'
  refine ⟨F.seq G, hf.seq hg, hs.seq hs', v.trans w, fun k l p => ?_⟩
  exact (F.colVia_seq (v.frame p) hf.exact hg.exact (w.frame _) _).trans
    ((congrArg _ (hv k l p)).trans (hw (i k) l (j p)))

variable [Module ℝ P] [Poles P]

theorem Matches.trans_link {d : Board E β P V} {i : α ↪ β}
    (h : b.Matches c i) (h' : c.Linked d id id 1) : b.Matches d i := by
  intro q
  have hh := (h q).trans h'
  rwa [mul_one] at hh

theorem Matches.map {i : α ↪ β} (h : b.Matches c i)
    (F : AF D E) (hf : F.Scales 1) (hs : Scalar.Pres F) :
    b.Matches (c.map F hf.exact) i :=
  h.trans_link (c.linked_map F hf hs)

end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
