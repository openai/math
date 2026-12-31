module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Air
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
# Exact satellites, restricted-roles variant

As in Mountain hedge choice, refill at any requested width. Use
especially on R₂.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}

variable {a : Room K r} {s : ℕ → ℕ} {F : Face}

namespace Room.Good

theorem refill (h : a.Good s F) {v : Set ℕ} (n : v.Nonempty) {w} (p : F.supports w) :
    ∃ l : a.bow.Lad F v, l.width = w ∧ ∀ᶠ i in a.U.f, (l.w i).width = l.width := by
  obtain ⟨_,g⟩ := h
  obtain ⟨_,k⟩ := g.decks.wellStocked.has_heading
  have j : HasRole a.U (fun _ => v) := ⟨n.choose, .of_forall fun _ => n.choose_spec⟩
  obtain ⟨X,u,e⟩ := k.leading.refill j Spare.empty.batchSpare
    (.of_forall fun _ => Finset.empty_subset _) (Wallet.const k.1 p)
  have ew := e.mono fun _ h => h.2.2
  exact ⟨⟨X,w,u,(Approaches.const p).congr (ew.mono fun _ h => h.symm)⟩,rfl,ew⟩

theorem refill₂ (h : a.Good s F) {w} (p : F.supports w) :
    ∃ l : a.bow.Lad F Layout.R₂, l.width = w ∧ ∀ᶠ i in a.U.f, (l.w i).width = l.width :=
  h.refill (v := Layout.R₂) ⟨4,rfl⟩ p

end Room.Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
