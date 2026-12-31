module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Expand

/-!
# Working with eventual rows
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {I : ℕ → Type}

theorem choose_rows {Z : ℕ → Type} [∀ n, Nonempty (Z n)]
    {p : ∀ n, I n → Z n → Prop}
    (h : ∀ᶠ n in Scale.uf.f, ∀ i, ∃ z, p n i z) :
    ∃ z : ∀ n, I n → Z n, ∀ᶠ n in Scale.uf.f, ∀ i, p n i (z n i) :=
  ⟨fun n i ↦ Classical.epsilon (p n i), h.mono fun _ h i ↦ Classical.epsilon_spec (h i)⟩

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {X : World P S} {A : System X}

theorem System.OK.batch_mono (ok : A.OK) {d e : Plan P S I}
    (hd : X.s.Tall d) (he : X.s.Tall e) (h : ∀ᶠ n in Scale.uf.f, d n ≤ e n) :
    A.w d ≤ A.w e := by
  intro z hz
  rw [mem_w] at hz ⊢
  filter_upwards [hz,X.pull hd,X.pull he,X.pull h] with ω hz hd he h i
  exact (ok.stage _).mono (hd i).1 (he i).1 (h i) (hz i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
