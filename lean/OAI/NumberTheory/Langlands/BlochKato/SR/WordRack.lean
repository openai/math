module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Rates
public import OAI.NumberTheory.Langlands.BlochKato.WordFree

/-!
# Free-word SR alphabets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Screen

variable (T : Screen B S) (i : T.I)

abbrev Free := WordFree B.D.ℓ (T.k i)

lemma free_wire (ι : Type) [Finite ι] : T.Free i (T.wire i ι) :=
  (WordFree.word B.D _).pi ι

lemma free_tile : T.Free i (T.tile i) :=
  T.free_wire i (Entries n)

lemma free_stack (ι : Type) [Finite ι] : T.Free i (T.stack i ι) :=
  WordFree.pi (T.free_tile i) ι

lemma free_hidden : T.Free i (T.Y i) :=
  T.free_wire i (Reel.HidIx n m × Fin n)

lemma free_reg (a : T.R) : T.Free i (T.reg i a) :=
  WordFree.prod (T.free_hidden i) (T.free_wire i _)

end Screen

lemma hidden_free (B : Movie K n m) (k) :
    WordFree B.D.ℓ k (hidden B k) :=
  (WordFree.word B.D k).pi (Reel.HidIx n m × Fin n)

end OAI.NumberTheory.Langlands.BlochKato.SR
