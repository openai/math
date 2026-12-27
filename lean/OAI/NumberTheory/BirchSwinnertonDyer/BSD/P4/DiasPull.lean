module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dias
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SeenPull

/-!
# Haze respects reindexing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4
open Log P2

variable {α β I : Type}
variable {R : Realization} [R.World] {b : Budget α}
variable {B : α → AxBlock ℝ I}

theorem scrub_pull (r : β → α) (c : Budget β) :
    scrub R b B ⋙ Ent.pull r = Seen.pull c r ⋙ scrub R c (fun i => B (r i)) := rfl

variable {C : α × ℕ → AxBlock ℝ I} (r : β → α)

theorem haze_pull :
    haze R b C ⋙ Dias.pull r =
      Seen.pull (b.comp r).bump (fun i => (r i.1,i.2)) ⋙
        haze R (b.comp r) (fun i => C (r i.1,i.2)) := by
  unfold haze
  rw [Functor.assoc,fogQ_pull]
  rfl

theorem haze_pull_map {X Y} (f : X ⟶ Y) :
    (Dias.pull r).map ((haze R b C).map f) =
      (haze R (b.comp r) (fun i => C (r i.1,i.2))).map
        ((Seen.pull (b.comp r).bump (fun i => (r i.1,i.2))).map f) :=
  fogQ_pull_map r _


end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
