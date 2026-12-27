module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Trunc

/-!
# Truncation of a display
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Sheaf

variable {X : Type} [TopologicalSpace X] {I : Type} {Y : I → Type}
  [∀ i, TopologicalSpace (Y i)] {f : ∀ i, CMap (Y i) X} {x : X}
  {A A' : Sheaf X} {B B' : ∀ i, Sheaf (Y i)}
  {k l n : ℤ}

variable {u : ∀ i, A.Map (f i) (B i) k}

theorem see_tail (w : InReach f x) (n m h) :
    see (fun i => (u i).tailMap n m h) w = (see u w).tailMap n m h := by
  rcases w with ⟨i,y,e⟩
  subst x
  rw [see_rfl,see_rfl]
  rfl

theorem Display.tail (d : Display u) (e : n+k = l) :
    Display (fun i => (u i).tailMap n l e.ge) := by
  intro x
  simp_rw [see_tail]
  exact (d x).tail e

theorem see_tau (w : InReach f x) (n m h) :
    see (fun i => (u i).tauMap n m h) w = (see u w).tauMap n m h := by
  rcases w with ⟨i,y,e⟩
  subst x
  rw [see_rfl,see_rfl]
  rfl

theorem Display.tau (d : Display u) (e : n+k = l) :
    Display (fun i => (u i).tauMap n l e.le) := by
  intro x
  simp_rw [see_tau]
  exact (d x).tau e

end Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
