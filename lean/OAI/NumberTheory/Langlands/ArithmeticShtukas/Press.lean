module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Brooch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Glaze

/-!
# Lifting button presses along enamel

Turn a maker-mate condition into matching movements of mixers. No
composition of carriers with sparse identity tags is required.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications PIT Supply Stamping
open scoped Ac

namespace Cart.Enamel

variable {I : Type} {B : Bench} {B' : I → Bench}
  {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}
  {α : Type}

theorem presses (E : Enamel R R') (p : Ticket R α)
    (q : ∀ i, Ticket (R' i) α)
    (h : ∀ s A v, p s A v → ∃ v', E.MoverMate v v' ∧ ∀ i, q i s A (v' i))
    {m : α → ℕ} {W} {x : Stamping.Turns R W} (hP : Pressed p m x) :
    ∃ (X' : ∀ i, (B' i).N) (c : E.Cross x.C X')
      (f' : ∀ i j, Mor (X' i) ((R' i).v (deg (W j)) ⊗ₒ X' i)),
      (∀ j, Turns c (x.send j) (fun i => f' i j)) ∧
      (∀ i, Pressed (q i) m (⟨X' i, f' i⟩ : Stamping.Turns (R' i) W)) := by
  induction hP with
  | idle =>
    exact ⟨_, E.unit, fun i _ => still .., fun _ => Turns.still _, fun _ => .idle⟩
  | @jewel _ _ s ok mk =>
    obtain ⟨v', mate, mk'⟩ := h _ _ _ mk
    exact ⟨_, mate.cross, fun i j => arrow (v' i) (s j), fun _ => mate.arrow _,
      fun i => .jewel ok (mk' i)⟩
  | @add _ _ _ _ _ s _ _ ok mk cat ih =>
    obtain ⟨_, c, f', sends, pr⟩ := ih
    obtain ⟨v', mate, mk'⟩ := h _ _ _ mk
    exact ⟨_, E.tensor c mate.cross,
      fun i j => wrap (f' i j) (arrow (v' i) (s j)) _,
      fun j => (sends j).wrap (mate.arrow _) _,
      fun i => .add (pr i) ok (mk' i) cat⟩

end Cart.Enamel

namespace Yard.Fleet

variable [Wires.ExtensionKit.{0,0}] {α : Type}

theorem echo_presses (r : Fleet) (w : Height) (p : Ticket r.gearD α)
    (q : ∀ i, Ticket (r.gearA i) α)
    (h : ∀ s A v, p s A v →
      ∃ v', (r.enamel w).MoverMate v v' ∧ ∀ i, q i s A (v' i))
    {m : α → ℕ} {W} {x : Turns r.gearD W} (hP : Pressed p m x) :
    ∃ f' : ∀ i j, Mor (r.each x.C i) ((r.gearA i).v (deg (W j)) ⊗ₒ r.each x.C i),
      (∀ j, r.Echo w (Panel.auto (x.send j)) (fun i => Panel.auto (f' i j))) ∧
      (∀ i, Pressed (q i) m (⟨_, f' i⟩ : Turns (r.gearA i) W)) := by
  obtain ⟨X', c, f', mate, pr⟩ := (r.enamel w).presses p q h hP
  change r.each x.C = X' at c
  subst X'
  exact ⟨f', mate, pr⟩

end Yard.Fleet

end OAI.NumberTheory.Langlands.ArithmeticShtukas
