module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Latch
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Floats.EchoMoves

/-!
# Moves with local costs

Echo comparisons from one- and two-slot pressure estimates. The
`Slides` type of hypothesis (here `Floats`) doesn't mention any of the
gates; thus, in using this file, **only** the final local cost has to
estimate pressure displacement, for the particular move at hand.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN port

def duo {A B : Type} (f g : A → B) (z : A × A) := (f z.1,g z.2)

def bus {A B : Type} (f g : A → B) (x : A) := (f x,g x)

def fax {A B : Type} [AddCommGroup B] (f g : A → B) (z : A × A) := f z.1 - g z.2

variable {G : Geo finiteKit} {κ : Type} {E : κ → Type}
  [∀ k, Nonempty (E k)] [∀ k, Finite (E k)] {W I C : Type}
  [Finite W] [AddCommGroup W] [Finite I] [Finite C]
  {p : ∀ k, Node G (Pairline W (E k))} {S : Stack E I}
  {d w : Fog G} {η u : ℝ} {s : I ↪ C} {x y : Node G (Ribbon W C)}

namespace Floats

local notation "P" => chorus p S

/-- Internal duo move, paid locally. -/
lemma duo_cost (h : Floats s u d w η P x y)
    (a b : S.Slot) (ne : a ≠ b)
    (f : Ribbon W (E a.kind) → Ribbon W (E b.kind))
    (g : Ribbon W (E a.kind) →+ Ribbon W (E b.kind)) :
    let ha := apart_trans s (Stack.Slot.apart ne)
    w.trip (stitch ha f) (echo s u P x) (echo s u P y) ≤
      d.feed (p a.kind) (p b.kind) (duo f g) + d.trip (stitch ha g) x y + 2*η :=
  (h.core (Stack.Slot.apart ne) f g).trans <| add_le_add (add_le_add
    (d.post_slot p a b ne _ _ fun _ => rfl) le_rfl) le_rfl

variable [IsCone G] {D : Type} [Finite D] {l : D ↪ C} {t : ℝ}

/-- Column bus move with probe. -/
lemma bus_cost (h : Floats s u d w η P x y) (hu : 0 ≤ u)
    (hy : Bracket (once s P y) u t)
    (hl : Apart s l) (a : S.Slot)
    (q : Node G (Ribbon W D))
    (f g : Ribbon W D →+ Ribbon W (E a.kind)) :
    let ha := outer_right (r := a.emb) hl
    w.trip (stitch ha f) (echo s u P x) (echo s u P y) ≤
      2 * (d.feed x q (see l) + d.feed q (p a.kind) (bus f g)) +
      d.trip (stitch ha g) x y + 4*t + 2*η := by
  refine (h.column hu hy _ hl f g).trans ?_
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  refine (d.receive_slot p a x (fun z => bus f g (see l z))).trans ?_
  exact d.through x q _ (see l) (bus f g) (fun _ _ => Prod.ext (map_add f _ _) (map_add g _ _))

/-- Row fax move with probe. -/
lemma fax_cost (h : Floats s u d w η P x y) (hu : 0 ≤ u)
    (hy : Bracket (once s P y) u t)
    (hl : Apart s l) (a : S.Slot)
    (q : Node G (Ribbon W D))
    (f g : Ribbon W (E a.kind) →+ Ribbon W D) :
    let ha := (outer_right (r := a.emb) hl).symm
    w.trip (stitch ha f) (echo s u P x) (echo s u P y) ≤
      2 * (d.feed (p a.kind) q (fax f g) + d.feed q x (ins l)) +
      d.trip (stitch ha g) x y + 4*t + 2*η := by
  refine (h.row hu hy _ hl f g).trans ?_
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  refine (d.emit_slot p a x (fun z => ins l (fax f g z))).trans ?_
  exact d.through _ q x (fax f g) (ins l) (map_add (ins l))

end Floats

end OAI.NumberTheory.Langlands.BlochKato.Cal
