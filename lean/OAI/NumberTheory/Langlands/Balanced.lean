module

public import OAI.NumberTheory.Langlands.Compat

/-!
# Scalar balance after changing meters

Changing meter induces a bounded lattice map on each leg. To transport balance
of scalars we need both the push and pull compatibility with the lattice maps.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RAM

universe u v w

variable {A B C : Type*}
  [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B] [Lattice C] [BoundedOrder C]
  {R : RAM A B C}
  {A' B' C' : Type*}
  [Lattice A'] [BoundedOrder A'] [Lattice B'] [BoundedOrder B'] [Lattice C'] [BoundedOrder C']

lemma Balanced.map {f : BoundedLatticeHom A A'} {g : BoundedLatticeHom B B'}
    {h : BoundedLatticeHom C C'}
    {al au : A → A} {bl bu : B → B} {cl cu : C → C}
    {al' au' : A' → A'} {bl' bu' : B' → B'} {cl' cu' : C' → C'}
    (hr : R.Balanced al bl cu)
    (ha : Square f f al au al' au') (hb : Square g g bl bu bl' bu') (hc : Square h h cl cu cl' cu') :
    (R.map f g h).Balanced al' bl' cu' where
  left := Compat.map (R := R) (S := R) hr.left ha (.id g) hc
  right := Compat.map (R := R) (S := R) hr.right (.id f) hb hc

lemma balanced_pi {I : Type*} {X : I → Type u} {Y : I → Type v} {Z : I → Type w}
    [∀ i, Lattice (X i)] [∀ i, Lattice (Y i)] [∀ i, Lattice (Z i)]
    [∀ i, BoundedOrder (X i)] [∀ i, BoundedOrder (Y i)] [∀ i, BoundedOrder (Z i)]
    {P : ∀ i, RAM (X i) (Y i) (Z i)}
    {f : ∀ i, X i → X i} {g : ∀ i, Y i → Y i} {h : ∀ i, Z i → Z i}
    (hb : ∀ i, (P i).Balanced (f i) (g i) (h i)) :
    (pi P).Balanced (fun x i => f i (x i)) (fun y i => g i (y i)) (fun z i => h i (z i)) where
  left _ _ _ := forall_congr' fun i => (hb i).left _ _ _
  right _ _ _ := forall_congr' fun i => (hb i).right _ _ _

end OAI.NumberTheory.Langlands.RAM
