module

public import OAI.NumberTheory.Langlands.TrimRAM
public import Mathlib.Order.GaloisConnection.Defs

/-!
# Intertwining maps of mixed problems

Compatibility of triples of maps in the strong sense, stable under localization.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RAM

universe u v w p q r

variable {A B C : Type*}
  [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B] [Lattice C] [BoundedOrder C]
  {A' B' C' : Type*}
  [Lattice A'] [BoundedOrder A'] [Lattice B'] [BoundedOrder B'] [Lattice C'] [BoundedOrder C']
  {X Y Z : Type*}
  [Lattice X] [BoundedOrder X] [Lattice Y] [BoundedOrder Y] [Lattice Z] [BoundedOrder Z]
  {X' Y' Z' : Type*}
  [Lattice X'] [BoundedOrder X'] [Lattice Y'] [BoundedOrder Y'] [Lattice Z'] [BoundedOrder Z']

/-- Compatibility of f and g with two Galois connections. -/
structure Square {A X A' X' : Type*} [Preorder A] [Preorder X] [Preorder A'] [Preorder X']
    (f : A → A') (g : X → X') (l : A → X) (u : X → A) (l' : A' → X') (u' : X' → A') : Prop where
  gc : GaloisConnection l u
  gc' : GaloisConnection l' u'
  lower (a) : g (l a) = l' (f a)
  upper (x) : f (u x) = u' (g x)

lemma Square.id {A A' : Type*} [Preorder A] [Preorder A'] (f : A → A') :
    Square f f id id id id := ⟨.id, .id, fun _ => rfl, fun _ => rfl⟩

/-- Rectangle compatibility: pushing both inputs corresponds to pulling the output. -/
def Compat (R : RAM A B C) (S : RAM X Y Z)
    (al : A → X) (bl : B → Y) (cu : Z → C) : Prop :=
  ∀ a b z, S.rel (al a) (bl b) z ↔ R.rel a b (cu z)

lemma Compat.map {R : RAM A B C} {S : RAM X Y Z}
    {fa : BoundedLatticeHom A A'} {fb : BoundedLatticeHom B B'} {fc : BoundedLatticeHom C C'}
    {fx : BoundedLatticeHom X X'} {fy : BoundedLatticeHom Y Y'} {fz : BoundedLatticeHom Z Z'}
    {al : A → X} {au : X → A} {bl : B → Y} {bu : Y → B} {cl : C → Z} {cu : Z → C}
    {al' : A' → X'} {au' : X' → A'} {bl' : B' → Y'} {bu' : Y' → B'}
    {cl' : C' → Z'} {cu' : Z' → C'}
    (h : R.Compat S al bl cu)
    (ha : Square fa fx al au al' au')
    (hb : Square fb fy bl bu bl' bu')
    (hc : Square fc fz cl cu cl' cu') :
    (R.map fa fb fc).Compat (S.map fx fy fz) al' bl' cu' := by
  intro a' b' z'
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, r⟩
    refine ⟨au x, bu y, cu z, ?_, ?_, ?_, ?_⟩
    · rw [ha.upper]; exact ha.gc'.le_u hx
    · rw [hb.upper]; exact hb.gc'.le_u hy
    · rw [hc.upper]; exact hc.gc'.monotone_u hz
    · rw [← h]
      exact S.mono r (ha.gc.l_u_le _) (hb.gc.l_u_le _) le_rfl
  · rintro ⟨a, b, c, hx, hy, hz, r⟩
    refine ⟨al a, bl b, cl c, ?_, ?_, ?_, ?_⟩
    · rw [ha.lower]; exact ha.gc'.monotone_l hx
    · rw [hb.lower]; exact hb.gc'.monotone_l hy
    · rw [hc.lower]; exact hc.gc'.l_le hz
    · rw [h]
      exact R.out r (hc.gc.le_u_l c)

lemma compat_pi {I : Type*} {A : I → Type u} {B : I → Type v} {C : I → Type w}
    {X : I → Type p} {Y : I → Type q} {Z : I → Type r}
    [∀ i, Lattice (A i)] [∀ i, Lattice (B i)] [∀ i, Lattice (C i)]
    [∀ i, Lattice (X i)] [∀ i, Lattice (Y i)] [∀ i, Lattice (Z i)]
    [∀ i, BoundedOrder (A i)] [∀ i, BoundedOrder (B i)] [∀ i, BoundedOrder (C i)]
    [∀ i, BoundedOrder (X i)] [∀ i, BoundedOrder (Y i)] [∀ i, BoundedOrder (Z i)]
    {R : ∀ i, RAM (A i) (B i) (C i)} {S : ∀ i, RAM (X i) (Y i) (Z i)}
    {al : ∀ i, A i → X i} {bl : ∀ i, B i → Y i} {cu : ∀ i, Z i → C i}
    (h : ∀ i, (R i).Compat (S i) (al i) (bl i) (cu i)) :
    (pi R).Compat (pi S) (fun a i => al i (a i)) (fun b i => bl i (b i))
      (fun z i => cu i (z i)) :=
  fun _ _ _ => forall_congr' fun i => h i _ _ _

end OAI.NumberTheory.Langlands.RAM
