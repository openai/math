module

public import OAI.NumberTheory.Langlands.BiAF
import Mathlib.Tactic.Choose

/-!
# Tickets

A way to descend coherence to a localization without making it strict.
A ticket tags an object with component objects. Assume arrows on
components lift, and a right fractions condition (can change ticket
at source to represent any arrow). Then natural isos descend.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

/--
The ticket type may include, e.g., the identification of an object
with the image of a representative.
-/
structure Ticket (I : Type) (C D : Ac.{0}) where
  tag : D → (I → C) → Type
  Ar : ∀ {X Y x y}, tag X x → tag Y y → Mor X Y → (∀ i, Mor (x i) (y i)) → Prop

namespace Ticket

variable {I : Type} {C D E P Q R : Ac.{0}}

structure Law (p : Ticket I C P) : Prop where
  tagged (X) : ∃ x, Nonempty (p.tag X x)
  id {X x} (i : p.tag X x) : p.Ar i i (aid _) (fun _ => aid _)
  ext : ∀ {X Y x y} {i : p.tag X x} {j : p.tag Y y} {F G f g},
    p.Ar i j F f → p.Ar i j G g → (∀ k, f k = g k) → F = G
  seq : ∀ {X Y Z x y z} {i : p.tag X x} {j : p.tag Y y} {l : p.tag Z z} {F G f g},
    p.Ar i j F f → p.Ar j l G g → p.Ar i l (F ≫ₐ G) (fun k => f k ≫ₐ g k)
  iso : ∀ {X Y x y} (i : p.tag X x) (j : p.tag Y y) (f : ∀ k, IsoA (x k) (y k)),
    ∃ F : IsoA X Y, p.Ar i j F.hom (fun k => (f k).hom)
  roof : ∀ {X Y x y} (i : p.tag X x) (j : p.tag Y y) (F : Mor X Y),
    ∃ z, ∃ l : p.tag X z, ∃ s f, p.Ar l i (aid _) s ∧ p.Ar l j F f

structure Un (p : Ticket I C P) (q : Ticket I D Q) (m : AF C D) (n : AF P Q) where
  put : ∀ {X x}, p.tag X x → q.tag (n X) (fun k => m (x k))
  map : ∀ {X X' x x'} {i : p.tag X x} {i' : p.tag X' x'} {F f},
    p.Ar i i' F f → q.Ar (put i) (put i') (n.map F) (fun k => m.map (f k))

structure Bi (p : Ticket I C P) (q : Ticket I D Q) (r : Ticket I E R)
    (m : BiAF C D E) (n : BiAF P Q R) where
  put : ∀ {X Y x y}, p.tag X x → q.tag Y y → r.tag (n X Y) (fun k => m (x k) (y k))
  map : ∀ {X Y X' Y' x y x' y'}
    {i : p.tag X x} {j : q.tag Y y} {i' : p.tag X' x'} {j' : q.tag Y' y'}
    {F G f g}, p.Ar i i' F f → q.Ar j j' G g →
    r.Ar (put i j) (put i' j') (n.map F G) (fun k => m.map (f k) (g k))

variable {p : Ticket I C P} {q : Ticket I D Q} {r : Ticket I E R} {S : Ac.{0}}

lemma glue3 (l : p.Law) (m : q.Law) (n : r.Law) {A B : P → Q → R → S}
    (a : ∀ {X X' Y Y' Z Z'}, Mor X X' → Mor Y Y' → Mor Z Z' → Mor (A X Y Z) (A X' Y' Z'))
    (b : ∀ {X X' Y Y' Z Z'}, Mor X X' → Mor Y Y' → Mor Z Z' → Mor (B X Y Z) (B X' Y' Z'))
    (ok : ∀ {X Y Z x y z}, p.tag X x → q.tag Y y → r.tag Z z →
      Mor (A X Y Z) (B X Y Z) → Prop)
    (ida : ∀ X Y Z, a (aid X) (aid Y) (aid Z) = aid _)
    (idb : ∀ X Y Z, b (aid X) (aid Y) (aid Z) = aid _)
    (ex : ∀ {X Y Z x y z} (i : p.tag X x) (j : q.tag Y y) (k : r.tag Z z),
      ∃ e : IsoA (A X Y Z) (B X Y Z), ok i j k e.hom)
    (nat : ∀ {X X' Y Y' Z Z' x x' y y' z z'} {i : p.tag X x} {i' : p.tag X' x'}
      {j : q.tag Y y} {j' : q.tag Y' y'} {k : r.tag Z z} {k' : r.tag Z' z'}
      {F G H f g h e d}, p.Ar i i' F f → q.Ar j j' G g → r.Ar k k' H h →
      ok i j k e → ok i' j' k' d → a F G H ≫ₐ d = e ≫ₐ b F G H) :
    ∃ e : ∀ X Y Z, IsoA (A X Y Z) (B X Y Z),
      (∀ {X X' Y Y' Z Z'} (F : Mor X X') (G : Mor Y Y') (H : Mor Z Z'),
        a F G H ≫ₐ (e _ _ _).hom = (e _ _ _).hom ≫ₐ b F G H) ∧
      ∀ {X Y Z x y z} (i : p.tag X x) (j : q.tag Y y) (k : r.tag Z z),
        ok i j k (e _ _ _).hom := by
  have allNat {X X' Y Y' Z Z' x x' y y' z z'} {i : p.tag X x} {i' : p.tag X' x'}
      {j : q.tag Y y} {j' : q.tag Y' y'} {k : r.tag Z z} {k' : r.tag Z' z'}
      (F : Mor X X') (G : Mor Y Y') (H : Mor Z Z') {e d}
      (s : ok i j k e) (t : ok i' j' k' d) : a F G H ≫ₐ d = e ≫ₐ b F G H := by
    obtain ⟨_,i0,_,_,u,U⟩ := l.roof i i' F
    obtain ⟨_,j0,_,_,v,V⟩ := m.roof j j' G
    obtain ⟨_,k0,_,_,w,W⟩ := n.roof k k' H
    obtain ⟨_,o⟩ := ex i0 j0 k0
    have eq := nat u v w o s
    rw [ida, idb, Mor.aid_seq, Mor.seq_aid] at eq
    exact eq.symm ▸ nat U V W o t
  choose x i using l.tagged
  choose y j using m.tagged
  choose z k using n.tagged
  choose e he using fun X Y Z => ex (i X).some (j Y).some (k Z).some
  refine ⟨e, fun F G H => allNat F G H (he ..) (he ..), ?_⟩
  intro X Y Z x' y' z' i' j' k'
  obtain ⟨d,hd⟩ := ex i' j' k'
  have eq := allNat (aid X) (aid Y) (aid Z) hd (he ..)
  rw [ida, idb, Mor.aid_seq, Mor.seq_aid] at eq
  rw [eq]
  exact hd

lemma glue2 (l : p.Law) (m : q.Law) {A B : P → Q → S}
    (a : ∀ {X X' Y Y'}, Mor X X' → Mor Y Y' → Mor (A X Y) (A X' Y'))
    (b : ∀ {X X' Y Y'}, Mor X X' → Mor Y Y' → Mor (B X Y) (B X' Y'))
    (ok : ∀ {X Y x y}, p.tag X x → q.tag Y y →
      Mor (A X Y) (B X Y) → Prop)
    (ida : ∀ X Y, a (aid X) (aid Y) = aid _)
    (idb : ∀ X Y, b (aid X) (aid Y) = aid _)
    (ex : ∀ {X Y x y} (i : p.tag X x) (j : q.tag Y y),
      ∃ e : IsoA (A X Y) (B X Y), ok i j e.hom)
    (nat : ∀ {X X' Y Y' x x' y y'} {i : p.tag X x} {i' : p.tag X' x'}
      {j : q.tag Y y} {j' : q.tag Y' y'}
      {F G f g e d}, p.Ar i i' F f → q.Ar j j' G g →
      ok i j e → ok i' j' d → a F G ≫ₐ d = e ≫ₐ b F G) :
    ∃ e : ∀ X Y, IsoA (A X Y) (B X Y),
      (∀ {X X' Y Y'} (F : Mor X X') (G : Mor Y Y'),
        a F G ≫ₐ (e _ _).hom = (e _ _).hom ≫ₐ b F G) ∧
      ∀ {X Y x y} (i : p.tag X x) (j : q.tag Y y),
        ok i j (e _ _).hom := by
  obtain ⟨e,u,v⟩ := glue3 l m l (fun F G _ => a F G) (fun F G _ => b F G)
    (fun i j _ => ok i j) (fun X Y _ => ida X Y) (fun X Y _ => idb X Y)
    (fun i j _ => ex i j) (fun f g _ => nat f g)
  exact ⟨fun X Y => e X Y X, fun F G => u F G F, fun i j => v i j i⟩

end Ticket
end OAI.NumberTheory.Langlands.Fock
