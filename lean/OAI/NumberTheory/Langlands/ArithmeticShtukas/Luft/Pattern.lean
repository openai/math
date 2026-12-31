module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw.Frame
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-!
# Template for synchronised kites

Annual inputs for one wing:
* a rim coin;
* bank coins (one for each copy);
* payouts to ghost copies (active auxiliary arrows).

All required increments are plain. For using the template
simultaneously at two stations, use matching coins and payouts.
Copies parametrise the recipe but need not be the formula-prescribed
ones outside the large set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

open LatticeModifications Supply PIT Kite Kite.Draw
open scoped Ac

variable (B : Bench) (R : Graded B.N Grade)
  (b : Bank) (m : Marker) (k : Fin b.n → ℕ)

def tip := face b m \ m.word

theorem plain_tip : (tip b m).Plain := (face_plain b m).mono Finset.sdiff_subset

theorem tip_degree : deg m.word + deg (tip b m) = deg (face b m) := by
  have h : m.word ⊆ face b m := Finset.subset_union_left
  rw [tip, ← deg_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

def Blank := m.slots = ∅ ∧ b.template.slots = ∅

theorem eq_face (h : Blank b m) (j) : b.word j = face b m := by
  rw [face, marker_blank h.1, union_blank h.2, Finset.union_empty, word_blank h.2]

/-- Copy bill. -/
abbrev Bill {n : ℕ} (k : Fin n → ℕ) := (j : Fin n) × Fin (k j)

def slip {n : ℕ} (k : Fin n → ℕ) : Splice.chunks k ≃ Bill k := (Splice.number k).symm

variable (X : B.N) (Z : Fin b.n → B.N)

@[instance_reducible]
def shadow : Pkt B.N Grade where
  idx := Splice.chunks k
  term jk := ⟨deg (b.word (slip k jk).1),X⟩

structure Pattern where
  tipCoin : Coin B (R.v (deg (tip b m)))
  coins (jl : Bill k) : Coin B (R.v (deg (tab b m jl.1)))
  payout (jl : Bill k) : B.Arr (Z jl.1) X

variable {B R b m k X Z}

instance : Nonempty (Pattern B R b m k X Z) := ⟨⟨0,fun _ => 0,fun _ => 0⟩⟩

def pay (X : B.N) {g : Grade} (c : Coin B (R.v g)) : Car R B.A g X X :=
  Car.mk (B.F.map (tRUnit X).inv ≫ₐ B.A.wl X c)

def pen (X : B.N) {g h t : Grade} (c : Coin B (R.v h)) (e : g + h = t) :
    Ent R B.A ⟨g,X⟩ ⟨t,X⟩ :=
  (pay X c).regrade (show h = t - g from by rw [← e,add_sub_cancel_left])

namespace Pattern
variable (s : Pattern B R b m k X Z)

def rim : Mat R B.A (rubber m X) (wing B b m X) :=
  fun _ _ => pen X s.tipCoin (tip_degree b m)

/-- Bank core to ghost shadow. -/
def post : Mat R B.A (core B b Z) (shadow B b k X) :=
  .cols (fun j => (slip k j).1) fun j => Ent.ofEq R _ rfl (s.payout (slip k j))

open Classical in
def rowEntry (jl : Bill k) :
    Ent R B.A ⟨deg (b.word jl.1),X⟩ ⟨deg (face b m),X⟩ :=
  if h : Blank b m then Ent.ofEq R _ (congrArg deg (eq_face _ _ h _)) (aid _)
  else pen X (s.coins jl) (tab_degree b m jl.1)

def row : Mat R B.A (shadow B b k X) (wing B b m X) :=
  fun j _ => s.rowEntry (slip k j)

def bar : Mat R B.A (core B b Z) (wing B b m X) := s.post.seq s.row

def arm {v : Scale} (s : Pattern B R b m (b.copies v m) X Z) : Arm B R b m v X Z :=
  ⟨s.rim,s.post,s.row⟩

variable {n : Marker} {l : Fin b.n → ℕ} {Y : B.N}

@[instance_reducible]
def model (t : Pattern B R b n l Y Z) : Model B R (rubber m X) (rubber n Y) :=
  ⟨_,_,_,s.rim,s.bar,t.rim,t.bar⟩

@[instance_reducible]
def layer {v : Scale} (s : Pattern B R b m (b.copies v m) X Z) (t : Pattern B R b n (b.copies v n) Y Z) :
    Layer B R b m n v X Y := ⟨Z,s.arm,t.arm⟩

end Pattern

open Insert

/-- Orthogonal sections for a family of projections. -/
def Scattered {C : Ac.{0}} {J : Type} {X Y : C} (p : J → Mor X Y) :=
  ∃ a : J → Mor Y X,
    (∀ j, a j ≫ₐ p j = aid _) ∧ ∀ j k, j ≠ k → a j ≫ₐ p k = 0

/-- Joint coin issue.

There is one trim per target, and a copy for each demand at that
target. All coins obtained via the projections from a *single* rotor
on the biproduct of those copies.
-/
def Financed {J : Type} [Fintype J] (Y : J → B.N) {k : J → ℕ}
    (c : ∀ jl : (j : J) × Fin (k j), Coin B (Y jl.1)) :=
  ∃ (P : J → B.N) (z : ∀ j, Mor (P j) (Y j))
    (Q : B.N) (v : Spigot Q) (g : Coin B Q)
    (a : Cable (fun jl : (j : J) × Fin (k j) => P jl.1) Q),
    (∀ j, ∃ q, q ≫ₐ z j = aid _) ∧
    v.Rotor B.rank ∧ Exposes g v.val ∧ ∀ jl, c jl = g ≫ₐ B.F.map (a.proj jl ≫ₐ z jl.1)

def Endowed {Y : B.N} (c : Coin B Y) :=
  Financed (k := fun _ : Unit => 1) (fun _ => Y) (fun _ => c)

structure Pattern.Sound (s : Pattern B R b m k X Z) (r : B.S.Region) : Prop where
  tipCoin : B.s.Supports r s.tipCoin
  coins jl : B.s.Supports r (s.coins jl)
  payout jl : B.s.Supports r (s.payout jl)
  endowed : Endowed s.tipCoin
  financed : Financed (k := k) (fun j => R.v (deg (tab b m j))) s.coins
  scattered j : Scattered (X := B.F (Z j)) (Y := B.F X) (fun l => s.payout ⟨j,l⟩)

/-- Annual Kite quality. -/
def Genuine (b : Bank) (m n : Marker) (v : Scale) {X Y : B.N}
    (o : Model B R (rubber m X) (rubber n Y)) (r : B.S.Region) :=
  ∃ d : Layer B R b m n v X Y, d.Good (annual B R) () r ∧ d.model = o

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft
