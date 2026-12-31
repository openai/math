module

import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.Active.ActiveBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel
public import OAI.NumberTheory.Langlands.LatticeModifications.Clone

/-!
# Enamel from twins

`twins R R' B` compares arrows in packet grades housed in `B`, when
`R.Covers R' B`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Supply
open scoped Ac

variable {b : Bench} {R R' : Graded b.N Grade}
variable {X Y Z : b.N} {g : Grade} (B : Tokens)

def Matches (f : Car R b.A g X Y) (f' : Car R' b.A g X Y) : Prop :=
  (f = 0 ∧ f' = 0) ∨ (Housed B g ∧ f.Twin f')

namespace Matches

lemma zero : Matches B (0 : Car R b.A g X Y) (0 : Car R' b.A g X Y) := .inl ⟨rfl, rfl⟩

variable {B} {f f₂ : Car R b.A g X Y} {f' f₂' : Car R' b.A g X Y}

lemma add (a : Matches B f f') (c : Matches B f₂ f₂') :
    Matches B (f + f₂) (f' + f₂') := by
  rcases a with ⟨rfl, rfl⟩ | a
  · simpa using c
  rcases c with ⟨rfl, rfl⟩ | c
  · rw [add_zero, add_zero]
    exact .inr a
  exact .inr ⟨a.1, a.2.add c.2⟩

lemma smul (a : Matches B f f') (q : ℚ) :
    Matches B (q • f) (q • f') := by
  rcases a with ⟨rfl, rfl⟩ | a
  · rw [smul_zero, smul_zero]
    apply zero
  exact .inr ⟨a.1, a.2.smul q⟩

lemma thenTo {h k} {s : Car R b.A h Y Z} {s' : Car R' b.A h Y Z}
    (a : Matches B f f') (c : Matches B s s') (u : R.Covers R' B)
    (e : g + h = k) :
    Matches B (f.thenTo s e) (f'.thenTo s' e) := by
  rcases a with ⟨rfl, rfl⟩ | a
  · left; constructor <;> apply Car.ext <;> simp [Car.thenTo]
  rcases c with ⟨rfl, rfl⟩ | c
  · left; constructor <;> apply Car.ext <;> simp [Car.thenTo, Car.act]
  exact .inr ⟨e ▸ a.1.add c.1, a.2.thenTo c.2 u a.1 c.1 e⟩

lemma whiskL (a : Matches B f f') (Z : b.N) :
    Matches B (f.whiskL Z) (f'.whiskL Z) := by
  rcases a with ⟨rfl, rfl⟩ | a
  · simp [Car.whiskL_zero, zero]
  exact .inr ⟨a.1, a.2.whiskL Z⟩

lemma whiskR (a : Matches B f f') (Z : b.N) :
    Matches B (f.whiskR Z) (f'.whiskR Z) := by
  rcases a with ⟨rfl, rfl⟩ | a
  · simp [Car.whiskR_zero, zero]
  exact .inr ⟨a.1, a.2.whiskR Z⟩

lemma twin (a : Matches B f f') (u : R.Covers R' B) (h : Housed B g) :
    f.Twin f' := by
  rcases a with ⟨rfl, rfl⟩ | a
  · exact .zero (u.obj h)
  exact a.2

end Matches

def twins (R R' : Graded b.N Grade) (B : Tokens) : Enamel R (fun _ : Unit => R') where
  Cross X X' := X' = fun _ => X
  unit := rfl
  tensor := by rintro _ _ _ _ rfl rfl; rfl
  Mate {g X X' Y Y'} x y f f' :=
    R.Covers R' B →
    Matches B f ((show (i : Unit) → Car R' b.A g ((fun _ => X) i) ((fun _ => Y) i) from
      x ▸ y ▸ f') ())
  id := by rintro _ _ rfl u; exact .inr ⟨.zero _, Car.Twin.pure _ u _⟩
  zero := by rintro _ _ _ _ rfl rfl g u; exact Matches.zero _
  add := by rintro _ _ _ _ _ rfl rfl _ _ _ _ a c u; exact Matches.add (a u) (c u)
  smul := by rintro _ _ _ _ _ rfl rfl _ _ q a u; exact Matches.smul (a u) q
  thenTo := by
    rintro _ _ _ _ _ _ _ _ _ rfl rfl rfl _ _ _ _ e a c u
    exact Matches.thenTo (a u) (c u) u e
  whiskL := by rintro _ _ _ _ _ _ _ rfl rfl rfl _ _ a u; exact Matches.whiskL (a u) _
  whiskR := by rintro _ _ _ _ _ _ _ rfl rfl rfl _ _ a u; exact Matches.whiskR (a u) _

namespace twins

variable (R R')

def pkt (p : Pkt b.N Grade) : (twins R R' B).Pkt :=
  ⟨p.idx, fun j => ⟨(p.term j).g, (p.term j).aux, fun _ => (p.term j).aux, rfl⟩⟩

lemma wrapped (p : Pkt b.N Grade) : (twins R R' B).Wrapped p (fun _ => p) :=
  .mk (pkt R R' B p)

variable {R R' B}

lemma eq {p : Pkt b.N Grade} {p'} (h : (twins R R' B).Wrapped p p') :
    p' () = p := by
  rcases h with ⟨p⟩
  unfold Enamel.Pkt.left Enamel.Pkt.right
  congr 1
  funext j
  unfold Enamel.Atom.left Enamel.Atom.right
  exact congrArg _ (congrFun (p.term j).cross ())

lemma matched_iff (u : R.Covers R' B) {p q : Pkt b.N Grade}
    (hp : p.Housed B) (hq : q.Housed B)
    {f : Mat R b.A p q} {f' : Mat R' b.A p q} :
    (twins R R' B).Matched (p' := fun _ => p) (q' := fun _ => q) f (fun _ => f') ↔
    f.Twin f' := by
  apply (Enamel.matched_iff (pkt R R' B p) (pkt R R' B q)).trans
  constructor
  · exact fun h j k => Matches.twin (h j k u) u ((hq k).sub (hp j))
  · exact fun h j k _ => .inr ⟨(hq k).sub (hp j), h j k⟩

end twins

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
