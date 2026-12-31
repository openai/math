module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Glaze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Square
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Cove

/-!
# Cove from endpoint clearance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Fleet

variable (q : Fleet) (w : Height)

@[instance_reducible]
def pair (a : q.PP) : (q.enamel w).Pkt :=
  ⟨a.idx, fun j => ⟨(a.term j).g, (a.term j).aux, q.each _, rfl⟩⟩

lemma wrap (a : q.PP) : (q.enamel w).Wrapped a (q.pA a) :=
  .mk (q.pair w a)

open Cart.Enamel

lemma canonical (a : (q.enamel w).Pkt) :
    a = q.pair w a.left := by
  obtain ⟨idx,t⟩ := a
  simp only [pair, Cart.Enamel.Pkt.left, Cart.Enamel.Atom.left]
  congr 1
  funext j
  suffices ∀ x : (q.enamel w).Atom, x = ⟨x.g,x.aux,q.each _,rfl⟩ from this _
  rintro ⟨_,_,_,e⟩
  cases e
  rfl

lemma pair_surjective : Function.Surjective (q.pair w) :=
  fun _ => ⟨_,(q.canonical w _).symm⟩

lemma right (a : (q.enamel w).Pkt) : a.right = q.pA a.left := by
  rw [q.canonical w a]; rfl

lemma wrapped_iff {a : q.PP} {a'} :
    (q.enamel w).Wrapped a a' ↔ a' = q.pA a :=
  ⟨by rintro ⟨_⟩; exact q.right .., by rintro rfl; exact q.wrap ..⟩

lemma matched_iff {a b : q.PP} {f : q.DMat a b} {g : q.AMat a b} :
    (q.enamel w).Matched f g ↔ q.EchoM w f g :=
  Cart.Enamel.matched_iff (q.pair w a) (q.pair w b)

def canonicalMat {a b : (q.enamel w).Pkt} (g : a.RM b) : q.AMat a.left b.left := by
  unfold Pkt.RM at g
  rw [q.right w a, q.right w b] at g
  exact g

@[instance_reducible]
def cove : (q.enamel w).Cove where
  Square _ _ _ _ f g h k :=
    q.Square w f (q.canonicalMat w g) (q.canonicalMat w h) k
  wl := by
    intro a b c d
    obtain ⟨a,rfl⟩ := q.pair_surjective w a
    obtain ⟨b,rfl⟩ := q.pair_surjective w b
    obtain ⟨c,rfl⟩ := q.pair_surjective w c
    obtain ⟨d,rfl⟩ := q.pair_surjective w d
    intro f g h k z p
    obtain ⟨z,rfl⟩ := q.pair_surjective w z
    exact Square.wl p z
  wr := by
    intro a b c d
    obtain ⟨a,rfl⟩ := q.pair_surjective w a
    obtain ⟨b,rfl⟩ := q.pair_surjective w b
    obtain ⟨c,rfl⟩ := q.pair_surjective w c
    obtain ⟨d,rfl⟩ := q.pair_surjective w d
    intro f g h k z p
    obtain ⟨z,rfl⟩ := q.pair_surjective w z
    exact Square.wr p z

lemma cleared_iff {a b c d : q.PP} {f : q.DMat a b} {g : q.AMat b d}
    {h : q.AMat a c} {k : q.DMat c d} :
    (q.cove w).Cleared f g h k ↔ q.Square w f g h k :=
  Cove.cleared_iff (V := q.cove w) (q.pair w a) (q.pair w b) (q.pair w c) (q.pair w d)

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
