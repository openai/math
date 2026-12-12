module

public import Mathlib.Algebra.MvPolynomial.Degrees
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-!
Expression-depth caps. Cf. bigger price systems such as OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Meter,
but we'll merely count depth from a given set of pegs (typically including
0, 1 and −1), using a single fused multiply-add so as to streamline
inductions and cardinality.
For the polynomial bound cf. also OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.MvInd.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

variable {R S : Type} [CommRing R] [CommRing S]

/-- ExpressionDepth the pegs with multiply-adds up to a given depth.
The pins are assumed to include 0, 1, −1 in applications. -/
def ExpressionDepth (P : Set R) : ℕ → R → Prop
  | 0, x => x ∈ P
  | n+1, x => ∃ y z w, ExpressionDepth P n y ∧ ExpressionDepth P n z ∧ ExpressionDepth P n w ∧ x = y*z + w

structure ContainsGenerators (P : Set R) : Prop where
  zero : 0 ∈ P
  one : 1 ∈ P
  neg : -1 ∈ P

variable {P : Set R} {x y : R} {n m : ℕ}

theorem ExpressionDepth.map {Q : Set S} (f : R →+* S) (g : Set.MapsTo f P Q)
    (h : ExpressionDepth P n x) : ExpressionDepth Q n (f x) := by
  induction n generalizing x with
  | zero => exact g h
  | succ n ih =>
    rcases h with ⟨y,z,w,a,b,c,rfl⟩
    exact ⟨_,_,_,ih a, ih b, ih c, by rw [map_add,map_mul]⟩

namespace ContainsGenerators
variable (g : ContainsGenerators P)
include g

theorem peg (hx : x ∈ P) : ExpressionDepth P n x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ⟨0,0,x,ih g.zero,ih g.zero,ih hx,by simp⟩

theorem up (h : ExpressionDepth P n x) (e : n ≤ m) : ExpressionDepth P m x := by
  induction m, e using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ⟨0,0,x,g.peg g.zero,g.peg g.zero,ih,by simp⟩

theorem add (a : ExpressionDepth P n x) (b : ExpressionDepth P n y) : ExpressionDepth P (n+1) (x+y) :=
  ⟨x,1,y,a,g.peg g.one,b,by simp⟩

theorem sub (a : ExpressionDepth P n x) (b : ExpressionDepth P n y) : ExpressionDepth P (n+1) (x-y) :=
  ⟨y,-1,x,b,g.peg g.neg,a,by simp [sub_eq_neg_add]⟩

theorem mul (a : ExpressionDepth P n x) (b : ExpressionDepth P n y) : ExpressionDepth P (n+1) (x*y) :=
  ⟨x,y,0,a,b,g.peg g.zero,by simp⟩

variable {ι : Type} {s : Finset ι} {f : ι → R}

theorem prod (a : ∀ i ∈ s, ExpressionDepth P n (f i)) :
    ExpressionDepth P (n+s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty]; exact g.peg g.one
  | insert i s e ih =>
    rw [Finset.prod_insert e, Finset.card_insert_of_notMem e]
    rw [Finset.forall_mem_insert] at a
    exact g.mul (g.up a.1 (Nat.le_add_right n s.card)) (ih a.2)

theorem sum (a : ∀ i ∈ s, ExpressionDepth P n (f i)) :
    ExpressionDepth P (n+s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact g.peg g.zero
  | insert i s e ih =>
    rw [Finset.sum_insert e, Finset.card_insert_of_notMem e]
    rw [Finset.forall_mem_insert] at a
    exact g.add (g.up a.1 (Nat.le_add_right n s.card)) (ih a.2)

theorem pow (a : ExpressionDepth P n x) (k : ℕ) : ExpressionDepth P (n+k) (x^k) := by
  simpa using g.prod (s := Finset.range k) (f := fun _ => x) (fun _ _ => a)

end ContainsGenerators

open MvPolynomial

def terms (d : ℕ) := (d+1)^(d+1)

variable {ι : Type} [Fintype ι] {d : ℕ} {p : MvPolynomial ι S}

theorem count_terms (hi : Fintype.card ι ≤ d+1) (hp : p.totalDegree ≤ d) :
    p.support.card ≤ terms d := by
  exact p.card_support_le.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ hp) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos d) hi))

theorem ContainsGenerators.eval (g : ContainsGenerators P) (hi : Fintype.card ι ≤ d+1) (hp : p.totalDegree ≤ d)
    (γ : S →+* R) (c : ∀ e, γ (p.coeff e) ∈ P)
    (u : ι → R) (h : ∀ i, ExpressionDepth P n (u i)) :
    ExpressionDepth P (n+d+(d+1)+1 + terms d) (eval₂Hom γ u p) := by
  change ExpressionDepth _ _ (eval₂ γ u p)
  rw [eval₂_eq]
  refine g.up (g.sum ?_) (Nat.add_le_add_left (count_terms hi hp) _)
  intro e he
  refine g.mul (g.peg (c e)) ?_
  refine g.up (g.prod ?_) (Nat.add_le_add_left ((Finset.card_le_univ _).trans hi) _)
  intro i hi
  have l : e i ≤ e.sum fun _ k => k :=
    Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _) hi
  exact g.up (g.pow (h i) _) (Nat.add_le_add_left ((l.trans (le_totalDegree he)).trans hp) _)

/-- Pegs together with the variables. -/
def fabric (P : Set R) (I : Type) : Set (MvPolynomial I R) :=
  C '' P ∪ Set.range X

omit [Fintype ι] in
theorem ContainsGenerators.fabric (g : ContainsGenerators P) : ContainsGenerators (fabric P ι) where
  zero := .inl ⟨_,g.zero,map_zero _⟩
  one := .inl ⟨_,g.one,map_one _⟩
  neg := .inl ⟨_,g.neg,by simp⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps
