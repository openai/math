module

public import OAI.NumberTheory.BSD.C11.D.Random.Sites

/-!
# Crossings on the mesh

A finite set of *selected* knots at crossings with another line. The cardinality
is the squared slope difference; in particular if slopes are the same we
select no knots, even if the two lines coincide. Good data need only have
these knots pairwise disjoint on each line.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
namespace OAI.NumberTheory.BSD.C11.D.Surface

variable {T ι : Type} [AddCommGroup T] [Sites T]

set_option backward.isDefEq.respectTransparency false in
private lemma int_fiber (m : ℤ) (t : T) :
    ∃ J : Finset T, (J.card : ℤ) = m^2 ∧ ∀ z ∈ J, m • z = t := by
  cases m with
  | ofNat n =>
    by_cases h : n = 0
    · exact ⟨∅, by simp [h]⟩
    let d : ℕ+ := ⟨n, Nat.pos_of_ne_zero h⟩
    exact ⟨siteFiber d t, by simp [d],
      fun _ hz => by simpa [d] using mem_siteFiber.mp hz⟩
  | negSucc n =>
    exact ⟨siteFiber n.succPNat (-t), by rw [card_siteFiber, Nat.cast_pow]; exact (neg_sq _).symm,
      fun _ hz => by simpa using congrArg Neg.neg (mem_siteFiber.mp hz)⟩

/-- Knots of a base line with one sampled line. -/
@[no_expose] def knots (p : ℤ) (d : T) (r : ℤ) (b : T) : Finset T :=
  (int_fiber (p-r) (b-d)).choose

lemma card_knots (p : ℤ) (d : T) (r : ℤ) (b : T) :
    ((knots p d r b).card : ℤ) = (p-r)^2 :=
  (int_fiber _ _).choose_spec.1

lemma eq_of_knot {p : ℤ} {d : T} {r : ℤ} {b z : T} (h : z ∈ knots p d r b) :
    d + p • z = b + r • z := by
  have e := (int_fiber _ _).choose_spec.2 _ h
  rw [sub_smul] at e
  rw [sub_eq_iff_eq_add.mp e, ← add_assoc, add_sub_cancel]

lemma knots_self (p : ℤ) (d b : T) : knots p d p b = ∅ := by
  have h := card_knots p d p b
  simpa using h

/-- Given a base line, its knots with different sample labels are disjoint. -/
def Separated (p : ℤ) (d : T) (r : ι → ℤ) (b : ι → T) : Prop :=
  Pairwise fun i j => Disjoint (knots p d (r i) (b i)) (knots p d (r j) (b j))

/-- Clean samples. -/
structure Clean (r : ι → ℤ) (b : ι → T) (S : Finset T) : Prop where
  graph (i : ι) : Separated (r i) (b i) r b
  vertical (d) (hd : d ∈ S) : Separated 0 d r b

/-- At one fixed site z, no collision with given verticals. -/
def Avoid (r : ι → ℤ) (b : ι → T) (S : Finset T) (z : T) : Prop :=
  ∀ i, b i + r i • z ∉ S

end OAI.NumberTheory.BSD.C11.D.Surface
