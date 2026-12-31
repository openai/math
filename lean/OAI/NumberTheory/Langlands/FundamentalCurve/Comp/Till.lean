module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bill

/-! Charging loss over places for an individual test. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Audit
open scoped Ac

class Venue (B : Base) : Prop where
  full : Full B.R
  good : ∀ v : B.R.Place, v.canSpec.Good
  excess : B.R.Excess
  weight : ∀ r, (B.prime r).weight = 1
  cop : Pairwise fun r s => (B.prime r).Coprime (B.prime s)

attribute [scoped instance low] Venue.full Venue.good Venue.excess

variable {B : Base}

structure Span (B : Base) where
  r : Nat.Primes
  a : ℝ
  b : ℝ

namespace Span
variable (s : Span B)

abbrev place := B.prime s.r
abbrev red := s.place.reduce s.a s.b
abbrev time := width s.a s.b
abbrev cuts (A : B.R.Bundle) := Sb (s.red A.obj)
abbrev sp (A) : A.Cut → s.cuts A := s.place.canSpec.sp s.a s.b A

variable [Venue B] {A D : B.R.Bundle}

lemma mono (A) : Monotone (s.sp A) := s.place.canSpec.sp_mono ..
lemma size (A x) : rk (s.sp A x) = s.time * rk x := by
  simpa only [Venue.weight,one_mul] using (B.prime s.r).canSpec.rk_sp s.a s.b A x


lemma move {x y} {f : Mor A.obj D.obj} (h : (A.map D f).push x ≤ y) :
    (s.red.map f).push (s.sp A x) ≤ s.sp D y :=
  s.place.canSpec.push_sp_le _ _ _ _ _ h

lemma top (A) : s.sp A ⊤ = ⊤ := s.place.canSpec.sp_top ..
lemma bot (A) : s.sp A ⊥ = ⊥ := s.place.canSpec.sp_bot ..

end Span

structure Till (A : B.R.Bundle) where
  D : B.R.Bundle
  f : Mor A.obj D.obj
  y : D.Cut

namespace Till
variable {A : B.R.Bundle} (t : Till A)

abbrev g := A.map t.D t.f
abbrev demand := t.g.pull t.y
abbrev next (x) := x ⊓ t.demand
abbrev out (x) := t.g.push x ⊔ t.y
abbrev toll (s : Span B) : s.cuts A := (s.red.map t.f).pull (s.sp t.D t.y)
abbrev loss (s : Span B) (x) := rk (s.sp A x ⊓ t.toll s) - rk (s.sp A (t.next x))

lemma next_le [Venue B] (s : Span B) (x) :
    s.sp A (t.next x) ≤ s.sp A x ⊓ t.toll s :=
  le_inf (s.mono A inf_le_left)
    (Mor.push_le_iff.mp (s.move (Mor.push_le_iff.mpr inf_le_right)))

lemma cost_pos [Venue B] (s : Span B) (x) : 0 ≤ t.loss s x :=
  sub_nonneg.mpr (rk_mono (t.next_le s x))

lemma paid {x} (xr : A.Rational x) (yr : t.D.Rational t.y) :
    A.Rational (t.next x) := xr.inf (yr.pull _ _)

lemma issued {x} (xr : A.Rational x) (yr : t.D.Rational t.y) :
    t.D.Rational (t.out x) := (xr.push _ _).sup yr

variable [Venue B]

lemma loss_eq (s : Span B) (x) :
    t.loss s x =
    s.place.weight * s.place.canSpec.excessMap s.a s.b A t.D t.f x t.y := by
  rw [loss,s.size,Specialization.excessMap, Place.len,Venue.weight,one_mul,div_one]
  rfl

def cash (x) := charge A x + charge t.D t.y - charge A (t.next x) - charge t.D (t.out x)

def Charged (x) (r : Nat.Primes) (c) :=
  ∃ s : Span B, s.r = r ∧ c ≤ t.loss s x

lemma free (x r) : t.Charged x r 0 := ⟨⟨r,0,0⟩,rfl,t.cost_pos ..⟩

lemma claim {x} (xr : A.Rational x) (yr : t.D.Rational t.y)
    (P : Finset Nat.Primes) (cost : Nat.Primes → ℝ)
    (h : ∀ r ∈ P, t.Charged x r (cost r)) :
    ∑ r ∈ P, cost r ≤ t.cash x := by
  classical
  have : ∀ r, ∃ s : Span B, s.r = r ∧ (r ∈ P → cost r ≤ t.loss s x) := by
    intro r
    by_cases i : r ∈ P
    · obtain ⟨s,e,b⟩ := h r i
      exact ⟨s,e,fun _ => b⟩
    exact ⟨⟨r,0,0⟩,rfl,fun k => (i k).elim⟩
  choose s e b using this
  have cp : Pairwise fun i j => (s i).place.Coprime (s j).place :=
    fun i j k => Venue.cop (by rwa [e i,e j])
  apply le_trans _ ((sum_weight_mul_excessMap_le cp (fun i => (s i).place.canSpec)
    P (fun i => (s i).a) (fun i => (s i).b) t.f xr yr).trans _)
  · apply Finset.sum_le_sum
    intro i p
    rw [←loss_eq]
    exact b i p
  · unfold cash charge
    exact le_of_eq (by unfold next demand out g; ring)

lemma claim_one {x} (xr : A.Rational x) (yr : t.D.Rational t.y) (s) :
    t.loss s x ≤ t.cash x := by
  have h := t.claim xr yr {s.r} (fun _ => t.loss s x) (by
    intro i p; rw [Finset.mem_singleton] at p; subst i; exact ⟨s,rfl,le_rfl⟩)
  simpa using h

lemma charge_span {x} (s : Span B) (h : s.sp A x ≤ t.toll s) :
    t.Charged x s.r (s.time * (rk x - rk (t.next x))) := by
  refine ⟨s,rfl,?_⟩
  rw [loss,inf_eq_left.mpr h,s.size,s.size,mul_sub]

lemma charge_piece (x) (s : Span B) (U) (h : U ≤ t.toll s) :
    t.Charged x s.r (rk (U ⊓ s.sp A x) - rk (U ⊓ s.sp A (t.next x))) := by
  let X := s.sp A x
  let Y := s.sp A (t.next x)
  have y := t.next_le s x
  change Y ≤ X ⊓ _ at y
  have u : rk (U ⊓ X ⊔ Y) ≤ rk (X ⊓ t.toll s) :=
    rk_mono (sup_le (le_inf inf_le_right (inf_le_left.trans h)) y)
  refine ⟨s,rfl,?_⟩
  have e := rk_sup_add_rk_inf (U ⊓ X) Y
  rw [inf_assoc,inf_eq_right.mpr (y.trans inf_le_left)] at e
  change rk (U ⊓ X) - rk (U ⊓ Y) ≤ _ - rk Y
  linarith

/-- Certificate for a partial sum, leaving primes in `Z` unused. -/
def Total (x) (Z : Set Nat.Primes) (d : ℝ) :=
  ∃ (P : Finset Nat.Primes) (c : Nat.Primes → ℝ), d ≤ ∑ r ∈ P, c r ∧
    ∀ r ∈ P, r ∉ Z ∧ t.Charged x r (c r)

variable {t} {x : A.Cut} {Z : Set Nat.Primes} {d : ℝ}

lemma settle (xr : A.Rational x) (yr : t.D.Rational t.y) (h : t.Total x Z d) :
    d ≤ t.cash x := by
  obtain ⟨P,c,i,f⟩ := h
  exact i.trans (t.claim xr yr P c fun r j => (f r j).2)

omit [Venue B] in
lemma zero (t : Till A) (x Z) : t.Total x Z 0 := ⟨∅,0,by simp⟩

omit [Venue B] in
lemma Total.add {r e} (h : t.Total x (insert r Z) d) (a : r ∉ Z) (g : t.Charged x r e) :
    t.Total x Z (e+d) := by
  classical
  obtain ⟨P,c,i,f⟩ := h
  have rP : r ∉ P := fun p => (f r p).1 (Set.mem_insert ..)
  refine ⟨insert r P,Function.update c r e, ?_,?_⟩
  · rw [Finset.sum_insert rP,Function.update_self]
    apply add_le_add le_rfl (i.trans (Finset.sum_le_sum fun j p => ?_))
    rw [Function.update_of_ne (show j ≠ r by rintro rfl; contradiction)]
  · intro j p
    rcases Finset.mem_insert.mp p with rfl|p
    · rw [Function.update_self]; exact ⟨a,g⟩
    · rw [Function.update_of_ne (show j ≠ r by rintro rfl; contradiction)]
      exact ⟨fun k => (f j p).1 (Set.mem_insert_of_mem _ k),(f j p).2⟩

lemma settle_two (xr : A.Rational x) (yr : t.D.Rational t.y) {p q b e} (n : p ≠ q)
    (f : t.Charged x p b) (g : t.Charged x q e) (h : t.Total x {p,q} d) :
    e + (b+d) ≤ t.cash x := by
  have a := h.add (Set.mem_singleton_iff.not.mpr n) f
  rw [show ({q} : Set _) = insert q ∅ by ext; simp] at a
  exact settle xr yr (a.add (by simp) g)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Till
