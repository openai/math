module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Accurate

/-!
### Intermediate interface: short tape device

One tag call of small height, large width p. Replace by emulator.
Child tags same height, width v (smaller). Properties like
`Layer.Device`, but coefficients stated in charged batching terms.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
noncomputable section

structure Base where
  k : ℕ
  B : ℕ
  n : ℕ
  /-- Tip radius. -/
  M : ℕ
  /-- Catalyst multiplicity. -/
  r : ℕ
  /-- Short address bits (g' for Layer). -/
  g : ℕ
  /-- Short data bits. -/
  p : ℕ
  /-- Child data bits (v' for Layer). -/
  v : ℕ

namespace Base

variable (s : Base)

def N := 2^s.g
def R := s.N * s.v
def V := s.N * s.p
def cats := s.N * (4 * s.r * s.p)
def stretch : ℝ := 2 * s.k * s.M * s.cats

/-- Cutoff multiplier. -/
def D := s.B^200
/-- Capacity factor. -/
def A := s.B^8

abbrev Raw := Fin s.N
abbrev Tape := TagTape s.g s.p
abbrev Child := FlagTape s.g s.v
abbrev Pins (Cat : Type) := s.Tape × Rail s.k Cat

def target {Cat : Type} (x : s.Pins Cat) := x.1.wt * railId x.2

end Base

namespace Report

variable {limit : ℕ}

def stamp (r : Report limit) : Stamp Four
  | .inl c => r.f c
  | .inr false => r.pos
  | .inr true => r.neg

theorem stamp_le (r : Report limit) (i) : r.stamp i ≤ limit := by
  rcases i with c | (_|_) <;> simp only [stamp, pos, neg, f] <;> omega

def make (β : ℕ) (z : Stamp Four) (h : β ≤ limit) (hz : ∀ i, z i ≤ limit) :
    Report limit :=
  (⟨β, Nat.lt_succ_of_le h⟩, ⟨z.pos, Nat.lt_succ_of_le (hz _)⟩,
    ⟨z.neg, Nat.lt_succ_of_le (hz _)⟩, fun c ↦ ⟨z.f c, Nat.lt_succ_of_le (hz _)⟩)

@[simp] theorem stamp_make (β : ℕ) (z : Stamp Four) (h : β ≤ limit) (hz : ∀ i, z i ≤ limit) :
    (make β z h hz).stamp = z := by funext i; rcases i with c|(_|_) <;> rfl

@[simp] theorem enabled_make (β : ℕ) (z : Stamp Four) (h : β ≤ limit) (hz : ∀ i, z i ≤ limit) :
    (make β z h hz).enabled = β := rfl

def poly (x : Report limit → ℚ) : Charged Four :=
  ∑ r, r.stamp.term * sc (x r)

def push {H : Type} [Fintype H] (f : H → Report limit) (x : H → ℚ) (r : Report limit) :=
  ∑ i, if f i = r then x i else 0

theorem poly_push {H : Type} [Fintype H] (f : H → Report limit) (x : H → ℚ) :
    poly (push f x) = ∑ i, (f i).stamp.term * sc (x i) := by
  simp_rw [poly, push, map_sum, Finset.mul_sum, apply_ite sc, map_zero, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

variable {I : Type} [Fintype I]

def aggregate {m : ℕ} (hb : Fintype.card I * limit ≤ m) (r : I → Report limit) :
    Report m := make (∑ i, (r i).enabled) (∑ i, (r i).stamp)
  (by
    refine le_trans (Finset.sum_le_sum (g:=fun _ ↦ limit) ?_) ?_
    · intro i _; unfold enabled; omega
    · simpa)
  (by
    intro c
    rw [Finset.sum_apply]
    exact (Finset.sum_le_sum (fun i _ ↦ (r i).stamp_le c)).trans (by simpa))

variable {m : ℕ} (hb : Fintype.card I * limit ≤ m) (r : I → Report limit)

theorem aggregate_stamp : (aggregate hb r).stamp = ∑ i, (r i).stamp :=
  stamp_make ..

theorem aggregate_enabled : (aggregate hb r).enabled = ∑ i, (r i).enabled := rfl

theorem aggregate_f (c) : (aggregate hb r).f c = ∑ i, (r i).f c :=
  Finset.sum_apply ..

theorem poly_aggregate [DecidableEq I] (x : I → Report limit → ℚ) :
    poly (push (aggregate hb) (fun s ↦ ∏ i, x i (s i))) = ∏ i, poly (x i) := by
  rw [poly_push]
  simp_rw [aggregate_stamp, Stamp.term_sum, map_prod, ← Finset.prod_mul_distrib,
    poly, Fintype.prod_sum]

private theorem cutoff_terms (D W : ℕ) (r : I → Report limit) :
    cutoff D W (∏ i, (r i).stamp.term) =
      if ∀ c, D * ∑ i, (r i).f c ≤ W then 2^(∑ i, (r i).exponent) else 0 := by
  rw [← Stamp.term_sum, Stamp.cutoff_term]
  simp_rw [Stamp.exponent, Stamp.f, Stamp.pos, Stamp.neg, Finset.sum_apply,
    Nat.cast_sum, ← Finset.sum_sub_distrib]
  rfl

theorem cutoff_prod_poly [DecidableEq I] (D W : ℕ) (x : I → Report limit → ℚ) :
    cutoff D W (∏ i, poly (x i)) =
    ∑ s : I → Report limit, if ∀ c, D * ∑ i, (s i).f c ≤ W then
      2^(∑ i, (s i).exponent) * ∏ i, x i (s i)
    else 0 := by
  simp_rw [poly, Fintype.prod_sum, map_sum, Finset.prod_mul_distrib, ← map_prod sc,
    cutoff_mul_sc, cutoff_terms, ite_mul, zero_mul]

end Report

/-- Pricing budget. -/
def Base.price (s : Base) {m : ℕ} (r : Report m) : ℝ :=
  s.stretch + 16 * s.R - r.enabled * (s.R : ℝ) / 2^20
    + (s.B : ℝ)^100 * ∑ c, (r.f c : ℝ)

def Base.fmt (s : Base) (Cat : Type) : BSD.H.Format (Plane s.k) (s.Pins Cat) :=
  (BSD.H.Format.leg 0 _).prod (railFmt s.k Cat s.M)

lemma Base.fmt_agrees (s : Base) {Cat : Type} (p : Plane s.k) (x y : s.Pins Cat) :
    (s.fmt Cat).agrees p x y ↔
      (0 = p → x.1 = y.1) ∧ (∀ i b, ray s.M i b = p → x.2 i b = y.2 i b) := by
  simp [Base.fmt]

/-- Short tape emulator. -/
structure Short (s : Base) where
  limit : ℕ
  limit_le : 256 * limit ≤ s.n * s.R
  Cat : Type
  [catFin : Fintype Cat]
  [catEq : DecidableEq Cat]
  cat_card : Fintype.card Cat = s.cats
  Slot : Type
  [slotFin : Fintype Slot]
  [slotEq : DecidableEq Slot]
  physical : Fintype.card Slot ≤ s.B^80
  core : s.Pins Cat × Report limit × (Slot → s.Child) → ℚ
  closed : Report limit → s.Pins Cat → ℚ
  easy : Easy (s.n^800 * s.R) core
  mag (x) : PowBd ((s.B^80 * s.R : ℕ) : ℤ) (core x)
  enabled (p r y) : core (p,r,y) ≠ 0 → FlagTape.enabled y = r.enabled
  closed_eq (r p) : closed r p = ∑ y, core (p,r,y) * ∏ i, (y i).wt
  cheap (r) : Cheap (s.fmt Cat) (s.price r) (closed r)
  accurate : Accurate s.D s.A s.V (s.B^1001)
    s.target (fun p ↦ Report.poly (fun r ↦ closed r p))

attribute [instance] Short.catFin Short.catEq Short.slotFin Short.slotEq

open BSD.H

/-- Sum in any center-and-rail format. -/
lemma fmt_sum {k M : ℕ} {A Cat : Type} [Finite A] [Finite Cat] {b : ℝ}
    {I : Type} [Fintype I] {x : I → A × Rail k Cat → ℚ}
    {n : ℕ} (card : Fintype.card I ≤ 2^n)
    (h : ∀ i, Cheap ((Format.leg 0 A).prod (railFmt k Cat M)) b (x i)) :
    Cheap ((Format.leg 0 A).prod (railFmt k Cat M))
      (b + n * ((k * 2) * M : ℕ)) (fun p ↦ ∑ i, x i p) := by
  refine (Cheap.sum
    (fun q : Unit ⊕ (Fin k × Bool) ↦ Sum.elim (fun _ ↦ 0)
      (fun ib ↦ ray M ib.1 ib.2) q) 0 ?_ card h).mono ?_
  · intro p hp u v
    rw [Format.prod_agrees, Format.leg_agrees, railFmt_agrees]
    exact ⟨fun he => (hp ⟨Sum.inl (), he⟩).elim,
      fun i b he => (hp ⟨Sum.inr (i,b), he⟩).elim⟩
  · simp [Fintype.sum_sum_type]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
