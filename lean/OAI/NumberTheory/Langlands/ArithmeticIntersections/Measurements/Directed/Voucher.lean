module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Bare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Shift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-!
# Voucher extraction

This is our API for the last step `measurements:D:compare`: comparing
unscored prices through their underlying bath calls. A lower bound on a
price is witnessed approximately by a voucher, containing one bath problem.
That voucher / bath problem applies at every other placement and every other
specialization to which the original data also specializes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Filter
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

/-- Degree predicate respecting tensor powers. We'll allow e.g. the signed
twist degree budgets here. -/
structure Grade (k : Kit C) where
  atN : ℕ → ∀ {X Y : C}, Mor X Y → Prop
  free {X Y} {f : Mor X Y} : k.Free f → atN 0 f
  zero (n X Y) : atN n (0 : Mor X Y)
  add {n X Y} {f g : Mor X Y} : atN n f → atN n g → atN n (f+g)
  seq {m n X Y Z} {f : Mor X Y} {g : Mor Y Z} :
    atN m f → atN n g → atN (m+n) (f ≫ₐ g)
  tensor {m n X Y Z W} {f : Mor X Y} {g : Mor Z W} :
    atN m f → atN n g → atN (m+n) (f ⊗ₐ g)

abbrev Schedule (P Q S : Type) := (P → ℝ) × (Q → ℝ) × (S → ℝ)

/-- Placing a datum by setting times, horizontal positions, and possibly
replacing all colors by a function thereof. -/
structure Seating (P Q S H : Type) where
  times : Schedule P Q S
  across : S → H
  paint : ℝ≥0 → ℝ≥0 := id

variable {P Q S L I H : Type} [Zero H]

abbrev Seating.across0 (s : Seating P Q S H) : Option S → H :=
  fun i => i.elim 0 s.across

abbrev Seating.place (s : Seating P Q S H) (j : S) : H × ℝ :=
  (s.across j, s.times.2.2 j)

abbrev Seating.portsIn {V : Type} (A : Ports V) (s : Seating A.pos Q S H) : Ports V :=
  (A.retime s.times.1).recolor (s.paint ∘ A.color)

abbrev Seating.portsOut {V : Type} (B : Ports V) (s : Seating P B.pos S H) : Ports V :=
  (B.retime s.times.2.1).recolor (s.paint ∘ B.color)

abbrev Seating.Runs (A B : Ports C) (f : L → Mor A.obj B.obj)
    (s : Seating A.pos B.pos S H) : Prop :=
  ∀ l, Directed.Runs (s.portsIn A) (s.portsOut B) (f l)

abbrev Seating.value (p : Price C H) (A B : Ports C) [Finite L]
    (F : Format S L) (f : L → Mor A.obj B.obj) (s : Seating A.pos B.pos S H) :=
  p.val (s.portsIn A) (s.portsOut B) (F.map s.place) 0 f

/-- A call problem, stores position indices so it can run at many placements.
Includes account of the temporal contribution. -/
structure Voucher (C : Ac.{0}) [Tensor C] (I P Q S : Type) where
  src : Rack I C (Option S)
  tgt : Rack I C (Option S)
  run : Arr src.obj tgt.obj
  bill : Schedule P Q S →ₗ[ℝ] ℝ

namespace Voucher

variable (v : Voucher C I P Q S)

abbrev safe (t : Timer I) (k : Kit C) :=
  Safe t k v.src v.tgt v.run

abbrev call (b : Deck I C H) (s : Seating P Q S H) (z : ℝ) :=
  b.call (v.src.place s.paint s.across0) (v.tgt.place s.paint s.across0)
    v.run (z - v.bill s.times)

abbrev shift {k : Kit C} {D : Tensor.OnStamp (Tensor.stamp C)} {k' : Kit D.cat}
    (φ : Shift k k') : Voucher D.cat I P Q S :=
  ⟨v.src,v.tgt,fun i => φ.map (v.run i),v.bill⟩

end Voucher

/-- Predicate certifying an issued price. Will be concretely instantiated
by a prescription, with hypotheses about the kit/deck. -/
structure Ledger (I H : Type) where
  cert : ∀ {C : Ac.{0}} [Tensor C] [QLinear C], Kit C → Deck I C H → Price C H → Prop

namespace Ledger

variable (R : Ledger I H) (t : Timer I)

/-- A good voucher with error guarantee ε on a set of placements. -/
structure Valid [Finite L] (k : Kit C) (A B : Ports C)
    (F : Format S L) (f : L → Mor A.obj B.obj)
    (check : Set (Seating A.pos B.pos S H)) (ε : ℝ)
    (v : Voucher C I A.pos B.pos S) : Prop where
  safe : v.safe t k
  grade (g : Grade k) (h : ∀ l, g.atN 1 (f l)) :
    ∀ᶠ i in t.fl, g.atN (t.n i) (v.run i)
  bare [IsEmpty A.pos] [IsEmpty B.pos] : v.src.Bare ∧ v.tgt.Bare
  safe_shift {D : Tensor.OnStamp (Tensor.stamp C)} [QLinear D.cat] {k' : Kit D.cat}
      (φ : Shift k k') :
    (v.shift φ).safe t k'
  guarantee {D : Tensor.OnStamp (Tensor.stamp C)} [QLinear D.cat] {k' : Kit D.cat}
      (φ : Shift k k') {b : Deck I D.cat H} {p : Price D.cat H}
      (h : R.cert k' b p) {s} (hs : s ∈ check)
      (hf : Seating.Runs (C := D.cat) A B (fun l => φ.map (f l)) s)
      {z : ℝ} (hz : Seating.value p A B F (fun l => φ.map (f l)) s ≤ ↑z) :
    (v.shift φ).call b s (z + ε) = 0

/-- Uniform price extraction through vouchers. A single error for finitely many
placements (uniform in worlds!). Applies when issued price is *unscored*,
also when it is scored and hereby restricted to unscored data.
-/
structure Certified : Prop where
  capture : ∀ {C : Ac.{0}} [Tensor C] [QLinear C] {k : Kit C} {A B : Ports C} {S L : Type}
      [Finite L] {F : Format S L} {f : L → Mor A.obj B.obj},
    A.Good k.good → B.Good k.good →
    ∀ {D : Tensor.OnStamp (Tensor.stamp C)} [QLinear D.cat]
      {k' : Kit D.cat} (φ : Shift k k') {b : Deck I D.cat H} {p : Price D.cat H},
      R.cert k' b p → ∀ (s : Seating A.pos B.pos S H),
      Seating.Runs (C := D.cat) A B (fun l => φ.map (f l)) s →
    ∀ (z : ℝ), ↑z < Seating.value p A B F (fun l => φ.map (f l)) s →
    ∀ (check : Set (Seating A.pos B.pos S H)), check.Finite → ∀ ε : ℝ, 0 < ε →
    ∃ v, R.Valid t k A B F f check ε v ∧ 0 < (v.shift φ).call b s z
  bounded : ∀ {C : Ac.{0}} [Tensor C] [QLinear C] {k : Kit C} {A B : Ports C} {L : Type}
      [Finite L] (F : Format (H × ℝ) L) {f : L → Mor A.obj B.obj},
    A.Good k.good → B.Good k.good → (∀ l, Runs A B (f l)) →
    ∃ z : ℝ, ∀ {b : Deck I C H} {p : Price C H}, R.cert k b p →
      p.val A B F 0 f ≤ ↑z

end Ledger

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
