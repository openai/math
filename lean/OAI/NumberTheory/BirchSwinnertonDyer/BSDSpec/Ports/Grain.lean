module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Board

/-!
# Integral slots

A `Grain` pins one real Banach object with a subgroup and its reductions.
It includes finiteness and joint-detection properties. Thus an arrow
is determined by its reductions at any one prime.

Slots will additionally satisfy `Layered`: summands of finite powers
of a distinguished grain for an arithmetic sensor (see `Interprets`).
Balls test coordinatewise. In particular the subgroup is discrete
in radius < 1. We also ask that the family is `Gentle`: uniform cost
estimate for rounding by the subgroup.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Ports

open BSDSpec Laurent
open scoped ENNReal

variable {P : Plaza} {L : Alphabet P} {B : Board L ℝ}

structure Grain (B : Board L ℝ) where
  arch : B.C
  disc : P.Δ
  incl : disc ⟶ B.draw.obj arch
  mono : Mono incl
  spans {Y} (f g : arch ⟶ Y) :
    incl ≫ B.draw.map f = incl ≫ B.draw.map g → f = g
  finite : B.rank arch ≠ ⊤
  red (p : Nat.Primes) (n : ℕ) : P.Δ
  reduce (p n) : disc ⟶ red p n
  epi (p n) : Epi (reduce p n)
  modulus (p : Nat.Primes) (n) {Y} (f : disc ⟶ Y) :
    ((p : ℕ)^n • f = 0) ↔ ∃ g, reduce p n ≫ g = f
  cut (p) {m n : ℕ} (h : m ≤ n) : red p n ⟶ red p m
  reduce_cut (p) {m n} (h : m ≤ n) :
    reduce p n ≫ cut p h = reduce p m
  separates (p) {Y} (f g : Y ⟶ disc) :
    (∀ n, f ≫ reduce p n = g ≫ reduce p n) → f = g

namespace Grain

attribute [instance] mono epi

/-- Integral archimedean arrow, along with the induced maps
on the lattice and its reductions. -/
structure Map (X Y : Grain B) where
  arch : X.arch ⟶ Y.arch
  disc : X.disc ⟶ Y.disc
  red (p n) : X.red p n ⟶ Y.red p n
  square : disc ≫ Y.incl = X.incl ≫ B.draw.map arch
  natural (p n) : disc ≫ Y.reduce p n = X.reduce p n ≫ red p n

/-- Jointly tame retracts of finite powers. Balls test coordinatewise, so also
the coordinate projections a are tame (even contractive). -/
def Layered {ι : Type} (X : ι → Grain B) (Ω : Grain B) (d : ι → ℤ) : Prop :=
  ∃ (J : ι → Type) (_ : ∀ i, Fintype (J i))
    (a : ∀ i, J i → (X i).Map Ω) (b : ∀ i, J i → Ω.Map (X i)),
    SlowOver (fun i => lg (d i)) (fun i => Fintype.card (J i)) ∧
    B.Weigh (fun k : Σ i, J i => lg (d k.1)) (fun _ => 0)
      (fun k => (b k.1 k.2).arch) ∧
    ∀ i,
      (∑ j, (a i j).arch ≫ (b i j).arch) = 𝟙 _ ∧
      ∀ (r : ℝ) (U) (x : Sec L (B.draw.obj (X i).arch) U),
        (B.ball (X i).arch r x ↔
          ∀ j, B.ball Ω.arch r (readout L (B.draw.map (a i j).arch) x))

abbrev Split (X Ω : Grain B) : Prop :=
  Layered (fun _ : Unit => X) Ω (fun _ => 0)

/-- Rounds at radius r. -/
def Rounds (X : Grain B) (r : ℝ) {U} (x : Sec L (B.draw.obj X.arch) U) : Prop :=
  ∃ y : Sec L X.disc U, B.ball X.arch r (x - readout L X.incl y)

/-- Uniform rounding, polynomial log-radius budget for
exponentially small cost. -/
def Gentle {ι : Type} (X : ι → Grain B) (d : ι → ℤ) : Prop :=
  ∃ n : ℕ, ∀ i, ∀ t : ℝ, 1 ≤ t → lg (d i) ≤ t →
    ∀ U (x : Sec L (B.draw.obj (X i).arch) U),
      L.S.cost (fun a => (X i).Rounds (Real.exp ((2+t)^n)) (res L a x))
        ≤ ENNReal.ofReal (Real.exp (-t))

/-- Display the lattice itself as classes of integer labels
for a given signal. Gauge characterized by balls on the lattice
and local rounding, i.e., the corresponding Banach completion. -/
structure Displays (Ω : Grain B) (p : L.S.Signal)
    (j : Ω.disc ⟶ L.ambient.obj (.of ℤ ℤ)) : Prop where
  mono : Mono j
  image : imageSubobject j = L.group p (.of ℤ ℤ)
  ball (r : ℝ) (hr : 0 ≤ r) {U} (x : Sec L Ω.disc U) :
    B.ball Ω.arch r (readout L Ω.incl x) ↔
      ∃ s ∈ L.S.J U, ∀ V (a : V ⟶ U), s a →
        ∃ z : L.S.L V ℤ, p.read z ∧ (∀ u, (z u : ℝ) ∈ Set.Icc 0 r) ∧
          L.cls (.of ℤ ℤ) z = res L a (readout L j x)
  rounds {U} (x : Sec L (B.draw.obj Ω.arch) U) :
    ∃ s ∈ L.S.J U, ∀ V (a : V ⟶ U), s a →
      Ω.Rounds 1 (res L a x)

/-- Unit-rank signal grain. -/
def Interprets (Ω : Grain B) (p : L.S.Signal) : Prop :=
  B.rank Ω.arch = 1 ∧ ∃ j, Ω.Displays p j

end Grain
end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
