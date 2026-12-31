module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.RootsAfter
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Bill
public import OAI.NumberTheory.Langlands.Recording.Record.RecordWeight
public import OAI.NumberTheory.Langlands.Recording.Both
public import OAI.NumberTheory.Langlands.Recording.Tests
public import OAI.Probability.Langlands.Bipolar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Raw

/-!
# B calibration backend interface

Given any A sectors (Roots), the BPencil
hypothesis provides bounded-test passive slots with two equal layers,
for a second flag pass. Each record through these slots inherits A and
receives a joint A+B chart (with unmodeled extra provenance allowed).
The `earnings` clause controls B-trace on cuts through grading:
conditional on A-only regularity (established separately), it gives
joint regularity and nonnegative total on each axis.

Slot sign convention: false layer pays −2 on a single-slot unit probe,
true pays +2. No division by category ranks in the earnings clause.
Sector price laws include zero-length sectors.
The test accuracy is quantified before the size-and-sector inputs,
to keep local complexity uniform for Record preservation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Recording Entangle Var

abbrev Provenance (C : Ac.{0}) [Abel C] [Measured C] [LengthComplete C] :=
  ∀ {σ ι : Type} [Fintype σ] [Fintype ι] {X : σ → C}, Placard X ι → Prop

variable {M : ModeAlg} {N C : Ac.{0}}
  [Tensor N] [Tensor C] [Abel C] [Measured C] [LengthComplete C]

namespace Pencil

open Probability.Langlands

variable {J σ : Type} [Fintype J] [DecidableEq J] [Fintype σ]
variable {S : Stage M N C} {w : Ctx Noise} {X : σ → C}

structure Runs (δ : ℝ) (budget : ℕ) {A : Room J C} (P : A.PairLayers Bool) : Prop where
  pos : A.Pos
  test : A.Test (fun i j => ((P i j).inc false).range) δ budget
  valid (i j) : (P i j).Valid
  halves (i j k) : Record.fraction P i j k = 1 / 2

/-- The placard packet datum for a specific roots presentation.
The B-sector charge is specified separately. -/
structure Plate (κ : Fin 2 → ℝ) (Pro : Provenance C)
    (r : Roots S w X) (q : w.pos → ℝ)
    (D : Placard X (Ports w J)) : Prop where
  good : D.Regular κ
  origin : Pro D
  left (s : σ) (v) : D.slope s (probe 0 v) =
    bill M q ((r.mat s).mean M) 1 (v ∘ Sum.inl)
  price {U} : D.chart.reg U → r.Regular U → ∀ v,
    D.chart.d (probe 0 v) U = bill M q (r.g U) (rk U) (v ∘ Sum.inl)

variable (p : σ → Equiv.Perm J)

abbrev cut {A : Room J C} (P : A.PairLayers Bool) (z : Both J)
    (U : Sb (bipro X)) : Sb (bipro (Record.out X p P (Both.label p) z)) :=
  (Record.layers X p P (Both.label p)).cut z (U.tensor ⊤)

variable {A : Room J N} (P : A.PairLayers Bool)

abbrev Collection (S : Stage M N C) (w : Ctx Noise) (X : σ → C) :=
  ∀ z, Placard (Record.out X p (A.viaPairs P S.amp) (Both.label p) z) (Ports w J)

structure Resource [DecidableEq w.pos] (κ : Fin 2 → ℝ) (Pro : Provenance C)
    (r : Roots S w X) (q : w.pos → ℝ)
    (D : Collection p P S w X) : Prop where
  plate (z) : Plate κ Pro (r.after p P (Both.label p) z) q (D z)
  right (z a v) : (D z).slope a (probe 1 v) =
    ∑ i, -(2 * bipolar (z.left i)) *
      (v (.inr (.inl i)) + v (.inr (.inr (p a.1.1 i))))^2
  earnings {U} : r.Regular U →
    let g := fun z => cut p (A.viaPairs P S.amp) z U
    (∀ z, (r.after p P (Both.label p) z).Regular (g z)) →
    (∀ z, (D z).chart.reg (g z)) ∧
      ∀ i : J ⊕ J, 0 ≤ ∑ z, (D z).chart.d (probe 1 (Pi.single (.inr i) 1)) (g z)

end Pencil

def BPencil (S : Stage M N C) (κ : Fin 2 → ℝ) (Pro : Provenance C) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ budget : ℕ,
    ∀ {J σ : Type} [Fintype J] [Nonempty J] [DecidableEq J] [Fintype σ]
      (p : σ → Equiv.Perm J)
      {w : Ctx Noise} [Nonempty w.pos] [DecidableEq w.pos] (q : w.pos → ℝ)
      {X : σ → C} (r : Roots S w X),
      r.Valid → ∃ (A : Room J N) (P : A.PairLayers Bool),
        Pencil.Runs δ budget (A.viaPairs P S.amp) ∧
        ∃ D, Pencil.Resource p P κ Pro r q D
