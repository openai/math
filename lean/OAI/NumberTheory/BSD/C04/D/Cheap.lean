module

public import OAI.NumberTheory.BSD.C04.D.Sym
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

open RankCircuits RankCircuits.EC HeckeWeil.AR MeasureTheory

structure AgeTrial (E : Geo) (α : Type) where
  /-- Larger box. -/
  B : Box
  /-- Age thickness, at most that of the larger box. -/
  h : ℝ
  a : α → ℝ
  d : α → ℝ
  P : α → Pt
  F : ShaFiniteness.Amb
  [nf : NumberField F]
  [gal : IsGalois ℚ F]
  β : ℝ
  ε : ℝ
  /-- Error tolerance. -/
  δ : ℝ
  d_pos (i) : 0 < d i
  d_le (i) : d i ≤ a i
  defined (i) : P i ∈ ShaFiniteness.Defined E F
  β_pos : 0 < β
  ε_pos : 0 < ε
  δ_pos : 0 < δ
  ε_lt_h : ε < h
  ε_lt_mul (i) : ε < β * d i
  h_le : h ≤ B.h
  mul_le (i) : β * d i ≤ B.h

attribute [instance] AgeTrial.nf AgeTrial.gal

variable {ι : Type} {pr : Set Nat.Primes} {L : Type*}

namespace AgeTrial

variable {E : Geo} {α : Type} [Fintype α] (z : AgeTrial E α)

def bound (C w : ℝ) : ℝ :=
  ageBound E C w z.B.band z.h z.F z.a z.P z.d

/-- Evaluate a threshold function (`AgeError.Output`) at the
permitted dependency arguments. -/
def threshold (T : AgeError.Output) : ℝ :=
  T z.a z.P z.F z.B z.h z.d z.β z.ε z.δ

/-- The trial applies at state `X`, with columns `v`. -/
structure Applies [Finite ι] (T : AgeError.Output) (X : State ι) (v : α → Col ι) :
    Prop where
  valid : ValidFrame X.1 v
  span (i) : X.span (v i) = z.a i
  usable : z.B.m ≤ X.2
  threshold_le : z.threshold T ≤ X.2

def cut [CompleteLattice L] (g : TapeSym ι pr → L) (v : α → Col ι) (t : ℝ) : L :=
  g (.age z.B.band (z.h - t)) ⊓
    ⨅ i, g (.pt z.B.band (v i) (z.P i) z.β (z.β * z.d i - t))

end AgeTrial

/-- Upper bounds on the excess as the threshold `t` varies in `[0,ε]`. -/
def ExcessLaw := ℝ → ℝ → (ℝ → ℝ → Prop) → Prop

namespace ExcessLaw

def averaged : ExcessLaw :=
  fun ε err pred => ∃ q : ℝ → ℝ,
    (∀ t ∈ Set.Icc 0 ε, pred t (q t)) ∧
    IntegrableOn q (Set.Icc 0 ε) ∧
    (∫ t in Set.Icc 0 ε, q t) ≤ ε * err

def selected : ExcessLaw :=
  fun ε err pred => ∃ t ∈ Set.Icc 0 ε, pred t err

end ExcessLaw

/-- Sharp height test on an individual tape. -/
def TapeCheap [Finite ι] [RankLat L]
    (test : ExcessLaw) (E : Geo) (C : ℝ) (T : AgeError.Output)
    (X : State ι) (ht : L → WithTop ℝ) (g : TapeSym ι pr → L) : Prop :=
  ∀ {α : Type} [Fintype α] (z : AgeTrial E α) (v : α → Col ι),
    z.Applies T X v →
    test z.ε (z.δ * X.boxRank z.B) (fun t r =>
      ht (z.cut g v t) ≤ ↑(len (z.cut g v t) * z.bound C X.2 + r))

end OAI.NumberTheory.BSD.C04
