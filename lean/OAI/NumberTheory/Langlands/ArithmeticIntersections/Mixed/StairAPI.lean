module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Root
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper.Plan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Refine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slot
public import OAI.NumberTheory.Langlands.Digit.GenOn

/-!
# Broad-tape staircase theorem (API)

The digit-family step of the motion construction, with analytic generators,
distance rigidity and literal interleaving with actual slots. Closure separate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Digit OrdFrame First

/-- Approximation of `u` by a ramp of constraints `bar s b`, indexed by
level `s`, using duration `b`. Both comparisons have zero gap in the indicated
direction (submodule order). -/
structure Tracks {X : Type} [Lattice X] (g : Digit.Geometry X) (u : X)
    (S H : ℝ) (bar : ℝ → ℝ → X) : Prop where
  lower {s b} : s ∈ Set.Ioc 0 S → b ∈ Set.Ico 0 (s*H) → g.gap u (bar s b) = 0
  upper {ε : ℝ} : 0 < ε → ε ≤ 1 →
    ∃ (t : Finset ℝ) (h : t.Nonempty), (∀ s ∈ t, s ∈ Set.Icc 0 S) ∧
      g.gap (t.inf' h (fun s ↦ bar s ((s+ε)*H))) u = 0

variable {F : GField} {p : ℕ} [Fact p.Prime]

/-- Data for one staircase at broad width. `S` terminal score multiplier,
`t` vertical amount, `δ` root thickness cutoff, `H` height cap,
`ks` finite set of returns to test. -/
structure StairPlan (F : GField) (p : ℕ) [Fact p.Prime] where
  r : Request F
  ι : F →+* Cp p
  S : ℕ
  t : ℝ
  δ : ℚ
  H : ℝ
  ks : Finset ℤ

namespace StairPlan

variable (b : StairPlan F p)

def taper : Taper := Taper.stair b.S b.t

structure Good : Prop where
  fit : ∃ w, b.r.Fits p w
  atLoc : b.r.Local b.ι
  one_lt : 1 < b.S
  dies : b.r.a ≤ b.r.b * b.S
  nonneg : 0 ≤ b.t
  thick : 0 < b.δ
  high : 0 < b.H

def piece (k : ℤ) (h : F.G) (s : ℝ) : Profile F.G := b.taper.piece b.r p k h s

def vertical (s : ℝ) : ℕ → ℕ := ticks ⟨p,Fact.out⟩ (b.taper.indexAt s)

variable {K : GField} (le : F ≤ K) {o : OrdFrame} (m : Axes o) (W : Width o)

def bar (τ : K →+* Cp p) (k : ℤ) (h : F.G) (s t : ℝ) : OShell p (vec K m W) :=
  slotV τ m W (refineSlot le (b.piece k h s)) (b.vertical s) t

def Broad (le : F ≤ K) (W : Width o) : Prop :=
  ∀ (τ : K →+* Cp p), τ.comp (GField.incl le) = b.ι →
    ∀ k ∈ b.ks, ∀ h : F.G, ∀ s ∈ Set.Icc 0 (b.S : ℝ), ∀ t ∈ Set.Icc 0 ((b.S+1)*b.H),
      Precise W (slotIdeal τ (refineSlot le (b.piece k h s)) (b.vertical s) t)

local notation "G" => o.digitScale.geom p (vec K m W)
local notation "Θ" => Thick b.δ
local notation "J" => Set.Icc 0 b.H

structure Stair where
  broad : b.Broad le W
  shell : AinfC p → ℝ → OShell p (vec K m W)
  bounds {y t} : Θ y → t ∈ J → ∀ n,
    IsShell (shell y t n) ∧
    BetweenOn 0 (o.digitScale.n n * (b.S*t)) (shell y t n) (-logP p) 0
  zero {y} : Θ y → shell y 0 = (G).std
  close {y y' d t} : Θ y → Θ y' → b.r.Close b.ι y y' d → t ∈ J →
    t ≤ b.r.rate p * d → shell y t = shell y' t
  cost {y y' t} : Θ y → Θ y' → t ∈ J → ∀ n,
    (physical p _).cost (shell y t n) = (physical p _).cost (shell y' t n)
  distance {y y' t t'} : Θ y → Θ y' → t ∈ J → t' ∈ J →
    (G).dSq (shell y t) (shell y t') = (G).dSq (shell y' t) (shell y' t')
  analytic {S : Study (Tilt p (Cp p))} {V} {f} {t} :
    V ⊆ S.region → IsOpen V → S.WRegOn V f → (∀ z, BLine.pt z ∈ V → Θ (f z)) → t ∈ J →
    ∀ n, GenOn S V (fun z ↦ shell (f z) t n)
  hit {y d k h t} : Θ y → k ∈ b.ks → b.r.Hits b.ι k h y d → t ∈ J →
    t ≤ b.r.rate p * d → ∀ (τ : K →+* Cp p), τ.comp (GField.incl le) = b.ι →
    Tracks (G) (shell y t) b.S t (b.bar le m W τ k h)

end StairPlan
class StairAPI : Prop where
  stair {F : GField} {p : ℕ} [Fact p.Prime] (b : StairPlan F p) : b.Good →
    ∃ C : ℝ, ∀ {K : GField} (le : F ≤ K) {o : OrdFrame} (m : Axes o) (W : Width o),
      W.Pure p → C ≤ W.w → Nonempty (b.Stair le m W)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
