module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PairMap
public import OAI.NumberTheory.Langlands.BlochKato.Price.Thermal
public import OAI.NumberTheory.Langlands.EquivDefs

/-!
# Two-position profiles — statements

Theorem price:thm:pairs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price
open scoped Ac

namespace TwoPositions

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
    {i j : I} {w : ℝ}

/-- tp l.~1918, equality of profile notions. -/
def Classification : Prop :=
  ∀ {k I : Type} [NormedField k] [IsUltrametricDist k] [DecidableEq I]
    {i j : I} (_ : i ≠ j) {w : ℝ} (_ : 0 < w) (p : Profile k I),
    (∃ R : Room k ({i, j} : Set I), R.width {i, j} = w ∧ R.profile = p) ↔
    (∃ (C : Venue (o k)) (r : Rank C), r.Pays w ∧ r.profile i j w = p)

/-- Transposing (same tests, but reading rows where previously columns,
and vice versa). -/
def Reversal : Prop :=
  ∀ {k I : Type} [NormedField k] [IsUltrametricDist k]
    {i j : I} (_ : i ≠ j) {w : ℝ} (_ : 0 < w)
    {C : Venue (o k)} (r : Rank C), r.Pays w →
    r.op.Pays (C := C.op) w ∧
    r.op.profile (C := C.op) j i w = r.profile i j w

/-- For any nonempty (small) index set and family of thermal categories
over k at width w:

1. Any common extension implies some phase dominates the profiles.
2. For any such phase, there is a common extension, even with
this phase as profile and with faithful functors.
-/
def CommonExtensions : Prop :=
  ∀ {k I : Type} [NormedField k] [IsUltrametricDist k]
    {i j : I} (_ : i ≠ j) {w : ℝ} (_ : 0 < w)
    (L : Type) [Nonempty L] (C : L → Venue (o k)) (r : ∀ l, Rank (C l))
    (_ : ∀ l, (r l).Pays w),
    ((∃ (D : Venue (o k)) (d : Rank D), d.Pays w ∧
        ∀ l, ∃ F : TFun (C l) D, VLinear F ∧ (r l).Keeps d F) →
      ∃ p : Profile k I, p.Phase {i, j} ∧ ∀ l, (r l).profile i j w ≤ p)
    ∧
    (∀ p : Profile k I, p.Phase {i, j} → (∀ l, (r l).profile i j w ≤ p) →
      ∃ (D : Venue (o k)) (d : Rank D), d.Pays w ∧ d.profile i j w = p ∧
        ∀ l, ∃ F : TFun (C l) D, VLinear F ∧ (r l).Keeps d F ∧ F.Faithful)

/-! ## Specification of thermal profiles -/

abbrev input (i j : I) : ({i, j} : Set I) := ⟨i, by simp⟩

abbrev output (i j : I) : ({i, j} : Set I) := ⟨j, by simp⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Specification of tp's room R_C by localization. -/
structure ThermalRoom {C : Venue (o k)} (r : Rank C) (i j : I) (w : ℝ) where
  R : Room k ({i, j} : Set I)
  A : TFun C (R.toPre.venue (output i j))
  B : TFun C.ac.op (R.toPre.venue (input i j))
  linear : VLinear A
  linearB : VLinear (C := C.op) B
  equiv : A.IsEquiv
  equivB : B.IsEquiv
  m : PairMap R.toPre (input i j) (output i j) B A
  price : ∀ ⦃X Y⦄ (f : Mor X Y), R.h (m.val f) = (r.val f : ℝ) ^ w
  clears (X Y : C) (z : R.V) :
    R.toPre.gate (input i j) (output i j) (spot (B X.op)) (spot (A Y)) z = z →
    ∃ (a : o k) (_ : (a : k) ≠ 0) (f : Mor X Y), m.val f = (a : k) • z
  separates {X Y} (f g : Mor X Y) :
    m.val f = m.val g → ∃ a : o k, (a : k) ≠ 0 ∧ C.scale a f = C.scale a g

def ThermalRoom.TrialFormula {C : Venue (o k)} {r : Rank C} (H : ThermalRoom r i j w) :
    Prop :=
  ∀ (t : Test k I) (_ : t.On {i, j}) (b : Trial C i j t),
    let z := fun a => H.m.val (b.f a)
    (r.val (b.block t.P b.scale.2.1) : ℝ) ^ w =
      ‖b.d‖ * H.R.h (H.R.toPre.eval t.P z) ∧
    (r.val (b.block t.Q b.scale.2.2) : ℝ) ^ w =
      ‖b.d‖ * H.R.h (H.R.toPre.eval t.Q z)

/-- Least nonnegative comparison constant, including zero blocks. -/
def Optimal {C : Venue (o k)} (r : Rank C) (i j : I) (w : ℝ) : Prop :=
  ∀ (t : Test k I), t.On {i, j} →
  IsLeast
    {c : ℝ | 0 ≤ c ∧ ∀ b : Trial C i j t,
      (r.val (b.block t.P b.scale.2.1) : ℝ) ^ w ≤
      c * ((r.val (b.block t.Q b.scale.2.2) : ℝ) ^ w)}
    (r.profile i j w t)

def Realization : Prop :=
  ∀ {k I : Type} [NormedField k] [IsUltrametricDist k] [DecidableEq I]
    {i j : I} (_ : i ≠ j) {w : ℝ} (_ : 0 < w)
    {C : Venue (o k)} (r : Rank C) (_ : r.Pays w),
      Optimal r i j w ∧
      Nonempty (ThermalRoom r i j w) ∧
      ∀ H : ThermalRoom r i j w,
        H.R.width {i, j} = w ∧
        H.R.profile = r.profile i j w ∧
        H.TrialFormula

end TwoPositions
end OAI.NumberTheory.Langlands.BlochKato.Price
