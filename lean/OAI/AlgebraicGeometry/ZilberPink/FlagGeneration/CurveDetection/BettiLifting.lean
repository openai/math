module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ArithmeticExtension
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PuncturedLine

/-!
# Topological lifting for Betti comparisons

For twisted-coefficient period comparisons.
Credit as CurveDetection notes and throughout.
Uses especially the release Curves.Paths, covering-space and Hall machinery.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Polynomial
open Groups (FI)
open GrowthBounds

/-- Constant-degree squarefree monic punctures. -/
structure Crisp {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {P : Plain E ι}
    (s : P.Strip) (e : ℕ) : Prop where
  monic : s.poly.Monic
  degree : s.poly.natDegree = e
  simple (p c) : (s.eval p).eval c = 0 → (derivative (s.eval p)).eval c ≠ 0

/-- Short for a marked fiber condition. -/
def SimplyConnectedFibers {T H : Hall} (f : Pass T H) : Prop :=
  ∀ b, SimplyConnectedSpace ({x | f.lift x = b} : Set T.Mark)

/-- Configuration of two distinct points of the punctured plane. -/
def TwoPointConfig (s : Set ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 ∉ s ∧ p.2 ∉ s ∧ p.1 ≠ p.2}

def configFst (s : Set ℂ) : C(TwoPointConfig s, (sᶜ : Set ℂ)) :=
  ⟨fun p => ⟨p.val.1,p.property.1⟩,continuous_subtype_val.fst.subtype_mk _⟩

/-- LegendreExistence API for puncture topology and arithmetic. -/
class CocycleExtension : Prop where
  wheels {s : Set ℂ} : s.Finite → LoopExact (configFst s)
  crisp {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {P : Plain E ι}
    {s : P.Strip} {e : ℕ} : Crisp s e →
      LoopExact s.base.pt ∧ ∀ f : Pass s.total.H P.H, f.toHom = s.base → SimplyConnectedFibers f
  carry {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {P : Plain E ι}
    {s : P.Strip} {d : ℕ} (hs : Crisp s (d+1))
    (f : Pass s.total.H P.H) (hf : f.toHom = s.base)
    (n : ℕ → FI) (V : ∀ m, ArithmeticSystem 2 s.total.H (n m)) :
    (∀ m, (V m).Integral ∧ (V m).BettiIntegral ∧ NoVerticalInvariants s.base (V m)) →
    (BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ (Fintype.card (n m)) t) →
    Tariff n V →
    ∃ (X : ∀ m, ArithmeticSystem 2 P.H (Fin d × n m))
      (L : ∀ m, ArithmeticSystem 2 s.total.H (n m ⊕ Fin d × n m)),
      (∀ m, Payload f (V m) (X m) (L m)) ∧
      Tariff (fun m => .of (Fin d × n m)) X ∧
      Tariff (fun m => .of (n m ⊕ Fin d × n m)) L
