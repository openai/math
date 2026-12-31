module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Realizes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Rational

/-!
# Spec: enough to exhibit generators

`Images` is the geometric part of cyc:tensor over ℚ; preservation
of tensor is automatic by the `Realizes` API. `Seeds` is enough
for it by generation and closure properties.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG LatticeModifications Step
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B C A' B' : Word n E}

variable [BM (Space k)] [Biv (Space k)] [CorrMatrix p k n E]

variable (p k) in
def InImage (f : Mat A B ℚ) : Prop := ∃ α : Corr p k A B, Realizes α f

variable (p k n E)

def SwapSeed [NeZero n] : Prop :=
  ∀ (σ τ : E) (d e : Bool), InImage p k (swap [thin n σ d] [thin n τ e])

def CupSeed [NeZero n] : Prop :=
  ∀ σ : E, InImage p k (cup [thin n σ true])

def RefineSeed [NeZero n] : Prop :=
  ∀ s : Step n E, InImage p k (refineStep s)

structure Seeds [NeZero n] : Prop where
  swap : SwapSeed p k n E
  cup : CupSeed p k n E
  refine : RefineSeed p k n E

def Images : Prop :=
  ∀ {A B : Word n E} {f : Mat A B ℚ}, Intertwines (qmap ℂ f) → InImage p k f


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
