module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero
public import OAI.NumberTheory.Langlands.MGL.Binary
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.MeasureTheory.Langlands.MatMeasure
public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier
public import OAI.NumberTheory.Langlands.MerRegular
public import OAI.NumberTheory.Langlands.HaarDefs

/-!
# Rankin integrals in pivot form

First rank m+d, second rank m.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands

open _root_.MeasureTheory Matrix Filter

section Algebra

variable {K : Type} [CommRing K] {m d : ℕ}

/-- The matrix [0,1;g,gA]. -/
def pivot (g : MGL m K) (A : Matrix (Fin m) (Fin d) K) : MGL (m+d) K :=
  (MGL.long _ K * MGL.block₂ m d rfl (MGL.long m K, MGL.long d K)) *
    MGL.embedUL (Nat.le_add_right m d) g * MGL.rad₂ m d rfl A

/-- Initial basis vector. -/
def fstVec (m : ℕ) (K : Type) [CommRing K] (i : Fin m) : K :=
  if i.val = 0 then 1 else 0

/-- Top part of the inverse first column. -/
def columnTest (g : MGL m K) (A : Matrix (Fin m) (Fin d) K) : Fin m → K :=
  if d = 0 then (g⁻¹).val *ᵥ fstVec m K else -(A *ᵥ fstVec d K)

end Algebra

abbrev rightHalf : Filter ℂ := comap Complex.re atTop
abbrev leftHalf : Filter ℂ := comap Complex.re atBot

/-- Regular value of a meromorphic family, given by an absolutely converging integral. -/
structure Value {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℂ → X → ℂ) (Z : Mer) (s : ℂ) : Prop where
  integrable : Integrable (f s) μ
  reg : Z ∈ Mer.Reg s
  eq : Z s = ∫ x, f s x ∂μ

open Classical in
/-- Meromorphic continuation of the integral, for appropriate input. -/
def cont {X : Type*} [MeasurableSpace X] (l : Filter ℂ)
    (μ : Measure X) (f : ℂ → X → ℂ) : Mer :=
  if h : ∃ Z, ∀ᶠ s in l, Value μ f Z s then h.choose else 0

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {m d : ℕ}

def primal (W : MGL (m+d) K → ℂ) (W' : MGL m K → ℂ)
    (Φ : (Fin m → K) → ℂ) (s : ℂ) (g : MGL m K) :=
  W (MGL.embedUL (Nat.le_add_right m d) g) * W' g *
    Φ (MGL.lastRow g) * MGL.nu (s - d/2) g

def dual (W : MGL (m+d) K → ℂ) (W' : MGL m K → ℂ)
    (Φhat : (Fin m → K) → ℂ) (s : ℂ) (p : MGL m K × Matrix (Fin m) (Fin d) K) :=
  W (pivot p.1 p.2) * W' p.1 *
    Φhat (columnTest p.1 p.2) * MGL.nu (s - 1 + d/2) p.1

variable [MeasurableSpace K] [BorelSpace K] (ψ : AddCharacter K)
  (μ : Measure (MGL m K)) (W : MGL (m+d) K → ℂ) (W' : MGL m K → ℂ)

/-- Meromorphic continuation of the primal integral, for appropriate input. -/
def primalZ (Φ : (Fin m → K) → ℂ) : Mer :=
  cont rightHalf μ (primal W W' Φ)

def dualMeasure (d : ℕ) : Measure (MGL m K × Matrix (Fin m) (Fin d) K) :=
  μ.prod (matMeasure _ _ ψ.haar)

/-- Meromorphic continuation of the dual integral, for appropriate input. -/
def dualZ (Φhat : (Fin m → K) → ℂ) : Mer :=
  cont leftHalf (dualMeasure ψ μ d) (dual W W' Φhat)

/-- `μ` is a choice of quotient Haar for N\GL. -/
structure IsMeasure (μ : Measure (MGL m K)) : Prop where
  sigmaFinite : SigmaFinite μ
  qhaar : ∃ (dn : Measure (MGL.unip m K)) (dg : Measure (MGL m K)),
    IsHaarMeasureForMapOrZero dn ∧ IsHaarMeasureForMapOrZero dg ∧
      IsQHaar (MGL.unip m K).subtype dn dg μ

end OAI.NumberTheory.Langlands.FiniteRS
