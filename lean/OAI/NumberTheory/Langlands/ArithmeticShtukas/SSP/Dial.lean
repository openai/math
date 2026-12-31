module

public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.BandDef
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.AbelEnd

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
# Sensor readings

P5 detection with *fixed finite lists* of sensors before pinning. Instead of
comparing all cuts (and tracking gap errors), compare the entire function
of band-integrated low readings. This lets us use the existing band deficit
theorem. We recover even the reading at 1/2 from right-hand bands.
-/

open scoped Ac

/-- Basic sensor panel; `E` will usually be an endomorphism algebra (or
family thereof). -/
structure Panel (Λ E : Type) where
  C : TriCat.{0}
  price : Price C
  y : C → ℂ
  W : C.ac
  J : Λ → C.ac
  u : ∀ i, Mor W (J i)
  play : E → Mor W W

/-- Coordinates: total mass, low readout integrated from 1/2. -/
abbrev Score := ℝ × (ℝ → ℂ)

def Score.Loud (x : Score) (a : ℝ) : Prop :=
  ∀ b ∈ Set.Ioc (1/2 : ℝ) (3/4), (b - 1/2) * a ≤ ‖x.2 b‖

def measure {C : TriCat.{0}} (P : Price C) (y : C → ℂ) (X : C) : Score :=
  (P.mass X, fun b => (b - 1/2) • y X - P.bandHigh y (1/2) b X)

namespace Panel

variable {Λ E : Type} (P : Panel Λ E)

def rekey {F} (f : F → E) : Panel Λ F :=
  { P with play := P.play ∘ f }

abbrev Capped (k : ℝ) : Prop :=
  P.price.Capped P.y k

structure Action [Ring E] where
  source : E →+* Mor P.W P.W
  target : ∀ i, E →+* Mor (P.J i) (P.J i)
  natural (x) (i) : source x ≫ₐ P.u i = P.u i ≫ₐ target i x
  plays (x) : source x = P.play x

variable [Finite Λ]

def column (x : Λ → E) : Mor P.W (bipro P.J) :=
  bipro.lift (fun i => P.play (x i) ≫ₐ P.u i)

def cone (x : Λ → E) : P.C :=
  P.C.coneObj (P.column x).untri

def low (x : Λ → E) : P.C :=
  P.price.lower (1/2) (P.cone x)

def read (x : Λ → E) : ℂ :=
  P.y (P.low x)

def score (x : Λ → E) : Score :=
  measure P.price P.y (P.cone x)

structure Active [Ring E] (k a : ℝ) : Prop where
  capped : P.Capped k
  action : Nonempty P.Action
  loud : ∃ x, (P.score x).Loud a

end Panel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
