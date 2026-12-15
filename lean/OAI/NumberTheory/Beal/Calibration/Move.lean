module

public import OAI.NumberTheory.Beal.Spectral

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix NumberField Real
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration

/-- Positions for graph rows. The two extra rows of L are zero. -/
abbrev XCoord (m : ℕ) := Fin m ⊕ Fin 2
abbrev Coord (m : ℕ) := XCoord m ⊕ Fin 2
abbrev Letter (m : ℕ) := Coord m ⊕ Coord m

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

/-- An action on a single factor. -/
structure Act (K : Type) [Field K] (m : ℕ) where
  mat : Matrix (Letter m) (Letter m) (𝓞 K)
  h : Letter m → ℝ

namespace Act

/-- Z letters are shorter than X letters (w = −2 log D). -/
def logScale (w : ℝ) : Letter m → ℝ := Sum.elim (fun _ => 0) (fun _ => w)

/-- Certificate for GS lengths of the rows after column scaling. -/
structure Vol (a : Act K m) (w : ℝ) where
  len : (K →+* ℂ) → Letter m → ℝ
  lo : (K →+* ℂ) → Matrix (Letter m) (Letter m) ℂ
  rank : Letter m → ℕ
  diag : ∀ σ i, lo σ i i = 1
  tri : ∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ a.h i ≤ a.h j
  norm_sq : ∀ σ i,
    ∑ j, ‖(lo σ * a.mat.map (fun x => σ x)) i j‖^2 * exp (2 * logScale w j)
      ≤ exp (2 * len σ i)
  total : ∀ σ, ∑ i, len σ i = ∑ j : Letter m, logScale w j

def Vol.pred {a : Act K m} {w : ℝ} (v : a.Vol w) : ℝ :=
  ∑ i, a.h i * ∑ σ, v.len σ i

def idle : Act K m where
  mat := 1
  h _ := 0

def xOnly (M : Matrix (Coord m) (Coord m) (𝓞 K)) (h : Coord m → ℝ) : Act K m where
  mat := .fromBlocks M 0 0 1
  h := Sum.elim h (fun _ => 0)

end Act

open Spectral OAI.NumberTheory.Transcendence.Arith

variable (s : Input K)

/-- Cipher change of basis; last two rows are y. -/
def cipher : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 1

/-- As cipher, incorporating the flag basis. -/
def cipherFlag (v : FinPlace K) : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 ((s.flag v).mat.map fun z => (z : 𝓞 K))

/-- Depth increments at a uniform flag depth. -/
def pureH (U t : ℝ) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) (fun _ => t)

/-- Depth increments with flag variation. -/
def flagH (U t : ℝ) (v : FinPlace K) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) ![t + (s.flag v).w / 2, t - (s.flag v).w / 2]

def Act.pure (U t : ℝ) : Act K s.m :=
  .xOnly (cipher s) (pureH s U t)

def Act.mix (U t : ℝ) (v : FinPlace K) : Act K s.m where
  mat := .fromBlocks (cipherFlag s v) (cipherFlag s v) 0 1
  h := Sum.elim (flagH s U t v) (fun _ => 0)

end OAI.NumberTheory.Beal.Calibration
