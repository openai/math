module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochBasic

/-!
# Timeline parameters

Shared choices in the hierarchy. The stage indices leave room to insert
more choices as needed.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

open Epoch

abbrev preM_stage := 1000000
abbrev alpha_stage := 2000000
abbrev J_stage := 30000000
abbrev challenge_stage := 40000000
abbrev a_stage := 50000000

variable [Epoch]

/-- Regularity constant M of B1.2. -/
def preM := num preM_stage

/-- 1/α is half-integral as in B1.2. -/
def α := (big alpha_stage + 1 / 2)⁻¹

/-- The slow cap ε₀. -/
def eps0 := tiny 3000000
def χ := tiny 4000000
def m := tiny 5000000
def p := tiny 6000000
def dp := tiny 7000000
def db := tiny 8000000
def q := tiny 9000000
def r' := tiny 10000000
def t := tiny 11000000
def e := tiny 12000000
def r := tiny 13000000
def j := tiny 14000000
def l := tiny 15000000
def z := tiny 16000000
def β := tiny 17000000
def ε := tiny 18000000

def d0 := 10000 * num 5000000
def W := 100 * num 6000000

def J := num J_stage

def challenge : ℝ := (raw challenge_stage).2.1

/-- Requested rate tolerance; always positive. -/
def tol : ℝ :=
  let u := (raw challenge_stage).2.2
  if 0 < u then u else 1

theorem tol_pos : 0 < tol := by
  dsimp only [tol]
  split <;> first | assumption | exact zero_lt_one

def a := tiny a_stage

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
