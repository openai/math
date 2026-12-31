module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.HbDesign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Basic.Complex.Basic

/-!
# Gate patterns

Kinematic part of Cc4: data and rank conditions on phase normals,
chosen in Minkowski and to be used via frames at gates. Kept here
apart from the algebraic part (quartic calculation) so that
kinematics can be used in design/setup independently.

The signs throughout are `Hb.sign`, ++--. Phase normals in the
pattern are unsigned (positive-phase convention). We also specify
the frames for testing transverse-traceless components; the screen
orientation is momentum first (not ray first).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix

/-- A pair of spatial vectors giving an oriented orthonormal screen
in Minkowski for covector `ξ`. These are the fields of
`Spin.Pos (eta 4) (sp ξ) e`. -/
structure MinkScreen (ξ : V 4) (e : Fin 2 → V 4) : Prop where
  time (i) : e i 0 = 0
  ker (i) : sp ξ ⬝ᵥ sp (e i) = 0
  gram (i j) : bil (eta 4) (e i) (e j) = if i = j then 1 else 0
  pos : 0 < (Matrix.of ![sp ξ, sp (e 0), sp (e 1)]).det

theorem MinkScreen.dot {ξ : V 4} {e : Fin 2 → V 4} (h : MinkScreen ξ e) (i : Fin 2) :
    ξ ⬝ᵥ e i = 0 := by
  rw [dotProduct, Fin.sum_univ_succ, h.time, mul_zero, zero_add]
  exact h.ker i

/-- Screen at `Hb.red`, `(e₁,-e₂)`. -/
def redScreen : Fin 2 → V 4 := ![Pi.single 1 1, -Pi.single 2 1]

/-- `some i` indexes an input arm and `none` indexes the output
(in write mode: red). The output normal is specified at the scale
suited to the symbol calculation; one can further rescale it (e.g.,
at a transfer). -/
structure Pattern where
  phase : Option (Fin 4) → V 4
  scr : Option (Fin 4) → Fin 2 → V 4
  deriving Inhabited

/-- Kinematic requirements, in particular those from `Hb.Design`. -/
structure Pattern.Good (P : Pattern) (write : Bool) : Prop where
  null (i) : Hb.PastNull (P.phase i)
  sep (i j) : i ≠ j → bil (eta 4) (P.phase i) (P.phase j) < 0
  scr (i) : MinkScreen (P.phase i) (P.scr i)
  wr : write = true → P.phase none = Hb.red ∧ P.scr none = redScreen ∧
    Hb.WriteData (fun i => P.phase (some i))
  balance : write = false → ∑ i, Hb.sign i • P.phase (some i) = P.phase none
  indep : write = false → LinearIndependent ℝ (fun i => P.phase (some i))
  phase_rat (i j) : ∃ q : ℚ, P.phase i j = (q : ℝ)
  scr_rat (i a j) : ∃ q : ℚ, P.scr i a j = (q : ℝ)

/-- Bank of patterns. Index `none` is for logic and `some j` is for
writing to real TT axis `j`. -/
abbrev Bank := Option (Fin 2) → Pattern

def Bank.Good (B : Bank) : Prop := ∀ j, (B j).Good j.isSome

/-! ## Helicity convention

The two real TT coordinates are ordered
`((h₀₀-h₁₁)/2, h₀₁)` in screen basis. On extending scalars
to ℂ we can use circular coordinates instead via `helMatrix`.
Positive coordinate first: pure positive polarization means
`(z, I*z)` in real-axes convention and `(z, 0)` in circular.
-/

def helMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1/2, -Complex.I/2; 1/2, Complex.I/2]

def unhelMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; Complex.I, -Complex.I]

theorem hel_mulVec (x : Fin 2 → ℂ) :
    helMatrix *ᵥ x = ![(x 0 - Complex.I * x 1) / 2, (x 0 + Complex.I * x 1) / 2] := by
  funext i
  fin_cases i <;> simp [helMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem unhel_mulVec (x : Fin 2 → ℂ) :
    unhelMatrix *ᵥ x = ![x 0 + x 1, Complex.I * (x 0 - x 1)] := by
  funext i
  fin_cases i <;> simp [unhelMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem hel_mul_unhel : helMatrix * unhelMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, helMatrix, unhelMatrix,
      div_mul_eq_mul_div, Complex.I_mul_I]

theorem unhel_mul_hel : unhelMatrix * helMatrix = 1 :=
  mul_eq_one_comm.mp hel_mul_unhel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc
