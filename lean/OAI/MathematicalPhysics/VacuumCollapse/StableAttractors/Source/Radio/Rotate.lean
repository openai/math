module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

-- internal

/-! # Planar rotations (notably of pulse amplitudes; [V] F2) -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Quarter turn. -/
def spinL : X 2 →L[ℝ] X 2 where
  toFun := turn
  map_add' x y := by
    funext i; fin_cases i <;> simp [turn, add_comm]
  map_smul' a x := by
    funext i; fin_cases i <;> simp [turn]
  cont := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply 1).neg
    · exact continuous_apply 0

/-- Rotation `rot` as linear map (via the quarter-turn generator). -/
def rotate (t : ℝ) : X 2 →L[ℝ] X 2 :=
  Real.cos t • ContinuousLinearMap.id ℝ (X 2) + Real.sin t • spinL

lemma rotate_eq (t : ℝ) (x : X 2) : rotate t x = rot t x := /-impl-/ by
  change Real.cos t • x + Real.sin t • turn x = _
  funext i; fin_cases i <;> simp [rot, turn, sub_eq_add_neg, add_comm]

lemma rotate_zero (x : X 2) : rotate 0 x = x := /-impl-/ by simp [rotate]

lemma rotate_add (s t : ℝ) (x : X 2) :
    rotate s (rotate t x) = rotate (s + t) x := /-impl-/ by
  simp_rw [rotate_eq]
  funext i; fin_cases i <;> simp [rot, Real.sin_add, Real.cos_add] <;> ring

lemma rotate_reg (t : ℝ) : CAt ⊤ rotate t := /-impl-/
  (contDiffAt_id.cos.smul contDiffAt_const).add (contDiffAt_id.sin.smul contDiffAt_const)

variable {G : Gauge} {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Axes P ι] {cap : ℋ (ι → ℝ)} {p : ℋ P} {M : Mask ι} {k : ℕ∞}

open Gauge

/-- For an angle drifting at unit cost, rotations have unit cost. -/
lemma sym_rotate {f : ℋ (P → ℝ)}
    (hf : G.Drift k f p cap 1 M) :
    G.Sym k (fun q => rotate (f q)) p cap 1 M := /-impl-/ by
  have hc := hf.phase.clm Complex.reCLM
  have hs := hf.phase.clm Complex.imCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at hc hs
  simpa only [one_mul] using!
    (hc.smul (Sym.fixed (ContinuousLinearMap.id ℝ (X 2)))).add (hs.smul (Sym.fixed spinL))

lemma dom_rotate (a : ℋ ℝ) : G.Dom (rotate a) 1 := /-impl-/
  (sym_rotate (p := (0 : ℋ ℝ)) (cap := 1) (M := ⊤) (k := ⊤) (Drift.const a)).val

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Radio
