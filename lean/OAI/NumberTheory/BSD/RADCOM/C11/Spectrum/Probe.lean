module

public import OAI.NumberTheory.BSD.RADCOM.C11.World.Probe

/-!
# Polar plane probes in a column direction

`fstProbe x`, `sndProbe x`, `bothProbe x` as `colProbe x z` at
the three directions z. Plane chart phase always `probePhase x`, real
coordinates `probeVec x z`.
-/

@[expose] public section

open scoped Quaternion Classical
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

def polarQ (x : ℍ) : UQuat :=
  if h : x = 0 then 1 else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

@[simp] lemma polarQ_zero : polarQ 0 = 1 := by simp [polarQ]
@[simp] lemma polarQ_one : polarQ 1 = 1 := by simp [polarQ]; rfl

@[simp] lemma norm_smul_polarQ (x : ℍ) : ‖x‖ • (polarQ x : ℍ) = x := by
  by_cases h : x = 0
  · simp [h]
  simp [polarQ, h, smul_smul]

def fstDir : Fin 2 → ℤ := ![1,0]
def sndDir : Fin 2 → ℤ := ![0,1]
def bothDir : Fin 2 → ℤ := ![1,1]

lemma bothDir_eq : bothDir = fstDir + sndDir := by
  funext i; fin_cases i <;> simp [bothDir, fstDir, sndDir]

@[simp] lemma fstDir_zero : fstDir 0 = 1 := rfl
@[simp] lemma fstDir_one : fstDir 1 = 0 := rfl
@[simp] lemma sndDir_zero : sndDir 0 = 0 := rfl
@[simp] lemma sndDir_one : sndDir 1 = 1 := rfl
@[simp] lemma bothDir_apply (i) : bothDir i = 1 := by fin_cases i <;> rfl

variable {I : Type}

def probePhase (x : QCol I) (i : I) : UQuat := polarQ (x i ())

def probeVec (x : QCol I) (z : Fin 2 → ℤ) (ij : I × Fin 2) : ℝ :=
  z ij.2 * ‖x ij.1 ()‖

def colProbe (x : QCol I) (z : Fin 2 → ℤ) : I → PProbe :=
  PProbe.arr (probePhase x) (probeVec x z)

abbrev fstProbe (x : QCol I) := colProbe x fstDir
abbrev sndProbe (x : QCol I) := colProbe x sndDir
abbrev bothProbe (x : QCol I) := colProbe x bothDir

@[simp]
lemma colProbe_qs (x : QCol I) (z) :
    PProbe.qs (colProbe x z) = probePhase x := rfl
@[simp]
lemma colProbe_xs (x : QCol I) (z) :
    PProbe.xs (colProbe x z) = probeVec x z := rfl

lemma probeVec_bothDir (x : QCol I) :
    probeVec x bothDir = probeVec x fstDir + probeVec x sndDir := by
  funext ij; simp [probeVec, bothDir_eq, add_mul]

lemma col_probeVec [Finite I] (x : QCol I) (z) (ij) :
    PProbe.col (probePhase x) (probeVec x z) ij () = (z ij.2 : ℝ) • x ij.1 () := by
  simp only [PProbe.col_apply, probeVec, probePhase, mul_smul, norm_smul_polarQ]

end OAI.NumberTheory.BSD.RADCOM.C11
