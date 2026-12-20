module

public import OAI.NumberTheory.BSD.RADCOM.HMat.Real
public import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Mat
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Kinds

/-!
# Probe coordinates

Bridge between `Energy.Form` (a pair of finite real blocks, here)
and the real two-kind width matrices on selected global axes.

`ProbeCoords v` assigns distinct axes to the probe coordinates.
* `P.Fits k`: assigned axes have designated kinds.
* `P.lift`: embed block forms. `P.drop` inverse, taking real part.
* `P.col i`: embed real vectors in block i. `P.read i` inverse.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Energy

/-- One block for each kind of width. -/
abbrev kindBlocks : Blocks where
  idx := Bool
  κ _ := 1
  pos _ := one_pos
  le _ := le_rfl

abbrev launchDims (R : ℕ) : Dims kindBlocks where
  dim _ := Fin R ⊕ Fin R

/-- An injection of probe coordinates into the global axes. -/
structure ProbeCoords (v : Dims kindBlocks) where
  axis : (i : kindBlocks) → v i → ℕ
  inj : Function.Injective (fun a : Σ i, v i => axis a.1 a.2)

namespace ProbeCoords

variable {v : Dims kindBlocks} (P : ProbeCoords v)

/-- The axes have their designated kinds. -/
def Fits (k : Kinds) : Prop := ∀ i j, k (P.axis i j) = i

/-- Assigned axes. -/
def axes : Finset ℕ :=
  Finset.univ.image fun a : Σ i, v i => P.axis a.1 a.2

/-- Projection onto block i. -/
def proj (i : kindBlocks) : QMat (v i) ℕ :=
  QMat.select (P.axis i)

/-- Embed a pair of blocks as a global-axis matrix. -/
def lift : Form v →L[ℝ] HMat ℕ :=
  ∑ i, (HMat.pullL (P.proj i)).comp
        (SymMat.toHMat.comp (Form.proj v i).toContinuousLinearMap)

/-- Read the real parts of the corresponding blocks. -/
def drop : HMat ℕ →L[ℝ] Form v :=
  (Form.blocksEquiv v).symm.toLinearMap.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      HMat.real.comp (HMat.pushL (P.proj i)))

/-- Embed a vector of block i as global column. -/
def col (i : kindBlocks) : (v i → ℝ) →L[ℝ] QCol ℕ :=
  (P.proj i).adj.vec.toContinuousLinearMap

/-- Read the real parts at the assigned coordinates of block i. -/
def read (i : kindBlocks) : QCol ℕ →L[ℝ] (v i → ℝ) :=
  let re : Quaternion ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.re
      map_add' := by simp
      map_smul' := by simp }
  ContinuousLinearMap.pi fun j =>
    re.toContinuousLinearMap.comp (QMat.entryL (P.axis i j) ())

theorem lift_eq (X : Form v) :
    P.lift X = ∑ i, (SymMat.toHMat (X i)).pull (P.proj i) := by
  rw [lift, sum_apply]; rfl

theorem drop_eq (A : HMat ℕ) (i) :
    P.drop A i = HMat.real (A.push (P.proj i)) := rfl

theorem col_eq (i) (x) :
    P.col i x = (P.proj i).adj * QMat.realCol x := rfl

theorem read_eq (i) (x) (j) :
    P.read i x j = (x (P.axis i j) ()).re := rfl

end ProbeCoords
end OAI.NumberTheory.BSD.RADCOM.C05
