module

public import OAI.NumberTheory.BSD.C11.A.Slate.Data
public import OAI.NumberTheory.BSD.C11.Mural.Defs
public import OAI.NumberTheory.BSD.C11.QReal
public import OAI.NumberTheory.BSD.C11.Tag
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open scoped Matrix Quaternion

abbrev wFilter : Ultrafilter ℕ := Filter.hyperfilter ℕ

lemma wFilter_le : (wFilter : Filter ℕ) ≤ Filter.atTop :=
  Nat.hyperfilter_le_atTop

/-- One stage: a script with Euler forms, a plane `m` in axis space
(actually just a two-column matrix), a filtration with colors, and a
chosen model `Y` of the associated graded. -/
structure Pick (C : Stage) [C.Tensor] [C.Full] (ℓ : Type) where
  X : C.Obj
  ι : Type
  [fax : Fintype ι]
  [dax : DecidableEq ι]
  S : Slate X ι
  m : Matrix ι (Fin 2) ℍ
  L : Type
  [oline : LinearOrder L]
  [fline : Fintype L]
  Y : C.Obj
  mural : Mural L X Y
  color : L → ℓ

attribute [instance] Pick.fax Pick.dax Pick.oline Pick.fline

namespace Pick

variable {C : Stage} [C.Tensor] [C.Full] {ℓ : Type} (P : Pick C ℓ)

abbrev net : Net P.L P.X.Cut := P.mural.net
abbrev D : QDegree P.ι P.X.Cut := P.S.toScript.base.base

def p (l : P.L) : ℝ := P.net.wt l

def mean (l : P.L) : QHerm P.ι :=
  (P.p l)⁻¹ • (P.D.d (P.net.hi l) - P.D.d (P.net.lo l))

/-- Real plane mean. We center only this part, not the full quaternion,
as this is the part calibrated by the coupling. -/
def g (l : P.L) : Herm (Fin 2) ℝ :=
  QHerm.re ((P.mean l).cong P.mᴴ)

/-- Shift to be **subtracted** on the piece at `l`. -/
def shift (l : P.L) : QHerm (Fin 2) :=
  QHerm.ofReal (P.g l)

def coord (i : Fin 2) : QCol P.ι := P.m * QCol.ofReal (Pi.single i 1)

/-- Calibration error on two coordinate probes. -/
def calib (β : ℝ) (i j : Fin 2) : ℝ :=
  P.S.e (.one ..) (QHerm.rankOne (P.coord i)) (QHerm.rankOne (P.coord j)) -
    ∑ l, P.p l * (P.g l i i * P.g l j j - β * P.g l i j ^ 2)

/-- Pullback to the plane before any grading. -/
def initial : Script P.X (Fin 2) := P.S.toScript.rebase P.m

lemma p_nonneg (l : P.L) : 0 ≤ P.p l :=
  P.net.wt_nonneg l

lemma sum_p : ∑ l, P.p l = P.X.vol := by
  simp [p, P.net.sum_wt_top]

end Pick

/-- Sequence of stages on the given categories; color key of integral
symmetric matrices. -/
structure RawW (C : ℕ → Stage) [∀ n, (C n).Tensor] [∀ n, (C n).Full] where
  ℓ : Type
  [fcolors : Fintype ℓ]
  [dcolors : DecidableEq ℓ]
  T : ℓ → Matrix (Fin 2) (Fin 2) ℤ
  symm (i : ℓ) : (T i).IsSymm
  injective : Function.Injective T
  P (n : ℕ) : Pick (C n) ℓ

attribute [instance] RawW.fcolors RawW.dcolors

namespace RawW

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full] (R : RawW C)

def TZ (i : R.ℓ) : Herm (Fin 2) ℤ :=
  ⟨R.T i, Matrix.isHermitian_iff_isSymm.mpr (R.symm i)⟩

def TR (i : R.ℓ) : Herm (Fin 2) ℝ :=
  (R.TZ i).cast ℝ

def tag (n : ℕ) (l : (R.P n).L) : Tag :=
  ((R.P n).g l, R.TR ((R.P n).color l))

@[simp] lemma TZ_mat (i : R.ℓ) : (R.TZ i).mat = R.T i := rfl

@[simp] lemma TR_apply (i : R.ℓ) (j k : Fin 2) : R.TR i j k = (R.T i j k : ℝ) := by
  change algebraMap ℤ ℝ (R.T i j k) = _
  simp

lemma TZ_injective : Function.Injective R.TZ :=
  fun _ _ h => R.injective (congrArg Herm.mat h)

lemma TR_injective : Function.Injective R.TR := by
  intro i j h
  apply R.injective
  ext k l
  apply (Int.cast_injective (α := ℝ))
  rw [← TR_apply, ← TR_apply, h]

lemma tag_g (n : ℕ) (l : (R.P n).L) : (R.tag n l).g = (R.P n).g l := rfl

lemma tag_T (n : ℕ) (l : (R.P n).L) : (R.tag n l).T = R.TR ((R.P n).color l) := rfl

end RawW
end OAI.NumberTheory.BSD.C11
