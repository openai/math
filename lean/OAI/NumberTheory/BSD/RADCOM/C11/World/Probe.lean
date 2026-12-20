module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.ST.QGroup
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Unary

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Energy
open scoped Quaternion

section Quat

variable {I σ : Type}

def combine [Finite I] [Finite σ] (x : I → QCol σ) : QCol (I × σ) :=
  QMat.ofMatrix (Matrix.of fun ij k => x ij.1 ij.2 k)

def separate [Finite σ] (x : QCol (I × σ)) (i : I) : QCol σ :=
  QMat.ofMatrix (Matrix.of fun j k => x (i, j) k)

@[simp] theorem combine_apply [Finite I] [Finite σ] (x : I → QCol σ)
    (ij : I × σ) (k : Unit) : combine x ij k = x ij.1 ij.2 k := rfl

@[simp] theorem separate_apply [Finite σ] (x : QCol (I × σ)) (i : I) (j : σ) (k : Unit) :
    separate x i j k = x (i, j) k := rfl

@[simp] theorem combine_separate [Finite I] [Finite σ] (x : QCol (I × σ)) :
    combine (separate x) = x := rfl

@[simp] theorem separate_combine [Finite I] [Finite σ] (x : I → QCol σ) :
    separate (combine x) = x := rfl

end Quat

@[ext] structure PProbe where
  q : UQuat
  x : Fin 2 → ℝ

namespace PProbe

instance : Zero PProbe := ⟨⟨1, 0⟩⟩

@[simp] theorem zero_q : (0 : PProbe).q = 1 := rfl

@[simp] theorem zero_x : (0 : PProbe).x = 0 := rfl

variable {I : Type}

def arr (q : I → UQuat) (x : I × Fin 2 → ℝ) : I → PProbe :=
  fun i => ⟨q i, fun j => x (i,j)⟩

def qs (p : I → PProbe) : I → UQuat := fun i => (p i).q

def xs (p : I → PProbe) : I × Fin 2 → ℝ := fun ij => (p ij.1).x ij.2

@[simp] theorem qs_arr (q : I → UQuat) (x : I × Fin 2 → ℝ) : qs (arr q x) = q := rfl

@[simp] theorem xs_arr (q : I → UQuat) (x : I × Fin 2 → ℝ) : xs (arr q x) = x := rfl

@[simp] theorem arr_qs_xs (p : I → PProbe) : arr (qs p) (xs p) = p := rfl

def col [Finite I] (q : I → UQuat) (x : I × Fin 2 → ℝ) : QCol (I × Fin 2) :=
  QMat.ofMatrix (Matrix.of fun ij _ => x ij • (q ij.1 : ℍ))

@[simp] theorem col_apply [Finite I] (q : I → UQuat) (x : I × Fin 2 → ℝ)
    (ij : I × Fin 2) (k : Unit) :
    col q x ij k = x ij • (q ij.1 : ℍ) := rfl

end PProbe

variable {C : Sheet} [C.Tensor]

structure Quat (W : C.Ob) (σ : Type) where
  chart (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Chart (W.word I).columnShell (HMat (I × σ))

structure Plane (β : Beta) (W : C.Ob) where
  chart (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Chart (W.word I).columnShell ((I → UQuat) → β.Form (I × Fin 2))

variable {β : Beta} {W : C.Ob}
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

namespace Quat
variable {σ : Type} (w : Quat W σ)

def probe (x : QCol (I × σ)) : Chart (W.word I).columnShell ℝ :=
  (w.chart I).map fun g => g.quad x

def words [Finite σ] : Words W (QCol σ) where
  chart x := w.probe (combine x)

def letter [Finite σ] : Chart W.columnShell (HMat σ) :=
  (w.chart Unit).unword.map fun g => g.select (Prod.mk ())

end Quat

namespace Plane

variable (w : Plane β W)

def phase (q : I → UQuat) :
    Chart (W.word I).columnShell (β.Form (I × Fin 2)) :=
  (w.chart I).map fun g => g q

def test (q : I → UQuat) (X : β.Form (I × Fin 2)) :
    Chart (W.word I).columnShell ℝ :=
  (w.phase q).map X.dot

def probe (q : I → UQuat) (x : I × Fin 2 → ℝ) :
    Chart (W.word I).columnShell ℝ :=
  (w.phase q).map fun g => g.quad x

def words : Words W PProbe where
  chart p := w.probe (PProbe.qs p) (PProbe.xs p)

/-- Compatibility of a single degree across phases (at one cut). -/
def Coherent {I : Type} [Fintype I] [DecidableEq I]
    (g : (I → UQuat) → β.Form (I × Fin 2)) : Prop :=
  ∃ H : HMat (I × Fin 2), ∀ q x, (g q).quad x = H.quad (PProbe.col q x)

def Compatible : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : (W.word I).Col} {X : C.Cut}, (w.chart I).Reg A X →
      Coherent ((w.chart I).deg A X)

def letterSubst (β : Beta) : β.Subst (Unit × Fin 2) (Fin 2) :=
  Subst.ofLinear β <|
    { toFun := fun x ij => x ij.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem letterSubst_act (x : Fin 2 → ℝ) :
    (letterSubst β).act x = fun ij => x ij.2 := by
  unfold letterSubst
  rw [Subst.act_ofLinear]
  rfl

/-- Letter chart at phase one. (The other phases are redundant by compatibility.) -/
def letter : Chart W.columnShell (β.Form (Fin 2)) :=
  (w.phase (I := Unit) 1).unword.map (letterSubst β).pull

end Plane
end OAI.NumberTheory.BSD.RADCOM.C11
