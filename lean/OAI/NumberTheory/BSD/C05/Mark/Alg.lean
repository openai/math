module

public import OAI.NumberTheory.BSD.Base
public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Marker section algebras

Lightweight interface to divided-level sections on powers of *one*
marker elliptic curve, at **rational symmetric** widths only.

Used by C05 to construct the marker action. The intended example
has `Val` an algebra of all functions on a point set rich enough
to test sections (including whether they have a common zero). Thus
"no base point" here is coprimality *in `Val`*; the Bezout coefficients
are not required to be sections.

See AG/Marks/ for geometric background and implementation of the
section operations. The interface only captures basic algebraic
compatibilities and necessity of semidefiniteness; additional
properties needed must be proved for the intended example.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

/-- Rational symmetric PSD matrix of rank exactly one,
exhibited by a rational column. -/
def Herm.RankOne {ι : Type} (W : Herm ι ℚ) : Prop :=
  ∃ (t : ℚ) (v : ι → ℚ), 0 < t ∧ v ≠ 0 ∧ W = t • Herm.outer v

/-- Algebras of marker sections with change of variables. -/
structure MarkAlg where
  Val : Type
  [ring : CommRing Val]
  [algebra : Algebra Kalg Val]
  sect {ι : Type} [Finite ι] : Herm ι ℚ → Submodule Kalg Val
  one_mem (ι : Type) [Finite ι] : 1 ∈ sect (0 : Herm ι ℚ)
  mul_mem {ι : Type} [Finite ι] {W W' : Herm ι ℚ} {s t : Val} :
    s ∈ sect W → t ∈ sect W' → s * t ∈ sect (W + W')
  wt_nonneg {ι : Type} [Finite ι] {W : Herm ι ℚ} {s : Val} :
    s ∈ sect W → s ≠ 0 → 0 ≤ W
  /-- Pull back sections by the substitution corresponding to
  mapping marker *columns* by the given matrix (so the substitution
  on points uses its transpose). -/
  pull {ι κ : Type} [Finite ι] [Finite κ] : Matrix κ ι ℚ → Val →ₐ[Kalg] Val
  pull_mem {ι κ : Type} [Finite ι] [Finite κ] (m : Matrix κ ι ℚ)
      {W : Herm ι ℚ} {s : Val} : s ∈ sect W → pull m s ∈ sect (W.push m)
  pull_mul {ι κ σ : Type} [Finite ι] [Fintype κ] [Finite σ]
      (n : Matrix σ κ ℚ) (m : Matrix κ ι ℚ) (s : Val) :
    pull (n * m) s = pull n (pull m s)
  pull_one {ι : Type} [Finite ι] [DecidableEq ι] {W : Herm ι ℚ} {s : Val} :
    s ∈ sect W → pull (1 : Matrix ι ι ℚ) s = s

namespace MarkAlg

attribute [instance] ring algebra

/-- A homogeneous marker section, i.e. label for the marker action. -/
@[ext]
structure Lbl (M : MarkAlg) (ι : Type) [Finite ι] where
  wt : Herm ι ℚ
  val : M.Val
  mem : val ∈ M.sect wt

variable {M : MarkAlg} {ι κ : Type} [Finite ι] [Finite κ]

instance : One (M.Lbl ι) := ⟨⟨_, _, M.one_mem ι⟩⟩

instance : Mul (M.Lbl ι) :=
  ⟨fun a b => ⟨_, _, M.mul_mem a.mem b.mem⟩⟩

instance : SMul Kalg (M.Lbl ι) :=
  ⟨fun c a => ⟨_, _, (M.sect a.wt).smul_mem c a.mem⟩⟩

instance : Neg (M.Lbl ι) :=
  ⟨fun a => ⟨_, _, (M.sect a.wt).neg_mem a.mem⟩⟩

/-- Sum of two labels at equal weight. -/
def Lbl.add (a b : M.Lbl ι) (hw : a.wt = b.wt) : M.Lbl ι :=
  ⟨_, _, (M.sect a.wt).add_mem a.mem (hw ▸ b.mem : b.val ∈ M.sect a.wt)⟩

/-- Zero label at the given weight. -/
def zero (M : MarkAlg) (W : Herm ι ℚ) : M.Lbl ι :=
  ⟨_, _, (M.sect W).zero_mem⟩

/-- Scalar as a label of weight zero. -/
def scalar (M : MarkAlg) (ι : Type) [Finite ι] (r : Kalg) : M.Lbl ι :=
  r • 1

namespace Lbl

/-- Addition relation on labels. -/
def AddRel (a b c : M.Lbl ι) : Prop :=
  a.wt = b.wt ∧ a.wt = c.wt ∧ a.val + b.val = c.val

/-- Pullback on labels. -/
def pull (a : M.Lbl ι) (m : Matrix κ ι ℚ) : M.Lbl κ :=
  ⟨_, _, M.pull_mem m a.mem⟩

/-- Base-point-free pair. -/
def Pair (a b : M.Lbl ι) : Prop :=
  a.wt = b.wt ∧ IsCoprime a.val b.val

/-- Base-point-free pencil tested in the marker action. -/
def Pencil (a b : M.Lbl ι) : Prop :=
  a.Pair b ∧ a.wt.RankOne

variable (a b : M.Lbl ι) (r : Kalg) (hw : a.wt = b.wt)
  (m : Matrix κ ι ℚ) (W : Herm ι ℚ)

@[simp] theorem wt_one : (1 : M.Lbl ι).wt = 0 := rfl
@[simp] theorem wt_mul : (a * b).wt = a.wt + b.wt := rfl
@[simp] theorem wt_smul : (r • a).wt = a.wt := rfl
@[simp] theorem wt_neg : (-a).wt = a.wt := rfl
@[simp] theorem wt_add : (a.add b hw).wt = a.wt := rfl
@[simp] theorem wt_zero : (M.zero W).wt = W := rfl
@[simp] theorem wt_pull : (a.pull m).wt = a.wt.push m := rfl

@[simp] theorem val_one : (1 : M.Lbl ι).val = 1 := rfl
@[simp] theorem val_mul : (a * b).val = a.val * b.val := rfl
@[simp] theorem val_smul : (r • a).val = r • a.val := rfl
@[simp] theorem val_neg : (-a).val = -a.val := rfl
@[simp] theorem val_add : (a.add b hw).val = a.val + b.val := rfl
@[simp] theorem val_zero : (M.zero W).val = 0 := rfl
@[simp] theorem val_pull : (a.pull m).val = M.pull m a.val := rfl

@[simp] theorem wt_scalar : (M.scalar ι r).wt = 0 := rfl
@[simp] theorem val_scalar : (M.scalar ι r).val = algebraMap _ _ r :=
  Algebra.algebraMap_eq_smul_one r |>.symm

instance : CommMonoid (M.Lbl ι) where
  mul_assoc x y z := Lbl.ext (add_assoc ..) (mul_assoc ..)
  one_mul x := Lbl.ext (zero_add ..) (one_mul ..)
  mul_one x := Lbl.ext (add_zero ..) (mul_one ..)
  mul_comm x y := Lbl.ext (add_comm ..) (mul_comm ..)

instance : Inhabited (M.Lbl ι) := ⟨1⟩

end Lbl
end MarkAlg
end OAI.NumberTheory.BSD
