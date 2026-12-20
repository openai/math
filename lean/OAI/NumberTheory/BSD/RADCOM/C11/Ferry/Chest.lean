module
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Port
public import OAI.NumberTheory.BSD.RADCOM.C12.FrameSet
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GenInv
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Borel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

open C12 CategoryTheory
open scoped Quaternion
variable {C : Sheet} [C.Linear KB] [C.Tensor] [C.Length] [C.Ranked]

structure Chest (S T : Shell C) (a : ℕ) (I : Type) [Fintype I] where
  X : AG.Space KB
  marks : I → (X ⟶ Curve.aux.X KB)
  P : AG.Space KB
  left : P ⟶ X
  right : P ⟶ X
  W : C.Ob
  one : Port S W X
  two : Port T (W * W) P
  j : one.op.Joins one.op two.op left right (W*W).id
  frames : FrameSet a I
  Y : Label W.End frames.Val
  R : Label (W * W).End (Rot a)

namespace Chest

variable {a : ℕ} {I : Type} [Fintype I] {S T : Shell C} (b : Chest S T a I)

def mark (x : I → ℤ) : b.X ⟶ Curve.aux.X KB :=
  ∑ i, x i • b.marks i

def unaryLine (x : I → ℤ) : AG.Line b.X :=
  (Curve.aux.theta KB).pull (b.mark x)

def pairLine (x y : I → ℤ) : AG.Line b.P :=
  (Curve.aux.theta KB).pull ((b.left ≫ b.mark x) + (b.right ≫ b.mark y))

def coarse : Label (b.W * b.W).End b.frames.PairVal :=
  (b.Y.tensor b.Y).pair b.R

def high (x : I → ℤ) (t : ℝ) : Set b.frames.Val :=
  {y | t < ‖y.val.vec (fun i => x i)‖ ^ 2}

variable [C.Ab] [C.Rectangle]

structure Valid (c : ℍ → Chart S ℝ) (d : ℍ → ℍ → Chart T ℝ) (B : S.Box S T) : Prop where
  blank {F U} : (c 0).Reg F U → (c 0).deg F U = 0
  boxed (z w) : (c z).Boxed (c w) (d z w) B
  pos : 0 < b.W.rk
  one (z) : b.one.Valid (c z)
  two (z w) : b.two.Valid (d z w)
  box (z w) : (d z w).Isom (B.box b.one.base b.one.base) b.two.base (b.W*b.W).id
  gen : GenInv (Set.range b.j.left.φ ∪ Set.range b.j.right.φ)
  cocycle : b.R.IsCocycle
  comm : (b.Y.tensor b.Y).Commutes b.R
  unary_acts (z H) : b.one.Acts (c z) (b.Y.proj H)
  pair_acts (z w H) : b.two.Acts (d z w) (b.coarse.proj H)
  opt (x t) :
    ((c 1).D (b.one.ev (b.unaryLine x))).Opt t (b.Y.cut (b.high x t))
  bound (z w : ℍ) (x y : I → ℤ) (H : Set b.frames.PairVal)
      (hH : MeasurableSet H) (bnd : ℝ)
      (h : ∀ p ∈ H, ‖b.frames.pairRead z w p (fun i => x i)
          (fun i => y i)‖ ^ 2 ≤ bnd) :
    (d z w).deg (b.two.ev (b.pairLine x y)) (b.coarse.cut H) ≤
      len (b.coarse.cut H) * bnd

end Chest
end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
