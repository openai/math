module

public import OAI.NumberTheory.BSD.RADCOM.C12.FrameSet
public import OAI.NumberTheory.BSD.RADCOM.C12.Line.Action
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Borel

/-!
# Calibration base: C11 input

* `CalBase`: unary and pair realizations for each setting, labels of
  coarse frames and relative rotations.
* `Good`: action hypotheses and upper degree bound for paired marks
  on each coarse event.
* `Linear`: separate to isolate linearity assumptions.
* `Prefix`: previous recovery implication for HN calls, with a predicate
  on cuts. To use on outer cuts.

`Z` will be the type of translation sequences; here just an index type with
specified quaternion values `s`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C12
open scoped Quaternion
open CategoryTheory Sheet OAI.NumberTheory.HeckeWeil.AR

structure CalBase (J : Coh) (a : ℕ) (I : Type) [Fintype I] (Z : Type*) where
  /-- The unary space. -/
  X : AG.Space KB
  marks : I → (X ⟶ Curve.aux.X KB)
  /-- The paired space. -/
  P : AG.Space KB
  left : P ⟶ X
  right : P ⟶ X
  /-- Unary realization. -/
  F : Setting Z → J.LineAction X
  /-- Pair realization. -/
  G : Setting Z → Setting Z → J.LineAction P
  /-- Comparison isomorphism on split lines. -/
  γ : Setting Z → Setting Z → AG.Line X → AG.Line X → J.C.Arr
  B : J.G.Ob
  N : J.C.Ob
  S : FrameSet a I
  Y : Label B.End S.Val
  R : Label (B * B).End (Rot a)

namespace CalBase

variable {J : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
variable (c : CalBase J a I Z)

def mark (x : I → ℤ) : c.X ⟶ Curve.aux.X KB :=
  ∑ i, x i • c.marks i

def unaryLine (x : I → ℤ) : AG.Line c.X :=
  (Curve.aux.theta KB).pull (c.mark x)

def pairLine (x y : I → ℤ) : AG.Line c.P :=
  (Curve.aux.theta KB).pull ((c.left ≫ c.mark x) + (c.right ≫ c.mark y))

def coarse : Label (c.B * c.B).End c.S.PairVal :=
  (c.Y.tensor c.Y).pair c.R

structure Good (s : Z → ℍ) : Prop where
  gen : J.η.ob c.N = c.B
  neutral : J.Neutral c.N
  pos : 0 < c.B.rk
  ex (ρ) : (c.F ρ).Ex
  over (ρ) : (c.F ρ).Over c.B
  neutral_zero (ρ) : J.Neutral ((c.F ρ).obj 0)
  ex_pair (ρ τ) : (c.G ρ τ).Ex
  over_pair (ρ τ) : (c.G ρ τ).Over (c.B * c.B)
  product (ρ τ) : (c.G ρ τ).Product c.left c.right (c.F ρ) (c.F τ) (c.γ ρ τ)
  cocycle : c.R.IsCocycle
  comm_1 : c.R.Commutes (c.Y.tensorRight c.B)
  comm_2 : c.R.Commutes (c.Y.tensorLeft c.B)
  Y_acts (ρ H) : (c.F ρ).Acts (c.Y.proj H)
  Y_compat_1 (ρ τ H) : (c.G ρ τ).Compat (c.γ ρ τ) ((c.Y.tensorRight c.B).proj H)
  Y_compat_2 (ρ τ H) : (c.G ρ τ).Compat (c.γ ρ τ) ((c.Y.tensorLeft c.B).proj H)
  R_compat (ρ τ H) : (c.G ρ τ).Compat (c.γ ρ τ) (c.R.proj H)
  R_acts_amp (ρ H) : ((c.F ρ).amp c.N).Acts (c.R.proj H)
  R_compat_amp (ρ τ H) :
    ((c.G ρ τ).amp c.N).Compat (fun L M => c.γ ρ τ L M * c.N.id)
      ((c.R.tensorLeft c.B).proj H)
  coarse_bound (ρ τ : Setting Z) (x y : I → ℤ) (H : Set c.S.PairVal)
      (hH : MeasurableSet H) (bnd : ℝ)
      (h : ∀ p ∈ H, ‖c.S.pairRead (ρ.val s) (τ.val s) p (fun i => x i)
          (fun i => y i)‖ ^ 2 ≤ bnd) :
    J.deg ((c.G ρ τ).obj (c.pairLine x y)) (c.coarse.cut H) ≤
      len (c.coarse.cut H) * bnd

structure Linear [J.C.Linear KB] : Prop where
  unary (ρ) : (c.F ρ).Linear
  pair (ρ τ) : (c.G ρ τ).Linear

def D (ρ : Setting Z) (x : I → ℤ) : Deg J.G.Cut ℝ :=
  J.D ((c.F ρ).obj (c.unaryLine x))

def high (x : I → ℤ) (t : ℝ) : Set c.S.Val :=
  {y | t < ‖y.val.vec (fun i => x i)‖ ^ 2}

variable [One Z]

structure PrefixAt (Out : J.G.Cut → Prop) (x : I → ℤ) (t : ℝ) : Prop where
  lhs : (c.D .lhs x).lo t = (c.D .lhs x).hi t
  rhs : (c.D .rhs x).lo t = (c.D .rhs x).hi t
  opt (U) : Out U → (c.D .lhs x).Opt t U → (c.D .rhs x).Opt t U →
    (c.D .lhs x).Opt t (c.Y.cut (c.high x t))

def Prefix (Out : J.G.Cut → Prop) : Prop :=
  ∀ x, _root_.Dense {t | c.PrefixAt Out x t}

end CalBase
end OAI.NumberTheory.BSD.RADCOM.C12
