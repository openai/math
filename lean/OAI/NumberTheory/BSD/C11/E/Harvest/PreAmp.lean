module
public import OAI.NumberTheory.BSD.C11.H.W.Pick
public import OAI.NumberTheory.BSD.C11.E.Grid.Integral
public import OAI.NumberTheory.BSD.C11.D.Display.Degree
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage
public import OAI.NumberTheory.BSD.Cat.Mat.KLin

/-!
# Input for amplification

PreAmp: in addition to the arithmetical information in RawW, we have
at each stage an action on the grid and a second plane. A section estimate
holds on this plane.

Padding: square the letter without changing any of its statistics. This
is for obtaining spare coordinates in which to do matrix amplification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open Filter Topology
open scoped Matrix

section Pad

namespace Pick

variable {C : Stage} [C.Tensor] [C.Full] [C.TensorFlat] [C.TensorVol] {ℓ : Type} (P : Pick C ℓ)

/-- Two copies of the letter. -/
abbrev twice : Word P.X P.ι :=
  (Word.one ..).add (.one ..)

/-- Cylinder on the first copy. -/
def padNet : Net P.L (P.X ⊗ₒ P.X).Cut :=
  P.net.map (P.X.rect P.X).left

/-- Padded version: data supported on the first coordinate. -/
abbrev pad : Pick C ℓ where
  X := P.X ⊗ₒ P.X
  ι := P.ι ⊕ P.ι
  S := P.S.group P.twice
  m := P.m.fromRows 0
  L := P.L
  Y := P.padNet.obj
  mural := P.padNet.mural
  color := P.color

lemma pad_hi (i : P.L) : P.pad.net.hi i = P.net.hi i ⊗ₛ ⊤ := rfl
lemma pad_lo (i : P.L) : P.pad.net.lo i = P.net.lo i ⊗ₛ ⊤ := rfl

end Pick

abbrev RawW.pad {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
    [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol] (R : RawW C) : RawW C :=
  { R with P := fun n => (R.P n).pad }

end Pad

namespace E

section Stage

variable {C : Stage} [C.Tensor] [C.Full] {ℓ : Type}

structure Extension (P : Pick C ℓ) where
  T : Type
  S : Type
  [finT : Fintype T]
  [finS : Fintype S]
  [decT : DecidableEq T]
  [decS : DecidableEq S]
  [neT : Nonempty T]
  grid : PowGrid P.X P.ι T S
  lines : D.Lines T S
  Y : Matrix T (Fin 2) ℤ
  B : ℕ

namespace Extension

attribute [instance] finT finS decT decS neT

variable {P : Pick C ℓ}

abbrev d (E : Extension P) (w : Fin 2 → ℤ) : Degree P.X.Cut :=
  E.grid.one.degree E.lines (E.Y *ᵥ w)

structure Good (E : Extension P) (σ : C.KLin Kalg) : Prop where
  coherent : E.grid.Coherent
  integral : E.grid.Integral P.S.toScript
  scal : E.grid.one.scal = σ.toScalars
  lines : E.lines.Good
  pos : 0 < E.B
  zero (s) : E.Yᵀ * E.lines.slope s * E.Y = 0
  lo (w i) : (E.d w).reg (P.net.lo i)
  hi (w i) : (E.d w).reg (P.net.hi i)

/-- Normalized call at a label-dependent strike. -/
def charge (E : Extension P) (w : Fin 2 → ℤ) (strike : ℓ → ℤ) : ℝ :=
  (∑ i, (E.d w).callBetween (P.net.lo i) (P.net.hi i)
    ((E.B:ℝ)^2 * (strike (P.color i):ℝ))) / (E.B:ℝ)^2

end Extension
end Stage

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]

structure PreAmp (R : RawW C) where
  data (n : ℕ) : Extension (R.P n)

/-- Additional hypotheses (besides those on R). -/
structure PreAmp.Good {R : RawW C} (A : PreAmp R) (σ : ∀ n, (C n).KLin Kalg) : Prop where
  stage (n) : (A.data n).Good (σ n)
  small (w : Fin 2 → ℤ) :
    Tendsto (fun n => (A.data n).charge w (fun l => w ⬝ᵥ R.T l *ᵥ w)) atTop (𝓝 0)

end E
end OAI.NumberTheory.BSD.C11
