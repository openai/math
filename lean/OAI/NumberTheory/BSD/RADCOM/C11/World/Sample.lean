module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Raw
public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.VarianceDefs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Energy Filter
open scoped Topology

/-- One stage of B₀. -/
structure Sample (C : Sheet) [C.Tensor] (β : Beta) where
  W : C.Ob
  σ : Type
  [fintype : Fintype σ]
  [decidableEq : DecidableEq σ]
  raw : Raw W σ
  A : (Fin 2 → ℝ) →ₗ[ℝ] QCol σ
  chain : FChain W.Lat
  t : chain.ι → TBin

attribute [instance] Sample.fintype Sample.decidableEq

namespace Sample

variable {C : Sheet} [C.Tensor] {β : Beta} (s : Sample C β)

def subst : β.Subst (s.σ × Fin 4) (Fin 2) :=
  Subst.ofLinear β (QMat.coord.comp s.A)

def letter : Chart s.W.columnShell (β.Form (Fin 2)) :=
  (s.raw.realLetter β).map s.subst.pull

def e : β.Euler (Fin 2) :=
  s.subst.euler (β.qe s.raw.e)

variable [C.Length] [C.Complete]

def g (i : s.chain.ι) : β.Form (Fin 2) :=
  s.letter.single.means s.chain i

def gMat (i : s.chain.ι) : GBin :=
  (s.g i ()).mat

def val (i : s.chain.ι) : GVal :=
  (s.gMat i, s.t i)

def centeredE : β.Euler (Fin 2) :=
  s.e - ∑ i, s.chain.mass i • (s.g i).Q (s.g i)

/-- Vertical within-grades variance. -/
def withinV (x : Fin 2 → ℝ) : EReal :=
  (s.raw.words.letter (s.A x)).single.withinV s.chain

variable [C.Rectangle] [C.Linear KB]

structure Valid : Prop where
  raw : s.raw.Valid β
  regular : s.raw.letter.single.ChainReg s.chain
  finite (x) : s.withinV x ≠ ⊤

/-- B₀. -/
structure ValidSeq (u : Ultrafilter ℕ) (S : Finset TBin) (s : ℕ → Sample C β) : Prop where
  valid (i) : (s i).Valid
  tendsto_withinV (x) : Tendsto (fun i => (s i).withinV x) u (𝓝 0)
  tendsto_centeredE_sq (x y) : Tendsto (fun i => (s i).centeredE (β.sq x) (β.sq y)) u (𝓝 0)
  labels : LabelBounds β u S (fun i => (s i).chain.mass) (fun i => (s i).gMat) (fun i => (s i).t)

end Sample
end OAI.NumberTheory.BSD.RADCOM.C11
