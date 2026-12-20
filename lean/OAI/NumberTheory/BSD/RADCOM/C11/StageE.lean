module
public import OAI.NumberTheory.BSD.RADCOM.C11.Admissibility
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Probe
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.C12.FrameSet
public import OAI.NumberTheory.BSD.RADCOM.QMat.Borel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open C12 C11EC CategoryTheory Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

variable {C : Sheet} [C.Tensor] [C.Length] [C.Ranked]

/-- Frame data with successful and failed selection events. -/
structure StageE (W : C.Ob) (a : ℕ) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] where
  S : FrameSet a I
  U : Label (W.word I).End (Bool × S.Val)
  R : Label (W.word I * W.word I).End (Rot a)

namespace StageE

variable {W : C.Ob} {a : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

section Mark

def marks (i : I) : mp (I × Fin 2) ⟶ M := axis (i,0)

def mark (x : I → ℤ) : mp (I × Fin 2) ⟶ M :=
  ∑ i, x i • marks i

def left : mp ((I ⊕ I) × Fin 2) ⟶ mp (I × Fin 2) :=
  C11EC.rename (Word.splitCoord (.refl (I ⊕ I)) (Fin 2) ∘ Sum.inl)

def right : mp ((I ⊕ I) × Fin 2) ⟶ mp (I × Fin 2) :=
  C11EC.rename (Word.splitCoord (.refl (I ⊕ I)) (Fin 2) ∘ Sum.inr)

def unaryLine (x : I → ℤ) : AG.Line (mp (I × Fin 2)) :=
  theta.pull (mark x)

def pairLine (x y : I → ℤ) : AG.Line (mp ((I ⊕ I) × Fin 2)) :=
  theta.pull ((left ≫ mark x) + (right ≫ mark y))

end Mark

def probe (z : ℍ) : PProbe := ⟨polarQ z, fun j => fstDir j * ‖z‖⟩

@[simp] theorem probe_zero : probe 0 = 0 := by
  apply PProbe.ext
  · exact polarQ_zero
  · funext j; simp [probe]

theorem probe_quat (z : ℍ) (j) :
    (probe z).x j • ((probe z).q : ℍ) = (fstDir j : ℝ) • z := by
  simp only [probe, mul_smul, norm_smul_polarQ]

def unaryProbe (z : ℍ) : I → PProbe := fun _ => probe z

def pairProbe (z z' : ℍ) : I ⊕ I → PProbe :=
  Sum.elim (unaryProbe z) (unaryProbe z')

variable (e : StageE W a I)

abbrev PairVal := ((Bool × e.S.Val) × (Bool × e.S.Val)) × Rot a

/-- Joint frame and rotation label on pair tensor. -/
def joint : Label (W.word I * W.word I).End e.PairVal :=
  (e.U.tensor e.U).pair e.R

/-- Joint label on pair word. -/
def pair : Label (W.word (I ⊕ I)).End e.PairVal :=
  e.joint.push _ (W.wordSplit (.refl (I ⊕ I))).inv

def good : Set (Bool × e.S.Val) := {b | b.1 = true}

def success : C.Cut := e.U.cut e.good

/-- Area of successful unary event. -/
def liftEvent (H : Set e.S.Val) : Set (Bool × e.S.Val) :=
  e.good ∩ Prod.snd ⁻¹' H

/-- Area of successful pair event within the joint pair label. -/
def liftPair (H : Set e.S.PairVal) : Set e.PairVal :=
  ((Prod.fst ∘ Prod.fst) ⁻¹' e.good) ∩ ((Prod.snd ∘ Prod.fst) ⁻¹' e.good) ∩
    ((fun p => ((p.1.1.2,p.1.2.2),p.2)) ⁻¹' H)

def high (x : I → ℤ) (t : ℝ) : Set e.S.Val :=
  {y | t < ‖y.val.vec (fun i => x i)‖ ^ 2}

theorem measurableSet_good : MeasurableSet e.good :=
  (measurableSet_singleton true).preimage measurable_fst

theorem measurableSet_liftEvent {H} (h : MeasurableSet H) :
    MeasurableSet (e.liftEvent H) :=
  e.measurableSet_good.inter (h.preimage measurable_snd)

theorem measurableSet_liftPair {H} (h : MeasurableSet H) :
    MeasurableSet (e.liftPair H) := by
  exact ((e.measurableSet_good.preimage (measurable_fst.comp measurable_fst)).inter
    (e.measurableSet_good.preimage (measurable_snd.comp measurable_fst))).inter
      (h.preimage (by fun_prop))

theorem measurableSet_high (x) (t) : MeasurableSet (e.high x t) := by
  apply (isOpen_lt continuous_const _).measurableSet
  simp only [QMat.vec_def]
  fun_prop

variable [C.Ab]

def carrier : C.Ob := (W.word I).sub e.success

def incl : C.Arr := (W.word I).incl e.success

/-- Induced unitary label on the successful summand tensor square. -/
def rel : Label (e.carrier * e.carrier).End (Rot a) :=
  e.R.pull _ (e.incl * e.incl)

variable [C.Linear KB] (w : Words W PProbe) (P : WordOps W)

structure Valid : Prop where
  unary_adm : P.Adm w e.U
  pos : 0 < len e.success
  comm : e.R.Commutes (e.U.tensor e.U)
  pair_adm : P.Adm w e.pair
  intertwines : e.rel.Intertwines e.R (e.incl * e.incl)
  cocycle : e.rel.IsCocycle
  high_opt (x : I → ℤ) (t : ℝ) :
    let D := P.evalD w (unaryProbe 1) (unaryLine x)
    let H := e.U.cut (e.liftEvent (e.high x t))
    D.Reg H ∧ ∀ V, V ≤ e.success → D.Reg V → D.score t V ≤ D.score t H
  pair_bound (x y : I → ℤ) (z z' : ℍ)
      (H : Set e.S.PairVal) (hH : MeasurableSet H) (bnd : ℝ)
      (h : ∀ p ∈ H, ‖e.S.pairRead z z' p (fun i => x i) (fun i => y i)‖^2 ≤ bnd) :
    let D := P.evalD w (pairProbe z z') (pairLine x y)
    let V := e.pair.cut (e.liftPair H)
    D.deg V ≤ len V * bnd

end StageE
end OAI.NumberTheory.BSD.RADCOM.C11
