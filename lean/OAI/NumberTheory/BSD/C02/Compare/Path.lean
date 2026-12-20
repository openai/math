module

public import OAI.NumberTheory.BSD.C02.Compare.Arrow
public import OAI.NumberTheory.BSD.C02.Compare.Canvas
public import OAI.NumberTheory.BSD.C02.Compare.Voice
public import OAI.NumberTheory.BSD.C02.Transfer.Coda
public import OAI.NumberTheory.HeckeWeil.AR.Solar
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open MeasureTheory HeckeWeil.AR
open scoped RankCircuits

variable {B : Bench} {A : Row Time} {R : Run B}

namespace Trial
variable {v : B.V} {l : Gear} {I : Type 1} {D : Catalog Arena2}

variable (T : Trial R v l I) (c : Coda T.cv D) (x : Duo B A)

/-- Right path (we only consume it in cases where it is guaranteed to
make sense). -/
def path (L : ℝ) : c.W 1 (A ∘ T.time) :=
  if 0 < L then c.point 1 (T.right x L) else 0

theorem path_pos {L : ℝ} (h : 0 < L) :
    T.path c x L = c.point 1 (T.right x L) :=
  ite_eq_left h

theorem path_nonpos {L : ℝ} (h : L ≤ 0) : T.path c x L = 0 := ite_eq_right (not_lt.mpr h)

theorem path_zero : T.path c x 0 = 0 := T.path_nonpos c x le_rfl

end Trial

namespace Duo

structure Performs (R : Run B) (x : Duo B A) (μ : Measure ℝ) : Prop where
  left {v l I} (T : Trial R v l I) {L : ℝ} (hL : 0 < L) :
    (T.left x L).Near T.uf
  right {v l I} (T : Trial R v l I) {L : ℝ} (hL : 0 < L) :
    (T.right x L).Near T.uf
  align {v l I} (T : Trial R v l I) {D} (c : Coda T.cv D) {L : ℝ} (hL : 0 < L) :
    c.B.Aligned (c.kit.L.emit 1 ⟨_, left T hL⟩) (c.emit 1 ⟨_, right T hL⟩)
  ray {v l I} (T : Trial R v l I) {D} (c : Coda T.cv D) :
    IsRay (T.path c x)
  one {v l I} (T : Trial R v l I) {D} (c : Coda T.cv D) :
    displ (T.path c x 1) 0 = μ
  q {v l I} (T : Trial R v l I) {D} (c : Coda T.cv D)
      {L : ℝ} (hL : 0 < L) {J : ℝ} (hJ : 0 < J) :
    c.B.q (J * L) (c.kit.L.emit 1 ⟨_, left T hL⟩)
      (c.kit.R.P.o 1 (A ∘ T.time)) = ↑(L * voice μ J)
  exp_pos {v l I} (T : Trial R v l I) {D} (c : Coda T.cv D) {J : ℝ} (hJ : 0 < J) :
    0 < ∫ z, Real.exp (z / J) ∂μ

def Realized (R : Run B) (x : Duo B A) : Prop :=
  ∃ μ, Performs R x μ

end Duo

def Album.Valid (P : Album B) (R : Run B) : Prop :=
  ∀ {A : Row Time} {x : Duo B A} {c}, P.plays x c → x.Realized R

end OAI.NumberTheory.BSD.C02
