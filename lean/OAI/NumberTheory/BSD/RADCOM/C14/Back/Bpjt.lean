module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zonal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Defs

/-! # Back-of-sheet sector projector -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Zonal] {r : RP}

/-- Sector projector on local dual objects. -/
def bpjt (S : Zone r) (A : W.C.Back.Ob) : W.C.Back.Arr :=
  (W.project S A.front).back

@[simp] theorem front_bpjt (S : Zone r) (A) :
    (W.bpjt S A).front = W.project S A.front := Arr.front_back _

theorem bpjt_back (S : Zone r) (A) :
    W.bpjt S A.back = (W.project S A).back := by
  rw [bpjt, Ob.front_back]

variable [BackAPI]

@[simp] theorem src_bpjt (S : Zone r) (A) : (W.bpjt S A).src = A := by simp [bpjt]

@[simp] theorem tgt_bpjt (S : Zone r) (A) : (W.bpjt S A).tgt = A := by simp [bpjt]

theorem bpjt_on (S : Zone r) (A) : W.bpjt S A :ₒ A ⟶ A :=
  ⟨W.src_bpjt S A, W.tgt_bpjt S A⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
