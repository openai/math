module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PMarker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.BitTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mask

/-! # Marker operations and place masks on pane bits -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits TopologicalSpace

namespace BSD
open P2 P3 Jump Marker SharedCat Common.Hodge

variable {p : Nat.Primes}

namespace P2.Realization
open Log

variable (R : Realization) [R.World] (x : ℝ) (n : ℕ)

section

variable (S : Pane (.finite (ratPlace p)))

abbrev paneBits : R.TestCat 2 :=
  (R.bitTest (p.val ^ n)).obj (S.obj (R.sWire x)).raw

/-- Measurement of operators on a pane. -/
def paneMeasure : End (S.obj (R.sWire x)) →+* End (R.paneBits x n S) :=
  (RawOver.forget _ ⋙ R.bitTest (p.val ^ n)).mapEndRingHom _

def paneMarker : Ops Qbar (End (R.paneBits x n S)) :=
  (R.pMarker p x).map ((R.paneMeasure x n S).comp (R.smallPane x S))

def panePlace (s : Clopens (PhasePlace p)) : End (R.paneBits x n S) :=
  R.paneMeasure x n S (End.coeEnd (S.mask (R.sWire x) s))

lemma panePlace_top : R.panePlace x n S ⊤ = 1 := by
  rw [panePlace,Pane.mask_id (U := ⊤) (R.binary_sWire x) (fun _ _ => trivial),End.coeEnd_id,map_one]

lemma panePlace_compl (s) : R.panePlace x n S sᶜ = 1 - R.panePlace x n S s := by
  rw [eq_sub_iff_add_eq',panePlace,panePlace,← map_add,← End.coeEnd_add,
    Pane.mask_compl (R.binary_sWire x), End.coeEnd_id,map_one]

lemma panePlace_inf (s t) :
    R.panePlace x n S (s⊓t) = R.panePlace x n S s * R.panePlace x n S t := by
  unfold panePlace
  rw [inf_comm, ← map_mul, ← End.coeEnd_comp,Pane.mask_mask (R.binary_sWire x)]


lemma paneMarker_repl {u a I} (ha : PRepl p u a I)
    {d} (f : Sat (R.sWire x) (R.sWire x) d) (hd : Pole.PFee p d)
    (hf : f.motion = (R.ops x).repl u a I) :
    (R.paneMarker x n S).repl u a I =
      R.paneMeasure x n S (End.coeEnd (f.onPane S S)) := by
  have h : (R.pMarker p x).repl u a I = pSmallOfSat f hd :=
    Subtype.ext ((R.pMarker_val_repl p x ha).trans hf.symm)
  change R.paneMeasure x n S (R.smallPane x S ((R.pMarker p x).repl u a I)) = _
  rw [h, ← R.smallPane_ofSat x S f hd]
  rfl

end

variable (p)

/-- Uniform date pane of a valuation duration. -/
def date (b D : ℝ) : Pane (.finite (ratPlace p)) := .band _ b (b + D * Real.log p)

lemma date_depth (b D : ℝ) (hD : 0 ≤ D) : (date p b D).depth = Pole.window p D := by
  rw [date,Pane.band_depth,Pole.window_eq,add_sub_cancel_left,posPart_eq_self.mpr]
  exact mul_nonneg hD (Phase.period_pos _).le

def panelTail (b D d : ℝ) : Subobject (R.paneBits x n (date p b D)) :=
  kernelSubobject ((R.bitTest (p.val ^ n)).map
    ((date p b D).move (date p b d) (R.sWire x)).raw)

end P2.Realization
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
