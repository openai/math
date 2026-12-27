module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSlotPane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionMeet

/-! # The small operator ring at p

This is just a subring of motions: the ones admitting an off-p fee.
Such motions can act as actual endomorphisms over p.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2
open P3 SharedCat

namespace Pole

variable {p : Nat.Primes} {d e : Pole}

structure PFee (p : Nat.Primes) (d : Pole) : Prop where
  nonneg : 0 ≤ d
  zero (w : PhasePlace p) : d (.inl w.val) = 0

lemma pfee_zero : PFee p 0 := ⟨le_rfl, fun _ => rfl⟩

lemma PFee.add (hd : PFee p d) (he : PFee p e) : PFee p (d+e) :=
  ⟨add_nonneg hd.nonneg he.nonneg, fun w => by simp [hd.zero w, he.zero w]⟩

lemma PFee.inf_window (hd : PFee p d) {t : ℝ} (ht : 0 ≤ t) :
    d ⊓ window p t = 0 := by
  ext i
  induction i using PlaceOver.lab_cases (.finite (ratPlace p)) with
  | onLab w =>
    rw [inf_apply,show d w.lab = 0 from hd.zero w]
    exact inf_eq_left.mpr (_root_.map_nonneg (window p) ht _)
  | off i hi =>
    simp [window_eq,atBase_apply,hi]
    exact hd.nonneg i


lemma PFee.canMove (hd : PFee p d) (S : Pane (.finite (ratPlace p))) : S.CanMove d S :=
  ⟨Set.Subset.rfl, fun w _ => by rw [show d w.lab = 0 from hd.zero w,add_zero],
    fun w _ => by rw [show d w.lab = 0 from hd.zero w,add_zero]⟩

/-- Allowed nonnegative off-p fees. -/
def pFees (p : Nat.Primes) : Motion.Fees Pole where
  allows := PFee p
  zero := pfee_zero
  add := PFee.add
  nonneg := PFee.nonneg

end Pole

namespace Realization

open Pole
variable (R : Realization) [R.World] (p : Nat.Primes) (x : ℝ)

/-- Motion subring over p. -/
abbrev pSmall : Subring (Motion (R.sWire x) (R.sWire x)) :=
  (pFees p).ring (R.sWire x)

lemma mem_pSmall (f : Motion (R.sWire x) (R.sWire x)) :
    f ∈ R.pSmall p x ↔ ∃ d, PFee p d ∧ f.Admits d := .rfl

variable {R p x}

/-- A Sat with small fee gives an element. -/
def pSmallOfSat {d} (f : Sat (R.sWire x) (R.sWire x) d) (hd : PFee p d) : R.pSmall p x :=
  (pFees p).ofSat hd f

@[simp] lemma pSmallOfSat_val {d} (f : Sat (R.sWire x) (R.sWire x) d) (hd : PFee p d) :
    (pSmallOfSat f hd).val = f.motion := rfl

lemma exists_ofSat (f : R.pSmall p x) :
    ∃ d, ∃ hd : PFee p d, ∃ g, pSmallOfSat g hd = f :=
  (pFees p).exists_ofSat f


variable (R x)

lemma exists_smallPane (S : Pane (.finite (ratPlace p))) :
    ∃ φ : R.pSmall p x →+* End (S.obj (R.sWire x)),
      ∀ d (f : Sat (R.sWire x) (R.sWire x) d) (hd : PFee p d),
        (φ (pSmallOfSat f hd)).coeHom = f.onPane S S := by
  have hW := R.binary_sWire x
  have := hW.monic
  refine ((pFees p).exists_action
    (fun _ _ f => End.coeEnd (X := S.obj (R.sWire x)) (f.onPane S S)) ?_ ?_ ?_ ?_).imp
    (fun φ h d f hd => h d hd f)
  · exact fun _ _ _ he le f => congrArg End.coeEnd
      (Sat.onPane_relax hW f le (PFee.canMove he S))
  · exact fun _ _ f g => congrArg End.coeEnd (Sat.onPane_add f g)
  · rw [Sat.onPane_id,Pane.move_self hW]
    rfl
  · exact fun _ _ hd he f g => congrArg End.coeEnd
      (Sat.onPane_comp hW hW f g (PFee.canMove hd S) (PFee.canMove he S))

def smallPane (S : Pane (.finite (ratPlace p))) : R.pSmall p x →+* End (S.obj (R.sWire x)) :=
  (R.exists_smallPane x S).choose

lemma smallPane_ofSat (S : Pane (.finite (ratPlace p))) {d}
    (f : Sat (R.sWire x) (R.sWire x) d) (hd : PFee p d) :
    (R.smallPane x S (pSmallOfSat f hd)).coeHom = f.onPane S S :=
  (R.exists_smallPane x S).choose_spec _ _ _

end Realization
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
