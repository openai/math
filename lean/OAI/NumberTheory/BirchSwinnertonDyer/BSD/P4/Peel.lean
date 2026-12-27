module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Coat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TTb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Syntax

/-! # Signed band of a cutoff step; uncoating syntax -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Log BSD.Bound

/-! ### Cutoff steps -/

variable {α I : Type}

namespace Letter

/-- Signed leg interval of this cutoff change. -/
def run (a : Letter) (c d : ℝ) : Leg :=
  if a.neg then Leg.band d c else Leg.band c d

variable (a : Letter) (V : Primary) (c d e : ℝ)

@[simp] theorem run_plus : (plus V).run c d = Leg.band c d := rfl
@[simp] theorem run_minus : (minus V).run c d = Leg.band d c := rfl

@[simp] theorem run_dual : a.dual.run c d = a.run d c := by
  rcases a with ⟨_,_|_⟩ <;> rfl

@[simp] theorem run_nonneg : 0 ≤ a.run c d ↔ a.Before c d := by
  unfold run Before; split <;> exact Leg.band_nonneg

theorem run_add : a.run c d + a.run d e = a.run c e := by
  unfold run
  split
  · rw [add_comm, Leg.band_add_band]
  · exact Leg.band_add_band ..

@[simp] theorem neg_run : -(a.run c d) = a.run d c := by
  unfold run; split <;> simp

end Letter

/-- Signed band in families (cf. rollback price in RollFee). -/
def ClosedLeg.run {b : Budget α} (hb : b.Light) (a : Letter)
    {c d : α → ℝ} (hc : Lin b.u c) (hd : Lin b.u d) : ClosedLeg b :=
  if a.neg then ClosedLeg.band hb hd hc else ClosedLeg.band hb hc hd

@[simp] theorem ClosedLeg.run_apply {b : Budget α} (hb : b.Light) (a : Letter)
    {c d : α → ℝ} (hc : Lin b.u c) (hd : Lin b.u d) (j : α) :
    run hb a hc hd j = a.run (c j) (d j) := by
  unfold run Letter.run; split <;> rfl

/-! ### Uncoating operations -/

namespace Leg.Coat

variable {b : Budget α}
variable (s : Coat b I) (x : α → Wrd I)

def fee : TTb b I :=
  LegTwist.legs s.legs

@[simp] theorem twist_fee : s.fee.twist = 0 := rfl
@[simp] theorem leg_fee : s.fee.leg = s.legs := rfl

/-- Uncoating the word. -/
def peel (i : α) : WOp (s.onWord x i) (x i) :=
  .atom ((s.satin i).uncoat (x i))

/-- Inverse to `peel`, paying opposite leg fee. -/
def wrap (i : α) : WOp (x i) (s.onWord x i) :=
  .atom ((s.satin i).encoat (x i))

variable (i : α)

@[simp] theorem eval_fee : s.fee.eval i = LegTwist.legs (s.satin i).legs := by
  rw [s.eq]
  exact LegTwist.ext (by simp) rfl

@[simp] theorem keys_peel : (s.peel x i).keys = [.glob] := rfl
@[simp] theorem keys_wrap : (s.wrap x i).keys = [.glob] := rfl

theorem cost_peel : (s.peel x i).cost = s.fee.eval i := by simp [peel]
theorem cost_wrap : (s.wrap x i).cost = -(s.fee.eval i) := by simp [wrap]

def perm : (s.onWord x i).ι ≃ (x i).ι := (s.satin i).strip _

variable (p : Nat.Primes)

theorem mat_peel (g) : (s.peel x i).mat p g = Satin.perm _ (s.perm x i) := rfl
theorem mat_wrap (g) : (s.wrap x i).mat p g = Satin.perm _ (s.perm x i).symm := rfl

end Leg.Coat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
