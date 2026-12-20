module

public import OAI.NumberTheory.EllipticRank.Inv.Route.Deficit
public import OAI.NumberTheory.EllipticRank.Inv.Route.Route

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book.Play
variable {B : P.Book} {r : B.Play}

variable (r)

/-- Seed capital for a job pool. -/
def seed (fast : Bool) := stride P • r.unload fast

/-- Excess fast reserve due to discount. -/
def gain := P.s.T^12 • r.unload true

/-- One unit's injections from deficit. -/
def injection := P.s.T^12 • r.deficit

/-- One unit's dues for redemptions. -/
def due := stride P • r.lots

theorem gain_full : P.s.l • r.gain = r.seed true := by
  rw [gain,seed,← mul_smul,mul_comm]

/-- Slow and fast seeds plus injection can fund unit demand with fast gain to spare. -/
theorem liquid :
    r.gain + stride P • r.demand ≤ r.seed false + (r.injection + r.seed true) := by
  have h : r.unload true + P.s.l • r.demand ≤
      P.s.l • r.unload false + (r.deficit + P.s.l • r.unload true) := by
    refine (add_le_add le_rfl r.covered).trans ?_
    have e : (P.s.l-1) • r.unload true + r.unload true = P.s.l • r.unload true := by
      rw [← succ_nsmul,Nat.sub_add_cancel (show 1 ≤ P.s.l by pay)]
    rw [out,← e]
    exact le_of_eq (by ac_rfl)
  unfold gain seed injection stride
  simpa only [smul_add,mul_smul] using nsmul_le_nsmul_right h (P.s.T^12)

/-- Do one slow step. Besides reserving fast inputs and dues and gain,
this returns the slow seed. -/
theorem line :
    r.Can (r.seed false + (r.injection + r.seed true))
      (r.seed false + ((r.due + r.gain) + stride P • r.load true))
      1 0 0 := by
  rw [add_comm (r.seed false) ((r.due + r.gain) + _)]

  refine (Can.slow _).up (le_trans ?_ r.liquid)
  rw [due,demand,smul_add,smul_add]
  exact le_of_eq (by ac_rfl)

/-- Do q slow steps reusing slow seed, then one fast batch.
Returns both seed capitals plus dues and gain. -/
theorem period {q : ℕ} (hq : 0 < q) :
    r.Can ((r.seed false + q • r.seed true) + q • r.injection)
      ((r.seed false + q • r.seed true) + q • (r.due + r.gain))
      q q 1 := by
  have p := r.line.repeat_catalyst q
  rw [mul_one,mul_zero,smul_add q (r.due + r.gain),
    ← add_assoc (r.seed false) (q • (r.due + r.gain))] at p
  have p := p.trans (Can.fast hq _)
  rw [add_zero,zero_add,zero_add,smul_add q r.injection] at p
  exact (p.up (le_of_eq (by ac_rfl))).down
    (le_of_eq (by unfold seed; ac_rfl))

/-- Repeat period ℓ times: gains double fast seed capital. -/
theorem doubling {q : ℕ} (hq : 0 < q) :
    r.Can ((r.seed false + q • r.seed true) + (P.s.l*q) • r.injection)
      ((r.seed false + (q*2) • r.seed true) + (P.s.l*q) • r.due)
      (P.s.l*q) (P.s.l*q) P.s.l := by
  have p := (r.period hq).repeat_catalyst P.s.l
  rw [mul_one,← mul_smul,← mul_smul,smul_add,
    show (P.s.l*q) • r.gain = q • r.seed true by rw [mul_comm,mul_smul,r.gain_full]] at p
  refine p.down (le_of_eq ?_)
  rw [mul_two,add_smul]
  rw [← add_assoc (r.seed false) (q • r.seed true),add_assoc,
      add_comm (q • r.seed true) ((P.s.l*q) • r.due)]

/-- Initial cargo: seeds only once, plus injections for all units. -/
def start (u : ℕ) := r.seed false + r.seed true + u • r.injection

/-- Iterate doubling: exponentially many units with only nℓ fast batches. -/
theorem stages (n : ℕ) :
    ∃ u : ℕ, u + P.s.l = P.s.l * 2^n ∧
    r.Can (r.start u)
      ((r.seed false + (2^n : ℕ) • r.seed true) + u • r.due)
      u u (n * P.s.l) := by
  induction n with
  | zero =>
    refine ⟨0,by simp,?_⟩
    rw [start,zero_smul,zero_smul,pow_zero,one_smul,zero_mul]
    exact Can.nil
  | succ n ih =>
    obtain ⟨u,e,p⟩ := ih
    rw [pow_succ,Nat.succ_mul]
    refine ⟨u + P.s.l*2^n, by pay [e],?_⟩
    have up := p.carry ((P.s.l * 2^n) • r.injection)
    have dq := (r.doubling (q := 2^n) (by positivity)).carry (u • r.due)
    rw [start,add_smul,add_smul]
    refine (up.up ?_).trans ((dq.up ?_).down ?_)
    all_goals apply le_of_eq; try unfold start
    all_goals simp only [add_comm,add_left_comm,add_assoc]

end Book.Play
end OAI.NumberTheory.EllipticRank.Inv.Palette
