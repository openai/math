module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Repaid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.LineCoupon

/-!
# Cutoff repayment exchange via Tate backing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model

open P2 SharedCat Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Station Haul

variable {I α : Type} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {M : Model R} [M.Full] {a : Letter} {j : I}

private lemma exchange (pay : M.Tickets b B a.complement j)
    {x : WW Unit} {n : ℕ} (hx : x.Headed a n)
    (P : PinPrime b.u) {c d s} (h : Affordable b c d s)
    (before : ∀ i, a.Before (c i) (d i))
    (hc : M.Valid b B (atRate x j c))
    {w} (hw : M.Valid b B w) :
    (M.station b B).Repays [P.cut j s] (h.toll P ^ n)
      (fun i => (WOp.crosscut x j (c i) (d i)).right (w i)) := by
  have k := M.slide_cutoff j h.light h.lin_c h.lin_d hx before hc
  refine (coupon_iff k).mp ?_ hw
  have p : Permit M b B := ⟨h.light,hc.allows⟩
  have b' (i) : a.complement.Before (d i) (c i) := by simpa using before i
  have vc : M.Valid b B (fun i => .ins a.complement j (c i)) := p.accept (.ins _ _ h.lin_c)
  have vd : M.Valid b B (fun i => .ins a.complement j (d i)) := p.accept (.ins _ _ h.lin_d)
  have backing : (M.station b B).Coupon [P.cut j s] (h.toll P)
      (pace (.atom a.complement ()) j d c) := by
    refine (coupon_iff (M.slide_cutoff j h.light h.lin_d h.lin_c a.complement.headed b' vd)).mpr
      (fun hv => ?_)
    have ht : a.complement.height = 1 := Primary.height_tate
    have z := pay P h.symm b' vd vc hv
    rw [ht,pow_one,h.toll_symm] at z
    exact z
  let : Unique (a.ballastN n).ι :=
    @WW.repeatedUnique _ _ _ (inferInstanceAs (Unique Unit))
  refine Coupon.exchange (l := a.ballastN n) h.lin_c (backing.pace_repeated n) k
    (M.slide_cutoff j h.light h.lin_d h.lin_c hx.compensate b' (p.accept (.focus _ _ h.lin_d)))
    (p.accept (.focus _ _ h.lin_c))
    (fun i => ?_) (fun hv => M.single hv _)
  change ((h.toll P).val i)^n ≠ 0
  exact pow_ne_zero _ (h.toll_pos _ i).ne'

variable (M)

/-- Repayment on a uniform pin for grouped words and arbitrary weight bound. -/
theorem slide_repay {x : WW Unit} {n : ℕ} (hx : x.Headed a n)
    (P : PinPrime b.u) {c d s} (h : Affordable b c d s)
    (before : ∀ i, a.Before (c i) (d i))
    (hc : M.Valid b B (atRate x j c))
    {w} (hw : M.Valid b B w) :
    (M.station b B).Repays [P.cut j s] (h.toll P ^ n)
      (fun i => (WOp.crosscut x j (c i) (d i)).right (w i)) := by
  refine exchange ?_ hx P h before hc hw
  rcases a with ⟨_,_|_⟩
  · intro Q _ _ _ hh d hc _ _ hw
    exact exchange (a := .minus .tate) (M.tickets_tate b B j) (Letter.headed _) Q hh d hc hw
  · exact M.tickets_tate b B j

variable (b B j)

theorem tickets (a) : M.Tickets b B a j := by
  intro P _ _ _ h d hc _ _ hw
  exact M.slide_repay a.headed P h d hc hw

lemma returns_impl : (M.station b B).Returns :=
  returns_of_tickets fun a j => M.tickets b B j a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model
