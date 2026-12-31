module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveChime.PairingChime
public import OAI.NumberTheory.Langlands.FundamentalCurve.CarriageAPI.RenewalCarriageAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalPennantLiftAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.EchoReturn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.EchoOps
import OAI.NumberTheory.Langlands.FundamentalCurve.RenewSeat.Carries.SeatLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic

/-! # Two seats and fixed comparators -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith ED Filter

public theorem haveChime
    [CarriageAPI] [PennantLiftAPI] [RunnerAPI] [LimitsAPI] [DiagonalAPI] :
    HaveChime where
  renew {R} _ {G} _ _ _ _ _ {P L t l m} h {s} hs ec u {a b} ha hb lo hi := by
    let S := m.D.sub.stage false
    obtain ⟨p,f,r,elo,ehi⟩ := Renewal.echoReturn h hs ec (S.realize.isogeny lo) (S.realize.isogeny hi)
    let U := UFrame.omega
    let W : Bool → ℕ → m.H.Bundle := fun k i => cond k (u i).tgt (u i).src
    let d : Bool → ℝ := fun k => cond k b a
    have peaks k : Peaks U.f (fun i => S.realize.bundle (W k i)) (fun _ => d k) := by
      cases k
      · exact ha.mono UFrame.omega_le_atTop
      · exact hb.mono UFrame.omega_le_atTop
    let v := P.place ⟨2,Nat.prime_two⟩
    have := h.arith

    have pw k : Peaks U.f (Post.bundles (fun _ => m.twist false v 0) (W k)) (fun _ => d k) := by
      have e : Post.bundles (fun _ => m.twist false v 0) (W k) =
          fun i => (S.realize.bundle (W k i)).shift v 0 := by
        funext i
        unfold Post.bundles PrimeMotion.twist
        rw [WireSys.SubRightAct.twist_bundle,zero_div]
        rfl
      rw [e]
      simpa only [mul_zero,add_zero] using (peaks k).shift v (fun _ => 0)
    obtain ⟨J,A,seat,_pad,valid,sh,carries⟩ :=
      CarriageAPI.renew r v (fun _ => 0) W d pw
    refine ⟨A false, A true, valid _,valid _,sh false,sh true,?_⟩
    intro _ w g ok cmp
    have kit k := PennantLiftAPI.liftKit h (valid k) false
    obtain ⟨z,src,tgt,ret⟩ := (carries false true).liftEcho
      (fun i => (u i).withRight (J.J i)) (kit _) (kit _) w ok
    change p.Retells S.realize.toMap (fun _ => lo) lo at elo
    change p.Retells S.realize.toMap (fun _ => hi) hi at ehi
    refine ⟨z,src,tgt,elo.compare ret ?_,ret.compare ehi ?_⟩
    · exact (cmp.mono fun i hi => (hi _ _).1).filter_mono UFrame.omega_le_atTop
    · exact (cmp.mono fun i hi => (hi _ _).2).filter_mono UFrame.omega_le_atTop
