module
public import OAI.NumberTheory.EllipticRank.Down.Activate
public import OAI.NumberTheory.EllipticRank.Desk.Result
public import OAI.NumberTheory.RankCircuits.Assembly.Coupon
public import OAI.NumberTheory.RankCircuits.Arithmetic
public import OAI.NumberTheory.RankCircuits.SQ.Carrier
public import OAI.NumberTheory.RankCircuits.SQ.Tight
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Contract
public import OAI.NumberTheory.RankCircuits.WFlags.PassagePlus

import OAI.NumberTheory.RankCircuits.Assembly.Sink
import OAI.NumberTheory.RankCircuits.EC.Existence
import OAI.NumberTheory.RankCircuits.Place.Calibrate
import OAI.NumberTheory.RankCircuits.Torque.Ballet.Finale
import OAI.NumberTheory.RankCircuits.Torque.Keel.Gauges
import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Choreo
import OAI.NumberTheory.EllipticRank.Shield.Main

namespace OAI.NumberTheory.EllipticRank.Down
open OAI.NumberTheory.RankCircuits NSA Growth Square Assembly
set_option synthInstance.maxSize 4096

public theorem arithmetic
    [PlaceAPI] [SQ.Soundness] [SQ.Tight] [SQ.PassagePlus] [SQ.Eng.Engine]
    (hp : PNT.Effective) (setup : Desk.Arranges) (activate : Activate)
    (coupons : ∀ {z : Archive} (F : Cab z), F.Coupons) :
    Arithmetic := by
  apply OAI.NumberTheory.RankCircuits.HW.arithmetic_of_window hp EC.existence

  intro E
  obtain ⟨k,k1,start⟩ := setup
  obtain ⟨p,flare⟩ := activate
  have kl : 1 ≤ std k := by standardize; linarith only [k1]
  obtain ⟨a,rfl,ak,⟨air⟩⟩ := Filing.exists_air E AdFrame.calibrates hp (std k) ⟨kl,by trop⟩
  obtain ⟨d,⟨album⟩,hist⟩ := start a ak (p a)
  let z : Archive := ⟨a,d⟩
  obtain ⟨t⟩ := flare z album air
  have : Keeps z := ⟨Shield.wear hist⟩

  let F : Cab z := ⟨t,air⟩
  have lit : F.Lit := ⟨F.pas,F.lease,Ink.gauges F F.pas F.portEnd,coupons F⟩
  have b := F.airBudget lit (Ink.choreo F F.pas F.portEnd) Ballet.performance
  exact b.tests

end OAI.NumberTheory.EllipticRank.Down
