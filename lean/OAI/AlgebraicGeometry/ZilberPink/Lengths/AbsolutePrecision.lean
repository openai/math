module

import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.EchoProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.EchoProof
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.RecoveryProof
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WindowScheduleOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.MeshProof
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.TransportLeakageProofs

/-!
# Absolute echo

Adapt EchoProof, RecoveryProof and CalendarOps of FourierGates, with
explicit room and no threshold for k ≥ 2 (and C ≥ 1).

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds FourierGates VolumeComparison PriceSelection
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Filter _root_.Topology MeasureTheory
open SurfaceEnergy.JetCost CircleBounds

namespace Screen
open Nonstandard

def slack (L ε : ℝ) : ℝ :=
  min (min (1/2) (ε/8)) ((ε/4)^2 / ((4*L+1)*(1+8*L*(40*L+1))))

def count (L ε : ℝ) : ℝ := 1 / slack L ε

def ratio (L C ε : ℝ) : ℝ := slack L ε / (2*C)

@[fun_prop] theorem count_ok : Budgeted fun p : ℝ × ℝ => count p.1 p.2 := by
  fun_prop (disch := positivity) [count, slack]

@[fun_prop] theorem ratio_ok : Budgeted fun p : ℝ × ℝ × ℝ => ratio p.1 p.2.1 p.2.2 := by
  fun_prop (disch := positivity) [ratio, slack]

variable {L C ε k : ℝ}

private theorem slack_pos (hL : 0 < L) (he : 0 < ε) : 0 < slack L ε := by
  unfold slack
  positivity

private theorem slack_le : slack L ε ≤ 1/2 := (min_le_left ..).trans (min_le_left ..)

theorem count_pos (hL : 0 < L) (he : 0 < ε) : 0 < count L ε :=
  one_div_pos.mpr (slack_pos hL he)

theorem ratio_pos (hL : 0 < L) (hC : 0 < C) (he : 0 < ε) : 0 < ratio L C ε :=
  div_pos (slack_pos hL he) (by positivity)

private theorem tolerance_le (hL : 0 < L) (he : 0 < ε) :
    tolerance L (slack L ε) ≤ ε / √2 := by
  have t := slack_pos hL he
  have t1 : slack L ε ≤ 1 := slack_le.trans (by norm_num)
  have t2 : slack L ε ≤ ε/8 := (min_le_left ..).trans (min_le_right ..)
  refine le_trans ?_ (div_le_div_of_nonneg_left he.le (by positivity) (show √(2:ℝ) ≤ 2 by norm_num))
  rw [show ε/2 = ε/4 + ε/4 by ring]
  unfold tolerance
  refine add_le_add (by linarith) (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  calc
    _ ≤ (4*L + 1)*(slack L ε + 8*L*((40*L + 1)*slack L ε)) := by gcongr
    _ = slack L ε * ((4*L+1)*(1+8*L*(40*L+1))) := by ring
    _ ≤ _ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)

private theorem recovered [InterpolationSystem] (hL : 0 < L) (hc : 1 ≤ C) (he : 0 < ε) (hk1 : 1 ≤ k) :
    Recovers L C ε 1 k (count L ε) (ratio L C ε) := by
    let := OAI.NumberTheory.Transcendence.PeriodBounds.Whole.Sidecar.holds
    have hk := zero_lt_one.trans_le hk1
    have hC := zero_lt_one.trans_le hc
    let t := slack L ε
    have ht : 0 < t := slack_pos hL he
    have fee := tolerance_le hL he
    intro H θ β S R hH hθ hθ' hβ hh hr
    have hs : 0 < S := hh ▸ Real.rpow_pos_of_pos hk β
    have st : S ≤ C*k :=
      hh.trans_le <| (Real.rpow_le_rpow_of_exponent_le hk1 hβ).trans
        ((Real.rpow_one _).trans_le (le_mul_of_one_le_left hk.le hc))
    refine ⟨hs,st,?_⟩
    intro ι F c _ ax s X G D hd w hw
    obtain ⟨cheap,μ,_,_,lo,hi,len,snap⟩ :=
      CircleBounds.of_prerequisites ax s X w k S (C*k) L R H θ hk hs st hL hr
        ((one_div_pos.mpr ht).trans_le hH) hθ hw
    have charge := budget hL ((div_pos hθ hk).trans_le lo) hs st ht
      (calc
        _ ≤ 2*(t/(2*C))/k * (C*k) := by gcongr; exact hi.trans (by gcongr; exact hθ')
        _ = t := by field_simp)
      ((div_le_div_of_nonneg_right hH hs.le).trans len)
    specialize snap G D hd
    refine ⟨cheap,snap.slices.1,snap.slices.2,fun τ => ⟨snap.outer τ,fun y hy => ?_⟩⟩
    obtain ⟨z,hz⟩ := snap.inner τ
    obtain ⟨_,_,_,_,_,_,bill⟩ := snap.comparison (9*S/10) (by linarith) (by linarith) τ τ y z hy hz
    rw [add_assoc] at bill
    exact rescale hr _ _ (bill.trans (add_le_add le_rfl (charge.trans fee)))

open HodgeEstimate

theorem echoes [InterpolationSystem] (hL : 0 < L) (hc : 1 ≤ C) (ze : 0 < ε)
    {K Pkt : Type} [Field K] [NumberField K] (D : PD K Pkt)
    (t : Ticket D Spin) (c : HodgeEstimate K) (β : ℝ)
    (eq : c.a.S true = c.k ^ β) (ble : β ≤ 1)
    (fits : c.w.Fits c.k (c.a.S true) c.R (count L ε) (ratio L C ε) D.U tick)
    (ec : c.ε = ε/2) : c.Repeats t C L ε := by
    have recov := recovered hL hc ze ((by norm_num : (1:ℝ) ≤ 2).trans c.hk)
    have ht := ratio_pos hL (zero_lt_one.trans_le hc) ze
    intro d near
    obtain ⟨F,v,m,clear,view,mask,full,_,disc⟩ := near
    rw [← m.ultra, ← m.t] at fits
    let p : Pitch F := ⟨mask,Nook.full _ _⟩
    let s : p.Stock := ⟨fun _ => ULift ℕ, fun _ => inferInstance⟩
    have : Mask.Full p.m := full
    have : p.l.Broad := ⟨fun g => Mask.Full.poly (S := mask) g.allowed⟩
    exact phased disc ze (scales s (Nook.Broad.axes _) ze disc recov ble eq ht fits)
      ec m clear view

theorem calendar (hL : 0 < L) (hc : 1 ≤ C) (he : 0 < ε) (hk1 : 1 ≤ k)
    (β : ℝ) (hβ : β ≤ 1) (R : ℝ) (hR : 0 < R) :
    ∃ w : Calendar, w.Due k (k ^ β) R (count L ε) (ratio L C ε) := by
  have hk := zero_lt_one.trans_le hk1
  have cp := zero_lt_one.trans_le hc
  let H := count L ε
  let θ := ratio L C ε
  have two : 2 * θ < H := by
    suffices θ < 1/2 ∧ 1 ≤ H by linarith
    exact ⟨(div_lt_iff₀ (by positivity)).mpr (slack_le.trans_lt (by linarith)),
      (one_le_div (slack_pos hL he)).mpr (slack_le.trans (by norm_num))⟩
  have kh := (Real.rpow_le_rpow_of_exponent_le hk1 hβ).trans_eq (Real.rpow_one _)
  have ht := ratio_pos hL cp he
  have hh := count_pos hL he
  have cut : 1 < H*k/(2*θ*k^β) := by
    rw [one_lt_div (by unfold θ; positivity)]
    exact mul_lt_mul_of_pos_of_nonneg' two kh (by positivity) hh.le
  have ex : ∀ᶠ b in atTop, ∃ p : ℕ+ × ℕ+,
      Pick k (k ^ β) R H θ (tick b) p.1 p.2 := by
    filter_upwards [tick_pos_tendsto.eventually
      (pick_exists hk (by positivity) hR hh ht cut)] with b eb
    obtain ⟨P,m,pm⟩ := eb
    obtain ⟨j,rfl⟩ := pm.round.2.1
    have hp : (1:ℝ) < P := cut.trans_le pm.small
    exact ⟨(⟨P, by exact_mod_cast zero_lt_one.trans hp⟩, ⟨2^j, by positivity⟩), pm⟩
  obtain ⟨p,hp⟩ := ex.choice
  exact ⟨⟨fun b => (p b).1, fun b => (p b).2⟩, hp⟩

end Screen
end OAI.AlgebraicGeometry.ZilberPink.Lengths
