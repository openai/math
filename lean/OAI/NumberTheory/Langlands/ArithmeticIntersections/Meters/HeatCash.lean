module

import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.Digit.WideGraph
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.JointJensenOnCurves
import OAI.NumberTheory.Langlands.LMS.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel.Coupon
public import OAI.NumberTheory.Langlands.MarkLimits
public import OAI.NumberTheory.Langlands.Jensen.MarkMotion

/-! # Cash heat coupons as debts or as marks -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open PosModel Digit Rack Jensen BLine Filter

variable [NatTransferWorks.{0,0}]

section

variable {p : Nat.Primes} {C : Ac.{0}} [Tensor C] [Rows C] {T : LMS C} {A : Row C}
variable {V : Set (BLine (Tilt p (Cp p)))} {g : Gens T (Tilt p (Cp p))}
variable {x : Tilt p (Cp p) → T A} {f : Tilt p (Cp p) → ℝ} {d r : ℝ}

private lemma redeem (hv : IsOpen V)
    (h : ∀ ε > 0, ∃ q, MarkOn T V g q ∧ ∀ z, dist (q z) (x z) < ε) :
    MarkOn T V g x :=
  .of_approx hv fun _ hB ε hε =>
    let ⟨q,a,b⟩ := h ε hε
    ⟨q,a.mono hB,fun z _ => by rw [dist_comm]; exact (b z).le⟩

lemma redeem_mark [DeleteAPI.{0,0}] [MarkGeoAPI.{0,0}] [T.Pure] (hv : IsOpen V)
    (h : Coupon T V g r x f d) (hf : HarmOn V f) :
    MarkOn T V g x := by
  obtain ⟨_,_,y,q,σ,ξ,c,hm,hb,hr,hk,_⟩ := h
  have hq : HarmOn V (fun z => ξ.busemann 0 (q z)) :=
    (hf.add (harmOn_const c)).congr fun _ hz =>
      (tendsto_comap.eventually (hv.eventually_mem hz)).mono fun _ he => (hb _ he).symm
  refine MarkOn.delete (y := y) ?_ hv (fun _ hz => LMS.Pure.centered _ (hk _ hz))
  exact ((((redeem hv hm).ray_const ξ 0 hq r).act σ.symm).congr hv fun z hz => by
    simp [hr z hz])

lemma redeem_debt (hv : IsOpen V) (hp : 0 ≤ r) (h : Coupon T V g r x f d) :
    DebtOn T V g x (fun z => r * f z) d := by
  obtain ⟨_,_,y,q,σ,ξ,c,hm,hb,hr,hk,hd⟩ := h
  have mq := redeem hv hm
  have reg : RegOn V (fun z => ξ.busemann 0 (q z)) :=
    mq.reg.busemann _ fun _ _ => .const _
  intro b hi j
  have rd := (Debt.heat (mq.mark hi j) ξ hp).act σ.symm
  rw [show (fun z : b.Sample => T.act σ.symm (ξ.ray (q z) r)) =
      fun z : b.Sample => T.mul (x z) (y z) from funext fun z => by simp [hr _ (hi z.2)]] at rd
  have yd := rd.erase (fun z w => (hk _ (hi z.2)).trans (hk _ (hi w.2)).symm)
    (fun z w => hd _ (hi z.2) _ (hi w.2))
  rw [zero_add] at yd
  rw [show (fun z : b.Sample => r * f z) =
      fun z : b.Sample => r * ξ.busemann 0 (q z) - r*c from funext fun z => by
        rw [hb _ (hi z.2)]; ring]
  apply yd.change
  · exact ((reg.hasBound_sample hi).const_mul _).sub (.const _)
  · rw [Mean.sub,Mean.const]; ring

end

variable [RowAPI]

theorem mkPosMotionAPI [DeleteAPI.{0,0}] [MarkGeoAPI.{0,0}]
    (cv : LMS.ConvolutionAPI.{0}) : PosMotionAPI where
  mark {p C _ _ T} ht {_ _} hm {_ _} hv _ {_} _ hr D _ {_ a _} hu hc ha hb t ht' := by
    obtain ⟨e,b,hw⟩ := hu.withSpread (ha.trans hb)
    have := (cv T).mp ht
    apply redeem_mark hv (lease hm hr (D := D) hw (r := t + a) ?_ ?_ ?_) (hc.const_mul _)
    all_goals linarith

theorem mkGraphDebt : GraphDebt where
  debt {p C _ _ T} _ {_ w} hm {_ _} hv _ {_} _ hr D _ {U _ _ e _} hu ha hb r hw t ht := by
    have hp : 0 ≤ r := by linarith
    rw [show (fun z => e.sign * w * r * (physical p D).cost (U z)) =
      fun z => r * (e.sign * w * (physical p D).cost (U z)) from funext fun z => by ring]
    exact redeem_debt hv hp (lease hm hr hu hp hw ht.le)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
