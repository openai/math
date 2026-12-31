module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.MDS.Fair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law.HBLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Local.HBLocal

/-!
# Ordinary horizontal axes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections
open Arith (Coherent)
open Audit
open Toric MDS

namespace HB

variable {B : Base} [Coherent B.R] {w : ℝ} {H : HB B.R w}
  (pos : 0 < w) (h : H.Law)

omit [Coherent B.R] in
private lemma rk' (h : H.Law) (P x) : rk (H.pkt P x) = min w (max x 0) :=
  h.packet_rank ..

/-- Standard horizontal binary axis. -/
def axis (pos : 0 < w) (h : H.Law) : MDS H.E.gen where
  w := w
  pos := pos
  pkt := H.pkt
  mono := h.mono
  mass P x := by
    have t : rk (⊤ : H.E.Cut) = w := (Sb.rk_top ..).trans h.rank
    rw [rk' h,t,div_mul_cancel₀ _ pos.ne']
    change w ⊓ _ = _ ⊔ _
    rw [inf_sup_left,inf_eq_right.mpr pos.le,sup_comm]
  fill s := by
    have g := h.fill _ _ s.inj s.nn s.sum
    simpa only [Finset.sup_eq_iSup,Finset.mem_univ,iSup_true] using g

lemma fair : Fair H.E (axis pos h) where
  rational := h.rational
  quoted {x} hx := by
    change x ∈ Set.Icc 0 w at hx
    refine ⟨fun P => h.rational ..,w*x,fun P => ?_⟩
    change charge H.E (H.pkt P x) ≤ w*x + P.height*(w-x)*rk (H.pkt P x)
    rw [rk' h,max_eq_left hx.1,min_eq_right hx.2,charge]
    have k := h.height P x hx
    rw [(h.rational ..).d_eq,← EReal.coe_neg,EReal.coe_le_coe_iff] at k
    rw [(h.rational ..).d_eq,EReal.toReal_coe]
    linarith only [k]

variable [∀ v : B.R.Place, v.canSpec.Good]

lemma hf (k : Local B H) {F : LField} (v : FinPlace F) :
    HF H.E (axis pos h) v where
  clear := fun _ _ s p d l e => k.fill v l e _ _ p d s.nn s.sum
  contact {P Q} p q {x y} xy _ _ low := by
    let a := axis pos h
    rcases le_total x 0 with hx|hx
    · rw [a.bot _ hx, snap, Arith.Specialization.sp_bot]
      exact bot_le
    rcases le_total y a.w with hy|hy
    · exact k.contact v p q hx xy hy low
    rw [a.top _ hy]
    exact Arith.Specialization.sp_mono _ _ _ _ le_top

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB
