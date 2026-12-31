module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Tailor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TwistSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway

/-! TwistAPI proof. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB

open ArithmeticIntersections Arith Shutter
open scoped Ac
variable {B : Base} {G : Type} [Finite G] {w : ℝ} {H : HB B.R w}
  (h : H.Law) {S : SectorRay B G} {c : ℝ} {L : Form H.E.gen}

variable [Coherent B.R]

private lemma neutral_iff (A : B.R.Bundle) : A.hn = 0 ↔ A.Neutral := by
  apply A.degree.hn_eq_zero_iff.trans
  unfold Degree.Neutral
  rw [Bundle.degree_apply, Bundle.d_top, EReal.coe_eq_zero]
  exact ⟨fun ⟨ha,hb⟩ => ⟨hb,ha⟩, fun h => ⟨h.nonpos,h.deg⟩⟩

include h

lemma Gauge.neutral (g : H.Gauge S c L) (ok : S.Good) : L.rep.Neutral := by
  let u := H.E.hn
  let z := L.rep.hn
  have eq (s t) (l : s < t) :
      (aid H.E.gen).Sends (u.ge t) (z.ge s) ∧ (aid H.E.gen).Sends (z.ge t) (u.ge s) := by
    obtain ⟨d,dp,small⟩ := ok.tiny c (sub_pos.mpr l)
    refine h.slice_induction dp
      (fun f => f.Sends (u.ge t) (z.ge s) ∧ f.Sends (z.ge t) (u.ge s))
      (fun i b n => ?_)
      (fun _ _ p q => ⟨
        fun x hx => by rw [Mor.add_apply]; exact Sb.add_mem _ (p.1 hx) (q.1 hx),
        fun x hx => by rw [Mor.add_apply]; exact Sb.add_mem _ (p.2 hx) (q.2 hx)⟩)
    obtain ⟨ll,uu⟩ := small _ _ i.ok n
    rw [←Twist.deg_neg] at ll
    exact ⟨Mor.sends_iff_push.mpr <|
             le_trans ((g.down b.1 i.ok b.2).hn t) (z.ge_antitone (by linarith)),
           Mor.sends_iff_push.mpr <|
             le_trans ((g.up b.1 i.ok b.2).hn t) (u.ge_antitone (by linarith))⟩
  have j : u = z := by
    refine Score.ext (funext fun t => ?_)
    refine le_antisymm ?_ ?_
    · rw [z.ge_eq t]; exact le_iInf₂ fun s l => Mor.sends_aid_iff.mp (eq s t l).1
    · rw [u.ge_eq t]; exact le_iInf₂ fun s l => Mor.sends_aid_iff.mp (eq s t l).2
  exact (neutral_iff _).mp (j.symm.trans ((neutral_iff _).mpr h.neutral))

variable [B.R.Complete]

lemma Gauge.spans (g : H.Gauge S c L) (ok : S.Good) : h.Spans S c L := by
  obtain ⟨M,m⟩ := h.produce S c
  rcases (Law.Spans.minimal h m g).eq_or_lt with e|e
  · exact e ▸ m
  have bad : M.rep.deg < L.rep.deg := Form.deg_lt_of_lt e
  rw [((Law.Spans.gauge h m).neutral h ok).deg,(g.neutral h ok).deg] at bad
  exact False.elim (lt_irrefl _ bad)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB

end

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
namespace HB.Law
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.Valid] {G : Type} [Finite G] {w : ℝ} {H : HB B.R w}
  (h : H.Law) {S : SectorRay B G} (ok : S.Good) (c : ℝ)

include h in
private lemma choice : H.Gauge S c (H.gaugeForm S c) := by
  obtain ⟨L,p⟩ := h.produce S c
  unfold gaugeForm
  split
  · exact Exists.choose_spec _
  · rename_i t
    exact False.elim (t ⟨L,p.gauge h⟩)

include h ok
theorem finish : H.Translation S c where
  gauge := by
    unfold twist
    rw [Form.form_rep]
    exact choice h c
  neutral := (choice h (S := S) c).neutral h ok
  integral_head x :=
    ((choice h (S := S) c).spans h ok).endomorphism h _ (h.integral_head x) (fun _ => h.head_comm ..)
  integral_rot ζ :=
    ((choice h (S := S) c).spans h ok).endomorphism h _ (h.integral_rot ζ) (fun _ => h.rot_comm_head ..)
  mirror {q} n := by
    have cop := B.coprime_prime n
    have u := (choice h (S := S) c).up le_rfl h.nn le_rfl
    have l := (choice h (S := S) c).down le_rfl h.nn le_rfl
    rw [h.slice_all,SectorRay.upper] at u
    rw [h.slice_all,SectorRay.lower,←map_neg] at l
    have send {A D : B.R.Bundle} {f : Mor A.gen D.gen} {x}
        (k : A.Budget D f (S.hem x)) : (B.prime q).Printable A D f := by
      obtain ⟨b,j,k'⟩ := ok.hem_bounded x
      exact ⟨_,cop.twist_away j,k.mono k'⟩
    exact ⟨send u, send l⟩

public theorem unique {L K' : Form H.E.gen}
    (a : H.Gauge S c L) (b : H.Gauge S c K') : L = K' :=
  le_antisymm (Spans.minimal h (a.spans h ok) b) (Spans.minimal h (b.spans h ok) a)

end HB.Law

public theorem twistAPI : TwistAPI where
  translation h ok := HB.Law.finish h ok

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
