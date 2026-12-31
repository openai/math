module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Braidwater
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Hardy

/-! Single horizontal width, translated externally. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith ArithmeticIntersections.Toric
open scoped Ac

variable {B : Base} [Venue B]
variable {X Y Z : B.R.Bundle}

open FundamentalCurve.Toric
variable {H : Axes B.R} {D : BrPkt H} {w : ℝ}


structure Ferryboat (H : Axes B.R) (w : ℝ) : Prop where
  wide : 1 ≤ w
  law : (H w).Law
  loc : HB.Local B (H w)

namespace Ferryboat
variable (h : Ferryboat H w)

omit [Venue B] in
include h in lemma pos : 0 < w := lt_of_lt_of_le zero_lt_one h.wide
omit [Venue B] in
include h in lemma rank : (H w).E.rank = w := h.law.rank

def frame : Rack (H w).E.gen Unit where
  ax _ := HB.axis h.pos h.law
  cross _ _ n := False.elim (n (Subsingleton.elim ..))

abbrev sign := Motif.plain h.frame

lemma one (P t) : h.sign.span P t = (H w).pkt (P ()) t :=
  Rapids.solo_plain ..

lemma tuned : Tuned (H w).E h.frame :=
  fun _ => HB.ready h.pos h.law h.loc

lemma roll : h.sign.Rolls :=
  fun p => ⟨_,h.law.integral_rot (p ()),fun _ => by
    rw [h.one,h.one,h.law.rot_pkt]
    simp [Motif.root,Site.ofDyad,Site.rotate]⟩

lemma seam {G : Type} [Fintype G] {S : SectorRay B G}
    {c : ℝ} (k : (H w).Translation S c) :
    Seam S (H w).E ((H w).twist S c) (.refl _) h.frame (fun _ => c) := by
  refine ⟨h.law.neutral,k.neutral,fun n => (k.mirror n).symm,h.tuned,
    HB.tuck h.law k.toTwistLaw, fun _ => HB.axis_stays h.pos h.law, ?_⟩
  intro i _ _ a
  rw [SectorRay.rate,Fintype.sum_unique]
  exact HB.wink h.pos h.law k.toTwistLaw i (a ())


lemma origin (t) (l : t ≤ w) :
    Comp.Bill (H w).E (h.sign.span (Motif.root 1) t) ((H w).E.rank * w) := by
  rw [h.one,h.rank]
  rw [Bill,EReal.coe_neg,EReal.neg_le]
  rcases le_total 0 t with p|p
  · have j := h.law.height (.ofDyad 1) t ⟨p,l⟩
    rw [Site.height_ofDyad,mul_zero,zero_add] at j
    exact j.trans (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left l h.pos.le))
  · rw [show (H w).pkt (Motif.root 1 ()) t = ⊥ from (h.frame.ax ()).bot _ p]
    rw [Bundle.d_bot,neg_zero]
    exact EReal.coe_nonneg.mpr (mul_nonneg h.pos.le h.pos.le)


include h in lemma good [B.Regular] [GroupingKit B.R] (s : Span B) (n : 5 ≤ s.r.val) :
    (lag H w).Good s where
  mono P _ _ l := h.law.mono _ (mul_le_mul_of_nonneg_right l h.pos.le)
  measure P {_} l u := by
    rw [rank h]
    refine (h.law.packet_rank P _).trans ?_
    rw [max_eq_left (mul_nonneg l h.pos.le),
      min_eq_right (mul_le_of_le_one_left h.pos.le u)]
  rat _ _ := h.law.rational ..
  fill {ι} _ {P d} dot j l sum := by
    obtain ⟨m,k⟩ := (Filter.eventually_all.mpr (fun i => over_site (P i))).exists
    rw [←Finset.sup_univ_eq_iSup]
    exact deep_fill (sea m) (fun v e => h.loc.fill v _ _ P (fun i => d i*w) k
      (fun i r u => (dot i).dist (dot r) (k i) (k r) (j.ne u) v (by rw [e]; omega))
      (fun i => mul_nonneg (l i) h.pos.le) (by rw [←Finset.sum_mul,sum,one_mul]))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Ferryboat
