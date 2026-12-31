module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law.SliceHead
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.SectorRay.Hem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormGenerate

/-!
# Generating the twist
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB

open ArithmeticIntersections Arith Shutter
open scoped Ac
variable {B : Base} {G : Type} [Finite G] {w : ℝ} {H : HB B.R w}
  (h : H.Law) {S : SectorRay B G} {c : ℝ} {L : Form H.E.gen}

namespace Gauge

lemma down (g : H.Gauge S c L) {a b} (x : 0 ≤ a) (y : a ≤ b) (z : b ≤ w) :
    H.E.Budget L.rep (H.slice a b) (-S.lower c a b) := by
  rw [← zero_sub,← Bundle.budget_twist_left,Bundle.budget_zero,
    ←Bundle.integral_form,Bundle.form_twist,Form.form_rep]
  exact g.lower _ _ x y z

lemma up (g : H.Gauge S c L) {a b} (x : 0 ≤ a) (y : a ≤ b) (z : b ≤ w) :
    L.rep.Budget H.E (H.slice a b) (S.upper c a b) := by
  rw [Bundle.budget_form_iff,Form.form_rep]
  exact g.upper _ _ x y z

end Gauge

namespace Law

variable (S c)

def linen (i : {i // i ≤ h.belt}) : Form.Dart H.E.gen where
  src := H.E.gen
  fee := (S.lower c i.val.lo i.val.hi).form +ᵥ H.E.form
  map := H.slice i.val.lo i.val.hi

abbrev Spans (L) := Form.DartSpans ((S.lower c 0 w).form +ᵥ H.E.form) (h.linen S c) L

lemma Spans.minimal {S : SectorRay B G} {c} (p : h.Spans S c L) {M} (g : H.Gauge S c M) :
    L ≤ M :=
  p.le (by rw [Form.le_iff,←h.slice_all]; exact g.lower _ _ le_rfl h.nn le_rfl)
    (fun i => g.lower _ _ i.prop.1 i.val.ok i.prop.2)

include h in
lemma slice_integral (a b) : H.E.form.Integral H.E.form (H.slice a b) := by
  rw [Bundle.integral_form, slice]
  obtain ⟨x,e⟩ := h.integral_head a
  obtain ⟨y,f⟩ := h.integral_head b
  exact ⟨y-x,by rw [Bundle.map_sub,e,f]⟩

lemma produce [B.R.Complete] :
    ∃ L, h.Spans S c L :=
  Form.exists_spans (L := ((S.upper c 0 w).form +ᵥ H.E.form))
    (Form.vadd_mono (S.fees c le_rfl h.nn le_rfl h.nn) le_rfl)
    (fun i => (h.slice_integral ..).vadd
      (S.fees c le_rfl i.val.ok i.prop.1 (i.val.ok.trans i.prop.2)))

variable {S c}

lemma Spans.gauge (p : h.Spans S c L) : H.Gauge S c L where
  lower a b x y z := p.mem ⟨⟨a,b,y⟩,x,z⟩
  upper a b x y z := by
    refine p.test ((h.slice_integral ..).vadd (S.fees c x (y.trans z) le_rfl y)) ?_
    rintro ⟨⟨u,v,d⟩,_⟩
    change Form.Integral _ _ (H.slice u v ≫ₐ _)
    by_cases g : v ≤ a ∨ b ≤ u
    · rw [h.slice_disj d y g]
      exact Bundle.integral_zero ..

    push Not at g
    exact ((h.slice_integral ..).seq (h.slice_integral ..)).vadd
      (S.fees c (le_max_left ..) (max_le d g.1.le) (le_max_right ..) (max_le g.2.le y))

include h in
lemma Spans.endomorphism (p : h.Spans S c L) (f : Mor H.E.gen H.E.gen)
    (hf : H.E.Integral H.E f) (sq : ∀ x, H.head x ≫ₐ f = f ≫ₐ H.head x) :
    L.Integral L f := by
  rw [←Bundle.integral_form] at hf
  refine p.test ?_ (fun i => ?_)
  · rw [←Mor.seq_aid f]
    exact (hf.vadd le_rfl).seq ((Form.le_iff ..).mp p.floor)
  · have e : (h.linen S c i).map ≫ₐ f = f ≫ₐ (h.linen S c i).map := by
      change H.slice _ _ ≫ₐ _ = _ ≫ₐ H.slice _ _
      rw [slice,Mor.sub_seq,Mor.seq_sub,sq,sq]
    rw [e]
    exact (hf.vadd le_rfl).seq (p.mem i)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law
