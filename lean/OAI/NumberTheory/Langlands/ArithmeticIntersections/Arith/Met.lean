module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionPersistence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Persistence of the metric axioms, density and trimming

For semicontinuity on a completed form, at any cut we can choose
an old form sufficiently close that its cut degree at that point
plus the distance is still below the test bound. Then we have
upper bounds through that old form for all nearby cuts.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {R : Arith} {X Y : R.G}

lemma Form.d_le_add_edist {L M : Form X} (h : edist L M < ⊤) (p : Sb X) :
    L.d p ≤ M.d p + ↑(edist L M).toReal :=
  (Form.d_le_add_pole h p).trans
    (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
      (ENNReal.toReal_mono h.ne (Form.pole_aid_le_edist ..))))

namespace FormCompletion

lemma form_tensor (Q : R.FormCompletion) (L : Form X) (M : Form Y) :
    Q.form (L.tensor M) = (Q.form L).tensor (Q.form M) :=
  (Q.incl.form_tensor L M).trans (Form.reframe_refl _)

namespace Valid

variable {Q : R.FormCompletion} (h : Q.Valid)
include h

lemma old_degree (L : Form X) (p : Sb X) :
    (Q.form L).d p = L.d p :=
  ((Q.incl.bundle L.rep).d_form _).trans (h.d_bundle L.rep p)

variable {Z : Q.S.G}

lemma near_old (L : Form Z) :
    ∃ M : Form (R := R) Z, edist L (Q.form M) < ⊤ := by
  exact (h.dense Z).exists_mem_open
    (isOpen_lt (continuous_const.edist continuous_id) continuous_const)
    ⟨L,show edist L L < ⊤ by simp⟩

lemma pass_coherent [R.Coherent] : Q.S.Coherent where
  toLengthComplete := inferInstanceAs (LengthComplete R.G)
  bounded A := by
    obtain ⟨L,hL⟩ := h.near_old A.form
    obtain ⟨c,hc⟩ := Coherent.bounded L.rep
    refine ⟨c + (edist A.form (Q.form L)).toReal, fun p => ?_⟩
    rw [EReal.coe_add, ← A.d_form]
    refine (Form.d_le_add_edist hL p).trans ?_
    rw [h.old_degree]
    exact add_le_add (hc p) le_rfl
  usc A := by
    intro p b hb
    obtain ⟨d,hd,hdb⟩ := EReal.exists_between_coe_real hb
    obtain ⟨c,hc,hcd⟩ := EReal.exists_between_coe_real hd
    rw [← A.d_form] at hc
    have pos := ENNReal.ofReal_pos.mpr (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hcd))
    obtain ⟨L,hn,he⟩ := (h.dense _).exists_mem_open
      ((isOpen_lt (Form.continuous_d p) continuous_const).inter
        (isOpen_lt (continuous_const.edist continuous_id) continuous_const))
      ⟨A.form, hc, show edist A.form A.form < ENNReal.ofReal (d-c) by simpa using pos⟩
    change (Q.form L).d p < c at hn
    rw [h.old_degree] at hn
    change edist A.form (Q.form L) < _ at he
    refine (Coherent.usc L.rep p _ hn).mono fun q hq => ?_
    change L.d q < c at hq
    rw [← A.d_form]
    refine (Form.d_le_add_edist (he.trans ENNReal.ofReal_lt_top) q).trans_lt ?_
    rw [h.old_degree]
    refine lt_of_le_of_lt (add_le_add (show L.d q ≤ c from hq.le) le_rfl) ?_
    rw [← EReal.coe_add]
    exact (EReal.coe_lt_coe_iff.mpr (lt_sub_iff_add_lt'.mp
      ((ENNReal.lt_ofReal_iff_toReal_lt (he.trans ENNReal.ofReal_lt_top).ne).mp he))).trans hdb

lemma pass_dense [R.IsDense] : Q.S.IsDense where
  dense A := by
    obtain ⟨L,hL⟩ := h.near_old A.form
    refine L.rep.dense.mono fun p hp => ?_
    refine Bundle.d_ne_bot.mp ?_
    rw [← A.d_form, Form.d_ne_bot, Form.rational_iff_of_edist_lt hL, ← Form.d_ne_bot,
      h.old_degree]
    exact Bundle.d_ne_bot.mpr hp

omit h in
lemma pass_trimmed [R.Trimmed] : Q.S.Trimmed where
  generated X := by
    obtain ⟨A,p,g,hg⟩ := Trimmed.generated (R := R) X
    exact ⟨Q.incl.bundle A,p,g,hg⟩

end Valid
end FormCompletion
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
