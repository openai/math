module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.SegmentSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricDegree

/-! Nonexpansive on a fixed segment -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment

variable {R : Arith} {X Y : R.G} {L L' : Form X} {M M' : Form Y}
    {q : Sq X Y}

private theorem le_edist (h : L.Segment M q) (h' : L'.Segment M' q)
    (hle : L ≤ L') :
    edist M M' ≤ edist L L' := by
  have hm : M ≤ M' := (Form.le_iff ..).mpr
    (h.descend h' q.square_aid ((Form.le_iff ..).mp hle))
  rw [edist_of_le hm, edist_of_le hle]
  apply ENNReal.ofReal_le_ofReal
  have k := d_le_add hle (q.pull ⊤)
  rw [h.d_pull, h'.d_pull, d_top, d_top, add_assoc, ← EReal.coe_add] at k
  have t := (add_le_add (d_mono hle q.lo) le_rfl).trans k
  rw [← EReal.coe_toReal (L.d_ne_top _) h.lo, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at t
  linarith

public theorem has_neighbor (h : L.Segment M q) (hd : edist L L' < ⊤) :
    ∃ N, L'.Segment N q :=
  L'.exists_segment q
    (d_ne_bot.mpr ((rational_iff_of_edist_lt hd _).mp (d_ne_bot.mp h.lo)))
    (d_ne_bot.mpr ((rational_iff_of_edist_lt hd _).mp (d_ne_bot.mp h.hi)))

public theorem contract (h : L.Segment M q) (h' : L'.Segment M' q) :
    edist M M' ≤ edist L L' := by
  by_cases hd : edist L L' = ⊤
  · rw [hd]; exact le_top
  obtain ⟨K,hK⟩ := exists_glb_of_edist_lt (lt_top_iff_ne_top.mpr hd)
  have kl : K ≤ L := hK.1 (by simp)
  obtain ⟨N,hN⟩ := h.has_neighbor (show edist L K < ⊤ by rw [edist_comm]; exact edist_lt_of_le kl)
  rw [edist_glb hK]
  refine (edist_triangle M N M').trans (add_le_add ?_ (hN.le_edist h' (hK.1 (by simp))))
  rw [edist_comm]
  exact hN.le_edist h kl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
