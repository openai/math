module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Reindex
public import OAI.NumberTheory.Langlands.ED.Mirror

/-!
# Relabeling the K0 scalar on either sheet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG ED

variable [Curve] [OriginData] [CurveLaw] [LineData] [Division] [Realize]
  [FramedLaw] [Division.Laws] [MirrorLaw]

/-- With one `K0` embedding used in the framing machinery and a second
(possibly different) one used for points, frames transport, up to choice
of the Gaussian turn. -/
theorem relabel {k : Type} [Field k] (β α : Algebra K0 k) :
    (@Points.FramedReady _ _ k _ α (canonicalAt β) ∧ α.algebraMap K0.I = β.algebraMap K0.I) ∨
    (@Points.FramedReady _ _ k _ α (canonicalAt β).reverse ∧ α.algebraMap K0.I ≠ β.algebraMap K0.I) := by
  let r := canonicalReceiver β
  obtain ⟨e,h⟩ := MirrorLaw.mirror (α.algebraMap) β.algebraMap
  obtain ⟨d⟩ := h.line
  have L : Nonempty ((L2 k).sheaf ≅ (r.L.pull e.hom).sheaf) := ⟨QC.tensorIso d d⟩
  by_cases s : α.algebraMap K0.I = β.algebraMap K0.I
  · exact .inl ⟨toReceiver _ r e h.add (fun x => h.smul s gi x) L, s⟩
  · refine .inr ⟨toReceiver _ r.reverse e h.add ?_ L, s⟩
    intro R x
    have hh := h.conj s gi x
    rw [show star gi = -gi from rfl, neg_smul] at hh
    exact hh

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
