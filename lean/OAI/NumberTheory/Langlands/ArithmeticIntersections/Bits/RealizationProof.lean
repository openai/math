module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Assembly
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits.Evaluation.RealizationStatement

/-!
# Evaluation and pasting, package
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped _root_.Topology ENNReal

open Arith Place

theorem evaluation_of [HullAPI] [QExtendAPI] [QevalAPI] [LMS.RevalueAPI.{0}]
    [LMS.HaveSections.{0,0}] [LMS.HaveAggregation.{0,0}]
    [LMS.CompletionTheory.{0}] {R : Arith} {Λ : Cardinal}
    (hc : R.EC Λ) (hr : R.Abounds) (v : R.Place) :
    Evaluation v Λ := by
  have := hc.full
  have hu : ∀ e : v.Eval, e.system.UnitScalar := QevalAPI.unit
  have hp := QevalAPI.paste hc hr v
  have hb := v.allBounded
  refine {
    clopen := ?_
    basis := hp.exists_clopen_subset hb
    bits := law_fair hc hr v
    paste := hp
    actual := exists_pt_iff
    exact_paste := ?_
    continuous := fun x hx => v.sections.continuous_rk (hb hx)
    scalar := hu
    iso := v.sections.isometry_unitVar hu
    surj := (v.sections.scalars_iff_surjective_unitVar hu).mp (hp.scalars hu)
    order := v.sections.le_iff_unitVar hu
    tensor := v.sections.unitVar_mul hu }
  · intro e he
    obtain ⟨c,hc,ec⟩ := hp.clopen hb he
    have sub {c d} (hc : IsClopen c) (hd : IsClopen d) (h : c =ᵐ[v.law] d) :
        c ⊆ d := by
      apply Set.sdiff_eq_empty.mp
      apply ((hc.isOpen.sdiff hd.isClosed).ae_eq_empty_iff_eq (μ := v.law)).mp
      simpa using h.diff (EventuallyEq.refl _ d)
    exact ⟨c, ⟨hc,ec⟩, fun d ⟨hd,ed⟩ =>
      Set.Subset.antisymm (sub hd hc (ed.symm.trans ec)) (sub hc hd (ec.symm.trans ed))⟩
  · intro A x y e _ he
    obtain ⟨z,hz,ez⟩ := hp.paste_good hb x.good_pt y.good_pt he
    have hz' : z ∈ Set.Icc (x ⊓ y).pt (x ⊔ y).pt := by
      rw [Set.mem_Icc, Lat.pt_inf, Lat.pt_sup,
        v.sections.le_iff_rep, v.sections.le_iff_rep z]
      constructor
      · refine .of_forall fun i => ?_
        rw [x.good_pt.rep_inf y.good_pt, ez]
        split
        · exact inf_le_left
        · exact inf_le_right
      · refine .of_forall fun i => ?_
        rw [x.good_pt.rep_sup y.good_pt, ez]
        split
        · exact le_sup_left
        · exact le_sup_right
    obtain ⟨a,_,rfl⟩ := (image_pt_Icc ..).ge hz'
    exact ⟨a, fun i => by simpa only [Lat.rep_pt] using ez i⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
