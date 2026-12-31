module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Focus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Show.Stable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.QueryRoll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total

/-!
# Reduction to one quote
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open scoped NNRat
variable {c : LocalScene p N} {H T B : Type} [Finite L]

lemma Show.stamp_legal (sh : Show c L H T) (s : T → ℝ) :
    (sh.stamp s).Legal sh.base.osc := sh.legal

variable {sh : Show c L H T}
variable (u : B → H → QpBar p) (s : B → T → ℝ) (a : B)

private lemma Focus.good (f : Focus sh) (bg : Probe.atom f.bg ≤ sh.cash) (h : sh.Rolled f.theme)
    (hl : ((f.snap u s a).draw a).Legal sh.base.osc) :
    f.Good u s a := by
  refine ⟨⟨fun _ => sh.kit_good, fun b => ?_, fun _ => hl⟩, h.affine, fun b => ?_⟩
  · obtain ⟨w,hw,eq⟩ := h.eqn (s b)
    change (f.theme.stamp (s b)).Legal sh.base.osc
    rw [eq]
    exact (hw.mono Set.subset_union_left).roll_legal
      (sh.kit_good (u := u b)).legal (sh.stamp_legal _)
  · obtain ⟨w,hw,eq⟩ := h.eqn (s b)
    apply Probe.price_mono
    change Probe.atom f.bg * bill c _ (f.theme.stamp (s b)) ≤ sh.cash * _
    rw [eq]
    exact mul_le_mul' bg (bill_roll_le (hw.mono Set.subset_union_left))

lemma Show.pay_le [Process] [Helpers] {limit : EReal}
    (term : ∀ f : Focus sh, f.Good u s a →
      ((f.snap u s a).target a).price ≤ limit) :
    sh.pay (u a) (s a) ≤ limit := by
  rw [pay, total, ← Probe.iSup_atoms sh.cash, Probe.iSup_mul, Probe.price_iSup]
  refine iSup_le ?_
  rintro ⟨bg,hbg⟩
  unfold bill Frame.quote Frame.damp
  simp only [Probe.mul_iSup, Probe.price_iSup]
  refine iSup₂_le fun w hw => iSup_le fun cap => ?_
  obtain ⟨f,rfl,rfl,h,e⟩ := from_roll u s a bg cap hw
  have legal := hw.roll_legal sh.kit_good.legal (sh.stamp_legal (s a))
  rw [Frame.cap_same c.readerLaw _ _ sh.kit_good.toValid legal e]
  exact term f (f.good u s a hbg h (e.legal.mp legal))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
