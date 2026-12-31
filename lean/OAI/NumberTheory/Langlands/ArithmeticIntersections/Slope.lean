module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SuccessiveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.LowTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSurvey
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# `transfer:focus-slopes`
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Arith.Bundle

lemma Rational.dNeg_quot_zero {R : Arith} [Coherent R] {A : R.Bundle} {K : A.Cut}
    (hk : A.Rational K) (ha : A.Neutral) {a : ℝ}
    (h : ∀ X ≥ K, ∀ d : ℝ, ↑d ≤ A.d X → d + a * gap ⊤ X ≤ 0) :
    hk.quotBundle.dNeg a = 0 := by
  let B := hk.quotBundle
  apply le_antisymm _ (B.dNeg_nonneg _)
  have he : B.dPlus a = B.degree.capacity ⊤ (-a) := by
    rw [Degree.capacity_top, neg_neg, dPlus_eq_profit]
  change B.dNeg a ≤ 0
  rw [dNeg, sub_nonpos, he]
  apply Degree.capacity_le_of_forall
  intro Y _ d hd
  have hd' : (↑(hk.subbundle.deg + d) : EReal) ≤ A.d (K.proj.pull Y) := by
    rw [hk.d_proj_pull, hk.d_eq_subbundle, EReal.coe_add]
    exact add_le_add le_rfl hd
  have h' := h _ ((K.ker_proj.ge).trans (K.proj.ker_le_pull Y)) _ hd'
  rw [← K.proj.gap_gc, K.proj.push_top, K.proj_epic.range, gap, top_inf_eq, Sb.rk_top] at h'
  change hk.subbundle.deg + d + a * (B.rank - rk Y) ≤ 0 at h'
  have hb : B.deg = -hk.subbundle.deg := hk.quotBundle_deg.trans (by rw [ha.deg, zero_sub])
  rw [hb]
  linarith

end Arith.Bundle

namespace KernelSource.Good

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  [Arith.Ambient R] [Arith.Excess R] [Arith.EvalRank] [GermExactAPI]
  {k : KernelSource R G}

private lemma at_residue (hk : k.Good s m) {v : ℝ}
    {F g : Profile G} (hv : F.mass + g.mass ≤ v) (hf : (k.T v).Rational (k.ker v F))
    {r : ℝ → s.Route} (hr : Sample.Visit r)
    {a : ℝ} (hd : ∀ᶠ n in atTop, a ≤ (r n).duration)
    (hg : ∀ γ : ReturnGerm P, γ.Selected s → ∃ d,
      (∀ᶠ i in γ.filter, (r i.1).depth i.2 = d) ∧ (0 < d →
      γ.bar (k.T v) d (fun n => k.ker v (g.right (tauBack n))) ≤
        γ.bar (k.T v) d fun _ => k.ker v F)) :
    (k.residue v F).dNeg a = 0 := by
  have hv' := (add_nonneg F.mass_nonneg g.mass_nonneg).trans hv
  have ha := hk.source.neutral hv'
  rw [residue_eq hf]
  apply hf.dNeg_quot_zero ha
  intro X hx d hx'
  let A := k.T v
  let Y n := k.ker v (g.right (tauBack n))
  have px : A.Pays (fun _ => X) (fun _ => d) := .exact_of (.of_forall fun _ => hx')
  have py : A.Cheap Y := hk.cheap hv' g
  have pp := py.inf_route px ha hk.sample.sound r (hr.bdd hk.sample)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have pf : ∀ᶠ n in atTop, (r n).fee A (Y n) X ≤ (r n).duration * 0 + ε/2 := by
    refine hr.fee hk.sample A Y (fun _ => X) le_rfl ?_ (half_pos hε)
    intro γ hγ
    obtain ⟨b,he,hle⟩ := hg γ hγ
    refine ⟨b,he, fun hb => ?_⟩
    rw [mul_zero]
    exact (gap_eq_zero.mpr ((hle hb).trans
      ((hγ.good hk.sample.places).bar_mono A b fun _ => hx))).le
  obtain ⟨n,hnd,hj,hnf,Z,_,hnz⟩ :=
    (hd.and ((hk.ker_tauBack hv).and (pf.and (pp _ (half_pos hε))))).exists
  have e : Y n ⊔ X = ⊤ := top_unique (hj.ge.trans
    (sup_le (hx.trans le_sup_right) le_sup_left))
  have h₁ := EReal.coe_nonpos.mp (hnz.trans (ha.nonpos Z))
  have h₂ := (r n).fee_add_saving A hk.sample.sound (Y n) X
  have h₃ : gap (Y n) X = gap ⊤ X := by rw [gap_eq, e, gap, top_inf_eq]
  rw [h₃] at h₂
  linarith only [h₁,h₂,hnf,mul_le_mul_of_nonneg_right hnd (gap_nonneg ⊤ X)]

private lemma laws [T2Space G] [SecondCountableTopology G] [SuccessiveAPI]
    (hk : k.Good s m) : k.FocusSlopeLaws where
  slope hf _ hw := hk.zero_capacity hw hf
  lower {ι l z F v w} h hw hv {x} hx := by
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hw ((div_lt_iff₀ (scale_pos z)).mpr hx))
    obtain ⟨hb₁,hb₂⟩ := max_lt_iff.mp hb
    obtain ⟨U,_,ho,_,hu⟩ := Profile.Cell.exists_mem
      (Filter.univ_mem (f := 𝓝 (1 : TimeGroup G)))
    let g := U.layer (b/U.size)
    have hg : g.mass = b :=
      (U.mass_layer (div_nonneg hb₁.le hu.le)).trans (mul_div_cancel₀ _ hu.ne')
    have hx' : x < scale z * g.mass := by
      rw [hg]; exact (div_lt_iff₀' (scale_pos z)).mp hb₂
    have ht : 0 < w - (0 + g.mass) := by rw [zero_add, hg]; exact sub_pos.mpr hb'
    filter_upwards [hk.survey h (Profile.Cell.lsc_layer ho _) hx',
      hv.eventually (le_mem_nhds hw), h.rational hk.toRankLaws hw hv,
      (hv.sub (h.mass.add_const g.mass)).eventually (le_mem_nhds ht)] with i hi hv hf ht
    obtain ⟨r,hr,hd,hg⟩ := hi hv
    refine at_residue hk (sub_nonneg.mp ht) hf hr hd (fun γ hγ => ?_)
    obtain ⟨d,he,hle⟩ := hg γ hγ
    exact ⟨d,he, fun hd => (hle hd).2⟩

end KernelSource.Good

lemma FocusSlopeAPI.of_input [Arith.EvalRank] [GermExactAPI] [SuccessiveAPI]
    (h : ∀ R : Arith, R.Excess) : FocusSlopeAPI where
  focusSlope {G} _ _ _ _ _ _ _ _ {R} _ _ _ _ _ hk := by
    have := h R
    exact KernelSource.Good.laws hk

end OAI.NumberTheory.Langlands.ArithmeticIntersections
