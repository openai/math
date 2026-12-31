module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.Relay
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.WalkCompare
import OAI.NumberTheory.Langlands.PP.IsoMore
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.Transport

/-! Reading a split and a lower bound at full width. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Shows
open Slot _root_.MeasureTheory
open scoped Ac
variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : NNReal} {j : Arc S T Ω} {d : Ω → ℝ} {p : Ω → ℝ → WinRead S}
    (h : j.Shows μ w d p) (hf : ∫ z, d z ∂μ = w)
    {E Z : C} {K : S.pred Z} {β : Mor E Z}

include h hf

lemma split_flip (hs : ∀ᵐ z ∂μ, Split (p z (d z)).toRawPP β ((p z (d z)).sp K)) :
    Split S.toRawPP (T w ◁ₐ β) (S.map (tBraid _ _).hom (j.wCut w d K)) := by
  obtain ⟨W⟩ := h.walk_zero
  have c := W.cut K
  rw [h.gCut_zero] at c
  constructor
  · have e := W.eq_of_ae (W.pre β c) (W.bot E) (hs.mono fun _ t => t.ker)
    rw [h.den_zero, inf_top_eq, h.den_bot hf] at e
    rw [← S.map_hom_pre _ _ (tBraid_nat ..), e, S.map_bot]
  · have e := W.eq_of_ae (W.sup c (W.map β (W.top E))) (W.top Z)
      (hs.mono fun _ t => t.fills)
    simp only [h.den_bot hf, h.den_zero, sup_bot_eq] at e
    replace e := congrArg (S.map (tBraid _ _).hom) e
    rwa [S.map_sup, S.map_hom_map _ _ (tBraid_nat ..), S.map_hom_top, S.map_hom_top] at e

lemma read_lower (β : Mor E Z) {α : Mor E Z} {s : ℝ}
    (hu : ∀ᵐ z ∂μ, (p z (d z)).mark s Z ≤ (p z (d z)).sp K ⊔ (p z (d z)).map α ⊤)
    {m : Ω → ℝ} (im : Integrable m μ)
    (hm : ∀ᵐ z ∂μ, m z ≤ rk ((p z (d z)).mark s E)) :
    j.mult * (∫ z, m z ∂μ) ≤
      rk (S.pre (T w ◁ₐ β) (S.map (tBraid _ _).hom (j.wCut w d K) ⊔ S.map (T w ◁ₐ α) ⊤)) := by
  obtain ⟨W⟩ := h.walk_zero
  have r := W.pre β (W.sup (W.cut K) (W.map α (W.top E)))
  rw [h.gCut_zero, h.den_zero, h.den_bot hf, sup_bot_eq, inf_top_eq] at r
  rw [← S.map_hom_top (tBraid E _), ← S.map_hom_map _ _ (tBraid_nat ..), ← S.map_sup,
    ← S.map_hom_pre _ _ (tBraid_nat ..), S.rk_map_hom, W.rank r, h.den_bot hf,
    S.rk_bot, add_zero]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae im (W.integrable r) ?_) h.mult_pos.le
  filter_upwards [hu, hm] with z hz hz'
  exact hz'.trans (rk_mono ((p z (d z)).map_le_iff.mp
    ((((p z (d z)).mark s).stable β).trans hz)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Arc.Shows
