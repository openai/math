module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.LawService
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.RectTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.StarTask
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Exhaust
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.ProbeCouple
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Project
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.PairGrid
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.OptSplit
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Low

/-!
# Volume law assembly
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open OAI.NumberTheory.HeckeWeil.AR Sheet Filter MeasureTheory
open scoped Topology

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}

namespace Weaver.Link

lemma shrinkLaw (h : L.Link R S) : S.ShrinkLaw where
  raw_shrink B _ :=
    h.tendsto_raw (E := fun n => (B.shrink n).profile G) (F := B.profile G)
      (fun _ => Edges.profile_lsc _ _)
      (fun i j => (B i j).monotone_profile_shrink G)
      (fun i j => (B i j).tendsto_profile_shrink)
      tendsto_const_nhds

lemma focus [C08.CoreTheory] [C08.PriceTheory]
    [W.Scaled] [R.Law] [R.HasTapes] [S.Basic]
    (h : L.Link R S) {w : ℝ} (hw : 0 < w) :
    ∃ F : ℕ → Profile G,
      (∀ᶠ i in atTop, S.regular (F i) ∧ 0 < (F i).mass) ∧
      (∀ ε > 0, ∀ᶠ i in atTop, (F i).ThinAt 1 ε) ∧
      Tendsto (fun i => (F i).mass) atTop (𝓝 0) ∧
      Tendsto (fun i => (F i).comass / (F i).mass) atTop (𝓝 1) ∧
      Tendsto (fun i => (∫ z, |z-w| ∂S.layer w 0 (F i)) / (F i).mass) atTop (𝓝 0) := by
  have hT := h.normal 0 w
  have we : (L.tape 0 w).width = w := max_eq_left hw.le
  let M := (W.η.ob (L.tape 0 w).obj).full
  have ml : len M = w := hT.rank_eq.trans we
  let e (i : ℕ) := 1 / (i+1:ℝ)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  unfold M at ml
  choose F hf using fun i => hT.exists_focus (by rwa [we]) 1 (e i) (by unfold e; positivity)
  have good : ∀ᶠ i in atTop, S.regular (F i) ∧ 0 < (F i).mass := by
    filter_upwards [he.eventually (gt_mem_nhds hw)] with i hi
    rw [h.regular]
    exact ⟨hT.toInput.regular (hf i).lsc
      ((hf i).mass_le.trans_lt (we.symm ▸ hi)) (hf i).reg, (hf i).mass_pos⟩
  refine ⟨F,good,fun ε hε => ?_, ?_, ?_, ?_⟩
  · filter_upwards [he.eventually (gt_mem_nhds hε)] with i hi
    exact (hf i).thin.mono (le_of_lt hi)
  · exact squeeze_zero (fun i => (hf i).mass_pos.le) (fun i => (hf i).mass_le) he
  · refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) he)
    rw [Real.dist_eq, div_sub_one (hf i).mass_pos.ne', abs_div, abs_of_pos (hf i).mass_pos,
        div_le_iff₀ (hf i).mass_pos]
    simpa using (hf i).comass_close
  · refine squeeze_zero' (.of_forall fun i => div_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (hf i).mass_pos.le) ?_ he
    filter_upwards [good] with i hi
    rw [div_le_iff₀ hi.2, h.layer 0 _ S.regular_zero hi.1 zero_le,
      hT.toBasic.ker_zero]
    simpa only [Z.R_one, one_mul, mul_one, inf_eq_right.mpr (hT.toBasic.ker_le _), ml, SLaw.dev]
      using (hf i).dev

end Weaver.Link

public theorem lawServiceProof
    [C08.CoreTheory] [C08.PriceTheory] [C08.RectangleTheory]
    [C08.StarTheory.{0}] [TensorPressureTheory] : Sky.LawService where
  proveLaws {W} _ _ _ _ _ _ _ _ {S} _ h := by
    have := h.shrinkLaw
    have := h.zip
    have : S.Wing := {
      project := h.project
      jensen := h.jensen
      couple := h.couple
      focus := h.focus
    }
    exact S.laws_raw h.twoRaw h.splitRaw h.doubleRaw h.threeRaw h.internalRaw

end OAI.NumberTheory.BSD.RADCOM.C09
