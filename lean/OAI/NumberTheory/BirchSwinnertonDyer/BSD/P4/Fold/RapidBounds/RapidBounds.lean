module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RapidBoundsCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.EntireBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Recurrent.Value
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Diagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FoldSector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankApproxSector


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.RapidBounds

open _root_.CategoryTheory CategoryTheory BSD.Bound P3 Vol Paired Dyad
open scoped ENNReal

variable {P : Probe} [P.Saturated]

open ArcCat

variable {A : Pair (Entire (Ban ℂ P)) ℤ}

public theorem sector (h : RapidBounds A) : Jensen.Sector A.blocks.p :=
  let ⟨_, hb, hw⟩ := h.pivot_soft
  hw.sector hb (h.coeff_prices 0 1 .p).origin

public theorem hyp (h : RapidBounds A) : PV.Hyp (A.map (ofEntire ⊤)) where
  column := PV.column_of_entire A
  bound t D _ := by
    simp_rw [PV.expands_of_entire]
    have hb := (h.coeff_prices D.c D.r t).bound
    simp_rw [coeffPert_get] at hb
    exact hb
  growth := by rw [PV.totalCost_of_entire]; exact h.sector.growth
  decay := by
    obtain ⟨b, hb, he⟩ := h.pivot_soft
    rw [PV.totalCost_of_entire]
    obtain ⟨R, hR⟩ := he.course_sector (δ := 1/3) hb (by positivity) ((1 + Growth.id)^2)
    refine ⟨2, by norm_num, R, fun z hz t ht => ?_⟩
    have hz' : (1/3)*‖z‖ ≤ z.re := by
      have h := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg (by linarith [abs_nonneg z.im] : 0 ≤ z.re)] at h
      linarith
    specialize hR z hz' t ht
    rw [Growth.pow_apply, Growth.add_apply, Growth.one_apply, Growth.id_apply,
      max_eq_right (norm_nonneg _)] at hR
    rw [ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl ENNReal.ofReal_ne_top)]
    exact hR

public theorem unique (h : RapidBounds A) {z : ℂ}
    {m : Blocks (parity (baseSeq A.R))} {hm : IsDiff m}
    (hs : Steps (pπ (baseSeq A.R)) (A.map (Entire.eval z)).blocks m) :
    (Pair.mk _ m hm) = (foldPair A).map (Entire.eval z) := by
  have := hs.unique (h.steps_eval z) (joint_pπ _)
  subst m
  rfl

lemma fiber (h : RapidBounds A) (z : ℂ) :
    h.hyp.fiber z = (foldPair A).map (Entire.eval z) := by
  apply h.unique
  have e : (A.map (ofEntire ⊤)).blocks.map (PV.atPt z) = (A.map (Entire.eval z)).blocks := by
    apply Blocks.ext
    · funext j; exact eval_ofEntire _ (A.blocks.a j) z _
    · funext j; exact eval_ofEntire _ (A.blocks.b j) z _
    · funext j; exact eval_ofEntire _ (A.blocks.c j) z _
    · funext j; exact eval_ofEntire _ (A.blocks.p j) z _
  rw [← e]
  exact h.hyp.steps_fiber z

open scoped Topology
open Potential

public theorem pot_ap (h : RapidBounds A) {z : ℂ}
    (ha : Acyclic ((foldPair A).map (Entire.eval z))) :
    Filter.Tendsto (Jensen.pot A.blocks.p) (ap z)
      (𝓝 (τ ((foldPair A).map (Entire.eval z)))) := by
  have hs : {w : ℂ | ‖w‖ ≤ ‖z‖ + 1} ∈ 𝓝 z :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_one _))
  rw [← h.fiber z] at ha
  rw [← PV.Φ_of_entire, ← h.fiber z]
  apply h.hyp.value h.hyp.bounds.toRegularity ha hs
  simp_rw [h.fiber]
  exact h.wide _

/-- At regular points of the series the fold is acyclic, with torsion the actual value. -/
public theorem regular_point (h : RapidBounds A) {z : ℂ} (hz : Jensen.Regular A.blocks.p z) :
    (∀ i, IsIso (((foldPair A).map (Entire.eval z)).blocks.p i)) ∧
      Jensen.pot A.blocks.p z = τ ((foldPair A).map (Entire.eval z)) := by
  have hd : PV.Diagonal (fun j => (Entire.eval z).map (A.blocks.p j))
      ((foldPair A).map (Entire.eval z)) := by
    apply PV.AcrossParity.diagonal
    · intro i
      refine ⟨Iso.refl _, fun j => ?_⟩
      erw [Iso.refl_hom, Category.id_comp, Category.id_comp]
      exact (h.steps_eval z).p.comm j i j.2
    · obtain ⟨p,hp⟩ := h.hyp.growth
      rw [PV.totalCost_of_entire] at hp
      exact ⟨p.comp (Growth.const ‖z‖ + Growth.id), fun s hs => by
        rw [Growth.comp_apply, Growth.add_apply, Growth.const_apply, Growth.id_apply,
          abs_norm, max_eq_right hs]
        exact hp z s hs⟩
  have hr := Jensen.regular_iff.mp hz
  refine ⟨hd.regular_iff.mpr hr, hd.torsion hr ?_⟩
  exact WidePair.trimPair ((h.wide ‖z‖).reindex (fun _ => ⟨z, le_refl ‖z‖⟩))

public theorem precise (h : RapidBounds A) {z : ℂ} (hz : Jensen.Regular A.blocks.p z) :
    Filter.Tendsto (Jensen.pot A.blocks.p) (ap z) (𝓝 (Jensen.pot A.blocks.p z)) := by
  rw [(h.regular_point hz).2]
  exact h.pot_ap (acyclic_pivot (h.regular_point hz).1)

open MeasureTheory

public theorem ae_iso (h : RapidBounds A) :
    ∀ᵐ z : ℂ ∂volume, ∀ i, IsIso (((foldPair A).map (Entire.eval z)).blocks.p i) :=
  h.hyp.bounds.ae_regular_entire.mono (fun _ hz => (h.regular_point hz).1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.RapidBounds
