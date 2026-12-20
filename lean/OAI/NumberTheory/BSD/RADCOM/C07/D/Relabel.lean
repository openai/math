module

public import OAI.NumberTheory.BSD.RADCOM.C07.D.Phase
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Turn

/-!
# Relabel phase masks

Valid RF and transport laws survive a measurable phase relabeling, provided
compatible with the rotations (we use coset adjustment).
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM

open MeasureTheory Set
open scoped Quaternion

variable {G H : QGroup} {W : Coh} {P : GoodSet} (r : Relabel G H)

namespace Relabel

theorem profile_comp (B : Box) (z : Z G) :
    B.profile (r z) = B.profile z := by
  have : r z ∈ B.strip ↔ z ∈ B.strip := by
    rw [Band.mem_strip, Band.mem_strip, r.time]
  by_cases h : z ∈ B.strip
  · rw [B.profile_of_mem h, B.profile_of_mem (this.mpr h)]
  · rw [B.profile_of_notMem h, B.profile_of_notMem (this.not.mpr h)]

theorem preimage_piece_hypo (B : Box) {m : Set (Z H)} (hm : MeasurableSet m) :
    Prod.map r id ⁻¹' (B.profile.piece m).hypo =
      (B.profile.piece (r ⁻¹' m)).hypo := by
  ext x
  rw [mem_preimage, Profile.mem_hypo, Profile.mem_hypo,
    Prod.map_snd, Prod.map_fst, id_eq,
    Profile.piece_apply _ hm, Profile.piece_apply _ (r.measurable hm)]
  by_cases h : r x.1 ∈ m
  · rw [indicator_of_mem h, indicator_of_mem (mem_preimage.mpr h), r.profile_comp]
  · rw [indicator_of_notMem h, indicator_of_notMem (mem_preimage.not.mpr h)]

end Relabel


namespace Intensity

theorem relabel_μ (i : Intensity G) :
    (i.relabel r).μ = i.μ.map (Prod.map r id) := rfl

theorem relabel_m_piece (i : Intensity G) (B : Box) {m : Set (Z H)} (hm : MeasurableSet m) :
    (i.relabel r).m (B.profile.piece m) = i.m (B.profile.piece (r ⁻¹' m)) := by
  rw [Intensity.m, relabel_μ, map_measureReal_apply (r.measurable.prodMap measurable_id)
    (Profile.measurableSet_hypo _), r.preimage_piece_hypo B hm]
  rfl

theorem relabel_integral_piece (i : Intensity G) (B : Box)
    {m : Set (Z H)} (hm : MeasurableSet m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z H × ℝ → E} (hf : StronglyMeasurable f) :
    ∫ x in (B.profile.piece m).hypo, f x ∂(i.relabel r).μ =
      ∫ x in (B.profile.piece (r ⁻¹' m)).hypo, f (r x.1, x.2) ∂i.μ := by
  rw [relabel_μ, setIntegral_map (Profile.measurableSet_hypo _) hf.aestronglyMeasurable
    (r.measurable.prodMap measurable_id).aemeasurable, r.preimage_piece_hypo B hm]
  rfl

end Intensity

namespace PhaseRF

theorem IsHom.relabel {F F' : PhaseRF W P G} {f} (h : F.IsHom F' f) :
    (F.relabel r).IsHom (F'.relabel r) f where
  fam := h.fam
  proj B w _ hm := h.proj B w (r.measurable hm)

variable {F : PhaseRF W P G}


theorem Base.relabel (hF : F.Base) : (F.relabel r).Base where
  ρ_pos := hF.ρ_pos
  proj_univ B w := hF.proj_univ B w
  proj_compl B w _ hm := hF.proj_compl B w (r.measurable hm)
  proj_inter B w _ _ hm hn := hF.proj_inter B w (r.measurable hm) (r.measurable hn)
  len_proj B w _ hm := by
    rw [relabel_intensity, Intensity.relabel_m_piece _ _ _ hm]
    exact hF.len_proj B w (r.measurable hm)
  proj_res B A w _ hm := hF.proj_res B A w (r.measurable hm)
  proj_rad B p u v _ hm := hF.proj_rad B p u v (r.measurable hm)

variable [W.Here]

@[simp]
theorem relabel_loc (F : PhaseRF W P G) (p d B w m) :
    (F.relabel r).loc p d B w m = F.loc p d B w (r ⁻¹' m) := rfl

theorem Valid.relabel (hF : F.Valid) : (F.relabel r).Valid where
  toBase := hF.toBase.relabel r
  rf := hF.rf
  specializable hp hd B w _ hm := hF.specializable hp hd B w (r.measurable hm)


variable [EvalTheory] {R : Rotation (W.evalBase P) G} {S : Rotation (W.evalBase P) H}

theorem Transport.relabel (hF : F.Transport R)
    (hr : ∀ x (n : ℤ) z, r (z * (R.α x ^ n)⁻¹) = r z * (S.α x ^ n)⁻¹) :
    (F.relabel r).Transport S where
  loc_cross := by
    intro p d hp hd ω B A hc n hn w m hm
    have he (x) : r ⁻¹' ((· * (S.α x ^ n)⁻¹) ⁻¹' m) =
        (· * (R.α x ^ n)⁻¹) ⁻¹' (r ⁻¹' m) := by
      ext z; simp only [mem_preimage, hr]
    rw [relabel_loc, relabel_loc, he]
    exact hF.loc_cross hp hd ω hc hn w (r.measurable hm)

theorem Transport.adjust (hF : F.Transport R) (s : CosetGauge G H)
    (h : ∀ p ω, (R.h p ω : ℍ) = S.h p ω) :
    (F.relabel s.relabel).Transport S := by
  refine hF.relabel _ ?_
  intro x n z
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  apply s.map_div
  · rfl
  · change ((R.h x.1 x.2 ^ n : G) : ℍ) = ((S.h x.1 x.2 ^ n : H) : ℍ)
    rw [QGroup.coe_zpow, QGroup.coe_zpow, h]

end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
