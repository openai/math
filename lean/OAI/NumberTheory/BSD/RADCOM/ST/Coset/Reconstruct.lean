module

public import OAI.NumberTheory.BSD.RADCOM.ST.Services
public import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Form
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Frame
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.PhaseTape
import OAI.NumberTheory.BSD.RADCOM.C07.E.Cover
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.ST.Sigma

/-!
# Integral projectors from excess
-/

namespace OAI.NumberTheory.BSD.RADCOM.ST.Coset

open Set Sheet OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory PhaseRF

variable {G : QGroup}

private lemma frame_exists {w : ℝ} (hw : 0 < w) : ∃ B : Box, B.mass = w :=
  let I : Band := default
  ⟨⟨I, w / I.ell, (div_pos hw I.ell_pos).le⟩, div_mul_cancel₀ _ I.ell_pos.ne'⟩

section Lat
variable {L : Type*} [ValLat L] [OrderBot L]
  {w ρ : ℝ} {i : Intensity G} {K : Profile G → L} (laws : TapeLaws w ρ i K)
  {m : Set (Z G)} (hm : MeasurableSet m) {B : Box} (hB : B.mass = w)
include laws hm

private lemma blind_lat (eq : ∀ (D : Box), D.mass = w →
      K (B.profile.piece m) = K (D.profile.piece m))
    (E : Box) : K (B.profile.piece m) ≤ K (E.profile.piece m) := by
  refine Profile.of_clip (C := fun P => K (B.profile.piece m) ≤ K P)
    _ laws.width_pos (laws.le_total _) ?_ ?_
  · intro P Q h k
    rw [laws.sup]
    exact le_inf h k
  intro A hA
  let D : Box := ⟨A.band, w / A.ell, (div_pos laws.width_pos A.ell_pos).le⟩
  have sub : A ≤ D := ⟨le_rfl, (le_div_iff₀ A.ell_pos).mpr hA.le⟩
  rw [eq D (div_mul_cancel₀ _ A.ell_pos.ne')]
  apply laws.anti
  intro z
  rw [Profile.inf_apply, Profile.piece_apply _ hm, Profile.piece_apply _ hm]
  by_cases hz : z ∈ m
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    exact le_trans inf_le_right (Box.profile_mono sub z)
  · simp [hz]

include hB
variable [Strict L]

private lemma pair_lat :
    Disjoint (K (B.profile.piece m)) (K (B.profile.piece mᶜ)) ∧
    K (B.profile.piece m) ⊔ K (B.profile.piece mᶜ) = K 0 := by
  have d : Disjoint (K (B.profile.piece m)) (K (B.profile.piece mᶜ)) := by
    have e : B.profile.piece m ⊔ B.profile.piece mᶜ = B.profile := by
      ext z
      rw [Profile.sup_apply, Profile.piece_apply _ hm, Profile.piece_apply _ hm.compl]
      by_cases hz : z ∈ m <;> simp [hz] <;> exact B.profile.nonneg z
    rw [disjoint_iff, ← laws.sup, e]
    symm
    apply eq_of_len_eq bot_le
    rw [laws.bot, laws.frame hB le_rfl, i.m_profile, hB, sub_self, mul_zero]
  refine ⟨d, eq_of_len_eq (sup_le (laws.le_total _) (laws.le_total _)) ?_⟩
  have v := len_val (K (B.profile.piece m)) (K (B.profile.piece mᶜ))
  have a := mass_two i measurable_id B.profile hm
  rw [i.m_profile, hB, preimage_id, preimage_id] at a
  rw [d.eq_bot, laws.bot, laws.frame hB (piece_le _ hm),
    laws.frame hB (piece_le _ hm.compl), ← mul_add] at v
  rw [laws.total]
  linear_combination v - ρ * a
end Lat

variable {W : Coh} [W.Here] {S : GoodSet} {F : PhaseRF W S G}
  [KernelTheory]

private lemma clear_approx (h : F.Valid) (w) (P)
    (approx : ∀ {ε : ℝ}, 0 < ε → ∃ Q,
      dist (F.ker w P) (F.ker w Q) < ε ∧ F.h w Q ≤ ε) :
    W.Clear (F.fam.T w) (F.ker w P) := by
  have cheap : F.h w P ≤ 0 := by
    by_contra! ht
    obtain ⟨a,ha,lt⟩ := EReal.exists_between_coe_real ht
    have lsc := h.k.cutCost_lsc (h.rf.bundle_T w)
    obtain ⟨ε,hε,near⟩ := Metric.eventually_nhds_iff.mp (lsc (F.ker w P) _ lt)
    obtain ⟨Q,d,c⟩ := approx (lt_min hε (EReal.coe_pos.mp ha))
    have : (a : EReal) < F.h w Q := near ((dist_comm ..).trans_lt (lt_of_lt_of_le d (min_le_left ..)))
    exact this.not_ge (c.trans (EReal.coe_le_coe (min_le_right ..)))
  have reg := F.h_ne_top.mp ((cheap.trans_lt (by simp)).ne)
  rw [h.k.h_eq reg, ← EReal.coe_zero, EReal.coe_le_coe_iff,
    div_le_iff₀ h.ρ_pos, zero_mul, neg_nonpos] at cheap
  exact reg.clear_of_nonneg (h.rf.neutral_T w) cheap

variable [EvalTheory] [CheapService]
  {R : Rotation (W.evalBase S) G}
  (h : F.Seeded R)
  {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop)

include h hU

public theorem split (full : F.fam.IsRF S)
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {c : Z G → X} (hc : Continuous c)
    (inv : ∀ y ∈ (R.σ U).support, ∀ z, c (z/y) = c z)
    {A : Set X} (hA : MeasurableSet A) :
    Integral F (c ⁻¹' A) := by
  refine integral_of_tomography h.toValid full (hc.measurable hA) fun w => ?_
  rcases le_or_gt w 0 with hw | hw
  · exact tomography_nonpos h.toValid hw
  obtain ⟨B,hB⟩ := frame_exists hw
  have laws := h.tapeLaws hw
  have kill := tripleKill_of_cheap laws hU (fun _ => R.isOpen_excess U w)
    (CheapService.cheap h hU hw)
  have mt := R.σ_time hU
  have sep := CheapService.negativeSep h hw
  have blind {D} (hd : MeasurableSet D) :
      Blind F w (c ⁻¹' D) (F.ker w (B.profile.piece (c ⁻¹' D))) := {
    clear := clear_approx h.toValid w _ (cheap_approx mt laws kill hc inv sep hd hB)
    le := blind_lat laws (hc.measurable hd) (fun _ => frame_eq mt laws kill hc inv hd hB)
    eq := ⟨B,rfl⟩ }
  refine ⟨_, _, blind hA, blind hA.compl, ?_⟩
  rw [← h.k.ker_zero]
  exact pair_lat laws (hc.measurable hA) hB

end OAI.NumberTheory.BSD.RADCOM.ST.Coset
