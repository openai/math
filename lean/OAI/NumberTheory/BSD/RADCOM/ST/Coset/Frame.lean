module

public import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Approx
public import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Tape
public import OAI.NumberTheory.BSD.RADCOM.ST.SepTheory
public import OAI.NumberTheory.BSD.RADCOM.ST.ExcessDefs
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Exhaust

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.ST.Coset
open Set MeasureTheory OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {G : QGroup}
variable {L : Type*} [ValLat L] [OrderBot L]

/-- Triple annihilation criterion from excess on the unit band. -/
def TripleKill (σ : Measure (Z G)) (w : ℝ) (K : Profile G → L) : Prop :=
  ∀ (P Q R : Profile G), Continuous P → Continuous Q → Continuous R →
    TripleCover σ w P Q R (Z.t ⁻¹' Icc 0 1) → (K P ⊔ K Q) ⊓ K R = ⊥

variable [Strict L]
section Factor

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable {σ : Measure (Z G)} [IsFiniteMeasureOnCompacts σ]
  (marginal : MeasurePreserving Z.t σ volume)
  {w ρ : ℝ} {i : Intensity G} {K : Profile G → L} (laws : TapeLaws w ρ i K)
  (kill : TripleKill σ w K)
  {c : Z G → X} (hc : Continuous c) (inv : ∀ y ∈ σ.support, ∀ z, c (z/y) = c z)

include marginal laws kill hc inv

private lemma frame_le {A : Set X} (hA : MeasurableSet A)
    {B D : Box} (hB : B.mass = w) (hD : D.mass = w) :
    K (D.profile.piece (c ⁻¹' A)) ≤ K (B.profile.piece (c ⁻¹' A)) := by
  refine le_of_triple (laws.le_total _) (laws.le_total _)
    (laws.le_total (B.profile.piece (c ⁻¹' Aᶜ))) ?_ ?_
  · rw [laws.total, laws.bot,
      laws.frame hB (piece_le _ (hc.measurable hA)),
      laws.frame hB (piece_le _ (hc.measurable hA.compl))]
    have h := mass_two i hc.measurable B.profile hA
    rw [i.m_profile, hB] at h
    rw [← mul_add, add_zero]
    exact le_of_eq (congrArg (ρ * ·) (by linarith))
  · refine triple_limit _ _ _ (fun ε hε => ?_)
    obtain ⟨P, Q, R, hP, hQ, hR, mP, mQ, mR, cover⟩ :=
      cover_approx marginal i hc inv hB hD hA (div_pos hε laws.ρ_pos)
    exact ⟨K P, K Q, K R,
      (laws.gap_le ..).trans ((le_div_iff₀' laws.ρ_pos).mp mP),
      (laws.gap_le ..).trans ((le_div_iff₀' laws.ρ_pos).mp mQ),
      (laws.gap_le ..).trans ((le_div_iff₀' laws.ρ_pos).mp mR),
      kill P Q R hP hQ hR (fun z _ => cover z trivial)⟩

/-- Tape kernel for a mask lifted from an invariant factor does not
depend on the frame (single box of mass equal to tape width). -/
lemma frame_eq {A : Set X} (hA : MeasurableSet A)
    {B D : Box} (hB : B.mass = w) (hD : D.mass = w) :
    K (B.profile.piece (c ⁻¹' A)) = K (D.profile.piece (c ⁻¹' A)) :=
  le_antisymm
    (frame_le marginal laws kill hc inv hA hD hB)
    (frame_le marginal laws kill hc inv hA hB hD)

/-- Factor measure of a frame does not depend on the frame. -/
lemma factorMeasure_eq {B D : Box} (hB : B.mass = w) (hD : D.mass = w) :
    factorMeasure i c B.profile = factorMeasure i c D.profile := by
  ext A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← Measure.real_def, ← Measure.real_def,
    factor_real i hc.measurable _ hA, factor_real i hc.measurable _ hA]
  have e := congrArg len (frame_eq marginal laws kill hc inv hA hB hD)
  rw [laws.frame hB (piece_le _ (hc.measurable hA)),
    laws.frame hD (piece_le _ (hc.measurable hA))] at e
  exact sub_right_injective (mul_left_cancel₀ laws.ρ_pos.ne' e)

/-- Arbitrarily cheap approximations to the common frame kernel. -/
lemma cheap_approx {cost : Profile G → EReal} (sep : NegativeSep w cost)
    {A : Set X} (hA : MeasurableSet A) {B : Box} (hB : B.mass = w) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, d1 (K (B.profile.piece (c ⁻¹' A))) (K P) < ε ∧ cost P ≤ ε := by
  obtain ⟨F, sF, F', sF', hF, hF', loss⟩ :=
    two_cores (factorMeasure i c B.profile) hA (div_pos hε laws.ρ_pos)
  obtain ⟨J, U, hJ, hU, sJ, δ, hδ, freq⟩ :=
    negative_collar marginal hc inv hF hF' (disjoint_compl_right.mono sF sF')
  obtain ⟨ℓ, hℓ, narrow, small, low⟩ :
      ∃ ℓ, 0 < ℓ ∧ ℓ ≤ δ ∧ ℓ ≤ 0.54 ∧
        (∀ᶠ t in atBot, ∀ D : Box, D.ell = ℓ → D.lo = t → D.mass = w →
          ∃ P, D.sector J ≤ P ∧ P ≤ D.sector U ∧ cost P ≤ ε) := by
    apply Eventually.exists (f := 𝓝[>] 0)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show (0:ℝ) < 0.54 by norm_num)),
      sep hJ hU sJ] with ℓ a b d h
    exact ⟨a,b,d,h ε hε⟩
  obtain ⟨t, collar, low⟩ := (freq.and_eventually low).exists
  let D : Box := ⟨Band.ofEll t ℓ hℓ small, w/ℓ, (div_pos laws.width_pos hℓ).le⟩
  have hell : D.ell = ℓ := Band.ell_ofEll t ℓ hℓ small
  have hD : D.mass = w := by
    rw [Box.mass, hell]
    exact div_mul_cancel₀ _ hℓ.ne'
  obtain ⟨P, lo, hi, cheap⟩ := low D hell rfl hD
  refine ⟨P, ?_, cheap⟩
  rw [frame_eq marginal laws kill hc inv hA hB hD]
  refine (laws.lip ..).trans_lt ((lt_div_iff₀' laws.ρ_pos).mp ?_)
  rw [factorMeasure_eq marginal laws kill hc inv hB hD] at loss
  have hm := hc.measurable hA
  have hp := hi.trans (D.sector_le_profile U)
  have hq := piece_le D.profile hm
  refine (δ_on i hc.measurable hq hp (hF.union hF').measurableSet ?_).trans_lt loss
  intro z hz
  by_cases hd : z ∈ D.strip
  swap
  · have e := D.profile_of_notMem hd
    exact le_antisymm ((hq z).trans (e.trans_le (P.nonneg z)))
      ((hp z).trans (e.trans_le (Profile.nonneg _ _)))
  obtain ⟨h₁, h₂⟩ := collar z ⟨hd.1, hd.2.trans_le (add_le_add_right narrow _)⟩
  rw [Profile.piece_apply _ hm]
  rcases hz with hf | hf
  · rw [indicator_of_mem (show z ∈ c ⁻¹' A from sF hf)]
    refine le_antisymm (le_trans ?_ (lo z)) (hp z)
    rw [D.profile_of_mem hd, D.sector_apply hJ.measurableSet,
      indicator_of_mem (show z ∈ D.strip ∩ Z.g ⁻¹' J from ⟨hd, h₁ hf⟩)]
  · rw [indicator_of_notMem (show z ∉ c ⁻¹' A from sF' hf)]
    refine le_antisymm (P.nonneg z) ((hi z).trans ?_)
    rw [D.sector_apply hU.measurableSet,
      indicator_of_notMem (show z ∉ D.strip ∩ Z.g ⁻¹' U from fun h => h₂ hf h.2)]

end Factor

variable {w ρ : ℝ} {i : Intensity G} {K : Profile G → L}
  (laws : TapeLaws w ρ i K)

include laws

private lemma tape_exhaust (D : L) (I : Band)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ᶠ t in atTop,
      gap D (K ((I.translate t).box r).profile) ≤ ε * r) :
    D = ⊥ := by
  refine thin_exhaust _ _ I.ell_pos (div_pos laws.width_pos I.ell_pos) ?_ h
  intro n r hr hnr t ht
  refine laws.separate (fun j => (I.translate (t j)).box r) ?_ ?_
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hij|hji
    · left
      change I.hi + t i ≤ I.lo + t j
      linarith [show t i + (I.hi-I.lo) ≤ t j from ht i j hij]
    · right
      change I.hi + t j ≤ I.lo + t i
      linarith [show t j + (I.hi-I.lo) ≤ t i from ht j i hji]
  · simp [Box.mass, hr.le, ← mul_assoc, hnr, I.ell_pos.ne']

omit laws in
private lemma box_le (I : Band) (b d : Profile G)
    (cover : ∀ z ∈ I.strip, b z = 1 ∨ d z = 1) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ((I.translate t).box r).profile ≤
      (b.rt (Z.tau t)).scale r ⊔ (d.rt (Z.tau t)).scale r := by
  intro z
  by_cases hz : z ∈ ((I.translate t).box r).strip
  · rw [Box.profile_of_mem _ hz, Band.h_box_of_nonneg _ hr.le, Profile.sup_apply,
      Profile.scale_apply_of_nonneg _ hr.le, Profile.scale_apply_of_nonneg _ hr.le,
      Profile.rt_apply, Profile.rt_apply]
    have h : z * (Z.tau t)⁻¹ ∈ I.strip := by
      change (z * (Z.tau t)⁻¹).t ∈ Ioo I.lo I.hi
      change z.t ∈ Ioo (I.lo + t) (I.hi + t) at hz
      rw [Z.t_mul, Z.t_inv]
      exact ⟨lt_sub_iff_add_lt.mpr hz.1, sub_lt_iff_lt_add.mpr hz.2⟩
    rcases cover _ h with e | e
    · rw [e, mul_one]; exact le_sup_left
    · rw [e, mul_one]; exact le_sup_right
  · exact (Box.profile_of_notMem _ hz).trans_le (Profile.nonneg _ _)

variable {B : EvalBase} {R : Rotation B G} {U : Ultrafilter ℝ}

/-- Triple annihilation from cheap enlargement. -/
lemma tripleKill_of_cheap (hU : U.toFilter ≤ atTop)
    (hopen : ∀ P : Profile G, Continuous P → IsOpen (R.Excess U w P))
    (cheap : R.Cheap U w (fun P => len (K P) / ρ)) :
    TripleKill (R.σ U) w K := by
  intro P Q S hP hQ hS cover
  have compact : IsCompact ((Z.t : Z G → ℝ) ⁻¹' Icc 0 1) := Z.isCompact_t isCompact_Icc
  have ho := (hopen _ hP).inter (hopen _ hQ)
  obtain ⟨C, D, hC, hD, sC, sD, eq⟩ :=
    compact.binary_compact_cover ho (hopen _ hS) (fun z hz => cover z hz)
  obtain ⟨b, -, hb, sb, b1⟩ := profile_taper hC ho sC zero_le_one
  obtain ⟨d, -, hd, sd, d1⟩ := profile_taper hD (hopen _ hS) sD zero_le_one
  let I : Band := ⟨0, 0.5, by norm_num, by norm_num⟩
  have full : ∀ z ∈ I.strip, b z = 1 ∨ d z = 1 := by
    intro z hz
    have hm : z.t ∈ Icc 0 1 := ⟨hz.1.le, hz.2.le.trans (by norm_num [I])⟩
    exact (eq.subset (mem_preimage.mpr hm)).imp (b1 z) (d1 z)
  refine tape_exhaust laws _ I (fun ε hε => ?_)
  have hδ : 0 < ε / ρ / 3 := div_pos (div_pos hε laws.ρ_pos) (by norm_num)
  filter_upwards [self_mem_nhdsWithin,
    cheap P hP b hb (sb.trans inter_subset_left) _ hδ,
    cheap Q hQ b hb (sb.trans inter_subset_right) _ hδ,
    cheap S hS d hd sd _ hδ] with r hr gp gq gs
  refine Frequently.filter_mono ?_ hU
  apply Eventually.frequently
  filter_upwards [gp, gq, gs] with t hp hq hs
  refine (gap_anti_right _ (laws.anti (box_le I b d full t hr))).trans ?_
  rw [laws.sup]
  refine (triple_gap ..).trans ?_
  rw [← div_le_div_iff_of_pos_right laws.ρ_pos, add_div, add_div,
    laws.gap_div, laws.gap_div, laws.gap_div]
  refine (add_le_add (add_le_add hp hq) hs).trans ?_
  exact le_of_eq (by ring)

omit [Strict L] in
lemma bandKill_of_triple (kill : TripleKill (R.σ U) w K) :
    R.BandKill U w (fun P => len (K P) / ρ) := by
  intro P hP cover
  have h := kill P P P hP hP hP (fun _ hz => .inr (cover hz))
  rw [sup_idem, inf_idem] at h
  simp [h, laws.bot]

end OAI.NumberTheory.BSD.RADCOM.ST.Coset
