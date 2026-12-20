module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Intensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Box profiles

Open-band steps and their mass and weight by the marginal identity.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {G : QGroup}

namespace Band
variable (I : Band)

def strip : Set (Z G) := Z.t ⁻¹' I.carrier

@[simp]
lemma mem_strip {z : Z G} : z ∈ I.strip ↔ z.t ∈ I.carrier := Iff.rfl

lemma isOpen_strip : IsOpen (I.strip (G := G)) := isOpen_Ioo.preimage Z.continuous_t

lemma measurableSet_strip : MeasurableSet (I.strip (G := G)) := I.isOpen_strip.measurableSet

lemma isBounded_strip : Bornology.IsBounded (I.strip (G := G)) :=
  (Z.isProperMap_t.isCompact_preimage isCompact_Icc).isBounded.subset
    (preimage_mono Ioo_subset_Icc_self)

lemma strip_mono : Monotone (strip (G := G)) := fun _ _ h => preimage_mono (Ioo_subset_Ioo h.1 h.2)

lemma Disj.disjoint_strip {I J : Band} (h : I.Disj J) :
    Disjoint (I.strip (G := G)) J.strip := by
  refine disjoint_left.mpr (fun z h1 h2 => ?_)
  rcases h with h|h
  · exact h.not_gt (h2.1.trans h1.2)
  · exact h.not_gt (h1.1.trans h2.2)

lemma nuLo_lt_R {z : Z G} (hz : z ∈ I.strip) : I.nuLo < z.R :=
  Real.exp_lt_exp.mpr hz.1

lemma R_lt_nuHi {z : Z G} (hz : z ∈ I.strip) : z.R < I.nuHi :=
  Real.exp_lt_exp.mpr hz.2

lemma mem_strip_translate {z : Z G} (w : Z G) :
    z ∈ (I.translate w.t).strip ↔ z * w⁻¹ ∈ I.strip := by
  simp [carrier, ← sub_eq_add_neg, sub_lt_iff_lt_add, lt_sub_iff_add_lt]

@[simp] lemma kappa_real_strip : (kappa G).real I.strip = I.ell := by
  rw [strip, carrier, kappa_time.measureReal_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr I.lo_lt_hi.le), ell]

end Band
namespace Box

variable (B : Box)

/-- Step profile on the box. -/
def profile : Profile G := Profile.step B.strip B.h

/-- Step on the sector `U` of the box. -/
def sector (U : Set G) : Profile G := B.profile.piece (Z.g ⁻¹' U)

lemma profile_apply (z : Z G) :
    B.profile z = B.strip.indicator (fun _ => B.h) z :=
  Profile.step_apply_of_nonneg B.measurableSet_strip B.isBounded_strip B.h_nonneg _

lemma profile_of_mem {z : Z G} (h : z ∈ B.strip) : B.profile z = B.h := by
  rw [profile_apply, indicator_of_mem h]

lemma profile_of_notMem {z : Z G} (h : z ∉ B.strip) : B.profile z = 0 := by
  rw [profile_apply, indicator_of_notMem h]

lemma profile_le (z : Z G) : B.profile z ≤ B.h := by
  by_cases h : z ∈ B.strip
  · exact (B.profile_of_mem h).le
  · exact (B.profile_of_notMem h).le.trans B.h_nonneg

lemma support_profile_subset : (B.profile (G := G)).support ⊆ B.strip :=
  fun _ hz => by_contra (fun h => hz (B.profile_of_notMem h))

lemma support_profile (h : 0 < B.h) : (B.profile (G := G)).support = B.strip :=
  B.support_profile_subset.antisymm
    fun _ hz => B.profile.mem_support.mpr ((B.profile_of_mem hz).symm ▸ h)

lemma le_profile_iff {P : Profile G} :
    P ≤ B.profile ↔ P.support ⊆ B.strip ∧ ∀ z, P z ≤ B.h := by
  constructor
  · intro h
    exact ⟨fun z hz => B.support_profile_subset
      (B.profile.mem_support.mpr ((P.mem_support.mp hz).trans_le (h z))),
      fun z => (h z).trans (B.profile_le z)⟩
  · rintro ⟨hs, h⟩ z
    by_cases hz : P z = 0
    · exact hz.le.trans (B.profile.nonneg z)
    · exact (h z).trans (B.profile_of_mem (hs hz)).ge

lemma profile_mono : Monotone (profile (G := G)) := by
  intro A B h
  exact B.le_profile_iff.mpr
    ⟨A.support_profile_subset.trans (Band.strip_mono h.1),
      fun z => (A.profile_le z).trans h.2⟩

lemma hypo_profile :
    (B.profile (G := G)).hypo = B.strip ×ˢ Ico 0 B.h := by
  ext x
  simp only [Profile.mem_hypo, mem_prod, mem_Ico]
  by_cases h : x.1 ∈ B.strip
  · rw [B.profile_of_mem h, and_iff_right h]
  · rw [B.profile_of_notMem h]; simp only [h]; grind

lemma profile_translate (w : Z G) :
    (B.translate w.t).profile = B.profile.rt w := by
  classical
  ext z
  simp only [Profile.rt_apply, profile_apply, h_translate, band_translate, indicator,
    Band.mem_strip_translate]

variable {U : Set G}

lemma sector_apply (hU : MeasurableSet U) (z : Z G) :
    B.sector U z = (B.strip ∩ Z.g ⁻¹' U).indicator (fun _ => B.h) z := by
  classical
  rw [sector, Profile.piece_apply _ (Z.measurable_g hU)]
  simp only [indicator, mem_inter_iff, profile_apply, ite_and]
  split_ifs <;> rfl

lemma sector_le_profile (U : Set G) : B.sector U ≤ B.profile := by
  rw [sector, Profile.piece]
  split
  · exact indicator_le_self' (fun z _ => B.profile.nonneg z)
  · exact bot_le

@[simp] lemma sector_univ : B.sector (univ : Set G) = B.profile := by
  ext z; rw [sector_apply _ MeasurableSet.univ, profile_apply, preimage_univ, inter_univ]

@[simp] lemma sector_empty : B.sector (∅ : Set G) = 0 := by
  ext z; simp [sector_apply]

lemma sector_mono {U V : Set G} (hU : MeasurableSet U) (hV : MeasurableSet V) (h : U ⊆ V) :
    B.sector U ≤ B.sector V := by
  intro z
  rw [sector_apply _ hU, sector_apply _ hV]
  exact indicator_le_indicator_of_subset (inter_subset_inter_right _ (preimage_mono h))
    (fun _ => B.h_nonneg) z

lemma lsc_sector (hU : IsOpen U) : (B.sector U).Lsc := by
  intro z b hb
  by_cases hb' : b < 0
  · exact .of_forall fun y => hb'.trans_le ((B.sector U).nonneg y)
  rw [sector_apply _ hU.measurableSet] at hb
  classical
  simp only [indicator] at hb
  split at hb
  · rename_i hz
    filter_upwards [(B.isOpen_strip.inter (hU.preimage Z.continuous_g)).mem_nhds hz] with y hy
    rwa [sector_apply _ hU.measurableSet, indicator_of_mem hy]
  · contradiction

lemma lsc_profile : (B.profile (G := G)).Lsc := by
  rw [← sector_univ]
  exact B.lsc_sector isOpen_univ

lemma mass_sector (hU : MeasurableSet U) :
    (B.sector U).mass = B.mass * G.haar.real U := by
  unfold Profile.mass
  rw [show (B.sector U).toFun = _ from funext (B.sector_apply hU),
    integral_indicator_const _ (B.measurableSet_strip.inter (Z.measurable_g hU)), smul_eq_mul]
  change (kappa G).real (Z.equivProd ⁻¹' (Ioo B.lo B.hi ×ˢ U)) * _ = _
  rw [kappa_toProd.measureReal_preimage (measurableSet_Ioo.prod hU).nullMeasurableSet,
    Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
    ← Measure.real_def, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr B.lo_lt_hi.le),
    mass, Band.ell]
  ring

end Box
namespace Intensity

variable (i : Intensity G) (B : Box)

lemma integral_profile {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x in B.profile.hypo, f x.1.t ∂i.μ = B.h * ∫ t in Ioo B.lo B.hi, f t := by
  rw [B.hypo_profile]
  calc
    _ = ∫ y in Ioo B.lo B.hi ×ˢ Ico 0 B.h, f y.1
        ∂(i.μ.map (fun x => (x.1.t, x.2))) :=
      (setIntegral_map (measurableSet_Ioo.prod measurableSet_Ico)
        (hf.comp measurable_fst).aestronglyMeasurable
        i.marginal_preserving.measurable.aemeasurable).symm
    _ = _ := by
      rw [i.marginal]
      simpa only [mul_one, setIntegral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply measurableSet_Ico,
        inter_eq_left.mpr Ico_subset_Ici_self, Real.volume_Ico, sub_zero,
        ENNReal.toReal_ofReal B.h_nonneg, mul_comm] using
        setIntegral_prod_mul (μ := volume) (ν := volume.restrict (Ici (0 : ℝ)))
          f (fun _ => 1) (Ioo B.lo B.hi) (Ico 0 B.h)

lemma m_profile : i.m B.profile = B.mass := by
  simpa only [m, Box.mass, Band.ell, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr B.lo_lt_hi.le)] using
    i.integral_profile B (f := fun _ => 1) measurable_const

lemma M_profile : i.M B.profile = B.vol := by
  unfold M Z.R
  rw [integral_profile i B Real.measurable_exp,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le B.lo_lt_hi.le, integral_exp]
  rfl

variable {B} {P : Profile G}

lemma m_le_mass (h : P ≤ B.profile) : i.m P ≤ B.mass := (i.m_mono h).trans (i.m_profile _).le

lemma M_le_vol (h : P ≤ B.profile) : i.M P ≤ B.vol := (i.M_mono h).trans (i.M_profile _).le

lemma nuLo_mul_m_le_M (h : P ≤ B.profile) : B.nuLo * i.m P ≤ i.M P := by
  rw [mul_comm, m, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (i.integrableOn_hypo P continuous_const)
    (i.integrableOn_R P) P.measurableSet_hypo (fun x hx => ?_)
  have h' := Profile.hypo_mono h hx
  rw [B.hypo_profile] at h'
  exact (B.nuLo_lt_R h'.1).le

lemma M_le_nuHi_mul_m (h : P ≤ B.profile) : i.M P ≤ B.nuHi * i.m P := by
  rw [mul_comm, m, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (i.integrableOn_R P)
    (i.integrableOn_hypo P continuous_const) P.measurableSet_hypo (fun x hx => ?_)
  have h' := Profile.hypo_mono h hx
  rw [B.hypo_profile] at h'
  exact (B.R_lt_nuHi h'.1).le

end Intensity

namespace Box

@[simp] lemma mass_profile (B : Box) : (B.profile (G := G)).mass = B.mass := by
  rw [← Intensity.m_haar, Intensity.m_profile]

@[simp] lemma comass_profile (B : Box) : (B.profile (G := G)).comass = B.vol := by
  rw [← Intensity.M_haar, Intensity.M_profile]

end Box
end OAI.NumberTheory.BSD.RADCOM
