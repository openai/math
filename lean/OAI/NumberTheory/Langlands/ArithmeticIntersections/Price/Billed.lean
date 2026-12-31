module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Height
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraMixed

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.StepBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LegPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.HeightExcess
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Semienergy billing a preliminary tape

Apply epoch laws, including the zoom/overlap argument from the epoch
chapter. Weak pricing ensures a rich energy domain. This does not yet
use aperture.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
open _root_.MeasureTheory TimeGroup Filter Topology Set Multiplicative Real
open scoped ENNReal NNReal

variable {R : Arith} {F : GField}

/-- Energy law billing the profile tape (at one width). -/
structure Billed (X : R.Bundle) (r w : ℝ) (P : Profile F.G → X.Cut)
    (E : (TimeGroup F.G → ℝ) → ℝ≥0∞) : Prop extends Semienergy E where
  pays (f : Profile F.G) (fit : f.mass < w) :
    X.height (P f) = ENNReal.ofReal r * energyHeight E w f

variable {X : R.Bundle} {A : Palette R F} {r w : ℝ} {P : Profile F.G → X.Cut}
  {E : (TimeGroup F.G → ℝ) → ℝ≥0∞}


lemma exists_small_scale (a : ℝ) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ c : ℝ≥0 in 𝓝[>] 0, (c : ℝ) * a < w :=
  ((NNReal.continuous_coe.mul continuous_const).continuousWithinAt).eventually
    (gt_mem_nhds (by simpa))

section

variable (hb : Billed X r w P E) (h : Preliminary A X r w P) (hr : 0 < r) (hw : 0 < w)
include hb h hr hw

lemma Billed.finite_step {f : Profile F.G} (hf : f.Step) : E f.signal ≠ ∞ := by
  obtain ⟨c,hc,hw⟩ := (Eventually.and (eventually_mem_nhdsWithin) (exists_small_scale f.mass hw)).exists
  change 0 < c at hc
  have hfin := Arith.Bundle.height_finite.mpr (h.toIsSlots.step_rational h.weakCheap (hf.smul c))
  rw [hb.pays _ (by rwa [Profile.mass_smul]), energyHeight, Profile.signal_smul,
    Profile.coe_smul, hb.smul f.signal.isSignal f.signal.nonneg] at hfin
  intro top
  exact hfin (by rw [top, ENNReal.mul_top (by positivity), add_top, ENNReal.mul_top (by positivity)])

lemma Billed.bumps : HasTinyBumps E := by
  intro U hU
  have hcont : Continuous fun x : ℝ => ((ofAdd x, 1) : TimeGroup F.G) :=
    continuous_id.prodMk continuous_const
  obtain ⟨ℓ,hℓ,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds ((hcont.tendsto 0) hU))
  let f := leg 0 ℓ (1 : F.G) 1
  refine ⟨f.signal, ?_, ?_, hb.finite_step h hr hw (step_leg ..)⟩
  · rw [tsupport, Profile.support_signal]
    apply Subset.trans _ (image_subset_iff.mpr hsub)
    refine closure_minimal ?_ (isCompact_Icc.image hcont).isClosed
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_of_leg_ne_zero hz
    refine ⟨z.1.toAdd, Ioc_subset_Icc_self (by simpa using h₁), Prod.ext rfl h₂.symm⟩
  · have pos : 0 < f.mass := by
      rw [mass_leg _ _ hℓ.le zero_le_one]
      have hcard : 0 < Nat.card F.G := Nat.card_pos
      positivity
    apply f.signal.mass_nonneg.lt_of_ne
    rw [ne_comm]
    intro he
    refine pos.ne' (f.mass_eq_zero_iff.mpr ?_)
    filter_upwards [f.signal.mass_eq_zero_iff.mp he]
    simp [exp_ne_zero]

lemma Billed.energyCap : HasEnergyCap E := by
  intro u _
  let s : Set (TimeGroup F.G) := (toAdd ⁻¹' Icc 0 u) ×ˢ univ
  have hs : IsCompact s := (show IsCompact (Icc 0 u) from isCompact_Icc).prod isCompact_univ
  let f := Profile.strip hs.measurableSet hs.closure 1
  let g : Profile F.G := Profile.slab 0 u 1
  have he : f.signal.toFun = fun z => (Icc 0 u).indicator (fun x => exp (x / 2)) z.1.toAdd := by
    ext z
    rw [Profile.signal_apply]
    change _ * s.indicator (fun _ => (1:ℝ)) z = _
    simp [s, indicator]
  rw [← he, hb.congr_ae f.signal.isSignal f.signal.nonneg g.signal.isSignal g.signal.nonneg]
  · exact lt_top_iff_ne_top.mpr (hb.finite_step h hr hw (Profile.step_bar ..))
  · filter_upwards [preserving_toAdd.comp measurePreserving_fst |>.quasiMeasurePreserving.ae
        (show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff])] with z hz
    change z.1.toAdd ≠ 0 at hz
    rw [Profile.signal_apply, Profile.signal_apply]
    change _ * s.indicator (fun _ => (1:ℝ)) z = _ * (rect 0 u univ).indicator (fun _ => max (1:ℝ) 0) z
    simp [s, rect, indicator, hz.symm, lt_iff_le_and_ne]

end

section
variable [R.Ambient] [R.GroupingKit]
variable [HaveHorizonFrob] [EpochTheory] [Packet.Energization]

theorem Preliminary.billing (h : Preliminary A X r w P) (hg : A.Good)
    (hr : 0 < r) (hw : 0 < w) :
    ∃ E, Billed X r w P E ∧ IsEnergy E ∧ HasEnergyCap E := by
  obtain ⟨_,gp⟩ := hg.exists_primeGrouping
  have g := h.goodWire_of_grouping gp hr hw
  obtain ⟨p,E,law⟩ := (gp.artinColors.valid gp.valid).existsWireLaw gp.artinColors.horizon g
  have hb : Billed X r w P E := by
    refine ⟨law.semienergy, fun f fit => ?_⟩
    apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hw).ne' ENNReal.ofReal_ne_top).mp
    refine (law.slot g f).trans ?_
    change ENNReal.ofReal X.rank * _ = _
    rw [law.affine _ _ fit, h.rank, ENNReal.ofReal_mul hr.le, mul_comm (ENNReal.ofReal _), mul_assoc]
  exact ⟨E,hb,law.isEnergy (hb.bumps h hr hw), hb.energyCap h hr hw⟩

end

/-- Convert a bonus in arithmetic heights at a single (small) thickness scale
to a bonus in energy. -/
theorem Billed.bonus (hb : Billed X r w P E) (hr : 0 < r)
    (f a b : Profile F.G) {c : ℝ≥0} (hc : 0 < c) {B : ℝ} (hn : 0 ≤ B)
    (hf : (c • (f+a+b)).mass < w)
    (hh : X.height (P (c • (f+a+b))) + X.height (P (c • f)) +
      ENNReal.ofReal (r * (c^2 * B)) ≤ X.height (P (c • (f+a))) + X.height (P (c • (f+b)))) :
    (E (f+a+b).signal : EReal) + E f.signal ≤
      (E (f+a).signal : EReal) + E (f+b).signal +
        ((a.mass * b.moment + b.mass * a.moment - B : ℝ) : EReal) := by
  let m (g : Profile F.G) := (w - (c • g).mass) * (c • g).moment
  have mp g (hg : (c • g).mass < w) : 0 ≤ m g :=
    mul_nonneg (sub_nonneg.mpr hg.le) (Profile.moment_nonneg _)
  have ha : (c • (f+a)).mass < w :=
    (le_add_of_nonneg_right (c • b).mass_nonneg).trans_lt (by rwa [← Profile.mass_add, ← smul_add])
  have hf₀ : (c • f).mass < w :=
    (le_add_of_nonneg_right (c • a).mass_nonneg).trans_lt (by rwa [← Profile.mass_add, ← smul_add])
  have hd : (c • (f+b)).mass < w :=
    (le_add_of_nonneg_right (c • a).mass_nonneg).trans_lt (by
      rwa [← Profile.mass_add, ← smul_add, add_right_comm])
  set D := a.mass * b.moment + b.mass * a.moment
  have hp : 0 ≤ D := add_nonneg
    (mul_nonneg a.mass_nonneg b.moment_nonneg)
    (mul_nonneg b.mass_nonneg a.moment_nonneg)
  have e : m (f+a) + m (f+b) = m (f+a+b) + m f + c^2 * D := by
    simp only [m,Profile.mass_smul,Profile.mass_add,Profile.moment_smul,Profile.moment_add,D]
    ring
  have pay (g k) (hg : (c • g).mass < w) (hk : (c • k).mass < w) :
      X.height (P (c • g)) + X.height (P (c • k)) =
        ENNReal.ofReal r * (ENNReal.ofReal (m g + m k) + c^2 * (E g.signal + E k.signal)) := by
    rw [hb.pays _ hg,hb.pays _ hk, ← mul_add, energyHeight, energyHeight,
      Profile.signal_smul, Profile.signal_smul,Profile.coe_smul,Profile.coe_smul,
      hb.smul g.signal.isSignal g.signal.nonneg,hb.smul k.signal.isSignal k.signal.nonneg,
      add_add_add_comm, ← mul_add, ENNReal.ofReal_add (mp g hg) (mp k hk)]
  have rs (x : ℝ) : ENNReal.ofReal (c^2 * x) = c^2 * ENNReal.ofReal x := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_coe_nnreal]
  rw [pay _ _ hf hf₀,pay _ _ ha hd,e,
    ENNReal.ofReal_add (add_nonneg (mp _ hf) (mp _ hf₀)) (by positivity),
    ENNReal.ofReal_mul hr.le, rs,rs, ← mul_add,
    ENNReal.mul_le_mul_iff_right (by positivity) ENNReal.ofReal_ne_top] at hh
  rw [add_assoc, add_assoc (ENNReal.ofReal _), ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top,
    ← mul_add, ← mul_add, ENNReal.mul_le_mul_iff_right (by positivity) (by finiteness),
    add_comm (ENNReal.ofReal _)] at hh
  replace hh := add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hh) ((-B:ℝ) : EReal)
  rwa [EReal.coe_ennreal_add,EReal.coe_ennreal_add,EReal.coe_ennreal_add,EReal.coe_ennreal_add,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hn, max_eq_left hp,
    add_assoc, ← EReal.coe_add, add_neg_cancel,EReal.coe_zero,add_zero,
    add_assoc _ (D:EReal), ← EReal.coe_add, ← sub_eq_add_neg] at hh
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
