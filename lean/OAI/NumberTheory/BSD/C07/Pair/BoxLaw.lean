module

public import OAI.NumberTheory.BSD.C04.Box
public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Subbox cut laws

Dual orientation: the cut grows with the subbox.
Coordinates in measures: `(t,u)` = log-frequency, age.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD
namespace Box
variable (B : Box)

/-- Half-open support. -/
def Ioc : Set (ℝ × ℝ) :=
  B.band.Ioc ×ˢ Set.Ioc 0 B.h

/-- Unnormalized volume, of mass `B.m`. -/
def vol : Measure (ℝ × ℝ) :=
  volume.restrict B.Ioc

@[measurability]
theorem measurableSet_Ioc_box : MeasurableSet B.Ioc :=
  measurableSet_Ioc.prod measurableSet_Ioc

theorem volume_Ioc : volume B.Ioc = ENNReal.ofReal B.m := by
  rw [Ioc, Measure.volume_eq_prod, Measure.prod_prod, Band.Ioc, Real.volume_Ioc,
    Real.volume_Ioc, sub_zero, m, Band.ell, ENNReal.ofReal_mul B.pos.le, mul_comm]

theorem vol_prod :
    B.vol = (volume.restrict B.band.Ioc).prod (volume.restrict (Set.Ioc 0 B.h)) := by
  rw [Measure.prod_restrict, vol, Measure.volume_eq_prod, Ioc]

theorem vol_univ : B.vol univ = ENNReal.ofReal B.m := by
  rw [vol, Measure.restrict_apply_univ, volume_Ioc]

instance : IsFiniteMeasure B.vol :=
  ⟨by rw [vol_univ]; exact ENNReal.ofReal_lt_top⟩

theorem ae_vol : ∀ᵐ x ∂B.vol, x ∈ B.Ioc :=
  ae_restrict_mem B.measurableSet_Ioc_box

theorem vol_real_univ : B.vol.real univ = B.m := by
  rw [Measure.real, vol_univ, ENNReal.toReal_ofReal B.m_pos.le]

variable {B} {b : Box}

theorem Ioc_subset_of_le (h : b ≤ B) : b.Ioc ⊆ B.Ioc :=
  prod_mono (Band.Ioc_subset.mpr h.1) (Ioc_subset_Ioc_right h.2)

theorem vol_restrict (h : b ≤ B) : B.vol.restrict b.Ioc = b.vol :=
  Measure.restrict_restrict_of_subset (Ioc_subset_of_le h)

theorem vol_Ioc (h : b ≤ B) : B.vol b.Ioc = ENNReal.ofReal b.m := by
  rw [← Measure.restrict_apply_univ, vol_restrict h, vol_univ]

theorem vol_real_Ioc (h : b ≤ B) : B.vol.real b.Ioc = b.m := by
  rw [Measure.real, vol_Ioc h, ENNReal.toReal_ofReal b.m_pos.le]

open MeasurableSpace in
/-- Uniqueness from tests on subboxes (finite measures). -/
theorem measure_ext {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ B.Ioc) (hν : ∀ᵐ x ∂ν, x ∈ B.Ioc)
    (heq : ∀ b ≤ B, μ b.Ioc = ν b.Ioc) :
    μ = ν := by
  rw [← Measure.restrict_eq_self_of_ae_mem hμ, ← Measure.restrict_eq_self_of_ae_mem hν]
  have hgen : generateFrom (range (Iic (α := ℝ))) = _ :=
    (borel_eq_generateFrom_Iic ℝ).symm
  have hspan : IsCountablySpanning (range (Iic (α := ℝ))) := by
    refine ⟨fun n => Iic n, fun n => ⟨_, rfl⟩, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  refine ext_of_generate_finite _
    (generateFrom_eq_prod hgen hgen hspan hspan).symm
    (isPiSystem_Iic.prod isPiSystem_Iic) ?_
    (by simpa only [Measure.restrict_apply_univ] using heq B le_rfl)
  rintro _ ⟨_, ⟨t, rfl⟩, _, ⟨u, rfl⟩, rfl⟩
  have hs := measurableSet_Iic (a := t) |>.prod (measurableSet_Iic (a := u))
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    inter_comm, Ioc, prod_inter_prod, Band.Ioc, Ioc_inter_Iic, Ioc_inter_Iic]
  rcases le_or_gt (B.band.hi ⊓ t) B.band.lo with h | h
  · simp only [Ioc_eq_empty_of_le h, empty_prod, measure_empty]
  rcases le_or_gt (B.h ⊓ u) 0 with k | k
  · simp only [Ioc_eq_empty_of_le k, prod_empty, measure_empty]
  exact heq
    ⟨⟨_, _, h, (sub_le_sub_right inf_le_left _).trans B.band.short⟩, _, k⟩
    ⟨⟨le_rfl, inf_le_left⟩, inf_le_left⟩

theorem measure_ext_real {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ B.Ioc) (hν : ∀ᵐ x ∂ν, x ∈ B.Ioc)
    (heq : ∀ b ≤ B, μ.real b.Ioc = ν.real b.Ioc) :
    μ = ν :=
  measure_ext hμ hν fun b hb => by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      congrArg ENNReal.ofReal (heq b hb)

end Box

variable {L : Type*} [RankLat L]

/-- Settlement of a box by restriction cuts. We do *not* require that age
prefixes have complements. -/
structure BoxLaw (B : Box) (slot : Box → L) : Prop where
  mono {b b' : Box} (h : b ≤ b') (h' : b' ≤ B) : slot b ≤ slot b'
  apart {b b' : Box} (hb : b ≤ B) (hb' : b' ≤ B) (h : b.Apart b') :
    Disjoint (slot b) (slot b')
  law {b : Box} (hb : b ≤ B) : len (slot b) = total L * (b.m / B.m)

/-- Binary partition of a box along frequency. -/
structure BandPair (B l r : Box) : Prop where
  left : l.band.lo = B.band.lo
  seam : l.band.hi = r.band.lo
  right : r.band.hi = B.band.hi
  height_left : l.h = B.h
  height_right : r.h = B.h

/-- Stable under frequency projections; test binary splits only. -/
def BandStable (B : Box) (slot : Box → L) (x : L) : Prop :=
  ∀ l r, BandPair B l r → (x ⊓ slot l) ⊔ (x ⊓ slot r) = x

/-- Specification of the measure of an event in these coordinates. -/
structure IsBoxMass (B : Box) (slot : Box → L) (x : L) (μ : Measure (ℝ × ℝ)) : Prop where
  finite : IsFiniteMeasure μ
  ae : ∀ᵐ z ∂μ, z ∈ B.Ioc
  law {b : Box} (hb : b ≤ B) : μ.real b.Ioc = len (x ⊓ slot b)

open Classical in
/-- Canonical measure of an event (for stable events under the box law). -/
def boxMass (B : Box) (slot : Box → L) (x : L) : Measure (ℝ × ℝ) :=
  if h : ∃ μ, IsBoxMass B slot x μ then h.choose else 0

instance (B : Box) (slot : Box → L) (x : L) : IsFiniteMeasure (boxMass B slot x) := by
  rw [boxMass]
  split
  · rename_i h
    exact h.choose_spec.finite
  · infer_instance

theorem ae_boxMass (B : Box) (slot : Box → L) (x : L) :
    ∀ᵐ z ∂boxMass B slot x, z ∈ B.Ioc := by
  rw [boxMass]
  split
  · rename_i h
    exact h.choose_spec.ae
  · simp

variable {B : Box} {slot : Box → L} {x : L} {μ ν : Measure (ℝ × ℝ)}

theorem IsBoxMass.unique (h : IsBoxMass B slot x μ) (h' : IsBoxMass B slot x ν) : μ = ν :=
  have := h.finite
  have := h'.finite
  Box.measure_ext_real h.ae h'.ae fun _ hb => (h.law hb).trans (h'.law hb).symm

theorem IsBoxMass.boxMass_eq (h : IsBoxMass B slot x μ) : boxMass B slot x = μ := by
  have h' : ∃ μ, IsBoxMass B slot x μ := ⟨_, h⟩
  rw [boxMass, dite_eq_left h']
  exact h'.choose_spec.unique h

theorem BoxLaw.self (h : BoxLaw B slot) : slot B = ⊤ := by
  rw [← len_eq_total, h.law le_rfl, div_self B.m_pos.ne', mul_one]

theorem boxMass_bot : boxMass B slot ⊥ = 0 :=
  IsBoxMass.boxMass_eq ⟨inferInstance, by simp, fun _ => by simp [Measure.real]⟩

theorem IsBoxMass.real_univ (h : IsBoxMass B slot x μ) (hs : BoxLaw B slot) :
    μ.real univ = len x := by
  calc
    μ.real univ = (μ.restrict B.Ioc).real univ := by rw [Measure.restrict_eq_self_of_ae_mem h.ae]
    _ = μ.real B.Ioc := by rw [Measure.real, Measure.restrict_apply_univ, Measure.real]
    _ = len x := by rw [h.law le_rfl, hs.self, inf_top_eq]

theorem BoxLaw.boxMass_top (h : BoxLaw B slot) :
    boxMass B slot ⊤ = ENNReal.ofReal (total L / B.m) • B.vol := by
  refine IsBoxMass.boxMass_eq ⟨?_, ?_, ?_⟩
  · constructor
    rw [Measure.smul_apply, smul_eq_mul, Box.vol_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · rw [ae_iff, Measure.smul_apply, (ae_iff.mp B.ae_vol), smul_zero]
  · intro b hb
    rw [Measure.real, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      B.vol_Ioc hb, ENNReal.toReal_ofReal (div_nonneg (total_nonneg L) B.m_pos.le),
      ENNReal.toReal_ofReal b.m_pos.le, top_inf_eq, h.law hb]
    ring

namespace BandPair
variable {l r : Box}

theorem left_le (h : BandPair B l r) : l ≤ B :=
  ⟨⟨h.left.ge, h.seam.le.trans (r.band.lt.le.trans h.right.le)⟩, h.height_left.le⟩

theorem right_le (h : BandPair B l r) : r ≤ B :=
  ⟨⟨h.left.ge.trans (l.band.lt.le.trans h.seam.le), h.right.le⟩, h.height_right.le⟩

theorem apart (h : BandPair B l r) : l.Apart r :=
  Or.inl h.seam.le

theorem m_add (h : BandPair B l r) : l.m + r.m = B.m := by
  rw [Box.m, Box.m, Box.m, Band.ell, Band.ell, Band.ell, h.left, h.seam, h.right,
    h.height_left, h.height_right]
  ring

theorem isCompl (h : BandPair B l r) (hs : BoxLaw B slot) : IsCompl (slot l) (slot r) := by
  have hd := hs.apart h.left_le h.right_le h.apart
  refine ⟨hd, codisjoint_iff.mpr (len_eq_total.mp ?_)⟩
  have hv := len_val (slot l) (slot r)
  rw [hd.eq_bot, len_bot, zero_add] at hv
  rw [hv, hs.law h.left_le, hs.law h.right_le, ← mul_add, ← add_div, h.m_add,
    div_self B.m_pos.ne', mul_one]

end BandPair

theorem bandStable_bot : BandStable B slot ⊥ := fun _ _ _ => by simp

theorem BoxLaw.bandStable_top (h : BoxLaw B slot) : BandStable B slot ⊤ :=
  fun _ _ hlr => by simpa only [top_inf_eq] using (hlr.isCompl h).sup_eq_top

end OAI.NumberTheory.BSD
