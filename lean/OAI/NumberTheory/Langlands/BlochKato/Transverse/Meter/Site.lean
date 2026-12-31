module

public import OAI.NumberTheory.Langlands.BlochKato.LHom
public import OAI.NumberTheory.Langlands.BlochKato.Section.DivSys
public import OAI.Probability.Langlands.PointLift
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Sites of observation

An ordinary charge will be localized on a measure space `Ω`. A site is
the input datum: a depth valuation at each point, with exact degree
formula on pieces bounded by a barrier.

Normalize by the barrier; pass to the measure weighted by the barrier,
finite. Lift the normalized evaluations.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter

open Section MeasureTheory Topology
open Filter hiding map_sup map_inf
open scoped ENNReal

variable {D : DivSys}

variable {Ω : Type} [MeasurableSpace Ω]

structure Site (D : DivSys) (i : Bool) (μ : Measure Ω) where
  read : Ω → LHom D ℝ
  meas (d) : Measurable (fun z => read z d)
  bar : D
  nonneg : 0 ≤ bar
  pos (z) : 0 < read z bar
  bound (d) : ∃ C : ℝ, ∀ z, |read z d| ≤ C * read z bar
  rate {d} (hd : 0 ≤ d) {C : ℝ} (hc : 0 ≤ C) (h : d ≤ C • bar) :
    ENNReal.ofReal (D.deg d i) = ∫⁻ z, ENNReal.ofReal (read z d) ∂μ

namespace Site

open Probability.Langlands

variable {μ : Measure Ω} {i : Bool} (s : Site D i μ)

/-- Normalizing density. -/
abbrev τ (z) := s.read z s.bar

def ν : Measure Ω := μ.withDensity (fun z => ENNReal.ofReal (s.τ z))

instance : IsFiniteMeasure s.ν where
  measure_univ_lt_top := by
    rw [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← s.rate s.nonneg (C := 1) zero_le_one (by rw [one_smul])]
    exact ENNReal.ofReal_lt_top

lemma ae_ν : ae s.ν = ae μ := by
  apply Filter.ext
  intro t
  rw [← eventually_mem_set, ν, ae_withDensity_iff (s.meas _).ennreal_ofReal]
  exact ⟨fun h => eventually_mem_set.mp (h.mono fun z hz =>
      hz (ENNReal.ofReal_pos.mpr (s.pos z)).ne'),
    fun h => (eventually_mem_set.mpr h).mono (fun _ hz _ => hz)⟩

instance [NeZero μ] : NeZero s.ν where
  out := ae_neBot.mp (by rw [s.ae_ν]; exact ae_neBot.mpr (NeZero.ne _))

lemma measurable_back {α : Type} [MeasurableSpace α] {f : Ω → α}
    (hf : AEMeasurable f s.ν) : AEMeasurable f μ := by
  obtain ⟨g,hg,e⟩ := hf
  exact ⟨g,hg,s.ae_ν ▸ e⟩

lemma weight {f : Ω → ℝ≥0∞} (hf : AEMeasurable f s.ν) :
    ∫⁻ z, f z ∂s.ν = ∫⁻ z, ENNReal.ofReal (s.τ z) * f z ∂μ :=
  lintegral_withDensity_eq_lintegral_mul₀ ((s.meas _).ennreal_ofReal.aemeasurable)
    (s.measurable_back hf)

def magnify (a : ℝ) (ha : 0 ≤ a) (r : LHom D ℝ) : LHom D ℝ where
  toFun d := a * r d
  map_add' := by simp [mul_add]
  map_smul' := by simp [mul_left_comm]
  map_sup' x y := by
    rw [map_sup]
    exact (show Monotone (a * ·) from fun _ _ h => mul_le_mul_of_nonneg_left h ha).map_max
  map_inf' x y := by
    rw [map_inf]
    exact (show Monotone (a * ·) from fun _ _ h => mul_le_mul_of_nonneg_left h ha).map_min

lemma magnify_apply (a ha) (r : LHom D ℝ) (d) :
    magnify a ha r d = a * r d := (rfl)

def ρ (z : Ω) : LHom D ℝ := magnify (s.τ z)⁻¹ (inv_nonneg.mpr (s.pos z).le) (s.read z)

lemma evalρ (z d) : s.ρ z d = s.read z d / s.τ z :=
  (magnify_apply ..).trans (div_eq_inv_mul ..).symm

lemma measρ (d) : Measurable (fun z => s.ρ z d) := by
  simp_rw [s.evalρ]
  exact (s.meas d).div (s.meas _)

lemma scale (z d) : s.τ z * s.ρ z d = s.read z d := by
  rw [s.evalρ, mul_div_cancel₀ _ (s.pos z).ne']

lemma barρ (z) : s.ρ z s.bar = 1 := by rw [s.evalρ, div_self (s.pos z).ne']

lemma boundρ (d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |s.ρ z d| ≤ C := by
  obtain ⟨C,h⟩ := s.bound d
  refine ⟨max C 0, le_max_right .., fun z => le_trans ?_ (le_max_left ..)⟩
  rw [s.evalρ, abs_div, abs_of_pos (s.pos z), div_le_iff₀ (s.pos z)]
  exact h z

variable (L : PointLift s.ν)

private lemma limρ (z d) : ∃ a, Tendsto (fun x => s.ρ x d) (L z) (𝓝 a) := by
  obtain ⟨C,_,h⟩ := s.boundρ d
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
    ((L z).map (fun x => s.ρ x d))
    (le_principal_iff.mpr (show ∀ᶠ x in (L z : Filter Ω), s.ρ x d ∈ _ from
      .of_forall fun x => abs_le.mp (h x)))
  exact ⟨a,ha⟩

def lens (z : Ω) : LHom D ℝ where
  toFun d := (s.limρ L z d).choose
  map_add' x y := by
    refine tendsto_nhds_unique (s.limρ L z _).choose_spec ?_
    simp_rw [map_add]
    exact (s.limρ L z x).choose_spec.add (s.limρ L z y).choose_spec
  map_smul' a x := by
    refine tendsto_nhds_unique (s.limρ L z _).choose_spec ?_
    simp_rw [map_smul]
    exact (s.limρ L z x).choose_spec.const_mul a
  map_sup' x y := by
    refine tendsto_nhds_unique (s.limρ L z _).choose_spec ?_
    simp_rw [map_sup]
    exact (s.limρ L z x).choose_spec.max (s.limρ L z y).choose_spec
  map_inf' x y := by
    refine tendsto_nhds_unique (s.limρ L z _).choose_spec ?_
    simp_rw [map_inf]
    exact (s.limρ L z x).choose_spec.min (s.limρ L z y).choose_spec

lemma focus (z d) :
    Tendsto (fun x => s.ρ x d) (L z) (𝓝 (s.lens L z d)) :=
  (s.limρ L z d).choose_spec

lemma bar_lens (z) : s.lens L z s.bar = 1 :=
  tendsto_nhds_unique (s.focus L z _) (by simp_rw [barρ]; exact tendsto_const_nhds)

lemma ae_lens (d) : ∀ᵐ z ∂μ, s.lens L z d = s.ρ z d := by
  rw [← s.ae_ν]
  exact (L.ae_tendsto (s.measρ d).aemeasurable).mono fun z hz =>
    tendsto_nhds_unique (s.focus L z _) hz

end Site
end OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter
