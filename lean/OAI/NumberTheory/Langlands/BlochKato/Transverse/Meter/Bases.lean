module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter.Site
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Lane
public import OAI.Analysis.Langlands.Age.Pitch

/-! # Concrete sites -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter

open Analysis.Langlands

open _root_.MeasureTheory TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (B : Surface G)

def relRead (z : TimeGroup G) : LHom B.D ℝ where
  toFun d := B.age d z
  map_add' := by simp
  map_smul' := by simp
  map_sup' := by simp
  map_inf' := by simp

lemma read_rel (z d) : relRead B z d = B.age d z := rfl

def relative : Site B.D false (kappa G) where
  read := relRead B
  meas d := (B.age d).measurable
  bar := B.rel (Age.barrier G)
  nonneg := B.rel.nonneg Age.barrier_nonneg
  pos z := by
    rw [read_rel, B.age_rel, Age.apply_eq, Age.sig_barrier]
    exact mul_pos (inv_pos.mpr (Age.rt_pos z)) (Real.exp_pos _)
  bound d := by
    obtain ⟨C,_,h⟩ := (B.age d).abs_le_barrier
    exact ⟨C,fun z => by simpa [read_rel] using Age.le_iff.mp h z⟩
  rate {d} hd {C} _ h := by
    rw [← map_smul] at h
    have e : B.D.deg d false = Age.H (B.age d) := by
      conv_lhs => rw [← B.rel_only hd h, B.deg_rel, Surface.moment_h]
    rw [e]
    exact ofReal_integral_eq_lintegral_ofReal (B.age d).integrable
      (.of_forall fun z => (relRead B z).nonneg hd)

variable (i : Bool) (p : Nat.Primes)

def axisRead (z : Phase G p) : LHom B.D ℝ where
  toFun d := B.strip i p d z
  map_add' := by simp
  map_smul' := by simp
  map_sup' := by simp
  map_inf' := by simp

lemma read_axis (z d) : axisRead B i p z d = B.strip i p d z := rfl

def axial : Site B.D i (phaseMeasure G p) where
  read := axisRead B i p
  meas d := (B.strip i p d).measurable.mono (B.m_le p) le_rfl
  bar := B.lane i p (Mask.const 1)
  nonneg := (B.lane i p).nonneg (Mask.const.nonneg zero_le_one)
  pos z := by simp [read_axis]
  bound d := by
    obtain ⟨C,_,h⟩ := (B.strip i p d).bounded
    exact ⟨C,by simpa [read_axis] using h⟩
  rate {d} hd {C} _ h := by
    rw [← map_smul] at h
    conv_lhs => rw [← B.lane_only i p hd h, B.deg_lane]
    simpa only [Section.wp_self, read_axis] using ofReal_integral_eq_lintegral_ofReal
      ((B.strip i p d).integrable (μ := phaseMeasure G p) (B.m_le p))
      (.of_forall fun z => (axisRead B i p z).nonneg hd)

lemma axial_τ (z) : (axial B i p).τ z = 1 := by simp [axial, Site.τ, read_axis]

end OAI.NumberTheory.Langlands.BlochKato.Transverse.Meter
