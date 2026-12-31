module

public import OAI.Analysis.Langlands.Age.Tape
public import OAI.Analysis.Langlands.Age.Laws
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.Circle
import OAI.NumberTheory.Langlands.EnergyLimit

/-!
# Working with atoms
-/

public section
noncomputable section

open MeasureTheory Filter Multiplicative
open scoped Topology OAI.Analysis.Langlands.Frobenius

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Z : UDual G → Measure ℝ}

section
variable (ρ : UDual G) (t : ℝ)

@[expose] def sampleLinear : Age G →ₗ[ℝ] ρ.Mat where
  toFun f := f.sample ρ t
  map_add' f g := by
    change _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample (f+g).song _ _ = _
    rw [song_add, _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_add f.int_song g.int_song]; rfl
  map_smul' c f := by
    change _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample (c • f).song _ _ = _
    rw [song_smul, _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_smul, Complex.coe_smul]; rfl

@[simp] theorem sample_zero : (0 : Age G).sample ρ t = 0 := map_zero (sampleLinear ρ t)
@[simp] theorem sample_add (f g : Age G) :
    (f+g).sample ρ t = f.sample ρ t + g.sample ρ t := map_add (sampleLinear ρ t) f g
@[simp] theorem sample_sub (f g : Age G) :
    (f-g).sample ρ t = f.sample ρ t - g.sample ρ t := map_sub (sampleLinear ρ t) f g
@[simp] theorem sample_smul (f : Age G) (c : ℝ) :
    (c • f).sample ρ t = c • f.sample ρ t := map_smul (sampleLinear ρ t) c f
@[simp] theorem sample_sum {ι : Type*} (s : Finset ι) (f : ι → Age G) :
    (∑ i ∈ s, f i).sample ρ t = ∑ i ∈ s, (f i).sample ρ t :=
  map_sum (sampleLinear ρ t) f s

theorem fades_sample {f : ℕ → Age G} {g} (h : Fades (fun n => f n - g)) :
    Tendsto (fun n => (f n).sample ρ t) atTop (𝓝 (g.sample ρ t)) := by
  refine _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.tendsto_sample (fun n => (f n).int_song) g.int_song ?_ _ _
  simpa only [sig_sub, Pi.sub_apply, song, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] using h.tendsto_sig

theorem sample_left (f : Age G) (a) :
    (f.left a).sample ρ t = f.sample ρ t * TimeMode.ρ (ρ,t) a⁻¹ := by
  have h := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_mul_left f.int_song a⁻¹ ρ t
  unfold song at h
  simpa [sample] using h

theorem sample_slide (f : Age G) (x) :
    (f.slide x).sample ρ t = timeChar t (ofAdd x) • f.sample ρ t := by
  erw [slide, sample_left, TimeMode.ρ_apply]
  simp only [Prod.fst_inv, Prod.snd_inv, timeChar_inv, neg_neg]
  simp

end

namespace Score.Atoms

variable {M : Score G} (h : M.Atoms Z)
include h

theorem null_iff (f : Age G) :
    M.Null f ↔ ∀ ρ t, (Z ρ).real {t} ≠ 0 → f.sample ρ t = 0 := by
  rw [Null, ← norm_eq_zero, ← sq_eq_zero_iff, ← (h f).tsum_eq]
  constructor
  · intro he ρ t hn
    have a := (h f).summable.le_tsum (ρ,t) (fun _ _ => atom_nonneg _ _ _ _)
    rw [he] at a
    have e : atom Z f ρ t = 0 := le_antisymm a (atom_nonneg _ _ _ _)
    simpa [atom, hn] using e
  · intro ha
    convert tsum_zero (α := ℝ) using 1
    refine tsum_congr fun ⟨ρ,t⟩ => ?_
    by_cases hn : (Z ρ).real {t} = 0
    · simp [atom, hn]
    · simp [atom, ha ρ t hn]

theorem multiplier (f g : Age G) (c : ℝ → ℂ)
    (e : ∀ ρ t, g.sample ρ t = c t • f.sample ρ t) :
    HasSum (fun i : UDual G × ℝ => ‖c i.2‖ ^ 2 * atom Z f i.1 i.2) (‖M.vec g‖ ^ 2) := by
  convert h g using 1
  ext i
  rcases i with ⟨ρ,t⟩
  simp [atom, e, norm_smul, mul_pow, mul_left_comm (‖c _‖ ^ 2)]


set_option backward.isDefEq.respectTransparency.types false in
theorem recurrent (f : Age G) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun n => M.vec (f.slide (t n))) atTop (𝓝 (M.vec f)) := by
  let F (x : ℝ → Circle) := ∑' i : UDual G × ℝ,
    ‖(x i.2 : ℂ) - 1‖ ^ 2 * atom Z f i.1 i.2
  have hc : Continuous F := by
    refine continuous_tsum (fun i => by fun_prop) ((h f).summable.mul_left (2 ^ 2)) ?_
    rintro ⟨ρ,t⟩ x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (atom_nonneg _ _ _ _))]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (atom_nonneg _ _ _ _)
    exact (norm_sub_le ..).trans (by simp; norm_num)
  let d (t : ℝ) : Circle := ⟨timeChar t (ofAdd 1), by
    change dist (timeChar t (ofAdd 1)) 0 = 1
    simp⟩
  have hcluster : MapClusterPt (F 1) atTop (fun n : ℕ => F (d ^ n)) :=
    ClusterPt.map (mapClusterPt_one_atTop_pow d) hc.continuousAt
      (by rw [Tendsto, map_map]; exact le_rfl)
  have e (n : ℕ) : F (d ^ n) = ‖M.vec (f.slide n) - M.vec f‖ ^ 2 := by
    rw [← map_sub]
    refine (h.multiplier f _ (fun t => ((d ^ n) t : ℂ) - 1) ?_).tsum_eq
    intro ρ t
    rw [sample_sub, sample_slide, Pi.pow_apply, Circle.coe_pow, sub_smul, one_smul]
    simp [d, ← map_pow]
    rw [show ofAdd (1 : ℝ) ^ n = ofAdd (n : ℝ) from congrArg ofAdd (show n • (1 : ℝ) = n by simp)]
  rw [show F 1 = 0 by simp [F]] at hcluster
  obtain ⟨p,hp,l⟩ := hcluster.tendsto_subseq
  refine ⟨fun i => p i,tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop,
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  simpa only [Function.comp_def, e, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using l.sqrt

end Score.Atoms
end OAI.Analysis.Langlands.Age
