module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Window

/-!
# Smooth trimming
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Seam

open Window

def trim (p : Seam G) (T : ℝ) : Seam G :=
  p.chop (f := lamp T) (fun j => ⟨_, lamp_bound T j⟩)

variable {p q : Seam G} {T : ℝ}

theorem trim_apply (p : Seam G) (T : ℝ) (z) :
    p.trim T z = lamp T z.1.toAdd * p z := p.chop_apply _ z

theorem Level.trim {K} (h : p.Level K) (T : ℝ) : (p.trim T).Level K := h.chop _

theorem trim_eq (p : Seam G) {z : TimeGroup G} (hz : |z.1.toAdd| ≤ T) :
    p.trim T z = p z := by rw [trim_apply, lamp_one hz, one_mul]

theorem trim_box (p : Seam G) (h : 0 ≤ T) : (p.trim T).InBox (T+1) := by
  intro z hz
  rw [trim_apply, mul_ne_zero_iff] at hz
  exact (lamp_support h hz.1).le

theorem trim_nonneg (hp : 0 ≤ p) (h : 0 ≤ T) : 0 ≤ p.trim T := by
  intro z
  rw [trim_apply]
  exact mul_nonneg (lamp_nonneg h _) (hp z)

theorem trim_le (hp : 0 ≤ p) (T : ℝ) : p.trim T ≤ p := by
  intro z
  rw [trim_apply]
  exact mul_le_of_le_one_left (hp z) (lamp_le_one ..)

theorem trim_mono (hp : 0 ≤ p) : Monotone p.trim := by
  intro _ _ h z
  rw [trim_apply, trim_apply]
  exact mul_le_mul_of_nonneg_right (lamp_mono h _) (hp z)

theorem flip_trim (p : Seam G) (T : ℝ) : (p.trim T).flip = p.flip.trim T := by
  ext z
  rw [flip_apply, trim_apply, trim_apply, flip_apply,
    show z⁻¹.1.toAdd = -z.1.toAdd from rfl, lamp_even, mul_left_comm]

def tariff (j : ℕ) : ℝ := 2^j * (2 * bill j)

theorem tariff_nonneg (j : ℕ) : 0 ≤ tariff j :=
  mul_nonneg (by positivity) (mul_nonneg (by positivity) (bill_nonneg j))

theorem weight_trim (p : Seam G) (T : ℝ) (j : ℕ) :
    (p.trim T).weight j ≤ tariff j * p.weight j := by
  rw [tariff, mul_assoc]
  exact p.weight_chop _ (lamp_bound T j)

theorem size_trim_sub (p : Seam G) (T : ℝ) {a : ℝ} (ha : a ≤ 4) (j : ℕ) :
    (p.trim T - p).size a j ≤
      exp ((a-4)*T) * ((tariff j + 1) * p.weight j) := by
  have ht (z) (hz : (p.trim T - p) z ≠ 0) : T ≤ |z.1.toAdd| := by
    by_contra! h
    exact hz (by rw [sub_apply, trim_eq _ h.le, sub_self])
  apply le_trans (size_tail ha ht j)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [add_mul, one_mul]
  exact (weight_sub_le ..).trans (add_le_add_left (weight_trim ..) _)

open Filter
open scoped Topology

theorem size_trim_tendsto (p : Seam G) {a : ℝ} (ha : a < 4) (j : ℕ) :
    Tendsto (fun T => (p.trim T - p).size a j) atTop (𝓝 0) := by
  apply squeeze_zero (fun T => size_nonneg _ ha.le _) (fun T => p.size_trim_sub T ha.le j)
  have h : Tendsto (fun T => (a-4)*T) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr ha)
  have he := Real.tendsto_exp_atBot.comp h
  simpa using he.mul_const ((tariff j + 1) * p.weight j)

variable [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

theorem mass_trim_tendsto (p : Seam G) :
    Tendsto (fun T => (p.trim T).mass) atTop (𝓝 p.mass) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun T => ?_)
    (p.size_trim_tendsto (show (5:ℝ)/2 < 4 by norm_num) 0)
  rw [← map_sub]
  exact abs_mass_le_size _ _

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
