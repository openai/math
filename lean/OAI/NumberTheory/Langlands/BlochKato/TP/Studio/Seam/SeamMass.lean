module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamSize
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.ConeIntegral

/-!
# The two masses

`p.mass` is μ(p), and `p.flip.mass` is ν(p).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

open Multiplicative _root_.MeasureTheory Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Seam

open Langlands

theorem bound_bal (p : Seam G) (z : TimeGroup G) (j : ℕ) :
    |p.bal z| ≤ exp (-cone 4 z.1.toAdd) * p.weight j :=
  (p.bound j z.2).le z.1.toAdd

theorem bound_rate (p : Seam G) {a : ℝ} (ha : a ≤ 4) (z : TimeGroup G) (j : ℕ) :
    |p z| ≤ exp (-cone (a-1/2) z.1.toAdd) * p.size a j := by
  rw [p.via_bal z, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((p.size_bound ha j z.2).le z.1.toAdd) (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (p.size_nonneg ha _)
  apply Real.exp_le_exp.mpr
  unfold cone
  linarith [neg_le_abs z.1.toAdd]

theorem bound_apply (p : Seam G) (z : TimeGroup G) (j : ℕ) :
    |p z| ≤ exp (-cone (7/2) z.1.toAdd) * p.weight j := by
  rw [show (7:ℝ)/2 = 4-1/2 by norm_num]
  exact p.bound_rate le_rfl z j

theorem bound_size (p : Seam G) (z : TimeGroup G) (j : ℕ) :
    |p z| ≤ exp (-cone 2 z.1.toAdd) * p.size (5/2) j := by
  simpa only [show (5:ℝ)/2 - 1/2 = 2 by norm_num] using
    p.bound_rate (show (5:ℝ)/2 ≤ 4 by norm_num) z j

variable [IsTopologicalGroup G]

theorem continuous_bal (p : Seam G) : Continuous p.bal := by
  obtain ⟨K, hK⟩ := p.exists_level
  rw [continuous_iff_continuousAt]
  intro z
  have h : Continuous (fun x : TimeGroup G => p.bal (x.1, z.2)) :=
    (p.rapid _).smooth.continuous.comp continuous_fst.toAdd
  apply h.continuousAt.congr
  have hh : ∀ᶠ x : TimeGroup G in 𝓝 z, z.2⁻¹ * x.2 ∈ K :=
    (continuous_const.mul continuous_snd).continuousAt.eventually
      (K.toOpenSubgroup.isOpen.mem_nhds (by simp))
  exact hh.mono (fun _ hx => hK.bal.same hx _)

@[fun_prop]
theorem continuous (p : Seam G) : Continuous p := by
  rw [funext p.via_bal]
  exact ((continuous_fst.toAdd.div_const 2).neg.rexp).mul p.continuous_bal

variable [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

private theorem measure_time :
    MeasurePreserving (fun z : TimeGroup G => z.1.toAdd) (TimeGroup.kappa G) volume :=
  TimeGroup.preserving_toAdd.comp measurePreserving_fst

theorem integrable (p : Seam G) : Integrable p (TimeGroup.kappa G) :=
  (measure_time.integrable_comp_of_integrable
    ((integrable_cone (a := 7/2) (by norm_num)).mul_const (p.weight 0))).mono'
    p.continuous.aestronglyMeasurable (Eventually.of_forall (fun z =>
      p.bound_apply z 0))

theorem integrable_bal (p : Seam G) : Integrable p.bal (TimeGroup.kappa G) :=
  (measure_time.integrable_comp_of_integrable
    ((integrable_cone (a := 4) (by norm_num)).mul_const (p.weight 0))).mono'
    p.continuous_bal.aestronglyMeasurable (Eventually.of_forall (fun z =>
      p.bound_bal z 0))

def mass : Seam G →ₗ[ℝ] ℝ where
  toFun p := ∫ z, p z ∂TimeGroup.kappa G
  map_add' p q := integral_add p.integrable q.integrable
  map_smul' r p := integral_const_mul r p

theorem mass_def (p : Seam G) : p.mass = ∫ z, p z ∂TimeGroup.kappa G := rfl

theorem flip_mass (p : Seam G) :
    p.flip.mass = ∫ z, exp z.1.toAdd * p z ∂TimeGroup.kappa G := by
  rw [mass_def, ← integral_inv_eq_self]
  simp [flip_apply]

theorem mass_mono : Monotone (mass (G := G)) :=
  fun p q h => integral_mono p.integrable q.integrable h

theorem mass_nonneg {p : Seam G} (hp : 0 ≤ p) : 0 ≤ p.mass := by
  simpa using mass_mono hp

theorem mass_pos {p : Seam G} (hp : 0 < p) : 0 < p.mass := by
  have : ∃ z, p z ≠ 0 := by
    by_contra! h
    exact hp.ne' (ext _ _ h)
  obtain ⟨_, hz⟩ := this
  exact integral_pos_of_integrable_nonneg_nonzero p.continuous p.integrable hp.le hz

theorem mass_strictMono : StrictMono (mass (G := G)) := by
  intro p q h
  rw [← sub_pos, ← map_sub]
  exact mass_pos (sub_pos.mpr h)

theorem abs_mass_le_size (p : Seam G) (j : ℕ) : |p.mass| ≤ p.size (5/2) j := by
  rw [mass_def, ← Real.norm_eq_abs]
  let T : TimeGroup G → ℝ := fun z => z.1.toAdd
  let f := fun t => exp (-cone 2 t) * p.size (5/2) j
  have hf : Integrable f := (integrable_cone (by norm_num)).mul_const _
  have hT : MeasurePreserving T (TimeGroup.kappa G) volume := measure_time
  calc
    _ ≤ ∫ z, f (T z) ∂TimeGroup.kappa G :=
      norm_integral_le_of_norm_le (hT.integrable_comp_of_integrable hf)
        (Eventually.of_forall (fun z => p.bound_size z j))
    _ = ∫ t, f t := by
      rw [← integral_map hT.measurable.aemeasurable, hT.map_eq]
      rw [hT.map_eq]
      exact hf.aestronglyMeasurable
    _ ≤ _ := by
      dsimp only [f]
      rw [integral_mul_const, integral_cone (by norm_num)]
      norm_num

theorem abs_mass_le (p : Seam G) (j : ℕ) : |p.mass| ≤ p.weight j :=
  (p.abs_mass_le_size j).trans (p.size_le_weight (by norm_num) j)

theorem abs_flip_mass_le (p : Seam G) (j : ℕ) : |p.flip.mass| ≤ p.weight j := by
  simpa using p.flip.abs_mass_le j

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
