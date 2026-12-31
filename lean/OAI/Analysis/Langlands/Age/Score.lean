module

public import OAI.Analysis.Langlands.AgeBasic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Abstract energy and mixed number

Conventions: squared norm is twice energy. Mixed number subtracts inner product.
See P9 `sw:S1:mixed`.
-/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace

open MeasureTheory Filter Set Multiplicative
open scoped Topology

namespace OAI.Analysis.Langlands.Age
open NumberTheory.Langlands.TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (G) in
/-- A Hilbert-valued realization of spectral energy. -/
structure Score where
  Space : Type
  [nr : NormedAddCommGroup Space]
  [ip : InnerProductSpace ℝ Space]
  [complete : CompleteSpace Space]
  vec : Age G →ₗ[ℝ] Space

namespace Score
attribute [instance] nr ip complete

variable (M : Score G)

/-- Energy. -/
def Q (f : Age G) : ℝ := ‖M.vec f‖ ^ 2 / 2

/-- Zero-energy. -/
def Null (f : Age G) : Prop := M.vec f = 0

def null : Submodule ℝ (Age G) := LinearMap.ker M.vec

@[simp] theorem mem_null {f} : f ∈ M.null ↔ M.Null f := Iff.rfl

/-- Mixed number. -/
def I : Age G →ₗ[ℝ] Age G →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => H f * V g + H g * V f - ⟪M.vec f, M.vec g⟫)
    (by intros; simp [inner_add_left]; ring)
    (by intros; simp [inner_smul_left]; ring)
    (by intros; simp [inner_add_right]; ring)
    (by intros; simp [inner_smul_right]; ring)

theorem I_def (f g : Age G) :
    M.I f g = H f * V g + H g * V f - ⟪M.vec f, M.vec g⟫ := rfl

theorem I_comm (f g : Age G) : M.I f g = M.I g f := by
  rw [I_def, I_def, add_comm, real_inner_comm]

theorem I_self (f : Age G) : M.I f f = 2 * (H f * V f - M.Q f) := by
  rw [I_def, Q, real_inner_self_eq_norm_sq]
  ring

theorem Q_nonneg (f : Age G) : 0 ≤ M.Q f := by unfold Q; positivity

@[simp] theorem Q_zero : M.Q 0 = 0 := by simp [Q]
@[simp] theorem Q_neg (f : Age G) : M.Q (-f) = M.Q f := by simp [Q]
@[simp] theorem Q_smul (c : ℝ) (f : Age G) : M.Q (c • f) = c ^ 2 * M.Q f := by
  rw [Q, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Q, mul_div_assoc]

theorem Q_add (f g : Age G) : M.Q (f + g) = M.Q f + M.Q g + ⟪M.vec f, M.vec g⟫ := by
  rw [Q, Q, Q, map_add, norm_add_sq_real]
  ring

theorem Q_sub (f g : Age G) : M.Q (f - g) = M.Q f + M.Q g - ⟪M.vec f, M.vec g⟫ := by
  simp [sub_eq_add_neg, Q_add]

@[simp] theorem Q_eq_zero {f : Age G} : M.Q f = 0 ↔ M.Null f := by
  simp [Q, Null]

@[simp] theorem null_zero : M.Null 0 := map_zero _

section
variable {M} {f g : Age G}
theorem Null.add (hf : M.Null f) (hg : M.Null g) : M.Null (f + g) :=
  M.null.add_mem hf hg
theorem Null.sub (hf : M.Null f) (hg : M.Null g) : M.Null (f - g) :=
  M.null.sub_mem hf hg
theorem Null.neg (hf : M.Null f) : M.Null (-f) :=
  M.null.neg_mem hf
theorem Null.smul (hf : M.Null f) (c : ℝ) : M.Null (c • f) :=
  M.null.smul_mem _ hf

theorem Null.vec (hf : M.Null f) : M.vec f = 0 := hf
theorem Null.Q (hf : M.Null f) : M.Q f = 0 := M.Q_eq_zero.mpr hf
theorem Null.I (hf : M.Null f) (g : Age G) :
    M.I f g = H f * V g + H g * V f := by
  simp [I_def, hf.vec]
end

/-- Order-bounded convergence with absolute moments and energy. -/
structure Converges (f : ℕ → Age G) (a : Age G) : Prop where
  bounded : ∃ b, ∀ n, |f n| ≤ b
  horiz : Tendsto (fun n => H (|f n - a|)) atTop (𝓝 0)
  vert : Tendsto (fun n => V (|f n - a|)) atTop (𝓝 0)
  vec : Tendsto (fun n => M.vec (f n)) atTop (𝓝 (M.vec a))

theorem converges_const (a : Age G) : M.Converges (fun _ => a) a where
  bounded := ⟨_, fun _ => le_rfl⟩
  horiz := by simp
  vert := by simp
  vec := tendsto_const_nhds

namespace Converges

variable {M} {f g : ℕ → Age G} {a b : Age G}

theorem tendsto_H (h : M.Converges f a) : Tendsto (fun n => H (f n)) atTop (𝓝 (H a)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => by rw [Real.norm_eq_abs, ← map_sub]; exact abs_H_le _) h.horiz

theorem tendsto_V (h : M.Converges f a) : Tendsto (fun n => V (f n)) atTop (𝓝 (V a)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => by rw [Real.norm_eq_abs, ← map_sub]; exact abs_V_le _) h.vert

theorem tendsto_Q (h : M.Converges f a) :
    Tendsto (fun n => M.Q (f n)) atTop (𝓝 (M.Q a)) :=
  (h.vec.norm.pow _).div_const _

theorem tendsto_I (hf : M.Converges f a) (hg : M.Converges g b) :
    Tendsto (fun n => M.I (f n) (g n)) atTop (𝓝 (M.I a b)) :=
  ((hf.tendsto_H.mul hg.tendsto_V).add (hg.tendsto_H.mul hf.tendsto_V)).sub
    (hf.vec.inner hg.vec)

theorem add (hf : M.Converges f a) (hg : M.Converges g b) :
    M.Converges (fun n => f n + g n) (a + b) where
  bounded := by
    obtain ⟨c, hc⟩ := hf.bounded
    obtain ⟨d, hd⟩ := hg.bounded
    exact ⟨_, fun n => (abs_add_le ..).trans (add_le_add (hc n) (hd n))⟩
  horiz := by
    have h := hf.horiz.add hg.horiz
    rw [add_zero] at h
    refine squeeze_zero (fun n => H_nonneg (abs_nonneg _)) (fun n => ?_) h
    rw [← map_add, add_sub_add_comm]
    exact H_mono (abs_add_le ..)
  vert := by
    have h := hf.vert.add hg.vert
    rw [add_zero] at h
    refine squeeze_zero (fun n => V_nonneg (abs_nonneg _)) (fun n => ?_) h
    rw [← map_add, add_sub_add_comm]
    exact V_mono (abs_add_le ..)
  vec := by simpa only [map_add] using hf.vec.add hg.vec

theorem neg (hf : M.Converges f a) : M.Converges (fun n => -f n) (-a) where
  bounded := by simpa using hf.bounded
  horiz := by simpa only [show ∀ x y : Age G, -x - -y = -(x - y) by intros; abel, abs_neg] using hf.horiz
  vert := by simpa only [show ∀ x y : Age G, -x - -y = -(x - y) by intros; abel, abs_neg] using hf.vert
  vec := by simpa only [map_neg] using hf.vec.neg

theorem sub (hf : M.Converges f a) (hg : M.Converges g b) :
    M.Converges (fun n => f n - g n) (a - b) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg


theorem smul_const (hf : M.Converges f a) (c : ℝ) :
    M.Converges (fun n => c • f n) (c • a) := by
  have habs (f : Age G) : |c • f| = |c| • |f| := by ext; simp [abs_mul]
  constructor
  · obtain ⟨b, hb⟩ := hf.bounded
    exact ⟨|c| • b, fun n => by
      rw [habs]; exact smul_le_smul_of_nonneg_left (hb n) (abs_nonneg _)⟩
  · simpa only [← smul_sub, habs, map_smul, smul_zero] using hf.horiz.const_smul |c|
  · simpa only [← smul_sub, habs, map_smul, smul_zero] using hf.vert.const_smul |c|
  · simpa only [map_smul] using hf.vec.const_smul c

end Converges

theorem converges_line {c : ℕ → ℝ} {a : ℝ} (h : Tendsto c atTop (𝓝 a)) (f : Age G) :
    M.Converges (fun n => c n • f) (a • f) := by
  have habs (c : ℝ) : |c • f| = |c| • |f| := by ext; simp [abs_mul]
  have h0 : Tendsto (fun n => |c n - a|) atTop (𝓝 0) := by
    simpa using (h.sub_const a).abs
  constructor
  · obtain ⟨C, hC⟩ := h.abs.bddAbove_range
    exact ⟨C • |f|, fun n => by
      rw [habs]; exact smul_le_smul_of_nonneg_right (hC (mem_range_self n)) (abs_nonneg _)⟩
  · simpa only [← sub_smul, habs, map_smul, zero_smul] using h0.smul_const (H (|f|))
  · simpa only [← sub_smul, habs, map_smul, zero_smul] using h0.smul_const (V (|f|))
  · simpa only [map_smul] using h.smul_const (M.vec f)

end Score
end OAI.Analysis.Langlands.Age
