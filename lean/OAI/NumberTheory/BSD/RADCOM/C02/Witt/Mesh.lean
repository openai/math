module

public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A mesh for the positive-lattice model

We use fixed mesh step data on [1,p), with mesh spacing 1/n, sample
at left endpoints. The `avg` functional integrates with respect to dr/r².
-/

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt
open Tape Filter Set MeasureTheory Topology

variable (p : Nat.Primes) (i : ℕ)

/-- Mesh samples. -/
abbrev Mesh := Fin ((p.val - 1) * n i)

namespace Mesh

lemma card_pos : 0 < (p.val - 1) * n i :=
  Nat.mul_pos (Nat.sub_pos_of_lt p.property.one_lt) (n_pos i)

/-- Index of mesh interval containing x (for x in the integration interval). -/
def snap (x : ℝ) : Mesh p i :=
  ⟨⌊(x-1) * n i⌋₊ % _, Nat.mod_lt _ (card_pos p i)⟩

lemma measurable_snap : Measurable (snap p i) :=
  (measurable_of_countable (fun k : ℕ => (⟨k % _, Nat.mod_lt _ (card_pos p i)⟩ : Mesh p i))).comp
    (((measurable_id'.sub_const 1).mul_const (n i : ℝ)).nat_floor)

variable {p i}

/-- Left endpoint of mesh interval. -/
def r (m : Mesh p i) : ℝ := 1 + m.val / (n i : ℝ)

/-- Right endpoint (not included). -/
def nextR (m : Mesh p i) : ℝ := m.r + 1 / (n i : ℝ)

section
variable (m : Mesh p i)

lemma one_le_r : 1 ≤ m.r := by unfold r; bound

lemma r_pos : 0 < m.r := lt_of_lt_of_le one_pos m.one_le_r

lemma r_lt_nextR : m.r < m.nextR :=
  lt_add_of_pos_right _ (one_div_pos.mpr (n_pos_real i))

lemma nextR_le : m.nextR ≤ p.val := by
  rw [nextR, r, add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ (n_pos_real i)]
  have h : (m.val : ℝ) + 1 ≤ ↑((p.val - 1) * n i) := by exact_mod_cast m.isLt
  rwa [Nat.cast_mul, Nat.cast_sub p.property.pos, Nat.cast_one] at h

lemma r_lt : m.r < p.val := m.r_lt_nextR.trans_le m.nextR_le

lemma r_mem : m.r ∈ Ico 1 (p.val : ℝ) := ⟨m.one_le_r,m.r_lt⟩

lemma snap_eq_iff {x : ℝ} (hx : x ∈ Ico 1 (p.val : ℝ)) :
    snap p i x = m ↔ x ∈ Ico m.r m.nextR := by
  have hn : 0 ≤ (x-1) * n i := mul_nonneg (sub_nonneg.mpr hx.1) (by positivity)
  have hk : ⌊(x-1) * n i⌋₊ < (p.val-1)*n i := by
    rw [Nat.floor_lt hn, Nat.cast_mul, Nat.cast_sub p.property.pos, Nat.cast_one]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_right hx.2 _) (n_pos_real i)
  rw [snap, Fin.ext_iff, Fin.val_mk, Nat.mod_eq_of_lt hk, Nat.floor_eq_iff hn,
    mem_Ico, nextR, r, add_assoc, ← add_div]
  symm
  rw [← le_sub_iff_add_le', ← sub_lt_iff_lt_add', div_le_iff₀ (n_pos_real i),
    lt_div_iff₀ (n_pos_real i)]

lemma snap_r : snap p i m.r = m :=
  (m.snap_eq_iff m.r_mem).mpr ⟨le_rfl, m.r_lt_nextR⟩

end

variable (i)

lemma snap_mem {x : ℝ} (hx : x ∈ Ico 1 (p.val : ℝ)) :
    x ∈ Ico (snap p i x).r (snap p i x).nextR :=
  (snap_eq_iff _ hx).mp rfl

variable {i}

lemma tendsto_snap {x : ℝ} (hx : x ∈ Ico 1 (p.val : ℝ)) :
    Tendsto (fun i => (snap p i x).r) atTop (𝓝 x) := by
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (f := id)
      (fun j => (Nat.le_succ j).trans (Nat.self_le_factorial _)) tendsto_id
  have hlo : Tendsto (fun i => x - 1/(n i : ℝ)) atTop (𝓝 x) := by
    have h : Tendsto (fun i => 1/(n i : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    simpa using h.const_sub x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun i => ?_) (fun i => (snap_mem i hx).1)
  exact sub_le_iff_le_add.mpr (snap_mem i hx).2.le

/-- Mesh average with dr/r² (not normalized to mass 1). -/
def avg (f : Mesh p i → ℝ) : ℝ :=
  ∫ x in Ico 1 (p.val : ℝ), f (snap p i x) / x^2

lemma measurable_step (f : Mesh p i → ℝ) : Measurable (fun x => f (snap p i x)) :=
  (measurable_of_countable f).comp (measurable_snap p i)

lemma norm_step_le (f : Mesh p i → ℝ) {C : ℝ} (h : ∀ m, ‖f m‖ ≤ C)
    {x : ℝ} (hx : 1 ≤ x) :
    ‖f (snap p i x) / x^2‖ ≤ C := by
  rw [norm_div, Real.norm_of_nonneg (sq_nonneg x)]
  exact le_trans (div_le_self (norm_nonneg _) (one_le_pow₀ hx)) (h _)

lemma integrable_step (f : Mesh p i → ℝ) :
    IntegrableOn (fun x => f (snap p i x) / x^2) (Ico 1 (p.val : ℝ)) := by
  obtain ⟨C,hC⟩ := (finite_range (fun m => ‖f m‖)).bddAbove
  refine IntegrableOn.of_bound (by simp)
    ((measurable_step f).div (measurable_id'.pow_const 2)).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact norm_step_le f (fun m => hC (mem_range_self m)) hx.1

lemma avg_mono {f g : Mesh p i → ℝ} (h : ∀ m, f m ≤ g m) :
    avg f ≤ avg g :=
  setIntegral_mono_on (integrable_step f) (integrable_step g) measurableSet_Ico
    (fun _ _ => div_le_div_of_nonneg_right (h _) (sq_nonneg _))

lemma avg_zero : avg (fun _ : Mesh p i => (0 : ℝ)) = 0 := by simp [avg]

lemma avg_nonneg {f : Mesh p i → ℝ} (h : ∀ m, 0 ≤ f m) :
    0 ≤ avg f :=
  avg_zero (p := p) (i := i) ▸ avg_mono h

lemma avg_add (f g : Mesh p i → ℝ) :
    avg (fun m => f m + g m) = avg f + avg g := by
  simp only [avg, add_div]
  exact integral_add (integrable_step f) (integrable_step g)

lemma avg_sub (f g : Mesh p i → ℝ) :
    avg (fun m => f m - g m) = avg f - avg g := by
  simp only [avg, sub_div]
  exact integral_sub (integrable_step f) (integrable_step g)

lemma avg_const_mul (c : ℝ) (f : Mesh p i → ℝ) :
    avg (fun m => c * f m) = c * avg f := by
  simp only [avg, mul_div_assoc, integral_const_mul]

lemma avg_mul_const (f : Mesh p i → ℝ) (c : ℝ) :
    avg (fun m => f m * c) = avg f * c := by
  simpa only [mul_comm c] using avg_const_mul c f

/-- Bounded convergence for mesh data when convergence at actual points is sequential. -/
lemma tendsto_avg (f : ∀ i, Mesh p i → ℝ) (g : ℝ → ℝ)
    (hb : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ m, ‖f i m‖ ≤ C)
    (hg : ∀ᵐ x ∂(volume.restrict (Ico 1 (p.val : ℝ))),
      Tendsto (fun i => f i (snap p i x)) atTop (𝓝 (g x))) :
    Tendsto (fun i => avg (f i)) atTop
      (𝓝 (∫ x in Ico 1 (p.val : ℝ), g x / x^2)) := by
  obtain ⟨C,hC⟩ := hb
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun i => (integrable_step (f i)).aestronglyMeasurable)
    ?_ (integrableOn_const (by simp)) ?_
  · filter_upwards [hC] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact norm_step_le (f i) hi hx.1
  · filter_upwards [hg] with x hx
    exact hx.div_const _

variable (p)

lemma tendsto_avg_r :
    Tendsto (fun i => avg (r (p:=p) (i:=i))) atTop (𝓝 (lg p)) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have h : (∫ x in Ico 1 (p.val : ℝ), x / x^2) = lg p := by
    calc
      _ = ∫ x in Ico 1 (p.val : ℝ), x⁻¹ := by
        refine setIntegral_congr_fun measurableSet_Ico ?_
        intro x hx
        have : 0 < x := lt_of_lt_of_le one_pos hx.1
        field_simp
      _ = _ := by
        rw [integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hp.le,
          integral_inv_of_pos one_pos (one_pos.trans hp), div_one]
        rfl
  rw [← h]
  refine tendsto_avg _ (fun x => x) ?_ ?_
  · exact ⟨p.val, Eventually.of_forall fun i m => by
      rw [Real.norm_of_nonneg m.r_pos.le]; exact m.r_lt.le⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact tendsto_snap hx

end Mesh
end OAI.NumberTheory.BSD.RADCOM.Witt
