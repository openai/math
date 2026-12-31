module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
public import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
import OAI.Analysis.AsymptoticField.ElemBasic

/-!
# Short slab and startup

For “early time,” rather than tracking the actual exponential startup weight
throughout, we work with the qualitative consequence that perturbations
vanish on an early cut before `-T` with more than polylog slack.
We begin the construction at such an early time; this only costs
a sub-polynomial factor in the total length of time we need to control.

For matching (A17) it's useful that the cut be a countable union
of intervals: we can then saturate closed constraints involving a
universal quantifier over the cut.
-/

open OAI.Analysis AsymptoticField.StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer

open AsymptoticField Set

variable [Scale] {t s : 𝓡}

namespace Time

private theorem exists_duration : ∃ x : 𝓡, (∀ k : ℕ, clogN ^ k < x) ∧ ‖x‖ = 1 := by
  obtain ⟨x, _, n, b⟩ := countable_bound (x := fun k : ℕ => clogN ^ k + 1)
    (fun k => um_add (by rw [norm_pow, norm_clogN, one_pow]) norm_one.le)
  exact ⟨x, fun k => (lt_add_one _).trans_le (b k), n⟩

/-- Startup duration multiplier: beyond polylog, still unit norm. -/
def duration : 𝓡 := exists_duration.choose

@[simp] theorem norm_duration : ‖duration‖ = 1 := exists_duration.choose_spec.right

/-- Generators of the depth cut. -/
def base (k : ℕ) := csqrt^[k] duration

theorem base_zero : base 0 = duration := by rw [base, Function.iterate_zero_apply]

private theorem base_succ (k) : base (k + 1) = csqrt (base k) :=
  Function.iterate_succ_apply' _ _ _

theorem base_gt (k j : ℕ) : clogN ^ j < base k := by
  induction k generalizing j with
  | zero => exact exists_duration.choose_spec.left j
  | succ k ih =>
    rw [base_succ, ← not_le, csqrt_le_left (pow_nonneg clogN_pos.le _), ← pow_mul]
    exact (ih _).not_ge

theorem two_lt_base (k) : 2 < base k :=
  two_lt_clogN.trans (by simpa only [pow_one] using base_gt k 1)

theorem base_pos (k) : 0 < base k := zero_lt_two.trans (two_lt_base k)

theorem base_sq (k) : base (k + 1) ^ 2 = base k := by
  rw [base_succ, sq_csqrt (base_pos k).le]

theorem double_base (j) : base (j + 1) + base (j + 1) ≤ base j := by
  rw [← two_mul, ← base_sq j, sq]
  exact mul_le_mul_of_nonneg_right (two_lt_base _).le (base_pos _).le

end Time

@[expose] section
namespace Time

/-- Far side of a sub-polynomial depth cut, beyond all polylogs. -/
def Deep (x : 𝓡) : Prop := ∃ k, base k ≤ x

theorem Deep.mono (h : Deep t) (h' : t ≤ s) : Deep s :=
  let ⟨k, hk⟩ := h; ⟨k, hk.trans h'⟩

theorem Deep.gt (h : Deep t) (j : ℕ) : clogN ^ j < t :=
  let ⟨k, hk⟩ := h; (base_gt k j).trans_le hk

theorem Deep.one_lt (h : Deep t) : 1 < t := by simpa using h.gt 0

theorem Deep.pos (h : Deep t) : 0 < t := zero_lt_one.trans h.one_lt

theorem duration_deep : Deep duration := ⟨0, base_zero.le⟩
theorem duration_pos : 0 < duration := duration_deep.pos

def start : 𝓡 := -emissionTimescale * duration
def stop : 𝓡 := 20 * emissionTimescale

theorem start_neg : start < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (cpowN_pos _)) duration_pos

theorem stop_pos : 0 < stop := mul_pos (by norm_num) (cpowN_pos _)

theorem start_lt_stop : start < stop := start_neg.trans stop_pos

theorem norm_start : ‖start‖ = ‖emissionTimescale‖ := by
  rw [start, norm_mul, norm_neg, norm_duration, mul_one]

theorem norm_stop : ‖stop‖ = ‖emissionTimescale‖ := by
  rw [stop, norm_mul, norm_ofNat_col, one_mul]

end Time

/-- Far in the past in terminal coordinates. Extends earlier than the working
slab; within the slab, a cut where some perturbations are kept zero. -/
def Early (t : 𝓡) : Prop := Time.Deep (-t / emissionTimescale)

open Time

theorem early_start : Early start := by
  rw [Early, start, neg_mul emissionTimescale duration,
    neg_neg, mul_div_cancel_left₀ _ (cpowN_pos _).ne']
  exact duration_deep

namespace Early

theorem deep (h : Early t) : Deep (-t / emissionTimescale) := h

theorem mono (h : Early t) (le : s ≤ t) : Early s :=
  h.deep.mono (div_le_div_of_nonneg_right (neg_le_neg le) (cpowN_pos _).le)

theorem iff : Early t ↔ ∃ k, t ≤ -(base k * emissionTimescale) :=
  exists_congr fun _ => (le_div_iff₀ (cpowN_pos _)).trans le_neg

theorem lt (h : Early t) (k : ℕ) : t < -(clogN ^ k * emissionTimescale) :=
  lt_neg.mp ((lt_div_iff₀ (cpowN_pos _)).mp (h.deep.gt k))

theorem lt_neg (h : Early t) : t < -emissionTimescale := by simpa using h.lt 0

theorem neg (h : Early t) : t < 0 :=
  h.lt_neg.trans (neg_neg_of_pos (cpowN_pos _))

theorem norm_le (h : Early t) : ‖emissionTimescale‖ ≤ ‖t‖ := by
  rw [← norm_neg t]
  exact AsymptoticField.norm_mono (cpowN_pos _).le (le_neg.mp h.lt_neg.le)

theorem slide {j} (ht : t ≤ -(base j * emissionTimescale))
    (hs : s - t ≤ base (j + 1) * emissionTimescale) : Early s := by
  refine iff.mpr ⟨j + 1, (sub_le_iff_le_add.mp hs).trans ?_⟩
  rw [add_comm, ← le_sub_iff_add_le, ← neg_add']
  refine ht.trans (neg_le_neg ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (double_base _) (cpowN_pos _).le

/-- Stability under shifts by `T` times any polylog factor. -/
theorem shift (h : Early t) (k : ℕ) (hs : s - t ≤ clogN ^ k * emissionTimescale) : Early s := by
  obtain ⟨j, hj⟩ := iff.mp h
  exact slide hj (hs.trans (mul_le_mul_of_nonneg_right (base_gt _ _).le (cpowN_pos _).le))

theorem shift_le (h : Early t) (hs : s - t ≤ emissionTimescale) : Early s :=
  h.shift 0 (by simpa using hs)

theorem shift_small (h : Early t) (hs : ‖s - t‖ < ‖emissionTimescale‖) : Early s :=
  h.shift_le (le_of_not_gt fun hh => hs.not_ge (AsymptoticField.norm_mono (cpowN_pos _).le hh.le))

end Early

theorem isOpen_early : IsOpen {t | Early t} := by
  refine Metric.isOpen_iff.mpr fun t (ht : Early t) =>
    ⟨‖emissionTimescale‖, norm_pos_iff.mpr (cpowN_pos _).ne', fun s hs => ht.shift_small ?_⟩
  simpa only [Metric.mem_ball, dist_eq_norm] using hs

namespace Time

/-- The collar for the function space is wide compared to the spatial
interaction scale, but narrow compared to the time slow scales. -/
def radius := Real.exp 0.22

omit [Scale] in
theorem radius_pos : 0 < radius := Real.exp_pos _

theorem radius_lt : radius < ‖emissionTimescale‖ := by
  rw [radius, emissionTimescale, norm_cpowN, Real.exp_lt_exp]
  norm_num

theorem cap_pos : 0 < ‖K‖⁻¹ := by
  rw [K, norm_cpowN]
  exact inv_pos.mpr (Real.exp_pos _)

theorem cap_le : ‖K‖⁻¹ ≤ radius := by
  rw [K, norm_cpowN, ← Real.exp_neg, radius, Real.exp_le_exp]
  norm_num

end Time

/-- Time domain and frequency cap for the short slab construction. -/
def timeTile : Tile 𝓡 :=
  Tile.onIcc start stop radius ‖K‖⁻¹ start_lt_stop.le cap_pos cap_le

namespace Time

theorem mem_cap : t ∈ timeTile.cap ↔ ‖t‖ ≤ ‖K‖⁻¹ := Iff.rfl

theorem sub : Icc start stop ⊆ timeTile.dom :=
  Tile.loosened.sub radius_pos.le

theorem start_mem : start ∈ timeTile.dom := sub ⟨le_rfl, start_lt_stop.le⟩
theorem stop_mem : stop ∈ timeTile.dom := sub ⟨start_lt_stop.le, le_rfl⟩
theorem zero_mem : (0 : 𝓡) ∈ timeTile.dom := sub ⟨start_neg.le, stop_pos.le⟩

theorem shift (ht : t ∈ timeTile.dom) (hs : ‖s - t‖ ≤ radius) : s ∈ timeTile.dom :=
  Tile.loosened.shift ht hs

theorem left (ht : t ∈ timeTile.dom) (hle : t ≤ start) : ‖t - start‖ ≤ radius :=
  Tile.loosened.left ht le_rfl hle

theorem right (ht : t ∈ timeTile.dom) (hle : stop ≤ t) : ‖t - stop‖ ≤ radius :=
  Tile.loosened.right ht le_rfl hle

theorem ordConnected : timeTile.dom.OrdConnected :=
  Tile.loosened.ordConnected

theorem norm_le (ht : t ∈ timeTile.dom) : ‖t‖ ≤ ‖emissionTimescale‖ :=
  Tile.loosened.norm_le ht norm_start.le norm_stop.le radius_lt.le

theorem stop_bound : emissionTimescale + emissionTimescale ≤ stop := by
  rw [← two_mul, stop]
  exact mul_le_mul_of_nonneg_right (by norm_num) (cpowN_pos _).le

theorem emissionTimescale_le_stop : emissionTimescale ≤ stop :=
  (le_add_of_nonneg_right (cpowN_pos _).le).trans stop_bound

theorem abs_le_mem (h : |t| ≤ emissionTimescale) : t ∈ timeTile.dom :=
  sub ⟨early_start.lt_neg.le.trans (abs_le.mp h).1,
    (abs_le.mp h).2.trans emissionTimescale_le_stop⟩

end Time

end
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
