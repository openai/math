module

public import OAI.AlgebraicGeometry.Langlands.Betti.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Integration of forms (normalized), positivity and dominated convergence.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Set Filter Topology _root_.MeasureTheory
open scoped ComplexOrder

namespace Form
variable {X : Type} [TopologicalSpace X] [PlotSpace X] [MeasurableSpace X] [BorelSpace X]
  [Nice X] (n : ℕ) [PureDim X n]

def LOne (a : Form X) : Prop := Integrable (ratio n a) (measure X n)

/-- Integral of top component, normalized by 2⁻ⁿ relative to the usual
integral (our top blade I^n ∏ dz∧dbarz has positive density 2ⁿ). -/
def total (a : Form X) : ℂ := ∫ x, ratio n a x ∂measure X n

variable {a b : Form X}

lemma Compactly.lOne (ha : a.Compactly) : LOne n a :=
  (ratio_cont n a).integrable_of_hasCompactSupport (ha.ratio n)

lemma lOne_zero : LOne n (0 : Form X) := by simp [LOne]
lemma total_zero : total n (0 : Form X) = 0 := by simp [total]

lemma total_smul (c : ℂ) (a : Form X) : total n (c • a) = c • total n a := by
  simp [total, integral_const_mul]

lemma total_cc (a : Form X) : total n (cc a) = (starRingEnd ℂ) (total n a) := by
  simp only [total, ratio_cc, integral_conj]

lemma total_congr (h : ∀ e : Patch X n, ∀ z ∈ e.source, a.read e z = b.read e z) :
    total n a = total n b := by rw [total, total, ratio_congr n h]

lemma total_proj (a : Form X) : total n (proj (2*n) a) = total n a :=
  total_congr n fun _ _ _ => top_proj ..

omit [MeasurableSpace X] [BorelSpace X] in
lemma ratio_nonneg (h : ∀ e : Patch X n, ∀ z ∈ e.source, 0 ≤ a.read e z) :
    0 ≤ ratio n a := by
  intro x
  obtain ⟨e,z,hz,rfl⟩ := PureDim.param n x
  rw [ratio_patch a hz]
  exact div_nonneg (h _ _ hz) (Complex.zero_le_real.mpr (weight_pos hz).le)

lemma total_nonneg (h : ∀ e : Patch X n, ∀ z ∈ e.source, 0 ≤ a.read e z) :
    0 ≤ total n a :=
  integral_nonneg (ratio_nonneg n h)

variable {n}

lemma LOne.int (ha : LOne n a) : Integrable (ratio n a) (measure X n) := ha

lemma LOne.add (ha : LOne n a) (hb : LOne n b) : LOne n (a + b) := by
  rw [LOne, map_add]; exact ha.int.add hb

lemma LOne.smul (ha : LOne n a) (c : ℂ) : LOne n (c • a) := by
  rw [LOne, map_smul]; exact ha.int.const_mul c

lemma lOne_sum {ι : Type*} {s : Finset ι} {f : ι → Form X}
    (hf : ∀ i ∈ s, LOne n (f i)) : LOne n (∑ i ∈ s, f i) := by
  rw [LOne, map_sum]
  apply integrable_finsetSum' _ hf

lemma total_add (ha : LOne n a) (hb : LOne n b) :
    total n (a + b) = total n a + total n b := by
  rw [total, map_add]; exact integral_add ha hb

lemma total_sub (ha : LOne n a) (hb : LOne n b) :
    total n (a - b) = total n a - total n b := by
  rw [total, map_sub]; exact integral_sub ha hb

lemma total_sum {ι : Type*} {s : Finset ι} {f : ι → Form X}
    (hf : ∀ i ∈ s, LOne n (f i)) :
    total n (∑ i ∈ s, f i) = ∑ i ∈ s, total n (f i) := by
  simp only [total, map_sum, Finset.sum_apply]
  exact integral_finsetSum _ hf

lemma total_pos (ha : LOne n a)
    (h : ∀ e : Patch X n, ∀ z ∈ e.source, 0 ≤ a.read e z)
    (h' : ∃ e : Patch X n, ∃ z ∈ e.source, 0 < a.read e z) :
    0 < total n a := by
  obtain ⟨e,z,hz,hp⟩ := h'
  have hne : ratio n a (e z) ≠ 0 := by
    rw [ratio_patch _ hz]
    exact div_ne_zero hp.ne' (Complex.ofReal_ne_zero.mpr (weight_pos hz).ne')
  have heq : total n a = (↑(∫ x, ‖ratio n a x‖ ∂measure X n) : ℂ) := by
    rw [total, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (Complex.norm_of_nonneg' (ratio_nonneg n h x)).symm)
  rw [heq]
  exact_mod_cast integral_pos_of_integrable_nonneg_nonzero
    (ratio_cont n a).norm ha.int.norm (fun _ => norm_nonneg _) (norm_ne_zero_iff.mpr hne)

lemma total_mono (ha : LOne n a) (hb : LOne n b)
    (h : ∀ e : Patch X n, ∀ z ∈ e.source, a.read e z ≤ b.read e z) :
    total n a ≤ total n b := by
  rw [← sub_nonneg, ← total_sub hb ha]
  apply total_nonneg
  intro e z hz
  rw [read, ev_sub, map_sub]
  exact sub_nonneg.mpr (h e z hz)

lemma LOne.mono (hb : LOne n b) (c : ℝ)
    (h : ∀ x, ‖ratio n a x‖ ≤ c * ‖ratio n b x‖) :
    LOne n a :=
  (hb.int.norm.const_mul c).mono' (ratio_cont n a).aestronglyMeasurable (Eventually.of_forall h)

lemma total_tendsto {f : ℕ → Form X} (hb : LOne n b) (c : ℝ)
    (h : ∀ i x, ‖ratio n (f i) x‖ ≤ c * ‖ratio n b x‖)
    (ht : ∀ x, Tendsto (fun i => ratio n (f i) x) atTop (𝓝 (ratio n a x))) :
    Tendsto (fun i => total n (f i)) atTop (𝓝 (total n a)) :=
  tendsto_integral_of_dominated_convergence _
    (fun i => (ratio_cont n (f i)).aestronglyMeasurable)
    (hb.int.norm.const_mul c)
    (fun i => Eventually.of_forall (h i))
    (Eventually.of_forall ht)

variable [CompactSpace X] (n)

lemma lOne_all (a : Form X) : LOne n a :=
  (show a.Compactly from a.closed_supp.isCompact).lOne n

variable (X)

/-- Integration trace. -/
def totalLinear : Form X →ₗ[ℂ] ℂ where
  toFun := total n
  map_add' _ _ := total_add (lOne_all n _) (lOne_all n _)
  map_smul' := total_smul n

lemma totalLinear_ne [Nonempty X] : totalLinear X n ≠ 0 := by
  obtain ⟨e,z,hz,-⟩ := PureDim.param n (Classical.ofNonempty : X)
  have h := total_pos (lOne_all n (reference X n)) (fun d _ hw => (reference_pos d hw).le)
    ⟨e,z,hz,reference_pos e hz⟩
  exact fun he => h.ne' (DFunLike.congr_fun he _)

end Form
end OAI.AlgebraicGeometry.Langlands.Betti
