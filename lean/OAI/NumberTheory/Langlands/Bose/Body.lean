module

public import OAI.NumberTheory.Langlands.Bose.Space
public import OAI.NumberTheory.Langlands.Tensor.WidthDefs
public import OAI.Analysis.Langlands.Square.Basic

/-!
Polygon bodies in the temperature plane, specified by a finite set
including zero, coerced to the support function.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open scoped RealInnerProductSpace

structure Body where
  pts : Finset ℂ
  zero_mem : 0 ∈ pts

namespace Body

variable (B C : Body) (z : ℂ)

def profile : ℂ → ℝ := suppFun B.pts

instance : CoeFun Body (fun _ ↦ ℂ → ℝ) := ⟨profile⟩

lemma nonempty : B.pts.Nonempty := ⟨0, B.zero_mem⟩

lemma apply_eq : B z = B.pts.sup' B.nonempty (fun a ↦ ⟪z, a⟫) := dite_eq_left B.nonempty

lemma inner_le {a : ℂ} (ha : a ∈ B.pts) : ⟪z, a⟫ ≤ B z := by
  rw [apply_eq]
  exact Finset.le_sup' _ ha

lemma nonneg : 0 ≤ B z := by simpa using B.inner_le z B.zero_mem

lemma exists_eq : ∃ a ∈ B.pts, B z = ⟪z, a⟫ := by
  rw [apply_eq]
  exact Finset.exists_mem_eq_sup' _ _

lemma smul {r : ℝ} (hr : 0 ≤ r) : B (r • z) = r * B z := by
  apply le_antisymm
  · obtain ⟨a, ha, h⟩ := B.exists_eq (r • z)
    rw [h, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (B.inner_le z ha) hr
  · obtain ⟨a, ha, h⟩ := B.exists_eq z
    rw [h, ← real_inner_smul_left]
    exact B.inner_le _ ha

@[simp] lemma at_zero : B 0 = 0 := by simpa using B.smul (0 : ℂ) (le_refl (0 : ℝ))

lemma bound : ∃ M : ℝ, ∀ z : ℂ, B z ≤ M * ‖z‖ := by
  refine ⟨B.pts.sup' B.nonempty norm, fun z ↦ ?_⟩
  obtain ⟨a, ha, h⟩ := B.exists_eq z
  rw [h, real_inner_comm]
  exact (real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' _ ha) (norm_nonneg _))

@[fun_prop] lemma continuous : Continuous B := by
  change Continuous (fun z ↦ B z)
  simp_rw [apply_eq]
  fun_prop

def width : ℝ := meanWidth B.pts

instance : Zero Body := ⟨⟨{0}, Finset.mem_singleton_self _⟩⟩

@[simp] lemma zero_pts : (0 : Body).pts = {0} := rfl
@[simp] lemma zero_apply : (0 : Body) z = 0 := by simp [apply_eq]

open scoped Classical

def sites (x : ℝ) : Finset Space := B.pts.image (pt x)
def base : Finset Space := B.sites 0

lemma pt_mem_sites (x : ℝ) {a : ℂ} (h : a ∈ B.pts) : pt x a ∈ B.sites x :=
  Finset.mem_image_of_mem _ h

lemma sites_nonempty (x : ℝ) : (B.sites x).Nonempty :=
  ⟨_, B.pt_mem_sites x B.zero_mem⟩

lemma zero_mem_base : 0 ∈ B.base := B.pt_mem_sites 0 B.zero_mem

@[simp] lemma zero_base : (0 : Body).base = {0} := by simp [base, sites]; rfl

def bridge (T : ℝ) : Finset Space := B.base ∪ C.sites T

lemma zero_mem_bridge (T : ℝ) : 0 ∈ B.bridge C T :=
  Finset.mem_union_left _ B.zero_mem_base

lemma supp_sites (x : ℝ) (v : Space) :
    suppFun (B.sites x) v = x * v.fst + B v.snd := by
  have hi (a : ℂ) : ⟪v, pt x a⟫ = x * v.fst + ⟪v.snd, a⟫ := by
    simpa only [pt_eta, mul_comm] using inner_pt v.fst v.snd x a
  rw [suppFun, dite_eq_left (B.sites_nonempty x)]
  apply le_antisymm
  · refine Finset.sup'_le _ _ ?_
    intro w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
    rw [hi]
    exact add_le_add le_rfl (B.inner_le _ ha)
  · obtain ⟨a, ha, h⟩ := B.exists_eq v.snd
    rw [h, ← hi]
    exact Finset.le_sup' _ (B.pt_mem_sites x ha)

lemma supp_base (v : Space) : suppFun B.base v = B v.snd := by simp [base, supp_sites]

lemma supp_bridge (T : ℝ) (v : Space) :
    suppFun (B.bridge C T) v = max (B v.snd) (T * v.fst + C v.snd) := by
  rw [← B.supp_base, ← C.supp_sites T v]
  have hb : B.base.Nonempty := ⟨_, B.zero_mem_base⟩
  have h : (B.bridge C T).Nonempty := ⟨_, B.zero_mem_bridge C T⟩
  simp only [suppFun, dite_eq_left hb, dite_eq_left h, dite_eq_left (C.sites_nonempty T)]
  exact Finset.sup'_union _ _ _

lemma ext {B C : Body} (h : B.pts = C.pts) : B = C := by cases B; cases C; congr

open Analysis.Langlands.Square

def square (r : ℝ) : Body where
  pts := insert 0 (Finset.univ.image fun i ↦ r • axis i)
  zero_mem := Finset.mem_insert_self ..

lemma axis_mem_square (r : ℝ) (i : Face) : r • axis i ∈ (square r).pts :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma square_apply {r : ℝ} (hr : 0 ≤ r) : square r z = r * D z := by
  apply le_antisymm
  · obtain ⟨a, ha, h⟩ := (square r).exists_eq z
    rw [h]
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rw [inner_zero_right]
      exact mul_nonneg hr (D_nonneg z)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha'
    rw [real_inner_comm, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (proj_le_D i z) hr
  · obtain ⟨i, hi⟩ := exists_proj_eq_D z
    rw [← hi, proj, ← real_inner_smul_left, real_inner_comm]
    exact (square r).inner_le _ (axis_mem_square r i)

@[simp] lemma square_zero : square 0 = 0 := by
  apply ext
  ext z
  simp [square, eq_comm]

end Body

end OAI.NumberTheory.Langlands.Bose
