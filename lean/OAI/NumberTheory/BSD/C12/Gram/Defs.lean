module

public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C06.Poly.Defs
public import OAI.NumberTheory.BSD.AG.Widths.Sq
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.C06.Poly.Calc

public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open EP FMat
variable {E : Geo} {s : Scope} {A : AC}

variable (F : BLex (widthChart E s) A)

/-- The score functional on all widths. -/
def score : Width →ₗ[ℝ] ℝ :=
  F.base.rank⁻¹ • (interpolate s fun W => (F.eval W).mass).grad 0

theorem score_def :
    F.score = F.base.rank⁻¹ • (interpolate s fun W => (F.eval W).mass).grad 0 := Eq.symm rfl

/-- The score pairing on all rows. -/
def pair : MarkRow →ₗ[ℝ] MarkRow →ₗ[ℝ] ℝ :=
  (2:ℝ)⁻¹ • crossWL.compr₂ F.score

theorem pair_apply (x y : MarkRow) : F.pair x y = F.score (crossW x y) / 2 :=
  (mul_comm ..).trans (div_eq_mul_inv ..).symm

theorem score_crossW (x y : MarkRow) : F.score (crossW x y) = 2 * F.pair x y := by
  rw [pair_apply]; ring

theorem pair_comm (x y : MarkRow) : F.pair x y = F.pair y x := by
  rw [pair_apply, pair_apply, crossW_comm]

theorem pair_self (x : MarkRow) : F.pair x x = F.score (outer x) := by
  rw [pair_apply, crossW_self, two_smul, _root_.map_add]; ring

theorem pair_slide (z : ℂ) (x y : MarkRow) :
    F.pair (z • x) y = F.pair x (star z • y) := by
  rw [pair_apply, pair_apply, crossW_smul_left_eq_right]

theorem pair_self_axis (i : Axis) : F.pair i.row i.row = F.score i.sq :=
  F.pair_self _

theorem score_zero_of_rank_zero (h : F.base.rank = 0) : F.score = 0 := by
  rw [score_def, h, inv_zero, zero_smul]

variable {F} {G : BLex (widthChart E s) A}

theorem pair_congr (h : F.score = G.score) : F.pair = G.pair :=
  LinearMap.ext fun x => LinearMap.ext fun y => by rw [pair_apply, pair_apply, h]

theorem Iso.score (e : F.Iso G) : F.score = G.score := by
  rw [score_def, score_def, e.base.rank_eq,
    interpolate_congr (Filter.Eventually.of_forall fun W => (e.eval W).mass_eq)]

theorem Iso.pair (e : F.Iso G) : F.pair = G.pair := pair_congr e.score

variable (F)

section coordinates

@[simp] theorem score_project (W : Width) :
    F.score (projectWidth W) = F.score W := by
  rw [score_def, LinearMap.smul_apply, LinearMap.smul_apply, Poly.grad_apply, Poly.grad_apply,
    D_project]

@[simp] theorem score_restrict (W : Width) :
    F.score (W.restrict s s) = F.score W := by
  rw [score_def, LinearMap.smul_apply, LinearMap.smul_apply, Poly.grad_apply, Poly.grad_apply,
    (interpolate_on s _).restrict_D]

theorem score_congr {U V : Width} (h : ∀ i ∈ s, ∀ j ∈ s, U i j = V i j) :
    F.score U = F.score V := by
  rw [← F.score_restrict U, ← F.score_restrict V]
  apply congrArg
  ext i j : 1
  rw [restrict_apply, restrict_apply]
  split
  · rename_i hij; exact h _ hij.1 _ hij.2
  · rfl

private theorem pe_star (i j : Axis) (z : ℂ) :
    projectEntry i j (star z) = star (projectEntry j i z) := by
  unfold projectEntry
  simp only [eq_comm (a := j.color) (b := i.color), eq_comm (a := j) (b := i),
    and_comm (a := j.div = true) (b := i.div = true)]
  split
  · rename_i h
    rw [h.1]
    split
    · simp
    · rfl
  · simp

@[simp] theorem score_star (W : Width) : F.score (star W) = F.score W := by
  rw [← F.score_project (star W), ← F.score_project W]
  apply congrArg
  ext i j : 1
  rw [projectWidth_apply, projectWidth_apply, star_apply, star_apply, pe_star, pe_star,
    star_star, add_comm]

@[simp] theorem score_adj (W : Width) : F.score W.adj = F.score W := F.score_star W

@[simp] theorem score_entries (W : Width) :
    F.score (projectEntries W) = F.score W := by
  conv => rhs; rw [← F.score_project W, projectWidth_def]
  rw [map_smul, _root_.map_add, score_star, smul_eq_mul]
  ring

theorem score_congr_entry {U V : Width}
    (h : ∀ i ∈ s, ∀ j ∈ s, projectEntry i j (U i j) = projectEntry i j (V i j)) :
    F.score U = F.score V := by
  rw [← F.score_entries U, ← F.score_entries V]
  exact F.score_congr h

theorem pair_congr_rows {x x' y y' : MarkRow}
    (hx : ∀ i ∈ s, x i = x' i) (hy : ∀ i ∈ s, y i = y' i) :
    F.pair x y = F.pair x' y' := by
  rw [pair_apply, pair_apply]
  congr 1
  apply F.score_congr
  intro i hi j hj
  rw [crossW_apply, crossW_apply, hx i hi, hx j hj, hy i hi, hy j hj]

theorem score_single (i j : Axis) (z : ℂ) :
    F.score (FMat.single i j z) = F.pair i.row (z • j.row) := by
  rw [pair_apply, crossW_row_smul_row, ← adj_single, _root_.map_add, score_adj]
  ring

theorem pair_axis_congr {i j : Axis} {z w : ℂ}
    (h : i ∈ s → j ∈ s → projectEntry i j z = projectEntry i j w) :
    F.pair i.row (z • j.row) = F.pair i.row (w • j.row) := by
  rw [← F.score_single, ← F.score_single]
  apply F.score_congr_entry
  intro a ha b hb
  rw [single_apply, single_apply]
  split
  · rename_i e; rcases e with ⟨rfl, rfl⟩; exact h ha hb
  · rfl

theorem pair_axis_zero {i j : Axis}
    (h : ¬ (i ∈ s ∧ j ∈ s ∧ i.color = j.color ∧ (i = j ∨ (i.div ∧ j.div)))) (z : ℂ) :
    F.pair i.row (z • j.row) = 0 := by
  have e : i ∈ s → j ∈ s → projectEntry i j z = projectEntry i j 0 := by
    intro hi hj
    rw [projectEntry, ite_eq_right (fun h' => h ⟨hi,hj,h'⟩)]
    rfl
  rw [F.pair_axis_congr e, zero_smul, _root_.map_zero]

theorem pair_axis_real {i : Axis} (hi : i.color = .E) (j : Axis) (z : ℂ) :
    F.pair i.row (z • j.row) = z.re * F.pair i.row j.row := by
  have e : projectEntry i j z = projectEntry i j z.re := by
    unfold projectEntry
    rw [ite_eq_left hi]
    split <;> rfl
  rw [F.pair_axis_congr (fun _ _ => e), Complex.coe_smul, map_smul, smul_eq_mul]

theorem pair_axis_diag (i : Axis) (z : ℂ) :
    F.pair i.row (z • i.row) = z.re * F.score i.sq := by
  have h := congrArg (fun w : ℂ => F.pair i.row (w • i.row))
    (show z + star z = ↑z.re + (z.re : ℂ) by apply Complex.ext <;> simp)
  rw [add_smul, add_smul, _root_.map_add, _root_.map_add, Complex.coe_smul, map_smul _ z.re,
    ← F.pair_slide z, F.pair_comm (z • i.row), smul_eq_mul, F.pair_self_axis] at h
  exact mul_left_cancel₀ (two_ne_zero' ℝ) ((two_mul _).trans (h.trans (two_mul _).symm))

theorem score_sum_of_in {W : Width} {t : Scope} (h : W.In t) :
    F.score W = ∑ i ∈ t, ∑ j ∈ t, F.pair i.row (W i j • j.row) := by
  conv => lhs; rw [← h.sum_single]
  simp only [_root_.map_sum, score_single]

theorem score_sum (W : Width) :
    F.score W = ∑ i ∈ s, ∑ j ∈ s, F.pair i.row (W i j • j.row) := by
  rw [← F.score_restrict W, F.score_sum_of_in .restrict]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [restrict_apply, ite_eq_left ⟨hi,hj⟩]

theorem score_sum_real (hs : ∀ i ∈ s, i.color = .E) (W : Width) :
    F.score W = ∑ i ∈ s, ∑ j ∈ s, (W i j).re * F.pair i.row j.row := by
  rw [F.score_sum]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ =>
    F.pair_axis_real (hs i hi) j _

theorem score_singleton {i : Axis} (F : BLex (widthChart E {i}) A) (W : Width) :
    F.score W = (W i i).re * F.score i.sq := by
  rw [F.score_sum, Finset.sum_singleton, Finset.sum_singleton, F.pair_axis_diag]

theorem score_diag (t : Scope) (z : Axis → ℂ) :
    F.score (FMat.diag t z) = ∑ i ∈ t, (z i).re * F.score i.sq := by
  simp only [FMat.diag, _root_.map_sum, score_single, pair_axis_diag]

theorem score_projW (t : Scope) :
    F.score (projW t) = ∑ i ∈ t, F.score i.sq := by
  simpa [projW, proj] using F.score_diag t (fun _ => 1)

end coordinates
end OAI.NumberTheory.BSD.BLex
