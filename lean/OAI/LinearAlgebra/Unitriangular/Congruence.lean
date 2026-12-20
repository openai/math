module

public import OAI.LinearAlgebra.Unitriangular.Norm
public import OAI.Analysis.Nonarchimedean.Reduction.ZeroExtension

/-!
# Reduction of integral unitriangular matrices

Every unitriangular matrix over the residue ring lifts to the unit ball.
On this ball, reduction preserves multiplication and inversion. Its kernel
consists of matrices whose entries strictly above the diagonal have norm less
than one. Reduction also commutes with the action on integral column vectors.
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra.Unitriangular

open OAI.Analysis.Nonarchimedean Reduction

section Congruence

variable {n : ℕ} {R S : Type*} [NormedCommRing R] [NormedCommRing S]
  {x y : Unitriangular n R}

/-- All entries above the diagonal are small. -/
def CongruentOne (x : Unitriangular n R) : Prop := ∀ i j, i < j → ‖x i j‖ < 1

theorem CongruentOne.norm (h : CongruentOne x) : ‖x‖ ≤ 1 :=
  norm_le_iff_upper.mpr ⟨le_rfl, fun i j hij => by rw [one_pow]; exact (h i j hij).le⟩

theorem congruentOne_one : CongruentOne (1 : Unitriangular n R) :=
  fun _ _ hij => by rw [one_apply_ne hij.ne, norm_zero]; exact zero_lt_one

theorem CongruentOne.map (h : CongruentOne x) (f : R →+*₁ S) : CongruentOne (map f.toRingHom x) :=
  fun i j hij => (f.norm_le _).trans_lt (h i j hij)

theorem congruentOne_map_iff (f : R →+*₁ S) (hf : Isometry f) :
    CongruentOne (map f.toRingHom x) ↔ CongruentOne x := by
  refine ⟨fun h i j hij => ?_, fun h => h.map f⟩
  rw [← hf.norm_map_of_map_zero (map_zero f)]
  exact h _ _ hij

variable [IsUltrametricDist R] [NormOneLeOne R]

theorem norm_map_ball_le (x : Unitriangular n (UnitBall R)) : ‖map UnitBall.coe x‖ ≤ 1 :=
  norm_le_one_iff.mpr fun _ _ => UnitBall.norm_le _

/-- Lift to the unit ball. -/
def ball (x : Unitriangular n R) (hx : ‖x‖ ≤ 1) : Unitriangular n (UnitBall R) where
  toMatrix := Matrix.of fun i j => ⟨x i j, norm_le_one_iff.mp hx i j⟩
  diag_one _ := UnitBall.ext (x.diag_one _)
  below_diag_zero h := UnitBall.ext (x.below_diag_zero h)

theorem map_ball (x : Unitriangular n R) (hx) : map UnitBall.coe (ball x hx) = x := rfl

theorem exists_ball (hx : ‖x‖ ≤ 1) :
    ∃ x', map UnitBall.coe x' = x := ⟨_, map_ball _ hx⟩

theorem congruentOne_map_ball_iff (x : Unitriangular n (UnitBall R)) :
    CongruentOne (map UnitBall.coe x) ↔ map ResidueRing.mk x = 1 := by
  refine ⟨fun h => ext_lt fun i j hij => ?_, fun h i j hij => ?_⟩
  · rw [map_apply, one_apply_ne hij.ne]
    exact ResidueRing.mk_eq_zero.mpr (h _ _ hij)
  · change ‖x i j‖ < 1
    rw [← ResidueRing.mk_eq_zero, ← map_apply, h, one_apply_ne hij.ne]

theorem CongruentOne.mul (hx : CongruentOne x) (hy : CongruentOne y) : CongruentOne (x * y) := by
  obtain ⟨_, rfl⟩ := exists_ball hx.norm
  obtain ⟨_, rfl⟩ := exists_ball hy.norm
  rw [congruentOne_map_ball_iff] at hx hy
  rw [← map_mul, congruentOne_map_ball_iff, map_mul, hx, hy, one_mul]

theorem CongruentOne.inv (hx : CongruentOne x) : CongruentOne (x⁻¹) := by
  obtain ⟨_, rfl⟩ := exists_ball hx.norm
  rw [congruentOne_map_ball_iff] at hx
  rw [← map_inv, congruentOne_map_ball_iff, map_inv, hx, inv_one]

theorem CongruentOne.div (hx : CongruentOne x) (hy : CongruentOne y) : CongruentOne (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem CongruentOne.conj (hx : CongruentOne x) (hy : ‖y‖ ≤ 1) : CongruentOne (y * x * y⁻¹) := by
  obtain ⟨_, rfl⟩ := exists_ball hx.norm
  obtain ⟨_, rfl⟩ := exists_ball hy
  rw [congruentOne_map_ball_iff] at hx
  rw [← map_mul, ← map_inv, ← map_mul, congruentOne_map_ball_iff, map_mul, map_mul,
    map_inv, hx, mul_one, mul_inv_cancel]

theorem congruentOne_div_iff (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    CongruentOne (x / y) ↔ ∀ i j, i < j → ‖x i j - y i j‖ < 1 := by
  obtain ⟨x, rfl⟩ := exists_ball hx
  obtain ⟨y, rfl⟩ := exists_ball hy
  rw [← map_div, congruentOne_map_ball_iff, map_div, div_eq_one]
  refine ⟨fun h i j hij => ?_, fun h => ext_lt fun i j hij => ResidueRing.mk_eq_mk.mpr (h i j hij)⟩
  change ‖x i j - y i j‖ < 1
  rw [← ResidueRing.mk_eq_mk, ← map_apply, ← map_apply, h]

end Congruence

section Reduction

variable {n : ℕ} {R S : Type*}

variable [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]
  {g h : Unitriangular n R}

/-- Reduce the matrix entrywise (extending reduction by zero). -/
def reduction (g : Unitriangular n R) : Unitriangular n (ResidueRing R) where
  toMatrix := g.toMatrix.map residue
  diag_one _ := by simp
  below_diag_zero h := by rw [Matrix.map_apply, g.below_diag_zero h, residue_zero]

@[simp]
theorem reduction_apply (g : Unitriangular n R) (i j) : g.reduction i j = residue (g i j) := rfl

theorem reduction_ball (x : Unitriangular n (UnitBall R)) :
    (map UnitBall.coe x).reduction = map ResidueRing.mk x :=
  ext fun i j => residue_coe (x i j)

theorem exists_reduction (x : Unitriangular n (ResidueRing R)) :
    ∃ g, ‖g‖ ≤ 1 ∧ reduction g = x := by
  obtain ⟨x, rfl⟩ := map_surjective ResidueRing.mk_surjective x
  exact ⟨_, norm_map_ball_le x, reduction_ball _⟩

@[simp]
theorem reduction_one : reduction (1 : Unitriangular n R) = 1 := by
  simpa only [map_one] using reduction_ball (1 : Unitriangular n (UnitBall R))

theorem reduction_mul (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduction (g * h) = g.reduction * h.reduction := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨h, rfl⟩ := exists_ball hh
  rw [← map_mul, reduction_ball, reduction_ball, reduction_ball, map_mul]

theorem reduction_inv (hg : ‖g‖ ≤ 1) : reduction g⁻¹ = g.reduction⁻¹ := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  rw [← map_inv, reduction_ball, reduction_ball, map_inv]

theorem reduction_div (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    reduction (g / h) = g.reduction / h.reduction := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨h, rfl⟩ := exists_ball hh
  rw [← map_div, reduction_ball, reduction_ball, reduction_ball, map_div]

theorem reduction_map (f : R →+*₁ S) (hg : ‖g‖ ≤ 1) :
    reduction (map f.toRingHom g) = map (ResidueRing.map f) g.reduction :=
  ext fun i j => residue_map f (norm_le_one_iff.mp hg i j)

theorem reduction_eq_one (hg : ‖g‖ ≤ 1) : g.reduction = 1 ↔ g.CongruentOne := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  rw [reduction_ball, congruentOne_map_ball_iff]

theorem reduction_eq_reduction (hg : ‖g‖ ≤ 1) (hh : ‖h‖ ≤ 1) :
    g.reduction = h.reduction ↔ CongruentOne (g / h) := by
  rw [← reduction_eq_one (div_le hg hh), reduction_div hg hh, div_eq_one]

theorem norm_actVec_le_one {v : Fin n → R} (hg : ‖g‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖g.actVec v‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨v, rfl⟩ := exists_ball_comp hv
  rw [actVec_map]
  exact norm_ball_comp _

theorem residue_actVec {v : Fin n → R} (hg : ‖g‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    residue ∘ g.actVec v = g.reduction.actVec (residue ∘ v) := by
  obtain ⟨g, rfl⟩ := exists_ball hg
  obtain ⟨v, rfl⟩ := exists_ball_comp hv
  rw [actVec_map, reduction_ball, residue_comp_ball, residue_comp_ball, actVec_map]

end Reduction

end OAI.LinearAlgebra.Unitriangular
