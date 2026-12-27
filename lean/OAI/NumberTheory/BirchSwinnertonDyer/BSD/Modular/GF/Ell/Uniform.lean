module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Ell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Unif.UnifAdd

/-! Weierstrass uniformization theorem. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell

open UpperHalfPlane WeierstrassCurve
open scoped MatrixGroups

/-- Uniformization. -/
theorem uniform (τ : ℍ) :
    ∃ P : ℂ →+ (short τ).toAffine.Point, Function.Surjective P ∧
      (∀ z, P z = 0 ↔ z ∈ lattice τ) ∧
      (∀ z, z ∉ lattice τ → ∃ h, P z = .some (x τ z) (y τ z) h) := by
  exact Unif.uniform τ

/-- Proportional coefficients imply modular equivalence. -/
theorem separate {τ τ' : ℍ} {s : ℂ}
    (ha : A τ' = s^4 * A τ) (hb : B τ' = s^6 * B τ) :
    ∃ γ : SL(2,ℤ), τ' = γ • τ ∧ s = den γ τ := by
  exact Unif.separate ha hb

def point (τ : ℍ) : ℂ →+ (short τ).toAffine.Point := (uniform τ).choose

lemma point_surjective (τ) : Function.Surjective (point τ) := (uniform τ).choose_spec.1

variable {τ : ℍ} {z w : ℂ}

lemma point_zero : point τ z = 0 ↔ z ∈ lattice τ :=
  (uniform τ).choose_spec.2.1 z

lemma nonsingular (h : z ∉ lattice τ) : (short τ).toAffine.Nonsingular (x τ z) (y τ z) :=
  ((uniform τ).choose_spec.2.2 z h).choose

lemma point_eq (h : z ∉ lattice τ) :
    point τ z = .some (x τ z) (y τ z) (nonsingular h) :=
  ((uniform τ).choose_spec.2.2 z h).choose_spec


lemma cubic (h : z ∉ lattice τ) :
    y τ z ^ 2 = x τ z ^ 3 + A τ * x τ z + B τ := by
  simpa [short] using (Affine.equation_iff ..).mp (nonsingular h).1

lemma point_inj :
    point τ z = point τ w ↔ z - w ∈ lattice τ := by
  rw [← point_zero,map_sub,sub_eq_zero]

lemma x_fiber (hz : z ∉ lattice τ) (hw : w ∉ lattice τ) :
    x τ z = x τ w ↔ z - w ∈ lattice τ ∨ z + w ∈ lattice τ := by
  rw [← point_inj,← point_zero,map_add,add_eq_zero_iff_eq_neg,point_eq hz,point_eq hw]
  exact Affine.Point.X_eq_iff

lemma y_zero_iff :
    y τ z = 0 ↔ z + z ∈ lattice τ := by
  by_cases h : z ∈ lattice τ
  · exact iff_of_true (y_zero h) (add_mem h h)
  rw [← point_zero,map_add,add_eq_zero_iff_eq_neg,point_eq h,Affine.Point.neg_some]
  simp [Affine.negY,short]
  rw [← add_eq_zero_iff_eq_neg,← two_mul]
  simp

variable {N : ℕ} [NeZero N] {t u : Mark N}

/-- Marked torsion points. -/
@[expose] def mark (τ : ℍ) (N : ℕ) [NeZero N] : Mark N →+ (short τ).toAffine.Point where
  toFun t := point τ (loc t τ)
  map_zero' := point_zero.mpr (loc_mem.mpr rfl)
  map_add' t u := by rw [← map_add,eq_comm,point_inj]; exact loc_add t u τ

lemma mark_loc : mark τ N t = point τ (loc t τ) := rfl
lemma mark_zero : mark τ N t = 0 ↔ t = 0 := point_zero.trans loc_mem
lemma mark_injective (τ N) [NeZero N] : Function.Injective (mark τ N) :=
  (injective_iff_map_eq_zero _).mpr fun _ ↦ mark_zero.mp


lemma mark_rep {a b : ℤ} (ha : (a : ZMod N) = t 0) (hb : (b : ZMod N) = t 1) :
    mark τ N t = point τ ((a * (τ:ℂ) + b)/N) :=
  (point_inj.mpr (loc_rep ha hb τ)).symm

lemma full (P : (short τ).toAffine.Point) :
    N • P = 0 ↔ ∃ t, mark τ N t = P := by
  constructor
  · obtain ⟨z,rfl⟩ := point_surjective _ P
    rw [← map_nsmul,point_zero,mem_lattice,nsmul_eq_mul]
    rintro ⟨a,b,e⟩
    exact ⟨![a,b],by rw [mark_rep (a := a) (b := b) rfl rfl,e,
      mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne N)]⟩
  · rintro ⟨t,rfl⟩
    rw [← map_nsmul,mark_zero]
    funext i
    simp [nsmul_eq_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell
