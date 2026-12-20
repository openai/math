module
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module

/-! Unbundled quadraticity API, finite basis interpolation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.GFrame

section

variable {E F G H : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  [AddCommGroup H] [Module ℝ H]

def Quad (q : E → F) : Prop :=
  ∃ Q : QuadraticMap ℝ E F, q = Q

namespace Quad

theorem ofMap (Q : QuadraticMap ℝ E F) : Quad Q := ⟨Q, rfl⟩

variable {q r : E → F}

theorem congr (hq : Quad q) (h : ∀ x, q x = r x) : Quad r := (funext h) ▸ hq

theorem comp (hq : Quad q) (L : G →ₗ[ℝ] E) : Quad (fun x => q (L x)) := by
  obtain ⟨Q,rfl⟩ := hq
  exact ⟨Q.comp L, rfl⟩

theorem map (hq : Quad q) (L : F →ₗ[ℝ] G) : Quad (fun x => L (q x)) := by
  obtain ⟨Q,rfl⟩ := hq
  exact ⟨L.compQuadraticMap Q, rfl⟩

theorem zero : Quad (fun _ : E => (0 : F)) := ⟨0, rfl⟩

theorem add (hq : Quad q) (hr : Quad r) : Quad (fun x => q x + r x) := by
  obtain ⟨Q,rfl⟩ := hq
  obtain ⟨R,rfl⟩ := hr
  exact ⟨Q + R, rfl⟩

theorem sub (hq : Quad q) (hr : Quad r) : Quad (fun x => q x - r x) := by
  obtain ⟨Q,rfl⟩ := hq
  obtain ⟨R,rfl⟩ := hr
  exact ⟨Q - R, rfl⟩

theorem smul (hq : Quad q) (c : ℝ) : Quad (fun x => c • q x) := by
  obtain ⟨Q,rfl⟩ := hq
  exact ⟨c • Q, rfl⟩

theorem neg (hq : Quad q) : Quad (fun x => -q x) := by
  obtain ⟨Q,rfl⟩ := hq
  exact ⟨-Q, rfl⟩

theorem const_mul {p : E → ℝ} (hp : Quad p) (c : ℝ) : Quad (fun x => c * p x) :=
  hp.smul c

theorem mul_const {p : E → ℝ} (hp : Quad p) (c : ℝ) : Quad (fun x => p x * c) :=
  (hp.const_mul c).congr (fun _ => mul_comm _ _)

theorem div_const {p : E → ℝ} (hp : Quad p) (c : ℝ) : Quad (fun x => p x / c) := by
  simp_rw [div_eq_mul_inv]
  exact hp.mul_const _

theorem diag (B : E →ₗ[ℝ] E →ₗ[ℝ] F) : Quad (fun x => B x x) :=
  ⟨LinearMap.BilinMap.toQuadraticMap B, rfl⟩

theorem bilin (B : F →ₗ[ℝ] G →ₗ[ℝ] H) (L : E →ₗ[ℝ] F) (M : E →ₗ[ℝ] G) :
    Quad (fun x => B (L x) (M x)) :=
  diag (B.compl₁₂ L M)

theorem prod (L M : E →ₗ[ℝ] ℝ) : Quad (fun x => L x * M x) :=
  bilin (LinearMap.mul ℝ ℝ) L M

theorem sq (L : E →ₗ[ℝ] ℝ) : Quad (fun x => L x ^ 2) := by
  simp_rw [pow_two]
  exact prod L L

theorem diagonalize (hq : Quad q) :
    ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] F, ∀ x, B x x = q x := by
  obtain ⟨Q,rfl⟩ := hq
  exact ⟨_, Q.associated_eq_self_apply ℝ⟩

theorem pi {ι : Type*} {F : ι → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
    {f : E → (∀ i, F i)} (hf : ∀ i, Quad (fun x => f x i)) : Quad f := by
  choose B hB using fun i => (hf i).diagonalize
  apply (diag (LinearMap.mk₂ ℝ (fun x y i => B i x y) ?_ ?_ ?_ ?_)).congr
  · intro x; ext i; exact hB i x
  all_goals intros; ext; simp

theorem map_zero (hq : Quad q) : q 0 = 0 := by
  obtain ⟨Q,rfl⟩ := hq; exact Q.map_zero

theorem map_smul (hq : Quad q) (c : ℝ) (x : E) : q (c • x) = c ^ 2 • q x := by
  obtain ⟨Q,rfl⟩ := hq; rw [pow_two]; exact Q.map_smul _ _

theorem line (hq : Quad q) (x y : E) (c : ℝ) :
    q (x + c • y) = q x + c • (q (x + y) - q x - q y) + c ^ 2 • q y := by
  obtain ⟨B,hB⟩ := hq.diagonalize
  simp only [← hB, map_add, _root_.map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

theorem parallelogram (hq : Quad q) (x y : E) :
    q (x + y) + q (x - y) = (2 : ℝ) • q x + (2 : ℝ) • q y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ, hq.line]
  module

end Quad

namespace QGrid

variable (E) [FiniteDimensional ℝ E]

abbrev Index := Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) × Bool

def point : Index E → E
  | (i,j,true) => (Module.finBasis ℝ E) i + (Module.finBasis ℝ E) j
  | (i,j,false) => (Module.finBasis ℝ E) i - (Module.finBasis ℝ E) j

def coeff : Index E → E → ℝ
  | (i,j,true), x =>
      ((Module.finBasis ℝ E).coord i x * (Module.finBasis ℝ E).coord j x) / 4
  | (i,j,false), x =>
      -(((Module.finBasis ℝ E).coord i x * (Module.finBasis ℝ E).coord j x) / 4)

theorem continuous_coeff [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [ContinuousSMul ℝ E] (i : Index E) : Continuous (coeff E i) := by
  rcases i with ⟨i,j,_|_⟩ <;> unfold coeff <;> fun_prop

end QGrid
open QGrid

theorem Quad.interp [FiniteDimensional ℝ E] {q : E → F} (hq : Quad q) (x : E) :
    q x = ∑ i : QGrid.Index E, coeff E i x • q (point E i) := by
  obtain ⟨Q,rfl⟩ := hq
  let B := (QuadraticMap.associatedHom ℝ) Q
  have symm (x y : E) : B x y = B y x := Q.associated_isSymm ℝ x y
  have sq (x : E) : Q x = B x x := (Q.associated_eq_self_apply ℝ x).symm
  simp only [sq, Fintype.sum_prod_type, Fintype.sum_bool, point, coeff]
  conv_lhs =>
    rw [← (Module.finBasis ℝ E).sum_repr x, map_sum B, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [_root_.map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, Module.Basis.coord_apply]
  rw [symm ((Module.finBasis ℝ E) j) ((Module.finBasis ℝ E) i)]
  module

theorem Quad.continuous [FiniteDimensional ℝ E] [TopologicalSpace E] [TopologicalSpace F]
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ E]
    [ContinuousSMul ℝ F] [T2Space E] {q : E → F} (hq : Quad q) : Continuous q := by
  rw [show q = _ from funext hq.interp]
  exact continuous_finsetSum _ fun i _ => (continuous_coeff E i).smul continuous_const

end
open QGrid
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]

theorem QGrid.cost_ex (R : ℝ) :
    ∃ C > 0, ∀ x : E, ‖x‖ ≤ R → ∑ i : QGrid.Index E, |coeff E i x| ≤ C := by
  have cont : Continuous (fun x => ∑ i : QGrid.Index E, |coeff E i x|) :=
    continuous_finsetSum _ fun i _ => (continuous_coeff E i).abs
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    cont.continuousOn
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    fun x hx => le_trans ((le_abs_self _).trans (hC x (by simpa using hx))) (le_max_left ..)⟩

variable (E) in
def QGrid.cost (R : ℝ) : ℝ := (cost_ex (E := E) R).choose

variable (E) in
theorem QGrid.cost_pos (R : ℝ) : 0 < cost E R := (cost_ex R).choose_spec.1

theorem Quad.bound {q : E → F} (hq : Quad q) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i, ‖q (point E i)‖ ≤ B) {x : E} {R : ℝ} (hx : ‖x‖ ≤ R) :
    ‖q x‖ ≤ cost E R * B := by
  rw [hq.interp x]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((cost_ex R).choose_spec.2 x hx) hB)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

end
end OAI.NumberTheory.BSD.GFrame
