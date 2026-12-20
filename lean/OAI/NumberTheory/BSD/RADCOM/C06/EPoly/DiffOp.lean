module

public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Line
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Constant-coefficient differential operators

`DiffOp X` is the free commutative ℝ-algebra on the vector space X.
`d v` is the generator in direction v; `d v • p` is the directional derivative.
Chain and split rules use `DiffOp.push`, pushing the generators along a linear map.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul

variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Constant-coefficient differential operators, `A • p`. -/
def DiffOp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  SymmetricAlgebra ℝ X

@[no_expose] instance : CommRing (DiffOp X) := inferInstanceAs (CommRing (SymmetricAlgebra ℝ X))

@[no_expose] instance : Algebra ℝ (DiffOp X) :=
  inferInstanceAs (Algebra ℝ (SymmetricAlgebra ℝ X))

/-- `d v • p` differentiates p in the direction v. -/
def d : X →ₗ[ℝ] DiffOp X := SymmetricAlgebra.ι ..

namespace DiffOp

@[elab_as_elim]
theorem induction {motive : DiffOp X → Prop}
    (algebraMap : ∀ r, motive (algebraMap ℝ _ r))
    (d : ∀ x, motive (d x))
    (add : ∀ A B, motive A → motive B → motive (A + B))
    (mul : ∀ A B, motive A → motive B → motive (A * B))
    (A) : motive A :=
  SymmetricAlgebra.induction _ _ algebraMap d mul add A

section

variable {R : Type*} [CommSemiring R] [Algebra ℝ R]

/-- Freeness. -/
def lift (f : X →ₗ[ℝ] R) : DiffOp X →ₐ[ℝ] R :=
  SymmetricAlgebra.lift f

@[simp] theorem lift_d (f : X →ₗ[ℝ] R) (x : X) : lift f (d x) = f x :=
  SymmetricAlgebra.lift_ι_apply f x

end

/-- Pushforward of generators. -/
def push (L : X →L[ℝ] Y) : DiffOp X →ₐ[ℝ] DiffOp Y := lift (d.comp L.toLinearMap)

variable (A : DiffOp X) (L : X →L[ℝ] Y)

@[simp] theorem push_d (x : X) : push L (d x) = d (L x) :=
  lift_d (d.comp L.toLinearMap) x

@[simp] theorem push_id : push (ContinuousLinearMap.id ..) A = A := by
  induction A using DiffOp.induction <;> simp [*]

theorem push_comp (M : Y →L[ℝ] Z) : push (M.comp L) A = push M (push L A) := by
  induction A using DiffOp.induction <;> simp [*]

open scoped IsMulCommutative in
private theorem exists_lift_nc {R : Type*} [Semiring R] [Algebra ℝ R]
    (f : X →ₗ[ℝ] R) (h : ∀ x y, Commute (f x) (f y)) :
    ∃ g : DiffOp X →ₐ[ℝ] R, ∀ x, g (d x) = f x := by
  let S := Algebra.adjoin ℝ (Set.range f)
  have hc : IsMulCommutative S := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact fun _ => h x y
  let f' : X →ₗ[ℝ] S :=
    f.codRestrict S.toSubmodule fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  refine ⟨S.val.comp (lift (R := ↥S) f'), fun x => ?_⟩
  rw [AlgHom.comp_apply, lift_d]
  rfl

private theorem rep_exists (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∃ g : DiffOp X →ₐ[ℝ] Module.End ℝ (Poly X), ∀ x, g (d x) = Poly.directional x :=
  exists_lift_nc {
    toFun := Poly.directional
    map_add' := Poly.directional_add
    map_smul' := fun r x => Poly.directional_smul x r
  } Poly.directional_commute

private def rep : DiffOp X →ₐ[ℝ] Module.End ℝ (Poly X) := (rep_exists X).choose

@[no_expose] instance : Module (DiffOp X) (Poly X) := Module.compHom _ rep.toRingHom

instance : IsScalarTower ℝ (DiffOp X) (Poly X) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r p
  change rep _ p = _
  rw [rep.commutes]
  rfl

instance : SMulCommClass ℝ (DiffOp X) (Poly X) := IsScalarTower.to_smulCommClass

instance : SMulCommClass (DiffOp X) ℝ (Poly X) := .symm ..

end DiffOp

namespace Poly

open DiffOp

variable (p q : Poly X) (v : X)

theorem d_eq_directional : d v • p = directional v p := by
  change DiffOp.rep (d v) p = _
  rw [show DiffOp.rep (d v) = _ from (rep_exists X).choose_spec v]

theorem coeff_one_line (x : X) : (line x v p).coeff 1 = (d v • p) x := by
  rw [d_eq_directional, directional_apply]

@[simp] theorem d_const (r : ℝ) : d v • algebraMap ℝ (Poly X) r = 0 := by
  rw [d_eq_directional, directional_const]

@[simp] theorem d_one : d v • (1 : Poly X) = 0 := by
  rw [← map_one (algebraMap ℝ _), d_const]

@[simp] theorem d_lin (L : X →L[ℝ] ℝ) :
    d v • lin L = algebraMap ℝ (Poly X) (L v) := by
  rw [d_eq_directional, directional_lin]

theorem d_mul : d v • (p * q) = (d v • p) * q + p * (d v • q) := by
  simp only [d_eq_directional, directional_mul]

/-- Polynomial dependence on argument and direction. -/
theorem isPoly_d {x v : Y → X}
    (hx : ∀ L : X →L[ℝ] ℝ, IsPoly (fun y => L (x y)))
    (hv : ∀ L : X →L[ℝ] ℝ, IsPoly (fun y => L (v y))) :
    IsPoly (fun y => (d (v y) • p) (x y)) := by
  simpa only [coeff_one_line] using p.isPoly_coeff_line hx hv 1

theorem d_aff (L : Y →L[ℝ] X) (x : X) (v : Y) :
    d v • aff L x p = aff L x (d (L v) • p) := by
  induction p using Poly.induction with
  | algebraMap r => simp
  | lin M => simp [aff_lin, smul_add]
  | add p q hp hq => simp only [map_add, smul_add, hp, hq]
  | mul p q hp hq => simp only [map_mul, d_mul, hp, hq, map_add]

/-- Chain rule. -/
theorem smul_aff (L : Y →L[ℝ] X) (x : X) (A : DiffOp Y) :
    A • aff L x p = aff L x (push L A • p) := by
  induction A using DiffOp.induction generalizing p with
  | algebraMap r => rw [AlgHom.commutes, algebraMap_smul, algebraMap_smul, map_smul]
  | d v => rw [d_aff, push_d]
  | add A B h k => rw [map_add, add_smul, add_smul, h, k, map_add]
  | mul A B h k => rw [map_mul, mul_smul, k, h, mul_smul]

theorem smul_comp (L : Y →L[ℝ] X) (A : DiffOp Y) :
    A • comp L p = comp L (push L A • p) := by rw [comp_eq_aff, smul_aff]

theorem smul_shift (A : DiffOp X) : A • shift v p = shift v (A • p) := by
  rw [shift_eq_aff, smul_aff, push_id]

/-- Transport an evaluation identity across a differential operator. -/
theorem push_smul_eval {p : Poly X} {q : Poly Y} (L : Y →L[ℝ] X) (x : X)
    (h : ∀ y, p (x + L y) = q y) (A : DiffOp Y) (y : Y) :
    (push L A • p) (x + L y) = (A • q) y := by
  have he : aff L x p = q := by ext; rw [aff_apply, h]
  rw [← he, smul_aff, aff_apply]

section Split

variable {p : Poly X}
variable (L : Y →L[ℝ] X) (M : Z →L[ℝ] X) (x : X)

/-- Split rule for evaluation on affine subspaces: finite sums. -/
theorem split_sum {ι : Type*} (s : Finset ι) (l : ι → Poly Y) (r : ι → Poly Z)
    (h : ∀ y z, p (x + L y + M z) = ∑ i ∈ s, l i y * r i z)
    (A : DiffOp Y) (B : DiffOp Z) (y : Y) (z : Z) :
    ((push L A * push M B) • p) (x + L y + M z) =
      ∑ i ∈ s, (A • l i) y * (B • r i) z := by
  have h₁ (y : Y) :
      (push M B • p) (x + L y + M z) = ∑ i ∈ s, l i y * (B • r i) z := by
    rw [push_smul_eval (q := ∑ i ∈ s, l i y • r i)]
    · rw [Finset.smul_sum, sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm B, smul_apply]
    · intro z
      simp [h]
  rw [mul_smul, add_right_comm x,
    push_smul_eval (q := ∑ i ∈ s, (B • r i) z • l i)]
  · rw [Finset.smul_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm A, smul_apply, mul_comm]
  · intro y
    rw [add_right_comm, h₁, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, mul_comm]

/-- Split rule for evaluation on affine subspaces. -/
theorem split {l : Poly Y} {r : Poly Z}
    (h : ∀ y z, p (x + L y + M z) = l y * r z)
    (A : DiffOp Y) (B : DiffOp Z) (y : Y) (z : Z) :
    ((push L A * push M B) • p) (x + L y + M z) = (A • l) y * (B • r) z := by
  simpa only [Finset.sum_singleton] using
    split_sum (p := p) L M x {()} (fun _ => l) (fun _ => r) (by simpa) A B y z

end Split

end Poly
end OAI.NumberTheory.BSD.RADCOM.Eul
