module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Obstruction module of a screen. Variation in the argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Screen

open Matrix Function Length
variable {R : Type} [CommRing R] {L U : Type} [Fintype L] (S : Screen R U)

variable (M : Type) [AddCommGroup M] [Module R M]
  {N : Type} [AddCommGroup N] [Module R N]

/-- Obstruction module: cokernel of the equation matrix on M. -/
abbrev Defect := Cok (actL M S.D)

variable {M}

/-- Functoriality. -/
def raise (f : M →ₗ[R] N) : S.Defect M →ₗ[R] S.Defect N :=
  Cok.map _ _ (LinearMap.piMap fun _ => f) (LinearMap.piMap fun _ => f) (map_act f S.D)

theorem raise_mk (f : M →ₗ[R] N) (x : S.Row → M) :
    S.raise f (Cok.mk _ x) = Cok.mk _ (f ∘ x) := rfl

theorem raise_surj {f : M →ₗ[R] N} (hf : Surjective f) : Surjective (S.raise f) :=
  Cok.map_surj _ _ _ _ _ (Surjective.piMap fun _ => hf)

/-- Stacked square. -/
def stackRows (u : L → U) : Matrix (L ⊕ S.Row) S.Col R :=
  fromRows (S.read.submatrix u id) S.D

private theorem card_sub (T : Submodule R M) :
    Nat.card M = Nat.card (M ⧸ T) * Nat.card T :=
  T.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup

private theorem card_map (f : M →ₗ[R] N) :
    Nat.card (LinearMap.ker f) * Nat.card N = Nat.card M * Nat.card (Cok f) := by
  nth_rw 1 [card_sub (LinearMap.range f)]
  rw [card_sub (LinearMap.ker f), Nat.card_congr f.quotKerEquivRange.toEquiv]
  ac_rfl

/-- Counting in finite coefficients. -/
theorem card_space_defect (M : Type) [AddCommGroup M] [Module R M] [Finite M]
    {d : ℕ} (hs : S.Size d) :
    Nat.card (S.space M) = Nat.card M ^ d * Nat.card (S.Defect M) := by
  apply mul_right_cancel₀ (show Nat.card (S.Row → M) ≠ 0 from Nat.card_pos.ne')
  rw [← Nat.card_congr (S.spaceEquiv M).toEquiv, card_map, Nat.card_fun, Nat.card_fun,
    Nat.card_eq_fintype_card (α := S.Col), Nat.card_eq_fintype_card (α := S.Row), hs, pow_add]
  ac_rfl

section solutions

open LinearMap (piMap)

variable (M) in
/-- Kernel inclusion with values prescribed by the observations. -/
def draw : S.space M →ₗ[R] (S.Col → M) :=
  (LinearMap.ker (actL M S.D)).subtype.comp (S.spaceEquiv M).symm.toLinearMap

theorem draw_injective : Injective (S.draw M) :=
  Subtype.val_injective.comp (S.spaceEquiv M).symm.injective

theorem draw_exact : Exact (S.draw M) (actL M S.D) := by
  intro y
  constructor
  · intro h
    exact ⟨S.spaceEquiv M ⟨y,h⟩, congrArg Subtype.val ((S.spaceEquiv M).symm_apply_apply _)⟩
  · rintro ⟨x,rfl⟩
    exact ((S.spaceEquiv M).symm x).property

theorem draw_zero (x : S.space M) : act S.D (S.draw M x) = 0 :=
  S.draw_exact.apply_apply_eq_zero x

theorem draw_read (x : S.space M) : act S.read (S.draw M x) = x.val :=
  congrArg Subtype.val ((S.spaceEquiv M).apply_symm_apply x)

end solutions

section evaluation

variable (u : L → U)

/-- Evaluation at a tuple. -/
def evaluate : S.space M →ₗ[R] (L → M) :=
  (LinearMap.funLeft R M u).comp (S.space M).subtype

omit [Fintype L] in
theorem evaluate_apply (x : S.space M) (i : L) :
    S.evaluate u x i = x.val (u i) := rfl

omit [Fintype L] in
theorem stack_draw (x : S.space M) :
    act (S.stackRows u) (S.draw M x) = Sum.elim (S.evaluate u x) 0 := by
  funext j
  cases j with
  | inl i => exact congrFun (S.draw_read x) (u i)
  | inr a => exact congrFun (S.draw_zero x) a

omit [Fintype L] in
theorem evaluate_range_iff (y : L → M) :
    Sum.elim y 0 ∈ LinearMap.range (actL M (S.stackRows u)) ↔
    y ∈ LinearMap.range (S.evaluate u) := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨x,rfl⟩ := (S.draw_exact x).mp (funext fun a => congrFun h (.inr a))
    rw [actL_apply, stack_draw] at h
    exact ⟨x, funext fun i => congrFun h (.inl i)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_, S.stack_draw u x⟩

omit [Fintype L] in
theorem idx_stack (Z : Type) [CommRing Z] [Algebra Z R]
    [Module Z M] [IsScalarTower Z R M] :
    idx ((actL M (S.stackRows u)).restrictScalars Z) =
      idx ((S.evaluate (M := M) u).restrictScalars Z) + Module.length Z (S.Defect M) := by
  let i : (L → M) →ₗ[Z] L ⊕ S.Row → M := {
    toFun := fun y => Sum.elim y 0
    map_add' := by intro _ _; ext a; cases a <;> simp
    map_smul' := by intro _ _; ext a; cases a <;> simp
  }
  apply idx_extension _ _ i (LinearMap.funLeft Z M Sum.inr) (S.evaluate_range_iff u)
  · intro z
    constructor
    · intro h
      exact ⟨z ∘ Sum.inl, funext fun | .inl _ => rfl | .inr a => congrFun h.symm a⟩
    · rintro ⟨x,rfl⟩; rfl
  · exact fun x => ⟨Sum.elim 0 x, rfl⟩

open Fintype (linearCombination)

theorem evaluate_lc (z : L → S.space R) :
    (S.evaluate u).comp (linearCombination R z) =
      actL R (of fun i j => (z j).val (u i)) := by
  classical
  apply free_ext
  intro i
  rw [LinearMap.comp_apply, lc_single]
  funext j
  rw [evaluate_apply, actL_apply, act_apply, bill_single, smul_eq_mul, mul_one]
  rfl

theorem evaluate_injective [IsDomain R] (hs : S.Size (Fintype.card L))
    (hp : S.psi u ≠ 0) : Injective (S.evaluate (M := R) u) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  let A := (S.stackRows u).submatrix (turnEquiv hs.square).symm id
  have hd : A.det ≠ 0 := by
    change turn (S.stackRows u) ≠ 0 at hp
    rwa [turn_def _ hs.square] at hp
  have h := S.stack_draw u x
  rw [hx, show Sum.elim (0 : L → R) (0 : S.Row → R) = 0 from
    funext fun | .inl _ => rfl | .inr _ => rfl] at h
  have k : act A (S.draw R x) = 0 := funext fun a => congrFun h ((turnEquiv hs.square).symm a)
  have hk := mul_act A.adjugate A (S.draw R x)
  rw [adjugate_mul, smul_act, one_act, k, act_zero] at hk
  exact S.draw_injective (((smul_eq_zero.mp hk).resolve_left hd).trans (map_zero _).symm)

end evaluation

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Screen
