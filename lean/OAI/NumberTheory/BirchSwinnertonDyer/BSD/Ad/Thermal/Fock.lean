module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Real.Basic

/-!
# Elementary fermionic algebra for Ad F.2

Each mode has a creation operator that raises degree by one. Here we use an
abstract Fock representation and build it recursively (by mode disjoint union)
from a single bit. Only rational coefficients needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal

open scoped Kronecker Matrix

/-- A basis-graded CAR representation over ℚ. (Our use also assumes `Full`.) -/
structure Fock where
  X : Type
  [labels : Fintype X]
  [eqDec : DecidableEq X]
  α : Type
  [modes : Fintype α]
  n : ℕ
  deg : X → ℕ
  deg_le (x) : deg x ≤ n
  vac : X
  deg_vac : deg vac = 0
  high : X
  deg_high : deg high = n
  character (s t : ℝ) : ∑ x, s ^ deg x * t ^ (n - deg x) = (s+t)^n
  c : α → Matrix X X ℚ
  raise (i) {x y} : c i x y ≠ 0 → deg x = deg y + 1
  cc (i j) : c i * c j = -(c j * c i)
  ca {i j} : i ≠ j → c i * (c j)ᵀ = -((c j)ᵀ * c i)
  ca' (i) : c i * (c i)ᵀ + (c i)ᵀ * c i = 1

attribute [instance] Fock.labels Fock.eqDec Fock.modes

namespace Fock

variable (F K : Fock)

instance : Inhabited F.X := ⟨F.vac⟩

abbrev M := Matrix F.X F.X ℚ

@[simp] theorem card_X : Fintype.card F.X = 2^F.n := by
  have h : (Fintype.card F.X : ℝ) = 2^F.n := by simpa [one_add_one_eq_two] using F.character 1 1
  exact_mod_cast h

def τ : F.M →ₗ[ℚ] ℚ where
  toFun A := A F.high F.vac
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem τ_apply (A) : F.τ A = A F.high F.vac := rfl

/-- Pure creations of degree d. -/
inductive Gr : ℕ → F.M → Prop
  | zero (d) : Gr d 0
  | one : Gr 0 1
  | c (i) : Gr 1 (F.c i)
  | add {d A B} : Gr d A → Gr d B → Gr d (A+B)
  | smul {d A} : Gr d A → ∀ q : ℚ, Gr d (q • A)
  | mul {d e A B} : Gr d A → Gr e B → Gr (d+e) (A * B)

def space (d : ℕ) : Submodule ℚ F.M where
  carrier := {A | F.Gr d A}
  zero_mem' := .zero d
  add_mem' := .add
  smul_mem' q _ h := Gr.smul h q

structure Full : Prop where
  col (x) : ∃ A, F.Gr (F.deg x) A ∧ ∀ y, A y F.vac = if y=x then 1 else 0
  row (x) : ∃ A, F.Gr (F.n-F.deg x) A ∧ ∀ y, A F.high y = if y=x then 1 else 0

namespace Gr

variable {F} {A : F.M} {d : ℕ}

theorem neg (h : F.Gr d A) : F.Gr d (-A) := (F.space d).neg_mem h

theorem raises (h : F.Gr d A) {x y} (hxy : A x y ≠ 0) : F.deg x = F.deg y + d := by
  induction h generalizing x y with
  | zero => exact (hxy rfl).elim
  | one => simp [Matrix.one_apply] at hxy; simp [hxy]
  | c => exact F.raise _ hxy
  | @add d A _ _ _ ih jh =>
    by_cases h : A x y = 0
    · exact jh (by simpa [h] using hxy)
    · exact ih h
  | smul _ _ ih => exact ih (fun h => hxy (by simp [h]))
  | mul _ _ ih jh =>
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hz
    rw [ih hx,jh hy]; omega

theorem eq_zero (h : F.Gr d A) (hd : F.n < d) : A = 0 := by
  ext x y
  by_contra ne
  have := h.raises ne
  have := F.deg_le x
  omega

theorem deg_eq (h : F.Gr d A) (hA : F.τ A ≠ 0) : d = F.n := by
  simpa [F.deg_vac, F.deg_high] using (h.raises hA).symm

private theorem super_left (h : F.Gr d A) (e) (B : F.M)
    (hc : ∀ i, F.c i * B = ((-1 : ℚ)^e) • (B * F.c i)) :
    A * B = ((-1 : ℚ)^(d*e)) • (B * A) := by
  induction h with
  | zero => simp
  | one => simp
  | c i => simpa using hc i
  | add _ _ ih jh => rw [add_mul,ih,jh,mul_add,smul_add]
  | smul _ _ ih => rw [smul_mul_assoc,ih,mul_smul_comm,smul_comm]
  | mul _ _ ih jh =>
    rw [mul_assoc,jh,mul_smul_comm,← mul_assoc,ih,smul_mul_assoc,mul_assoc,
      add_mul,pow_add,mul_smul,smul_comm]

theorem super (h : F.Gr d A) {e B} (g : F.Gr e B) :
    A * B = ((-1 : ℚ)^(d*e)) • (B * A) := by
  apply h.super_left
  intro i
  rw [g.super_left 1 _ (fun j => by simpa using F.cc j i)]
  rw [mul_one, smul_smul, ← mul_pow]
  simp

end Gr

/-! ### Parity, disjoint union -/

def z (d : ℕ) : F.M :=
  Matrix.diagonal fun x => (-1)^(d * F.deg x)

theorem z_apply (d x y) : F.z d x y = if x=y then (-1)^(d * F.deg x) else 0 := by
  rw [z,Matrix.diagonal_apply]

@[simp] theorem z_zero : F.z 0 = 1 := by simp [z]

theorem z_add (d e) : F.z (d+e) = F.z d * F.z e := by
  simp [z, add_mul, pow_add]

@[simp] theorem z_mul_self (d) : F.z d * F.z d = 1 := by
  simp [z, ← mul_pow]

@[simp] theorem z_even (d) : F.z (2*d) = 1 := by rw [two_mul,z_add,z_mul_self]

@[simp] theorem transpose_z (d) : (F.z d)ᵀ = F.z d := by simp [z]

theorem c_z (i) : F.c i * F.z 1 = -(F.z 1 * F.c i) := by
  ext x y
  by_cases h : F.c i x y = 0
  · simp [z,h]
  · simp [z,F.raise i h,pow_succ,mul_comm]

open Matrix

private theorem neg_k {F K} (A : Fock.M F) (B : Fock.M K) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext; simp [kroneckerMap_apply]

private theorem k_neg {F K} (A : Fock.M F) (B : Fock.M K) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext; simp [kroneckerMap_apply]

private theorem add_minus (x y) :
    F.n + K.n - (F.deg x + K.deg y) = (F.n - F.deg x) + (K.n - K.deg y) := by
  have := F.deg_le x
  have := K.deg_le y
  omega

/-- Disjoint union of modes. -/
@[instance_reducible] def pair : Fock where
  X := F.X × K.X
  α := F.α ⊕ K.α
  n := F.n + K.n
  deg x := F.deg x.1 + K.deg x.2
  deg_le _ := add_le_add (F.deg_le _) (K.deg_le _)
  vac := (F.vac,K.vac)
  deg_vac := by simp [deg_vac]
  high := (F.high,K.high)
  deg_high := by simp [deg_high]
  character s t := by
    simp only [Fintype.sum_prod_type, add_minus, pow_add]
    rw [← F.character, ← K.character, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  c := Sum.elim (fun i => F.c i ⊗ₖ (1 : K.M)) (fun j => F.z 1 ⊗ₖ K.c j)
  raise := by
    rintro (i|i) x y
    · rw [Sum.elim_inl, kroneckerMap_apply,mul_ne_zero_iff,one_apply]
      rintro ⟨h,h'⟩
      rw [F.raise i h,show x.2=y.2 by by_contra hx; simp [hx] at h']; omega
    · rw [Sum.elim_inr, kroneckerMap_apply,mul_ne_zero_iff,z_apply]
      rintro ⟨h,h'⟩
      rw [K.raise i h',show x.1=y.1 by by_contra hx; simp [hx] at h]; omega
  cc := by
    rintro (i|i) (j|j) <;>
      simp only [Sum.elim_inl,Sum.elim_inr,← mul_kronecker_mul,mul_one,one_mul]
    · rw [cc,neg_k]
    · rw [c_z,neg_k]
    · rw [c_z,neg_k,neg_neg]
    · rw [cc,k_neg]
  ca := by
    rintro (i|i) (j|j) h <;>
      simp only [Sum.elim_inl,Sum.elim_inr,← kroneckerMap_transpose,
        ← mul_kronecker_mul,transpose_one,transpose_z,mul_one,one_mul]
    · rw [ca _ (ne_of_apply_ne _ h),neg_k]
    · rw [c_z,neg_k]
    · have := congrArg transpose (F.c_z j)
      simp only [transpose_mul,transpose_neg,transpose_z] at this
      rw [this,neg_k]
    · rw [ca _ (ne_of_apply_ne _ h),k_neg]
  ca' := by
    rintro (i|i) <;>
      simp only [Sum.elim_inl,Sum.elim_inr,← kroneckerMap_transpose,
        ← mul_kronecker_mul,transpose_one,transpose_z,mul_one]
    · rw [← add_kronecker,ca',one_kronecker_one]
    · rw [← kronecker_add,ca',z_mul_self,one_kronecker_one]

@[simp] theorem pair_n : (F.pair K).n = F.n + K.n := rfl

def L : F.M →ₗ[ℚ] (F.pair K).M where
  toFun A := A ⊗ₖ (1 : K.M)
  map_add' _ _ := add_kronecker ..
  map_smul' _ _ := smul_kronecker ..

def R (e : ℕ) : K.M →ₗ[ℚ] (F.pair K).M where
  toFun B := F.z e ⊗ₖ B
  map_add' _ _ := kronecker_add ..
  map_smul' _ _ := kronecker_smul ..

@[simp] theorem L_one : F.L K 1 = 1 := one_kronecker_one

@[simp] theorem R_one : F.R K 0 1 = 1 := by
  unfold R
  simpa only [LinearMap.coe_mk,AddHom.coe_mk,z_zero] using
    (one_kronecker_one (m:=F.X) (n:=K.X) (α:=ℚ))

theorem L_mul (A B) : F.L K (A*B) = F.L K A * F.L K B := by
  simpa only [mul_one] using! mul_kronecker_mul A B (1 : K.M) (1 : K.M)

theorem R_mul (d e A B) : F.R K (d+e) (A*B) = F.R K d A * F.R K e B := by
  simpa only [← z_add] using! mul_kronecker_mul (F.z d) (F.z e) A B

theorem Gr.left {F d A} (h : Fock.Gr F d A) : (F.pair K).Gr d (F.L K A) := by
  induction h with
  | zero => rw [map_zero]; exact .zero _
  | one => rw [L_one]; exact .one
  | c i => exact Gr.c (F:=F.pair K) (Sum.inl i)
  | add _ _ ih jh => rw [map_add]; exact .add ih jh
  | smul _ _ ih => rw [map_smul]; exact .smul ih _
  | mul _ _ ih jh => rw [L_mul]; exact .mul ih jh

theorem Gr.right {K d A} (h : Fock.Gr K d A) : (F.pair K).Gr d (F.R K d A) := by
  induction h with
  | zero => rw [map_zero]; exact .zero _
  | one => rw [R_one]; exact .one
  | c i => exact Gr.c (F:=F.pair K) (Sum.inr i)
  | add _ _ ih jh => rw [map_add]; exact .add ih jh
  | smul _ _ ih => rw [map_smul]; exact .smul ih _
  | mul _ _ ih jh => rw [R_mul]; exact .mul ih jh

theorem lr (A B e) : F.L K A * F.R K e B = (A * F.z e) ⊗ₖ B := by
  simpa only [one_mul] using! (mul_kronecker_mul A (F.z e) (1 : K.M) B).symm

theorem lr_apply (A B e x y) :
    (F.L K A * F.R K e B) x y =
      A x.1 y.1 * (-1)^(e * F.deg y.1) * B x.2 y.2 := by
  rw [lr]
  simp [kroneckerMap_apply,z]

theorem τ_lr (A B e) :
    (F.pair K).τ (F.L K A * F.R K e B) = F.τ A * K.τ B := by
  rw [τ_apply, lr_apply, show F.deg (F.pair K).vac.1 = 0 from F.deg_vac]
  rw [mul_zero,pow_zero,mul_one]
  rfl

variable {F K}

theorem Gr.kron {d e A B} (h : F.Gr d A) (g : K.Gr (2*e) B) :
    (F.pair K).Gr (d+2*e) (A ⊗ₖ B) := by
  simpa only [lr,z_even,mul_one] using (h.left K).mul (g.right F)

theorem Full.pair (h : F.Full) (g : K.Full) : (F.pair K).Full where
  col := by
    rintro ⟨x,y⟩
    obtain ⟨A,hA,a⟩ := h.col x
    obtain ⟨B,hB,b⟩ := g.col y
    refine ⟨_,(hA.left K).mul (hB.right F),?_⟩
    rintro ⟨u,v⟩
    rw [lr_apply]
    change A u F.vac * (-1)^(_ * F.deg F.vac) * B v K.vac =
      if (u,v)=(x,y) then 1 else 0
    by_cases e : u=x <;> simp [a,b,deg_vac,e]
  row := by
    rintro ⟨x,y⟩
    obtain ⟨A,hA,a⟩ := h.row x
    obtain ⟨B,hB,b⟩ := g.row y
    let d := K.n - K.deg y
    rw [show (F.pair K).n - (F.pair K).deg (x,y) = (F.n-F.deg x)+d from
      add_minus F K x y]
    refine ⟨_, ((hA.left K).mul (hB.right F)).smul ((-1)^(d*F.deg x)),?_⟩
    rintro ⟨u,v⟩
    rw [Matrix.smul_apply,smul_eq_mul,lr_apply]
    change _ * (A F.high u * (-1)^(d * F.deg u) * B K.high v) =
      if (u,v)=(x,y) then 1 else 0
    rw [a,b]
    by_cases e : u=x
    · simp [e, ← mul_pow]
    · simp [e]

@[instance_reducible] def bit : Fock where
  X := Fin 2
  α := Unit
  n := 1
  deg x := x
  deg_le x := by omega
  vac := 0
  deg_vac := rfl
  high := 1
  deg_high := rfl
  character s t := by simp [Fin.sum_univ_two,add_comm]
  c _ := single 1 0 1
  raise _ := by simp [single, ite_eq_right_iff]
  cc _ _ := by simp
  ca h := (h (Subsingleton.elim ..)).elim
  ca' _ := by
    ext x y; fin_cases x <;> fin_cases y <;> simp [single,mul_apply,one_apply]

theorem bit_full : bit.Full where
  col := by
    intro x
    change Fin 2 at x
    fin_cases x
    · refine ⟨1,.one,?_⟩
      intro y; change (1 : bit.M) y bit.vac = if y=bit.vac then 1 else 0
      rw [one_apply]
    · refine ⟨_,.c (),?_⟩
      change ∀ y : Fin 2, (single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) y 0 = if y=1 then 1 else 0
      simp [single,eq_comm]
  row := by
    intro x
    change Fin 2 at x
    fin_cases x
    · refine ⟨_,.c (),?_⟩
      change ∀ y : Fin 2, (single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) 1 y = if y=0 then 1 else 0
      simp [single,eq_comm]
    · refine ⟨1,.one,?_⟩
      intro y; change (1 : bit.M) bit.high y = if y=bit.high then 1 else 0
      simp [one_apply,eq_comm]

end Fock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
