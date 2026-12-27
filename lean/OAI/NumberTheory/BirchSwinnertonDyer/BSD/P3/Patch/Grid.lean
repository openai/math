module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Period
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Lattice grids

A modification along a finite family of axes. On each axis, one matrix
unit over the localized period, sending the local frame into the ordinary
(étale) one. Grid clearance and tensor operations.

The grids for which we'll prove patching preserves structures are built
by tensor from unary grids; in particular their different-axis lattice
operators commute when acting in joint Laurent windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped Kronecker

namespace BSD.P3.Patch

variable {P : Period}

namespace Period

/-- `z^k x` is integral. No injectivity is required of the integral inclusion. -/
def Fits (P : Period) (x : P.L) (k : ℕ) : Prop :=
  ∃ y, P.incl P.z ^ k * x = P.incl y

namespace Fits

variable {x x' : P.L} {k l : ℕ}

def integral (h : P.Fits x k) : P.A := h.choose

@[simp] theorem incl_integral (h : P.Fits x k) :
    P.incl h.integral = P.incl P.z ^ k * x := h.choose_spec.symm

theorem mono (h : P.Fits x k) (hle : k ≤ l) : P.Fits x l := P.clear_mono h hle

theorem mul (h : P.Fits x k) (h' : P.Fits x' l) : P.Fits (x * x') (k + l) := by
  use h.integral * h'.integral
  rw [pow_add, mul_mul_mul_comm, map_mul, incl_integral, incl_integral]

theorem add (h : P.Fits x k) (h' : P.Fits x' k) : P.Fits (x + x') k := by
  use h.integral + h'.integral
  rw [mul_add, map_add, incl_integral, incl_integral]

theorem neg (h : P.Fits x k) : P.Fits (-x) k := by
  use -h.integral
  rw [mul_neg, map_neg, incl_integral]

@[simp] theorem zero : P.Fits 0 k := ⟨0, by simp⟩
@[simp] theorem one : P.Fits 1 k := ⟨P.z ^ k, by simp⟩
@[simp] theorem incl (x) : P.Fits (P.incl x) k := ⟨P.z ^ k * x, by simp⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → P.L}
    (h : ∀ i ∈ s, P.Fits (f i) k) : P.Fits (∑ i ∈ s, f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem at_zero : P.Fits x 0 ↔ x ∈ Set.range P.incl := by simp [Fits, eq_comm]

end Fits

variable {s s' t t' u : Type*} {k l : ℕ}

/-- Matrix fits entrywise. -/
def Clears (P : Period) (A : Matrix s t P.L) (k : ℕ) : Prop :=
  ∀ i j, P.Fits (A i j) k

namespace Clears

variable {A : Matrix s t P.L}

def integral (h : P.Clears A k) : Matrix s t P.A := Matrix.of fun i j => (h i j).integral

@[simp] theorem map_integral (h : P.Clears A k) :
    h.integral.map P.incl = (P.incl P.z ^ k) • A := by
  ext i j; exact (h i j).incl_integral


theorem of_map {M : Matrix s t P.A}
    (h : M.map P.incl = (P.incl P.z ^ k) • A) : P.Clears A k :=
  fun i j => ⟨M i j, congrArg (· i j) h.symm⟩

theorem mono (h : P.Clears A k) (hle : k ≤ l) : P.Clears A l :=
  fun i j => (h i j).mono hle

theorem kronecker {B : Matrix s' t' P.L} (h : P.Clears A k) (h' : P.Clears B l) :
    P.Clears (A ⊗ₖ B) (k + l) :=
  fun i j => (h i.1 j.1).mul (h' i.2 j.2)

theorem mul [Fintype t] {B : Matrix t u P.L} (h : P.Clears A k) (h' : P.Clears B l) :
    P.Clears (A * B) (k + l) :=
  fun i j => Fits.sum fun p _ => (h i p).mul (h' p j)

theorem smul {x : P.L} (hx : P.Fits x l) (h : P.Clears A k) : P.Clears (x • A) (l + k) :=
  fun i j => hx.mul (h i j)

theorem submatrix (h : P.Clears A k) (f : s' → s) (g : t' → t) :
    P.Clears (A.submatrix f g) k :=
  fun i j => h (f i) (g j)

@[simp] theorem zero : P.Clears (0 : Matrix s t P.L) k := fun _ _ => Fits.zero

@[simp] theorem one [DecidableEq s] : P.Clears (1 : Matrix s s P.L) k := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

@[simp] theorem map (M : Matrix s t P.A) : P.Clears (M.map P.incl) k :=
  fun _ _ => Fits.incl _

theorem at_zero : P.Clears A 0 ↔ ∃ M : Matrix s t P.A, M.map P.incl = A := by
  refine ⟨fun h => ⟨h.integral, by simp⟩, ?_⟩
  rintro ⟨_, rfl⟩; exact map _

end Clears

theorem clear_matrix (P : Period) [Finite s] [Finite t] (A : Matrix s t P.L) :
    ∃ k, P.Clears A k := by
  obtain ⟨k, y, h⟩ := P.clear_finite (fun i : s × t => A i.1 i.2)
  exact ⟨k, fun i j => ⟨_, h (i,j)⟩⟩

end Period

/-- Grid: lattice bases in étale coordinates. -/
abbrev Grid (I : Type) (P : Period) (s : Type) [Fintype s] [DecidableEq s] :=
  I → (Matrix s s P.L)ˣ

namespace Grid

variable {I : Type}
variable {s t : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]

def Clears (B : Grid I P s) (k : I → ℕ) : Prop := ∀ i, P.Clears (B i).val (k i)

theorem clear (B : Grid I P s) : ∃ k, B.Clears k :=
  Classical.skolem.mp fun i => P.clear_matrix (B i).val

def tensor (B : Grid I P s) (D : Grid I P t) : Grid I P (s × t) := fun i =>
  ⟨(B i).val ⊗ₖ (D i).val, ((B i)⁻¹).val ⊗ₖ ((D i)⁻¹).val,
    by rw [← Matrix.mul_kronecker_mul]; simp,
    by rw [← Matrix.mul_kronecker_mul]; simp⟩

@[simp] theorem val_tensor (B : Grid I P s) (D : Grid I P t) (i) :
    (B.tensor D i).val = (B i).val ⊗ₖ (D i).val := rfl

@[simp] theorem inv_tensor (B : Grid I P s) (D : Grid I P t) :
    (B.tensor D)⁻¹ = tensor B⁻¹ D⁻¹ := rfl

def reindex (B : Grid I P s) (e : s ≃ t) : Grid I P t := fun i =>
  ⟨(B i).val.submatrix e.symm e.symm, ((B i)⁻¹).val.submatrix e.symm e.symm,
    by rw [Matrix.submatrix_mul_equiv]; simp,
    by rw [Matrix.submatrix_mul_equiv]; simp⟩

@[simp] theorem val_reindex (B : Grid I P s) (e : s ≃ t) (i) :
    (B.reindex e i).val = (B i).val.submatrix e.symm e.symm := rfl

@[simp] theorem inv_reindex (B : Grid I P s) (e : s ≃ t) :
    (B.reindex e)⁻¹ = reindex B⁻¹ e := rfl

def scale (B : Grid I P s) (u : I → P.Lˣ) : Grid I P s := fun i =>
  ⟨(u i).val • (B i).val, ((u i)⁻¹).val • ((B i)⁻¹).val,
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp,
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp⟩

@[simp] theorem val_scale (B : Grid I P s) (u : I → P.Lˣ) (i) :
    (B.scale u i).val = (u i).val • (B i).val := rfl

@[simp] theorem inv_scale (B : Grid I P s) (u : I → P.Lˣ) :
    (B.scale u)⁻¹ = scale B⁻¹ u⁻¹ := rfl

@[simp] theorem scale_one (B : Grid I P s) : B.scale 1 = B := by
  ext; simp

theorem scale_scale (B : Grid I P s) (u v : I → P.Lˣ) :
    (B.scale u).scale v = B.scale (v * u) := by
  ext; simp [mul_assoc]

/-- Rank one. -/
def line (u : I → P.Lˣ) : Grid I P Unit := scale 1 u

@[simp] theorem line_apply (u : I → P.Lˣ) (i) (x y : Unit) :
    (line u i).val x y = (u i).val := by
  simp [line]

@[simp] theorem line_one : line (1 : I → P.Lˣ) = 1 := scale_one _

@[simp] theorem inv_line (u : I → P.Lˣ) : (line u)⁻¹ = line u⁻¹ := by simp [line]

theorem line_tensor (B : Grid I P s) (u : I → P.Lˣ) :
    ((line u).tensor B).reindex (Equiv.punitProd s) = B.scale u := by
  ext; simp

theorem tensor_line (B : Grid I P s) (u : I → P.Lˣ) :
    (B.tensor (line u)).reindex (Equiv.prodPUnit s) = B.scale u := by
  ext; simp [mul_comm]

variable {B B' : Grid I P s} {D : Grid I P t} {k l : I → ℕ}

theorem Clears.mono (h : B.Clears k) (hle : k ≤ l) : B.Clears l :=
  fun i => (h i).mono (hle i)

theorem Clears.tensor (h : B.Clears k) (h' : D.Clears l) :
    (B.tensor D).Clears (k + l) :=
  fun i => (h i).kronecker (h' i)

theorem Clears.mul (h : B.Clears k) (h' : B'.Clears l) :
    Clears (B * B') (k + l) :=
  fun i => (h i).mul (h' i)

theorem Clears.scale (h : B.Clears k) {u : I → P.Lˣ} (hu : ∀ i, P.Fits (u i) (l i)) :
    (B.scale u).Clears (l + k) :=
  fun i => (h i).smul (hu i)

theorem Clears.reindex (h : B.Clears k) (e : s ≃ t) : (B.reindex e).Clears k :=
  fun i => (h i).submatrix _ _

@[simp] theorem Clears.one : Clears (1 : Grid I P s) k :=
  fun _ => Period.Clears.one

@[simp] theorem line_clears {u : I → P.Lˣ} :
    (line u).Clears k ↔ ∀ i, P.Fits (u i) (k i) := by simp [Clears, Period.Clears]

/-- Modification supported on one axis. -/
def Unary (B : Grid I P s) (i : I) : Prop := ∀ j, j ≠ i → B j = 1

namespace Unary

variable {i : I}

@[simp] theorem one : Unary (1 : Grid I P s) i := fun _ _ => rfl

theorem inv (h : B.Unary i) : Unary B⁻¹ i := by
  intro j hj; rw [Pi.inv_apply, h j hj, inv_one]

theorem clears (h : B.Unary i) : B.Clears k ↔ P.Clears (B i).val (k i) := by
  refine ⟨fun hk => hk i, fun hk j => ?_⟩
  by_cases hj : j = i
  · exact hj ▸ hk
  · simp [h j hj]

theorem clear [DecidableEq I] (h : B.Unary i) :
    ∃ k, B.Clears (Pi.single i k) := by
  simpa [h.clears] using P.clear_matrix (B i).val

theorem tensor (h : B.Unary i) (h' : D.Unary i) : (B.tensor D).Unary i := by
  intro j hj
  apply Units.ext
  simp [h j hj, h' j hj]

theorem scale (h : B.Unary i) {u : I → P.Lˣ} (hu : ∀ j, j ≠ i → u j = 1) :
    (B.scale u).Unary i := by
  intro j hj
  apply Units.ext
  simp [h j hj, hu j hj]

theorem line {u : I → P.Lˣ} (hu : ∀ j, j ≠ i → u j = 1) :
    (Grid.line u).Unary i := one.scale hu

end Unary

/-- Built by tensoring unary modifications. -/
inductive Built : {s : Type} → [Fintype s] → [DecidableEq s] → Grid I P s → Prop
  | one {s : Type} [Fintype s] [DecidableEq s] : Built (1 : Grid I P s)
  | unary {s : Type} [Fintype s] [DecidableEq s] {B : Grid I P s} {i : I} :
      B.Unary i → Built B
  | tensor {s t : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
      {B : Grid I P s} {D : Grid I P t} : Built B → Built D → Built (B.tensor D)
  | reindex {s t : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
      {B : Grid I P s} : Built B → (e : s ≃ t) → Built (B.reindex e)

namespace Built

theorem inv (h : B.Built) : Built B⁻¹ := by
  induction h with
  | one => rw [inv_one]; exact one
  | unary h => exact unary h.inv
  | tensor _ _ h h' => exact h.tensor h'
  | reindex _ e h => exact h.reindex e

theorem line [Finite I] (u : I → P.Lˣ) : (Grid.line u).Built := by
  classical
  induction u using Pi.mulSingle_induction with
  | one => rw [line_one]; exact one
  | mul f g hf hg =>
    show Built (Grid.scale 1 (f * g))
    rw [← scale_scale, ← line_tensor]
    exact (hf.tensor hg).reindex _
  | mulSingle i m =>
    apply unary (i := i)
    exact Unary.line fun j hj => Pi.mulSingle_eq_of_ne hj _

theorem scale [Finite I] (h : B.Built) (u : I → P.Lˣ) : (B.scale u).Built := by
  rw [← line_tensor]
  exact ((line u).tensor h).reindex _

end Built
end Grid
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
