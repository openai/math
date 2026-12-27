module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Pi
public import Mathlib.Data.Matrix.Basic

/-! Matrices as maps between finite powers of total spaces. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {d : T}
variable {ι κ ν : Type*}

/-- Standard basis inclusion. -/
abbrev basis (X : Space C T) (i : ι) : Map X (X.arr ι) := single (fun _ => X) i

/-- Read entries of a block map. -/
def Map.entries (f : Map (X.arr ι) (Y.arr κ)) : Matrix κ ι (Map X Y) :=
  Matrix.of fun i j => (proj i).comp (f.comp (basis X j))

theorem Map.entries_apply (f : Map (X.arr ι) (Y.arr κ)) (i j) (x) :
    f.entries i j x = proj i (f (X.basis j x)) := rfl

variable [Fintype ι]

/-- Map with prescribed blocks. -/
def block (A : Matrix κ ι (Map X Y)) : Map (X.arr ι) (Y.arr κ) :=
  piLift fun i => piDesc fun j => A i j

theorem proj_block (A : Matrix κ ι (Map X Y)) (x) (i) :
    proj i (block A x) = ∑ j, A i j (proj j x) := piDesc_apply ..

@[simp] theorem proj_block_basis (A : Matrix κ ι (Map X Y)) (i j) (x) :
    proj i (block A (X.basis j x)) = A i j x := by
  rw [block, proj_piLift]
  exact piDesc_single ..

theorem degree_block {A : Matrix κ ι (Map X Y)} (h : ∀ i j, (A i j).Degree d) :
    (block A).Degree d :=
  degree_piLift fun i => degree_piDesc (h i)

@[simp] theorem entries_block (A : Matrix κ ι (Map X Y)) : (block A).entries = A := by
  ext i j x; rw [Map.entries_apply, proj_block_basis]

@[simp] theorem block_entries (f : Map (X.arr ι) (Y.arr κ)) : block f.entries = f :=
  pi_hom_ext fun j x => pi_ext fun i => proj_block_basis _ i j x

theorem Map.injective_entries :
    Injective (entries : Map (X.arr ι) (Y.arr κ) → Matrix κ ι (Map X Y)) :=
  (show LeftInverse _ _ from block_entries).injective

@[simp] theorem block_zero : block (0 : Matrix κ ι (Map X Y)) = 0 := by
  ext x
  apply pi_ext
  intro i
  simp [proj_block]

theorem block_add (A B : Matrix κ ι (Map X Y)) : block (A + B) = block A + block B := by
  ext x
  apply pi_ext
  intro i
  simp [proj_block, Finset.sum_add_distrib]

theorem block_comp [Fintype κ] (B : Matrix ν κ (Map Y Z)) (A : Matrix κ ι (Map X Y)) :
    (block B).comp (block A) =
      block (Matrix.of fun i j => ∑ k, (B i k).comp (A k j)) := by
  apply pi_hom_ext
  intro j x
  apply pi_ext
  intro i
  change proj i (block B (block A (X.basis j x))) = proj i (block _ (X.basis j x))
  rw [proj_block, proj_block_basis]
  simp [Map.sum_apply]

theorem block_mul [Fintype κ] (B : Matrix ν κ (Map X X)) (A : Matrix κ ι (Map X X)) :
    block (B * A) = (block B).comp (block A) := (block_comp ..).symm

theorem proj_block_diagonal [DecidableEq ι] (f : ι → Map X Y) (x) (i) :
    proj i (block (Matrix.diagonal f) x) = f i (proj i x) := by
  rw [proj_block, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem block_diagonal_const [DecidableEq ι] (f : Map X Y) :
    block (Matrix.diagonal fun _ : ι => f) = f.arr ι :=
  Map.ext fun x => pi_ext fun i => proj_block_diagonal _ x i

@[simp] theorem block_one [DecidableEq ι] : block (1 : Matrix ι ι (Map X X)) = 1 :=
  block_diagonal_const _

/-- Ring equivalence of block matrices and endomorphisms. -/
def blockEquiv (X : Space C T) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι (Map X X) ≃+* Map (X.arr ι) (X.arr ι) where
  toFun := block
  invFun := Map.entries
  left_inv := entries_block
  right_inv := block_entries
  map_mul' := block_mul
  map_add' := block_add

variable {R : Type*} [Semiring R] (ρ : R →+* Map X X)

/-- Matrix action from an action on scalars. -/
def action (A : Matrix κ ι R) : Map (X.arr ι) (X.arr κ) :=
  block (A.map ρ)

theorem proj_action (A : Matrix κ ι R) (x) (i) :
    proj i (action ρ A x) = ∑ j, ρ (A i j) (proj j x) := proj_block (A.map ρ) ..

@[simp] theorem proj_action_basis (A : Matrix κ ι R) (i j) (x) :
    proj i (action ρ A (X.basis j x)) = ρ (A i j) x := proj_block_basis (A.map ρ) ..

theorem degree_action (h : ∀ r, (ρ r).Degree 0) (A : Matrix κ ι R) :
    (action ρ A).Degree 0 :=
  degree_block fun _ _ => h _

@[simp] theorem entries_action (A : Matrix κ ι R) : (action ρ A).entries = A.map ρ :=
  entries_block _

@[simp] theorem action_zero : action ρ (0 : Matrix κ ι R) = 0 := by
  ext x
  apply pi_ext
  intro i
  simp [proj_action]

theorem action_add (A B : Matrix κ ι R) : action ρ (A + B) = action ρ A + action ρ B := by
  ext x
  apply pi_ext
  intro i
  simp [proj_action, Finset.sum_add_distrib]

theorem action_mul [Fintype κ] (B : Matrix ν κ R) (A : Matrix κ ι R) :
    action ρ (B * A) = (action ρ B).comp (action ρ A) := by
  unfold action
  rw [Matrix.map_mul, block_mul]

@[simp] theorem action_one [DecidableEq ι] : action ρ (1 : Matrix ι ι R) = 1 := by
  unfold action
  rw [Matrix.map_one, block_one] <;> simp

theorem action_mul_apply [Fintype κ] (B : Matrix ν κ R) (A : Matrix κ ι R) (x) :
    action ρ (B * A) x = action ρ B (action ρ A x) := by rw [action_mul]; rfl

theorem action_smul (r : R) (A : Matrix κ ι R) :
    action ρ (r • A) = ((ρ r).arr κ).comp (action ρ A) := by
  ext x
  apply pi_ext
  intro i
  simp [proj_action, smul_eq_mul]

theorem action_diagonal_const [DecidableEq ι] (r : R) :
    action ρ (Matrix.diagonal fun _ : ι => r) = (ρ r).arr ι := by
  unfold action
  rw [Matrix.diagonal_map, block_diagonal_const]
  exact map_zero _

/-- Ring action of square matrices. -/
def actionEnd (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι R →+* Map (X.arr ι) (X.arr ι) where
  toFun := action ρ
  map_zero' := action_zero ρ
  map_add' := action_add ρ
  map_one' := action_one ρ
  map_mul' := action_mul ρ

@[simp] theorem actionEnd_apply [DecidableEq ι] (A : Matrix ι ι R) :
    actionEnd ρ ι A = action ρ A := rfl

@[simp] theorem action_inv_apply [DecidableEq ι] (B : (Matrix ι ι R)ˣ) (x) :
    action ρ (↑B⁻¹ : Matrix ι ι R) (action ρ ↑B x) = x := by
  rw [← action_mul_apply]
  simp

@[simp] theorem action_apply_inv [DecidableEq ι] (B : (Matrix ι ι R)ˣ) (x) :
    action ρ ↑B (action ρ (↑B⁻¹ : Matrix ι ι R) x) = x := by
  rw [← action_mul_apply]
  simp

theorem bijective_action [DecidableEq ι] (B : (Matrix ι ι R)ˣ) :
    Bijective (action ρ (B : Matrix ι ι R)) :=
  ⟨(show LeftInverse _ _ from action_inv_apply ρ B).injective,
    fun x => ⟨_, action_apply_inv ρ B x⟩⟩

theorem action_map {S : Type*} [Semiring S] (φ : S →+* R) (A : Matrix κ ι S) :
    action ρ (A.map φ) = action (ρ.comp φ) A := rfl

theorem Map.arr_block {W : Space C T}
    (A : Matrix κ ι (Map X Y)) (B : Matrix κ ι (Map Z W))
    (f : Map X Z) (g : Map Y W) (h : ∀ i j x, g (A i j x) = B i j (f x)) (x) :
    g.arr κ (block A x) = block B (f.arr ι x) := by
  apply pi_ext
  intro i
  simp [proj_block, h]

theorem Map.arr_action (σ : R →+* Map Y Y) (f : Map X Y)
    (h : ∀ r x, f (ρ r x) = σ r (f x)) (A : Matrix κ ι R) (x) :
    f.arr κ (action ρ A x) = action σ A (f.arr ι x) :=
  Map.arr_block (A.map ρ) (A.map σ) f f (fun _ _ => h _) x

theorem reindex_block {ι' κ' : Type*} [Fintype ι'] (e : ι ≃ ι') (e' : κ ≃ κ')
    (A : Matrix κ ι (Map X Y)) (x) :
    Y.reindex e' (block A x) = block (A.submatrix e'.symm e.symm) (X.reindex e x) := by
  apply pi_ext
  intro i
  simp only [proj_reindex, proj_block, Matrix.submatrix_apply]
  exact (Equiv.sum_comp e.symm fun j => A (e'.symm i) j (proj j x)).symm

theorem reindex_action {ι' κ' : Type*} [Fintype ι'] (e : ι ≃ ι') (e' : κ ≃ κ')
    (A : Matrix κ ι R) (x) :
    X.reindex e' (action ρ A x) =
      action ρ (A.submatrix e'.symm e.symm) (X.reindex e x) :=
  reindex_block e e' (A.map ρ) x

theorem slotPi_block (A : Matrix κ ι (Map X Y)) (ps) (x) :
    slotPi _ ps ((block A).slot ps x) =
      block (A.map fun f => f.slot ps) (slotPi _ ps x) := by
  obtain ⟨x, rfl⟩ := (X.arr ι).surjective_π ps x
  rw [Map.slot_π, slotPi_π, slotPi_π]
  exact Map.arr_block A _ (X.π ps) (Y.π ps) (fun i j z => ((A i j).slot_π ps z).symm) x

theorem slotPi_action (A : Matrix κ ι R) (ps) (x) :
    slotPi _ ps ((action ρ A).slot ps x) =
      action ((X.slotEnd ps).comp ρ) A (slotPi _ ps x) :=
  slotPi_block (A.map ρ) ps x

end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
