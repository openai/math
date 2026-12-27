module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.CategoryTheory.Linear.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v u

namespace BSD

/-! # Finite chains of composable morphisms -/

/-- Initial vertex of an `n`-chain; reducible version of `0`. -/
abbrev fstV {n : ℕ} : Fin (n+1) := ⟨0, Nat.succ_pos _⟩

/-- Final vertex of an `n`-chain; reducible version of `Fin.last n`. -/
abbrev lastV {n : ℕ} : Fin (n+1) := ⟨n, Nat.lt_succ_self _⟩

/-- Source vertex of an edge; reducible version of `Fin.castSucc`. -/
abbrev src {n : ℕ} (i : Fin n) : Fin (n+1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/-- Target vertex of an edge; reducible version of `Fin.succ`. -/
abbrev tgt {n : ℕ} (i : Fin n) : Fin (n+1) := ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩


section Index

variable {n : ℕ}

@[simp] theorem val_fstV : (fstV (n:=n)).val = 0 := rfl
@[simp] theorem val_lastV : (lastV (n:=n)).val = n := rfl
@[simp] theorem val_src (i : Fin n) : (src i).val = i.val := rfl
@[simp] theorem val_tgt (i : Fin n) : (tgt i).val = i.val + 1 := rfl

theorem fstV_eq : fstV (n:=n) = 0 := rfl
theorem lastV_eq : lastV (n:=n) = Fin.last n := rfl
theorem src_eq (i : Fin n) : src i = i.castSucc := rfl
theorem tgt_eq (i : Fin n) : tgt i = i.succ := rfl

@[to_additive]
theorem prod_tgt {M : Type*} [CommMonoid M] (f : Fin (n + 1) → M) :
    (∏ i, f i) = f fstV * ∏ i, f (tgt i) :=
  Fin.prod_univ_succ f

@[to_additive]
theorem prod_src {M : Type*} [CommMonoid M] (f : Fin (n + 1) → M) :
    (∏ i, f i) = (∏ i, f (src i)) * f lastV :=
  Fin.prod_univ_castSucc f

variable {X : Fin (n+1) → Sort*}

/-- Prepend a vertex; definitionally computes on `fstV` and `tgt i`. -/
abbrev consV (x : X fstV) (xs : ∀ i, X (tgt i)) (i : Fin (n+1)) : X i :=
  Nat.casesOn (motive := fun k => ∀ h, X ⟨k,h⟩) i.val
    (fun _ => x) (fun k h => xs ⟨k,Nat.lt_of_succ_lt_succ h⟩) i.isLt

@[elab_as_elim]
abbrev casesV {motive : Fin (n+1) → Sort*}
    (first : motive fstV) (next : ∀ i, motive (tgt i)) (i : Fin (n+1)) : motive i :=
  consV first next i

@[elab_as_elim]
def lastCasesV {motive : Fin (n+1) → Sort*}
    (last : motive lastV) (prev : ∀ i, motive (src i)) (i : Fin (n+1)) : motive i :=
  Fin.lastCases last prev i

@[simp] theorem consV_fstV (x : X fstV) (xs : ∀ i, X (tgt i)) :
    consV x xs fstV = x := rfl

@[simp] theorem consV_tgt (x : X fstV) (xs : ∀ i, X (tgt i)) (i : Fin n) :
    consV x xs (tgt i) = xs i := rfl

@[simp] theorem consV_lastV {Y : Fin (n+2) → Sort*} (x : Y fstV) (xs : ∀ i, Y (tgt i)) :
    consV x xs lastV = xs lastV := rfl

@[simp] theorem consV_eta (xs : ∀ i, X i) :
    consV (xs fstV) (fun i => xs (tgt i)) = xs := by
  funext i; cases i using casesV <;> rfl

end Index

variable {C : Type u} [Category.{v} C]

/-- Compose a chain, from `X fstV` to `X lastV`. -/
def chain : {n : ℕ} → {X : Fin (n + 1) → C} →
    (∀ i : Fin n, X (src i) ⟶ X (tgt i)) → (X fstV ⟶ X lastV)
  | 0, X, _ => 𝟙 (X fstV)
  | _+1, X, f => f fstV ≫ chain (X := fun i => X (tgt i)) (fun i => f (tgt i))

variable {n : ℕ}

@[simp]
theorem chain_nil {X : Fin (0 + 1) → C} (f : ∀ i : Fin 0, X (src i) ⟶ X (tgt i)) :
    chain f = 𝟙 (X fstV) := by
  rw [chain]

theorem chain_cons {X : Fin (n + 2) → C} (f : ∀ i : Fin (n + 1), X (src i) ⟶ X (tgt i)) :
    chain f = f fstV ≫ chain (X := fun i => X (tgt i)) (fun i => f (tgt i)) := by
  rw [chain]

theorem chain_snoc {X : Fin (n + 2) → C} (f : ∀ i : Fin (n + 1), X (src i) ⟶ X (tgt i)) :
    chain f = chain (X := fun i => X (src i)) (fun i => f (src i)) ≫ f lastV := by
  induction n with
  | zero =>
    rw [chain_cons, chain_nil, chain_nil, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [chain_cons, ih, chain_cons (X := fun i => X (src i)), Category.assoc]

variable {X Y : Fin (n+1) → C} (f : ∀ i : Fin n, X (src i) ⟶ X (tgt i))

theorem map_chain {D : Type*} [Category* D] (F : C ⥤ D) :
    F.map (chain f) = chain (X := fun i => F.obj (X i)) (fun i => F.map (f i)) := by
  induction n with
  | zero => rw [chain_nil, chain_nil, F.map_id]
  | succ n ih => rw [chain_cons, F.map_comp, ih, chain_cons (X := fun i => F.obj (X i))]

theorem chain_naturality (g : ∀ i : Fin n, Y (src i) ⟶ Y (tgt i))
    (t : ∀ i, X i ⟶ Y i)
    (h : ∀ i, f i ≫ t (tgt i) = t (src i) ≫ g i) :
    chain f ≫ t lastV = t fstV ≫ chain g := by
  induction n with
  | zero => rw [chain_nil, chain_nil, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [chain_cons f, chain_cons g, Category.assoc,
      ih (Y := fun i => Y (tgt i)) _ (fun i => g (tgt i)) (fun i => t (tgt i)) (fun i => h (tgt i)),
      ← Category.assoc, h, Category.assoc]

theorem chain_pow {Z : C} (g : End Z) (n : ℕ) :
    chain (X := fun _ => Z) (fun _ : Fin n => g) = g ^ n := by
  induction n with
  | zero => rw [chain_nil, pow_zero]; rfl
  | succ n ih => rw [chain_cons, pow_succ, End.mul_def, ih]

theorem chain_zero [Limits.HasZeroMorphisms C] (i : Fin n) (h : f i = 0) : chain f = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [chain_cons]
    cases i using casesV with
    | first => rw [h, Limits.zero_comp]
    | next i => rw [ih _ i h, Limits.comp_zero]

theorem chain_smul {R : Type*} [CommSemiring R] [Preadditive C] [Linear R C]
    (a : Fin n → R) :
    chain (X := X) (fun i => a i • f i) = (∏ i, a i) • chain f := by
  induction n with
  | zero => rw [chain_nil, chain_nil, Fin.prod_univ_zero, one_smul]
  | succ n ih =>
    rw [chain_cons f, prod_tgt, chain_cons, ih, Linear.smul_comp, Linear.comp_smul, mul_smul]

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
