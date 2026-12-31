module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
public import Mathlib.Data.Matrix.Basic

/-!
# Coefficient matrices of slot operators

We keep all operators in matrix form (over a single fabric), instead of making
a new fabric to handle each coefficient system. All cohomology operations
are functorial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G H I : Fabric R D} {K L M : Set D} {a b c d e r s t : D}
variable {ι κ ρ σ : Type}

/-- Restriction to a slot. -/
def mrestrict (f : Matrix ι κ (Op F G K r)) (h : G.Covers K L) :
    Matrix ι κ (Op F G L r) :=
  Matrix.of fun i j => (f i j).restrict h

/-- Restriction to more cuts. -/
abbrev mcut (f : Matrix ι κ (Op F G K r)) (h : K ⊆ L) :
    Matrix ι κ (Op F G L r) :=
  mrestrict f (G.covers_subset h)

def mpay (f : Matrix ι κ (Op F G K r)) (h : r ≤ s) :
    Matrix ι κ (Op F G K s) :=
  Matrix.of fun i j => (f i j).pay h

variable (f : Matrix ι κ (Op F G K r))

@[simp] theorem mrestrict_apply (h : G.Covers K L) (i j) :
    mrestrict f h i j = (f i j).restrict h := rfl

theorem mcut_apply (h : K ⊆ L) (i j) :
    mcut f h i j = (f i j).cut h := rfl

@[simp] theorem mpay_apply (h : r ≤ s) (i j) :
    mpay f h i j = (f i j).pay h := rfl

@[simp] theorem mpay_refl :
    mpay f le_rfl = f := rfl

@[simp] theorem mpay_mpay (h : r ≤ s) (k : s ≤ t) :
    mpay (mpay f h) k = mpay f (h.trans k) := rfl

@[simp] theorem mrestrict_refl (h : G.Covers K K) :
    mrestrict f h = f :=
  Matrix.ext fun _ _ => restrict_refl ..

@[simp] theorem mrestrict_mrestrict (h : G.Covers K L) (k : G.Covers L M) :
    mrestrict (mrestrict f h) k = mrestrict f (h.trans k) :=
  Matrix.ext fun _ _ => restrict_restrict ..

theorem mrestrict_mpay (p : r ≤ s) (h : G.Covers K L) :
    mrestrict (mpay f p) h = mpay (mrestrict f h) p :=
  Matrix.ext fun _ _ => restrict_pay _ p h

/-- Repeat a scalar operator on the diagonal. -/
def diagMatrix (ι : Type) [DecidableEq ι] (f : Op F G K r) :
    Matrix ι ι (Op F G K r) :=
  Matrix.of fun i j => if i = j then f else 0

@[simp] theorem diagMatrix_apply [DecidableEq ι] (f : Op F G K r) (i j : ι) :
    diagMatrix ι f i j = if i = j then f else 0 := rfl

theorem mpay_diagMatrix (ι : Type) [DecidableEq ι] (f : Op F G K r) (p : r ≤ s) :
    mpay (diagMatrix ι f) p = diagMatrix ι (f.pay p) := by
  ext i j : 2
  by_cases h : i = j <;> simp [h]

theorem mrestrict_diagMatrix (ι : Type) [DecidableEq ι] (f : Op F G K r) (h : G.Covers K L) :
    mrestrict (diagMatrix ι f) h = diagMatrix ι (f.restrict h) := by
  ext i j : 2
  by_cases hij : i = j <;> simp [hij]

/-- Matrix identity. -/
def mid (F : Fabric R D) (K : Set D) (ι : Type) [DecidableEq ι] :
    Matrix ι ι (Op F F K 0) :=
  diagMatrix ι (Op.id F K)

theorem mid_apply [DecidableEq ι] (i j : ι) :
    mid F K ι i j = if i = j then Op.id F K else 0 := rfl

@[simp] theorem mrestrict_mid [DecidableEq ι] (h : F.Covers K L) :
    mrestrict (mid F K ι) h = mid F L ι := by
  simp [mid, mrestrict_diagMatrix]

/-- Operator matrix product; right acts first, fees add first to last. -/
def mcomp [Fintype ι] (g : Matrix ρ ι (Op G H K s))
    (f : Matrix ι κ (Op F G K r)) : Matrix ρ κ (Op F H K (r+s)) :=
  Matrix.of fun i k => ∑ j, (g i j).comp (f j k)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G H I : Fabric R D} {K L M : Set D} {a b c d e r s t : D}
variable {ι κ ρ σ : Type}

theorem mcomp_apply [Fintype ι] (g : Matrix ρ ι (Op G H K s))
    (f : Matrix ι κ (Op F G K r)) (i k) :
    mcomp g f i k = ∑ j, (g i j).comp (f j k) := rfl

/-- Operator matrix product with explicit target fee. -/
abbrev mcompPay [Fintype ι] (g : Matrix ρ ι (Op G H K s))
    (f : Matrix ι κ (Op F G K r)) (p : r+s ≤ t) : Matrix ρ κ (Op F H K t) :=
  mpay (mcomp g f) p

theorem mcomp_assoc [Fintype ι] [Fintype ρ]
    (h : Matrix σ ρ (Op H I K t)) (g : Matrix ρ ι (Op G H K s))
    (f : Matrix ι κ (Op F G K r)) :
    mcomp (mcomp h g) f = mpay (mcomp h (mcomp g f)) (add_assoc ..).le := by
  ext i j : 2
  simp only [mcomp_apply, sum_comp, mpay_apply, comp_sum, pay_sum, comp_assoc]
  rw [Finset.sum_comm]

theorem mcomp_mpay [Fintype ι] (g : Matrix ρ ι (Op G H K t))
    (f : Matrix ι κ (Op F G K r)) (p : r ≤ s) :
    mcomp g (mpay f p) = mpay (mcomp g f) (add_le_add_left p _) := by
  ext i j : 2
  simp [mcomp_apply, comp_pay]

theorem mpay_mcomp [Fintype ι] (g : Matrix ρ ι (Op G H K s))
    (f : Matrix ι κ (Op F G K r)) (p : s ≤ t) :
    mcomp (mpay g p) f = mpay (mcomp g f) (add_le_add_right p _) := by
  ext i j : 2
  simp [mcomp_apply, pay_comp]

theorem mrestrict_mcomp [Fintype ι] (g : Matrix ρ ι (Op G H K s))
    (f : Matrix ι κ (Op F G K r)) (h : H.Covers K L) (k : G.Covers K L) :
    mrestrict (mcomp g f) h = mcomp (mrestrict g h) (mrestrict f k) := by
  ext i j : 2
  simp only [mrestrict_apply, mcomp_apply, restrict_sum, restrict_comp _ _ h k]

theorem mcut_mcomp [Fintype ι] (g : Matrix ρ ι (Op G H K s))
    (f : Matrix ι κ (Op F G K r)) (h : K ⊆ L) :
    mcut (mcomp g f) h = mcomp (mcut g h) (mcut f h) :=
  mrestrict_mcomp ..

theorem diagMatrix_mcomp_apply [Fintype ι] [DecidableEq ι]
    (g : Op G H K s) (f : Matrix ι κ (Op F G K r)) (i j) :
    mcomp (diagMatrix ι g) f i j = g.comp (f i j) := by
  rw [mcomp_apply, Finset.sum_eq_single i]
  · simp
  · intro _ _ h
    simp [Ne.symm h]
  · simp

theorem mcomp_diagMatrix_apply [Fintype ι] [DecidableEq ι]
    (g : Matrix κ ι (Op G H K s)) (f : Op F G K r) (i j) :
    mcomp g (diagMatrix ι f) i j = (g i j).comp f := by
  rw [mcomp_apply, Finset.sum_eq_single j]
  · simp
  · intro _ _ h
    simp [h]
  · simp

theorem mcomp_diagMatrix [Fintype ι] [DecidableEq ι]
    (g : Op G H K s) (f : Op F G K r) :
    mcomp (diagMatrix ι g) (diagMatrix ι f) = diagMatrix ι (g.comp f) := by
  ext i j : 2
  rw [diagMatrix_mcomp_apply]
  by_cases h : i = j <;> simp [h]

theorem mid_mcomp [Fintype ι] [DecidableEq ι] (f : Matrix ι κ (Op F G K r)) :
    mcomp (mid G K ι) f = mpay f (add_zero _).symm.le := by
  ext i j : 2
  simp only [mid, diagMatrix_mcomp_apply, id_comp, mpay_apply]

theorem mcomp_mid [Fintype κ] [DecidableEq κ] (f : Matrix ι κ (Op F G K r)) :
    mcomp f (mid F K κ) = mpay f (zero_add _).symm.le := by
  ext i j : 2
  simp only [mid, mcomp_diagMatrix_apply, comp_id, mpay_apply]

/-- Tensor with the identity on the right. -/
def mr (σ : Type) [DecidableEq σ] (f : Matrix ι κ (Op F G K r)) :
    Matrix (ι × σ) (κ × σ) (Op F G K r) :=
  Matrix.of fun (i, a) (j, b) => if a = b then f i j else 0

/-- Tensor with the identity on the left. -/
def ml (σ : Type) [DecidableEq σ] (f : Matrix ι κ (Op F G K r)) :
    Matrix (σ × ι) (σ × κ) (Op F G K r) :=
  Matrix.of fun (a, i) (b, j) => if a = b then f i j else 0

section

variable [DecidableEq σ]

@[simp] theorem mr_apply (f : Matrix ι κ (Op F G K r)) (i : ι × σ) (j) :
    mr σ f i j = if i.2 = j.2 then f i.1 j.1 else 0 := rfl

theorem mpay_mr (f : Matrix ι κ (Op F G K r)) (p : r ≤ s) :
    mpay (mr σ f) p = mr σ (mpay f p) := by
  ext i j : 2
  by_cases h : i.2 = j.2 <;> simp [h]

theorem mrestrict_mr (f : Matrix ι κ (Op F G K r)) (k : G.Covers K L) :
    mrestrict (mr σ f) k = mr σ (mrestrict f k) := by
  ext i j : 2
  by_cases h : i.2 = j.2 <;> simp [h]

theorem mr_diagMatrix [DecidableEq ι] (f : Op F G K r) :
    mr σ (diagMatrix ι f) = diagMatrix (ι × σ) f := by
  ext i j : 2
  by_cases h : i.2 = j.2 <;> simp [Prod.ext_iff, h]

@[simp] theorem mr_mid [DecidableEq ι] :
    mr σ (mid F K ι) = mid F K (ι × σ) :=
  mr_diagMatrix ..

theorem mcomp_mr [Fintype ι] [Fintype σ] (g : Matrix ρ ι (Op G H K s))
    (f : Matrix ι κ (Op F G K r)) :
    mcomp (mr σ g) (mr σ f) = mr σ (mcomp g f) := by
  ext i j : 2
  rw [mcomp_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single j.2]
  · by_cases h : i.2 = j.2 <;> simp [h, mcomp_apply]
  · intro _ _ h
    simp [h]
  · simp

end

section

variable [DecidableEq σ]

@[simp] theorem ml_apply (f : Matrix ι κ (Op F G K r)) (i : σ × ι) (j) :
    ml σ f i j = if i.1 = j.1 then f i.2 j.2 else 0 := rfl

theorem mpay_ml (f : Matrix ι κ (Op F G K r)) (p : r ≤ s) :
    mpay (ml σ f) p = ml σ (mpay f p) := by
  ext i j : 2
  by_cases h : i.1 = j.1 <;> simp [h]

theorem mrestrict_ml (f : Matrix ι κ (Op F G K r)) (k : G.Covers K L) :
    mrestrict (ml σ f) k = ml σ (mrestrict f k) := by
  ext i j : 2
  by_cases h : i.1 = j.1 <;> simp [h]

theorem ml_diagMatrix [DecidableEq ι] (f : Op F G K r) :
    ml σ (diagMatrix ι f) = diagMatrix (σ × ι) f := by
  ext i j : 2
  by_cases h : i.1 = j.1 <;> simp [Prod.ext_iff, h]

@[simp] theorem ml_mid [DecidableEq ι] :
    ml σ (mid F K ι) = mid F K (σ × ι) :=
  ml_diagMatrix ..

theorem mcomp_ml [Fintype ι] [Fintype σ] (g : Matrix ρ ι (Op G H K s))
    (f : Matrix ι κ (Op F G K r)) :
    mcomp (ml σ g) (ml σ f) = ml σ (mcomp g f) := by
  ext i j : 2
  rw [mcomp_apply, Fintype.sum_prod_type, Finset.sum_eq_single j.1]
  · by_cases h : i.1 = j.1 <;> simp [h, mcomp_apply]
  · intro _ _ h
    simp [h]
  · simp

end

private theorem sum_H {X Y : DC R} (f : κ → (X ⟶d Y)) (s : Finset κ) (i : ℤ) :
    (∑ j ∈ s, f j).H i = ∑ j ∈ s, (f j).H i := by
  let g : (X ⟶d Y) →+ (X.H i →ₗ[R] Y.H i) :=
    ⟨⟨fun h => h.H i, Hom.zero_H i⟩, fun _ _ => Hom.add_H ..⟩
  exact map_sum g f s

/-- Apply a matrix of operators to a column in slot cohomology. -/
def mh [Fintype κ] (f : Matrix ι κ (Op F G K r)) (i : ℤ) (h : d+r ≤ e) :
    (κ → (F.slot K d).H i) →ₗ[R] (ι → (G.slot K e).H i) where
  toFun x j := ∑ k, ((f j k).map h).H i (x k)
  map_add' _ _ := funext fun _ => by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

theorem mh_apply [Fintype κ] (f : Matrix ι κ (Op F G K r)) (i : ℤ) (h : d+r ≤ e) (x) (j) :
    mh f i h x j = ∑ k, ((f j k).map h).H i (x k) := rfl

@[simp] theorem mh_mpay [Fintype κ] (f : Matrix ι κ (Op F G K r))
    (p : r ≤ s) (i : ℤ) (h : d+s ≤ e) :
    mh (mpay f p) i h = mh f i ((add_le_add_right p _).trans h) := rfl

theorem mh_diagMatrix [Fintype ι] [DecidableEq ι] (f : Op F G K r)
    (i : ℤ) (h : d+r ≤ e) (x) (j : ι) :
    mh (diagMatrix ι f) i h x j = (f.map h).H i (x j) := by
  rw [mh_apply, Finset.sum_eq_single j]
  · simp
  · intro _ _ ne
    simp [Ne.symm ne]
  · simp

theorem mh_mid [Fintype ι] [DecidableEq ι] (i : ℤ) (h : d+0 ≤ e) (x) (j : ι) :
    mh (mid F K ι) i h x j = (F.up K ((add_zero _).symm.le.trans h)).H i (x j) :=
  mh_diagMatrix ..

theorem mh_mcomp [Fintype ι] [Fintype κ] (g : Matrix ρ ι (Op G H K s))
    (f : Matrix ι κ (Op F G K r)) (i : ℤ) (h : a+r ≤ b) (k : b+s ≤ c) :
    mh (mcomp g f) i ((add_assoc ..).symm.le.trans ((add_le_add_left h _).trans k)) =
      (mh g i k).comp (mh f i h) := by
  refine LinearMap.ext fun x => funext fun j => ?_
  simp only [LinearMap.comp_apply, mh_apply, mcomp_apply, sum_map, sum_H,
    comp_map _ _ h k, Hom.comp_H, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm]

theorem mh_mr [Fintype κ] [Fintype σ] [DecidableEq σ] (f : Matrix ι κ (Op F G K r))
    (i : ℤ) (h : d+r ≤ e) (x) (j : ι) (k : σ) :
    mh (mr σ f) i h x (j, k) = mh f i h (fun l => x (l, k)) j := by
  rw [mh_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single k]
  · simp [mh_apply]
  · intro _ _ ne
    simp [Ne.symm ne]
  · simp

theorem mh_ml [Fintype κ] [Fintype σ] [DecidableEq σ] (f : Matrix ι κ (Op F G K r))
    (i : ℤ) (h : d+r ≤ e) (x) (j : ι) (k : σ) :
    mh (ml σ f) i h x (k, j) = mh f i h (fun l => x (k, l)) j := by
  rw [mh_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [mh_apply]
  · intro _ _ ne
    simp [Ne.symm ne]
  · simp

variable [Fintype κ] (f : Matrix ι κ (Op F G K r)) (i : ℤ)

theorem mh_pre (h : a ≤ d) (k : d+r ≤ e) (x : κ → (F.slot K a).H i) :
    mh f i k (fun j => (F.up K h).H i (x j)) =
      mh f i ((add_le_add_left h _).trans k) x := by
  funext j
  simp only [mh_apply, ← LinearMap.comp_apply, ← Hom.comp_H, pre]

theorem mh_post (h : d+r ≤ e) (k : e ≤ b) (x) :
    (fun j => (G.up K k).H i (mh f i h x j)) =
      mh f i (h.trans k) x := by
  funext j
  simp only [mh_apply, map_sum, ← LinearMap.comp_apply, ← Hom.comp_H, post]

theorem mh_mrestrict (h : G.Covers K L) (k : F.Covers K L)
    (p : d+r ≤ e) (x : κ → (F.slot K d).H i) :
    mh (mrestrict f h) i p (fun j => (k.map _).H i (x j)) =
      (fun j => (h.map _).H i (mh f i p x j)) := by
  funext j
  simp only [mh_apply, map_sum, mrestrict_apply, ← LinearMap.comp_apply, ← Hom.comp_H,
    restrict_map]

theorem mh_mcut (h : K ⊆ L) (p : d+r ≤ e) (x : κ → (F.slot K d).H i) :
    mh (mcut f h) i p (fun j => (F.res h _).H i (x j)) =
      (fun j => (G.res h _).H i (mh f i p x j)) :=
  mh_mrestrict f i _ (F.covers_subset h) p x

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
