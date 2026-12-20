module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix helpers for twists

Includes `Matrix.IsEquiv`, rectangular invertibility.
-/

@[expose] public section
noncomputable section
open Function

namespace Matrix

variable {m n o p : Type*} {R S T : Type*}
variable [CommRing R] [CommRing S] [CommRing T]

section
variable (f : R →+* S)

lemma rmap_one [DecidableEq m] : (1 : Matrix m m R).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)

lemma rmap_zero : (0 : Matrix m n R).map f = 0 :=
  Matrix.map_zero _ (map_zero f)

lemma rmap_add (A B : Matrix m n R) : (A+B).map f = A.map f + B.map f :=
  Matrix.map_add _ (map_add f) A B

lemma rmap_sub (A B : Matrix m n R) : (A-B).map f = A.map f - B.map f :=
  Matrix.map_sub _ (map_sub f) A B

lemma rmap_neg (A : Matrix m n R) : (-A).map f = -A.map f :=
  Matrix.map_neg _ (map_neg f) A

lemma rmap_sum (s : Finset p) (A : p → Matrix m n R) :
    (∑ i ∈ s, A i).map f = ∑ i ∈ s, (A i).map f := by
  ext; simp only [map_apply, sum_apply, map_sum]

lemma rmap_smul (c : R) (A : Matrix m n R) : (c • A).map f = f c • A.map f :=
  Matrix.ext fun _ _ ↦ map_mul f c _

lemma rmap_det [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    (A.map f).det = f A.det :=
  (f.map_det A).symm

lemma rmap_comp (g : S →+* T) (A : Matrix m n R) :
    A.map (g.comp f) = (A.map f).map g := rfl

lemma rmap_id (A : Matrix m n R) : A.map (RingHom.id _) = A := rfl

lemma rmap_mulVec [Fintype n] (A : Matrix m n R) (v : n → R) :
    f ∘ (A *ᵥ v) = (A.map f) *ᵥ (f ∘ v) :=
  funext (f.map_mulVec A v)

lemma vmap_zero : f ∘ (0 : n → R) = 0 :=
  funext fun _ ↦ map_zero f

lemma vmap_add (x y : n → R) : f ∘ (x+y) = f ∘ x + f ∘ y :=
  funext fun _ ↦ map_add f _ _

lemma vmap_neg (x : n → R) : f ∘ (-x) = -(f ∘ x) :=
  funext fun _ ↦ map_neg f _

lemma vmap_sub (x y : n → R) : f ∘ (x-y) = f ∘ x - f ∘ y :=
  funext fun _ ↦ map_sub f _ _

lemma vmap_sum (s : Finset p) (x : p → n → R) :
    f ∘ (∑ i ∈ s, x i) = ∑ i ∈ s, f ∘ x i := by
  ext; simp only [Function.comp_apply, Finset.sum_apply, map_sum]

lemma vmap_smul (c : R) (x : n → R) : f ∘ (c • x) = f c • (f ∘ x) :=
  funext fun _ ↦ map_mul f c _

lemma vmap_comp (g : S →+* T) (x : n → R) : (g.comp f) ∘ x = g ∘ (f ∘ x) := rfl

lemma vmap_id (x : n → R) : (RingHom.id R) ∘ x = x := rfl

end

section
variable {α β γ δ : Type*}
variable {f : α → β} {g : β → δ} {f' : α → γ} {g' : γ → δ}

lemma rmap_sq (h : ∀ a, g (f a) = g' (f' a)) (A : Matrix m n α) :
    (A.map f).map g = (A.map f').map g' :=
  Matrix.ext fun _ _ ↦ h _

lemma vmap_sq (h : ∀ a, g (f a) = g' (f' a)) (x : n → α) :
    g ∘ (f ∘ x) = g' ∘ (f' ∘ x) :=
  funext fun _ ↦ h _

end

variable [Fintype n]

/-- Rectangular invertibility. -/
def IsEquiv (A : Matrix m n R) := Bijective A.mulVec

lemma isEquiv_square [DecidableEq n] {A : Matrix n n R} : A.IsEquiv ↔ IsUnit A :=
  ⟨fun h ↦ mulVec_surjective_iff_isUnit.mp h.2,
    fun h ↦ ⟨mulVec_injective_of_isUnit h, mulVec_surjective_iff_isUnit.mpr h⟩⟩

lemma _root_.IsUnit.mat_isEquiv [DecidableEq n] {A : Matrix n n R} (h : IsUnit A) :
    A.IsEquiv := isEquiv_square.mpr h

lemma IsEquiv.isUnit [DecidableEq n] {A : Matrix n n R} (h : A.IsEquiv) :
    IsUnit A := isEquiv_square.mp h

lemma IsEquiv.det [DecidableEq n] {A : Matrix n n R} (h : A.IsEquiv) :
    IsUnit A.det := (A.isUnit_iff_isUnit_det).mp h.isUnit

@[simp] lemma isEquiv_one [DecidableEq n] : (1 : Matrix n n R).IsEquiv :=
  isUnit_one.mat_isEquiv

lemma mul_left_cancel_of_injective {A : Matrix m n R} (h : Injective A.mulVec)
    {B C : Matrix n o R} (e : A * B = A * C) : B = C :=
  Matrix.ext fun i j ↦ congrFun
    (h (a₁ := fun i ↦ B i j) (a₂ := fun i ↦ C i j)
      (funext fun k ↦ congrArg (fun M : Matrix m o R ↦ M k j) e)) i

lemma mul_right_cancel_of_surjective [Fintype m] {A : Matrix m n R}
    (h : Surjective A.mulVec) {B C : Matrix o m R} (e : B * A = C * A) : B = C :=
  ext_iff_mulVec.mpr fun v ↦ by
    obtain ⟨v,rfl⟩ := h v; rw [mulVec_mulVec, mulVec_mulVec, e]

lemma mulVec_surj_iff [Fintype m] [DecidableEq m] {A : Matrix m n R} :
    Surjective A.mulVec ↔ ∃ B : Matrix n m R, A * B = 1 := by
  constructor
  · intro h
    choose b hb using fun j ↦ h (fun i ↦ (1 : Matrix m m R) i j)
    exact ⟨.of fun i j ↦ b j i, Matrix.ext fun i j ↦ congrFun (hb j) i⟩
  · rintro ⟨B,e⟩ v
    exact ⟨B *ᵥ v, by rw [mulVec_mulVec,e,one_mulVec]⟩

lemma mulVec_inj_of_leftInv [Fintype m] [DecidableEq n] {A : Matrix m n R} {B : Matrix n m R}
    (e : B * A = (1 : Matrix n n R)) : Injective A.mulVec :=
  (show LeftInverse B.mulVec A.mulVec from fun _ ↦ by
    rw [mulVec_mulVec,e,one_mulVec]).injective

lemma mulVec_surj_map [Fintype m] {A : Matrix m n R}
    (h : Surjective A.mulVec) (f : R →+* S) : Surjective (A.map f).mulVec := by
  classical
  obtain ⟨B,e⟩ := mulVec_surj_iff.mp h
  exact mulVec_surj_iff.mpr ⟨B.map f, by rw [← Matrix.map_mul,e,rmap_one]⟩

namespace IsEquiv
variable {A : Matrix m n R}

lemma bijective (h : A.IsEquiv) : Bijective A.mulVec := h

lemma injective (h : A.IsEquiv) : Injective A.mulVec := h.1

lemma surjective (h : A.IsEquiv) : Surjective A.mulVec := h.2

def linearEquiv (h : A.IsEquiv) : (n → R) ≃ₗ[R] (m → R) :=
  LinearEquiv.ofBijective A.mulVecLin h

lemma mul [Fintype o] {B : Matrix n o R} (h : A.IsEquiv) (k : B.IsEquiv) :
    (A * B).IsEquiv := by
  unfold IsEquiv
  rw [show (A * B).mulVec = A.mulVec ∘ B.mulVec from funext fun _ ↦ (mulVec_mulVec ..).symm]
  exact h.bijective.comp k.bijective

lemma mul_left_cancel (h : A.IsEquiv) {B C : Matrix n o R} (e : A * B = A * C) : B = C :=
  mul_left_cancel_of_injective h.1 e

variable [Fintype m]

lemma mul_right_cancel (h : A.IsEquiv) {B C : Matrix o m R} (e : B * A = C * A) : B = C :=
  mul_right_cancel_of_surjective h.2 e

section
variable [DecidableEq m] [DecidableEq n]

lemma exists_inv (h : A.IsEquiv) :
    ∃ B : Matrix n m R, B * A = 1 ∧ A * B = 1 :=
  let ⟨B,e⟩ := mulVec_surj_iff.mp h.2
  ⟨B,h.mul_left_cancel (by rw [← Matrix.mul_assoc,e,Matrix.one_mul,Matrix.mul_one]),e⟩

lemma of_inverse (B : Matrix n m R) (e : B * A = 1) (d : A * B = 1) : A.IsEquiv :=
  ⟨mulVec_inj_of_leftInv e, mulVec_surj_iff.mpr ⟨B,d⟩⟩

end

lemma map (h : A.IsEquiv) (f : R →+* S) : (A.map f).IsEquiv := by
  classical
  obtain ⟨B,e,d⟩ := h.exists_inv
  exact of_inverse (B.map f) (by rw [← Matrix.map_mul,e,rmap_one]) (by rw [← Matrix.map_mul,d,rmap_one])

lemma transpose (h : A.IsEquiv) : Aᵀ.IsEquiv := by
  classical
  obtain ⟨B,e,d⟩ := h.exists_inv
  exact of_inverse Bᵀ (by rw [← transpose_mul,d,transpose_one]) (by rw [← transpose_mul,e,transpose_one])

lemma submatrix [Fintype o] [Fintype p] (h : A.IsEquiv) (e : o ≃ m) (f : p ≃ n) :
    (A.submatrix e f).IsEquiv := by
  classical
  obtain ⟨B,a,b⟩ := h.exists_inv
  exact of_inverse (B.submatrix f e)
    (by rw [submatrix_mul_equiv,a,submatrix_one _ f.injective])
    (by rw [submatrix_mul_equiv,b,submatrix_one _ e.injective])

lemma card_eq [StrongRankCondition R] (h : A.IsEquiv) : Fintype.card n = Fintype.card m := by
  rw [← Module.finrank_pi R, ← Module.finrank_pi R]
  exact h.linearEquiv.finrank_eq

end IsEquiv

lemma IsEquiv.smul {A : Matrix m n R} (h : A.IsEquiv) {c : R} (hc : IsUnit c) :
    (c • A).IsEquiv := by
  unfold IsEquiv
  rw [show (c • A).mulVec = (c • ·) ∘ A.mulVec from funext fun _ ↦ smul_mulVec ..]
  exact hc.smul_bijective.comp h.bijective

namespace IsEquiv
variable [DecidableEq n] {A : Matrix n n R}

lemma inv_mul (h : A.IsEquiv) : A⁻¹ * A = 1 := A.nonsing_inv_mul h.det

lemma mul_inv (h : A.IsEquiv) : A * A⁻¹ = 1 := A.mul_nonsing_inv h.det

lemma inv (h : A.IsEquiv) : A⁻¹.IsEquiv := of_inverse A h.mul_inv h.inv_mul

lemma inv_inv (h : A.IsEquiv) : A⁻¹⁻¹ = A := A.nonsing_inv_nonsing_inv h.det

lemma map_inv (h : A.IsEquiv) (f : R →+* S) : A⁻¹.map f = (A.map f)⁻¹ :=
  (inv_eq_left_inv (by rw [← Matrix.map_mul,h.inv_mul,rmap_one])).symm

end IsEquiv

end Matrix
