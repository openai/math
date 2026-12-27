module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Linear algebra of Poincaré duality
-/

@[expose] public section


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function

variable {R : Type} [CommRing R]
variable {A B : DG} [Module R A] [Module R B]

/-- A scalar-valued pairing concentrates at total degree `n`. -/
def PairAt (n : ℤ) (p : A →ₗ[R] B →ₗ[R] R) : Prop :=
  ∀ ⦃i j : ℤ⦄ ⦃x y⦄, A.Deg i x → B.Deg j y → i + j ≠ n → p x y = 0

variable {n i j : ℤ} {p : A →ₗ[R] B →ₗ[R] R}

theorem PairAt.flip (h : PairAt n p) : PairAt n p.flip :=
  fun _ _ _ _ hy hx e => h hx hy (by rwa [add_comm])

theorem PairAt.part_left (h : PairAt (i+j) p) (x : A) {y : B} (hy : B.Deg j y) :
    p (A.part i x) y = p x y := by
  induction x using DG.induction with
  | add _ _ a b => simp [a,b]
  | deg k x hx =>
    by_cases e : i = k
    · rw [e,hx]
    · rw [hx.eq_zero e, map_zero, LinearMap.zero_apply]
      exact (h hx hy (by omega)).symm

theorem PairAt.part_right (h : PairAt (i+j) p) {x : A} (hx : A.Deg i x) (y : B) :
    p x (B.part j y) = p x y :=
  (show PairAt (j+i) p.flip from add_comm i j ▸ h.flip).part_left y hx

theorem PairAt.parts (h : PairAt n p) (e : i+j=n) (x : A) (y : B) :
    p (A.part i x) y = p x (B.part j y) := by
  subst n
  exact (h.part_right (DG.deg_part ..) y).symm.trans (h.part_left x (DG.deg_part ..))

theorem PairAt.deg_iff (h : PairAt n p) (hp : Injective p) (e : i+j=n) (x : A) :
    A.Deg i x ↔ ∀ y, p x (B.part j y) = p x y := by
  subst n
  exact ⟨h.part_right, fun t => hp (LinearMap.ext fun y => (h.parts rfl x y).trans (t y))⟩

section Slice
variable [A.Linear R] [B.Linear R]

/-- Pairing restricted to a pair of degrees. -/
def slicePair (p : A →ₗ[R] B →ₗ[R] R) (i j : ℤ) :
    A.slice i →ₗ[R] B.slice j →ₗ[R] R :=
  p.compl₁₂ (A.sliceSubmodule R i).subtype (B.sliceSubmodule R j).subtype

theorem slicePair_apply (x : A.slice i) (y : B.slice j) :
    slicePair p i j x y = p x y := rfl

theorem PairAt.slice_bijective (h : PairAt n p) (hp : Bijective p) (e : i+j=n) :
    Bijective (slicePair p i j) := by
  subst n
  constructor
  · intro x x' hxx
    apply Subtype.ext
    apply hp.injective
    ext y
    rw [← h.part_right x.2 y, ← h.part_right x'.2 y]
    exact DFunLike.congr_fun hxx (B.sliceProj j y)
  · intro f
    obtain ⟨x,hx⟩ := hp.surjective (f.comp (B.sliceProjLinear R j))
    refine ⟨A.sliceProj i x, ?_⟩
    ext y
    refine (h.part_left x y.2).trans ?_
    rw [hx]
    exact congrArg f (Subtype.ext y.2)

theorem PairAt.slice_perfect (h : PairAt n p) (hp : p.IsPerfPair) (e : i+j=n) :
    (slicePair p i j).IsPerfPair where
  bijective_left := h.slice_bijective (LinearMap.IsPerfPair.bijective_left _) e
  bijective_right := h.flip.slice_bijective (LinearMap.IsPerfPair.bijective_right _)
    (by rwa [add_comm])
end Slice

section Diagonal
/-!
## Recovering a pairing from a diagonal tensor

The tensor is viewed in a model `P` of `A ⊗ B`, via a pairing κ.
Our convention for the snake identity puts a parity on the output.
(Equivalently, an ordinary snake using the pairing with one input
precomposed by parity.)
-/

variable {P : Type} [AddCommGroup P] [Module R P]

/-- Diagonal exhibits coevaluation for a perfect pairing,
up to parity. -/
def IsDiagonal (p : A →ₗ[R] B →ₗ[R] R) (κ : A →ₗ[R] B →ₗ[R] P) (Δ : P) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → A) (y : I → B),
    ∑ i, κ (x i) (y i) = Δ ∧ ∀ b, ∑ i, p (x i) b • y i = B.odd b

namespace IsDiagonal

open scoped TensorProduct

variable {κ : A →ₗ[R] B →ₗ[R] P} {Δ : P}

private def roundTrip (p : A →ₗ[R] B →ₗ[R] R) (b : B) :
    (A ⊗[R] B) →ₗ[R] B :=
  TensorProduct.lift ((LinearMap.lsmul R B).comp (p.flip b))

theorem contract (h : IsDiagonal p κ Δ) (hk : Injective (TensorProduct.lift κ))
    {I : Type*} [Fintype I] (x : I → A) (y : I → B)
    (m : R) (e : ∑ i, κ (x i) (y i) = m • Δ) (b : B) :
    ∑ i, p (x i) b • y i = m • B.odd b := by
  obtain ⟨_, _, u, v, eu, huv⟩ := h
  have t : ∑ i, x i ⊗ₜ[R] y i = m • ∑ j, u j ⊗ₜ[R] v j :=
    hk (by simpa [eu])
  rw [← huv]
  have := congrArg (roundTrip p b) t
  rw [map_sum, map_smul, map_sum] at this
  simpa [roundTrip] using this

variable {A' B' : DG} [Module R A'] [Module R B']
variable {P' : Type} [AddCommGroup P'] [Module R P']
variable {κ' : A' →ₗ[R] B' →ₗ[R] P'} {p' : A' →ₗ[R] B' →ₗ[R] R} {Δ' : P'}

/-- If semilinear transport scales the diagonal tensor,
it scales the pairing by the same factor. -/
theorem scale [B.Linear R] (h : IsDiagonal p κ Δ) (hp : p.IsPerfPair)
    (h' : IsDiagonal p' κ' Δ') (hk : Injective (TensorProduct.lift κ'))
    (f : A.Hom A') (g : B.Hom B') (k : P →+ P')
    (σ : R ≃+* R) (m : R)
    (hf : f.Semilinear σ.toRingHom) (hg : g.Semilinear σ.toRingHom) (hi : Injective g)
    (hκ : ∀ x y, k (κ x y) = κ' (f x) (g y))
    (e : k Δ = m • Δ')
    (a : A) (b : B) :
    p' (f a) (g b) = m * σ (p a b) := by
  dsimp [DG.Hom.Semilinear] at hf hg
  obtain ⟨_, _, x, y, eq, snake⟩ := h
  have eq' : ∑ i, κ' (f (x i)) (g (y i)) = m • Δ' := by
    simpa only [← eq, map_sum, hκ] using e
  have t := h'.contract hk (fun i => f (x i)) (fun i => g (y i)) m eq' (g b)
  let l : A →ₗ[R] R :=
    { toFun := fun x => σ.symm (p' (f x) (g b))
      map_add' := by intros; simp
      map_smul' := by intros; simp [hf] }
  obtain ⟨c,hc⟩ := (LinearMap.IsPerfPair.bijective_right p).surjective l
  have hc' (x) : σ (p x c) = p' (f x) (g b) :=
    (congrArg σ <| DFunLike.congr_fun hc x).trans (σ.apply_symm_apply _)
  have hb : B.odd c = B.odd (σ.symm m • b) := by
    apply hi
    rw [← snake, map_sum, DG.odd_smul, hg, ← g.graded.odd]
    simpa only [hg, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply, hc'] using t
  replace hb := congrArg B.odd hb
  rw [DG.odd_odd, DG.odd_odd] at hb
  rw [← hc', hb, map_smul, smul_eq_mul, map_mul, σ.apply_symm_apply]

end IsDiagonal
end Diagonal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
