module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane
public import OAI.NumberTheory.Langlands.Satake.Cell
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Satake index cells as complementary planes by orthogonal complement
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane

open Matrix Module

variable {n r : ℕ} {F : Type} [Field F]

def dot : LinearMap.BilinForm F (Fin n → F) := dotProductBilin F F

private lemma separates (x : Fin n → F) (h : ∀ y, y ⬝ᵥ x = 0) : x = 0 := by
  funext i
  simpa using h (Pi.single i 1)

private lemma nd : (dot (n := n) (F := F)).Nondegenerate :=
  ⟨fun x h => separates x (fun y => (dotProduct_comm ..).trans (h y)), separates⟩

def perp (W : Submodule F (Fin n → F)) := dot.orthogonal W

lemma twice (W : Submodule F (Fin n → F)) : perp (perp W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal nd
    (fun x y h => (dotProduct_comm y x).trans h) W

lemma dim (W : Submodule F (Fin n → F)) :
    finrank F (perp W) = n - finrank F W := by
  rw [perp, LinearMap.BilinForm.finrank_orthogonal nd]
  simp

lemma dims (W : Submodule F (Fin n → F)) :
    finrank F ((Fin n → F) ⧸ W) + finrank F W = n := by
  rw [Submodule.finrank_quotient_add_finrank]; simp

lemma grade (W : Submodule F (Fin n → F)) (hr : finrank F W + r = n) :
    HasRank F ((Fin n → F) ⧸ perp W) (n-r) := by
  have h := dims (perp W)
  rw [dim] at h
  have e : finrank F ((Fin n → F) ⧸ perp W) = n-r := by omega
  rw [← e]
  simpa only [Nat.card_fin] using HasRank.of_basis (finBasis F ((Fin n → F) ⧸ perp W))

lemma rk (hr : r ≤ n) (x : Plane n (n-r) F) :
    finrank F (perp x.kernel) + r = n := by
  have h := dims x.kernel
  rw [x.hasRank.finrank] at h
  rw [dim]
  omega

def turnCell {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] (hr : r ≤ n) :
    Satake.Cell n K r ≃ Plane n (n-r) (resField K) where
  toFun c := ⟨_,grade _ c.rk⟩
  invFun x := ⟨_,rk hr x⟩
  left_inv _ := Satake.Cell.ext (twice _)
  right_inv _ := QuotientPoint.ext (twice _)

lemma perp_image (W : Submodule F (Fin n → F)) (M : Matrix (Fin n) (Fin n) F)
    (h : Mᵀ = M) (hi : ∀ x, x ∈ W ↔ ∃ y, M *ᵥ y = x) (x) :
    x ∈ perp W ↔ M *ᵥ x = 0 := by
  have t (y) : dot (M *ᵥ y) x = y ⬝ᵥ M *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h]; rfl
  rw [perp, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro e
    exact separates _ (fun y => (t y).symm.trans (e _ ((hi _).mpr ⟨y,rfl⟩)))
  · intro e z hz
    obtain ⟨y,rfl⟩ := (hi z).mp hz
    rw [t,e,dotProduct_zero]

variable {R S : Type} [CommRing R] [CommRing S]

structure Balanced (x : Plane n r R) (B C : Matrix (Fin n) (Fin n) R) : Prop where
  kills (v) : v ∈ x.kernel → B *ᵥ v = 0
  lands (v) : C *ᵥ v ∈ x.kernel

lemma extend_mulVec (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) (v) :
    M.map f *ᵥ extend n f v = extend n f (M *ᵥ v) :=
  funext fun _ => (f.map_mulVec ..).symm

lemma Balanced.map {x : Plane n r R} {B C : Matrix (Fin n) (Fin n) R}
    (h : Balanced x B C) (f : R →+* S) :
    Balanced (base f x) (B.map f) (C.map f) := by
  constructor
  · suffices spanMap (extend n f) x.kernel ≤ LinearMap.ker (B.map f).mulVecLin from
      fun _ hv => this hv
    refine spanMap_le.mpr fun v hv => ?_
    change B.map f *ᵥ extend n f v = 0
    rw [extend_mulVec,h.kills v hv,map_zero]
  · intro v
    induction v using (isBC n f).inductionOn with
    | mem v =>
      rw [extend_mulVec]
      exact mem_spanMap (h.lands v)
    | add _ _ a b => rw [mulVec_add]; exact Submodule.add_mem _ a b
    | smul _ _ a => rw [mulVec_smul]; exact Submodule.smul_mem _ _ a

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane
