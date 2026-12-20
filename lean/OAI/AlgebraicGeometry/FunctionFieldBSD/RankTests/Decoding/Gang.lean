module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.MatrixTuples.Gate
public import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor
public import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Parallel powering and twisting of tests
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Decode
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {W Λ M C : Type}

abbrev Program (k : Type) [Field k] (Λ C W : Type) := W → W → Gate k C Λ

section Parallel
variable {P D : Type}

variable {A : Type}

def ports (P D : Type) : Option A → Type
  | none => D
  | some _ => P



def flatten : (Σ i : Option A, ports P D i) ≃ (A × P) ⊕ D where
  toFun
    | ⟨some a,p⟩ => .inl (a,p)
    | ⟨none,d⟩ => .inr d
  invFun
    | .inl (a,p) => ⟨some a,p⟩
    | .inr d => ⟨none,d⟩
  left_inv := by rintro ⟨(_|_),_⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl

def parallel [Fintype A] [Fintype D] (g : Program k Λ P W)
    (w : (A × P) ⊕ D ≃ C) : Program k Λ C (A → W) :=
  fun x y =>
    let f : (i : Option A) → Gate k (ports P D i) Λ
      | some a => g (x a) (y a)
      | none => (MultilinearMap.mkPiAlgebra k D k).compLinearMap
          (fun _ => LinearMap.proj none)
    MultilinearMap.domDomCongr (flatten.trans w)
      ((MultilinearMap.mkPiAlgebra k (Option A) k).compMultilinearMap f)

def frac {X : Type} [Fintype X] (m : Matrix X X k) : ℝ :=
  m.rank / (Fintype.card X : ℝ)

variable [DecidableEq C] [Fintype C] [DecidableEq A] [Fintype A] [DecidableEq P] [Fintype P]
  [DecidableEq M] [Fintype M] [Nonempty M] [Fintype W]

lemma frac_parallel [Fintype D] (g : Program k Λ P W)
    (w : (A × P) ⊕ D ≃ C) (L : C → Λ → Matrix M M k) :
    frac (run (parallel g w) L) =
      ∏ a, frac (run g fun p => L (w (.inl (a,p)))) := by
  classical
  let e : (C → M) ≃ (A → P → M) × (D → M) :=
    (Equiv.arrowCongr w.symm (Equiv.refl _)).trans <|
      (Equiv.sumArrowEquivProdArrow ..).trans <|
      (Equiv.curry ..).prodCongr (Equiv.refl _)
  let u : (A → W) × (C → M) ≃ (A → W × (P → M)) × (D → M) :=
    ((Equiv.refl _).prodCongr e).trans <|
      (Equiv.prodAssoc ..).symm.trans <|
      (Equiv.arrowProdEquivProdArrow ..).symm.prodCongr (Equiv.refl _)
  let X a := run g fun p => L (w (.inl (a,p)))
  have eq : run (parallel g w) L = ((piKronecker X) ⊗ₖ 1).submatrix u u := by
    rw [← piKronecker_one]
    ext i j
    unfold run parallel
    rw [Matrix.of_apply,MultilinearMap.domDomCongr_apply,MultilinearMap.compMultilinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply,Fintype.prod_option,mul_comm]
    rfl
  rw [eq]
  unfold frac
  rw [Matrix.rank_submatrix,rank_kronecker,rank_piKronecker,Matrix.rank_one,
    Fintype.card_congr u,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero),Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,
    Finset.prod_div_distrib]

lemma gang (g : Program k Λ P W) (i : A × P ↪ C) :
    ∃ G : Program k Λ C (A → W), ∀ L : C → Λ → Matrix M M k,
      frac (run G L) = ∏ a, frac (run g fun p => L (i (a,p))) := by
  classical
  let w := ((Equiv.ofInjective _ i.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range i))
  exact ⟨parallel g w, frac_parallel g w⟩

end Parallel

/-- Transport test ranks along a field automorphism. -/
lemma twist [Fintype W] [Fintype M] [DecidableEq M] [Fintype C] [DecidableEq C]
    (σ : k ≃+* k) (g : Program k Λ C W) :
    ∃ G : Program k Λ C W, ∀ L : C → Λ → Matrix M M k,
      frac (run G (fun i a => (L i a).map σ)) = frac (run g L) := by
  let f (x : Option Λ → k) := σ.symm ∘ x
  have add (x y) : f (x+y) = f x + f y := funext fun _ => map_add σ.symm ..
  have sm (c : k) (x) : f (c • x) = σ.symm c • f x := funext fun _ => map_mul σ.symm ..
  let G : Program k Λ C W := fun i j =>
    { toFun := fun x => σ (g i j (f ∘ x))
      map_update_add' := by
        intros; simp only [Function.comp_update,add,MultilinearMap.map_update_add,map_add]
      map_update_smul' := by
        intros; simp only [Function.comp_update,sm,MultilinearMap.map_update_smul,
          smul_eq_mul,map_mul,RingEquiv.apply_symm_apply] }
  refine ⟨G, fun L => ?_⟩
  have eq : run G (fun i a => (L i a).map σ) = (run g L).map σ := by
    ext i j
    change σ (g _ _ _) = σ (g _ _ _)
    congr 2
    ext p (_|a)
    · simp [signal,opt,f,Matrix.one_apply]
    · simp [signal,opt,f]
  rw [eq]
  unfold frac
  rw [show ⇑σ = ⇑σ.toRingHom from rfl, Matrix.rank_map]

end Decode
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
