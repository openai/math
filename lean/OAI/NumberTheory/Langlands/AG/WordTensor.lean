module

public import OAI.NumberTheory.Langlands.AG.QC.Tensor
public import OAI.NumberTheory.Langlands.AG.QC.Unit

import OAI.NumberTheory.Langlands.IsBCTensor

/-!
# Tensor words

Strictly pullback-compatible tensor products indexed by finite words.
`QC.word M (i::l)` is definitionally `(M i).tensor (QC.word M l)`.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace OAI.NumberTheory.Langlands.AG

variable {ι : Type}

namespace WordTensor
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T}

/-- Word tensor module. -/
@[instance_reducible]
def carrier (M : ι → ModuleCat.{0} R) : List ι → ModuleCat.{0} R
  | [] => ModuleCat.of R R
  | i::l => ModuleCat.of R (M i ⊗[R] carrier M l)

variable {M : ι → ModuleCat.{0} R} {N : ι → ModuleCat.{0} S} {P : ι → ModuleCat.{0} T}

/-- Semilinear map of tensor words. -/
def map (f : ∀ i, M i →ₛₗ[σ] N i) :
    ∀ l, carrier M l →ₛₗ[σ] carrier N l
  | [] => σ.toSemilinearMap
  | i::l => TensorProduct.map (f i) (map f l)

lemma map_id (f : ∀ i, M i →ₗ[R] M i) (h : ∀ i x, f i x = x) (l) :
    map f l = LinearMap.id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [map, show f i = LinearMap.id from LinearMap.ext (h i), ih]
    exact TensorProduct.map_id

lemma map_comp [RingHomCompTriple σ τ ρ] (g : ∀ i, N i →ₛₗ[τ] P i)
    (f : ∀ i, M i →ₛₗ[σ] N i) (l) :
    map (fun i => (g i).comp (f i)) l = (map g l).comp (map f l) := by
  induction l with
  | nil =>
    apply LinearMap.ext
    intro x
    change ρ x = τ (σ x)
    rw [← (RingHomCompTriple.comp_eq : τ.comp σ = ρ)]
    rfl
  | cons i l ih =>
    rw [map,ih]
    exact TensorProduct.map_comp ..

lemma isBC_map (f : ∀ i, M i →ₛₗ[σ] N i) (h : ∀ i, IsBC (f i)) (l) :
    IsBC (map f l) := by
  induction l with
  | nil => exact IsBC.ringHom _
  | cons i l ih => exact (h i).tensor ih

/-- Evaluation. -/
def eval (f : ∀ i, M i →ₗ[R] R) : ∀ l, carrier M l →ₗ[R] R
  | [] => LinearMap.id
  | i::l => (TensorProduct.lid R R).toLinearMap.comp
      (TensorProduct.map (f i) (eval f l))

lemma eval_tmul (f : ∀ i, M i →ₗ[R] R) (i : ι) (l) (x : M i) (y : carrier M l) :
    eval f (i::l) (x ⊗ₜ y) = f i x * eval f l y := rfl

lemma eval_map (f : ∀ i, M i →ₛₗ[σ] N i) (u : ∀ i, M i →ₗ[R] R)
    (v : ∀ i, N i →ₗ[S] S)
    (h : ∀ i x, v i (f i x) = σ (u i x)) (l) (t : carrier M l) :
    eval v l (map f l t) = σ (eval u l t) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    induction t using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
    | tmul =>
      rw [map,TensorProduct.map_tmul,eval_tmul,eval_tmul,map_mul,ih,h]

end WordTensor
namespace QC

variable {k : Type} [CommRing k] {X Y : Space k}

@[instance_reducible]
def word (M : ι → QC X) (l : List ι) : QC X where
  obj x := WordTensor.carrier (fun i => (M i).obj x) l
  map φ h := WordTensor.map (fun i => (M i).mapL φ h) l
  map_add' φ h := (WordTensor.map (fun i => (M i).mapL φ h) l).map_add
  map_smul' φ h := (WordTensor.map (fun i => (M i).mapL φ h) l).map_smulₛₗ
  map_id x t := LinearMap.congr_fun
    (WordTensor.map_id (M := fun i => (M i).obj x)
      (fun i => (M i).mapL (𝟙 _) (X.map_id x)) (fun i => (M i).map_id x) l) t
  map_map {A B C} {_ _ _} φ ψ h h' t := by
    have : RingHomCompTriple (φ.hom : A →+* B) (ψ.hom : B →+* C)
      ((φ ≫ ψ).hom : A →+* C) := ⟨rfl⟩
    apply LinearMap.congr_fun (f := (WordTensor.map _ _).comp (WordTensor.map _ _))
    rw [← WordTensor.map_comp]
    congr 1
    exact funext fun i => LinearMap.ext ((M i).map_map _ _ _ _)
  isBC' φ h := WordTensor.isBC_map _ (fun i => (M i).isBC φ h) _

lemma word_nil (M : ι → QC X) : word M [] = unit X := rfl

lemma word_cons (M : ι → QC X) (i l) :
    word M (i::l) = tensor (M i) (word M l) := rfl

lemma word_pull (a : X ⟶ Y) (M : ι → QC Y) (l) :
    (pull a).obj (word M l) = word (fun i => (pull a).obj (M i)) l := rfl

variable {M N : ι → QC X}

def wordHom (f : ∀ i, M i ⟶ N i) (l) : word M l ⟶ word N l :=
  Hom.mk' (fun x => WordTensor.map (fun i => (f i).appL x) l)
    fun {A B x y} φ h _ => LinearMap.congr_fun
      (show (WordTensor.map (fun i => (f i).appL y) l).comp
        (WordTensor.map (fun i => (M i).mapL φ h) l) =
        (WordTensor.map (fun i => (N i).mapL φ h) l).comp
          (WordTensor.map (fun i => (f i).appL x) l) from by
            rw [← WordTensor.map_comp, ← WordTensor.map_comp]
            congr 1
            exact funext fun i => LinearMap.ext ((f i).naturality _ _)) _

lemma wordHom_nil (f : ∀ i, M i ⟶ N i) : wordHom f [] = 𝟙 (unit X) := rfl

lemma wordHom_cons (f : ∀ i, M i ⟶ N i) (i l) :
    wordHom f (i::l) = tensorHom (f i) (wordHom f l) := rfl

end QC
end OAI.NumberTheory.Langlands.AG
