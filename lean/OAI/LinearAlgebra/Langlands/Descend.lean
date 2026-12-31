module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Finite descent of tensor entries

Helpers for period frames. Over a field `K`, inside a bigger
field `R`, tensor expressions in coefficients can descend to
intermediate fields containing finite subsets of R. We use the
filter on finite subsets. Also helpers for transporting tensor
relations via injectivity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.LinearAlgebra.Langlands.Descend

open scoped TensorProduct
open Filter Algebra.TensorProduct Matrix

variable {k R A B : Type} [Field k] [Field R] [Algebra k R] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

/-- Injective on tensors. -/
abbrev lift {L : Type} [Field L] [Algebra k L] (e : L →ₐ[k] R) :
    L ⊗[k] A →ₐ[k] R ⊗[k] A :=
  map e (.id k A)

variable {m n : Type}

lemma eventually_tensor (x : R ⊗[k] A) :
    ∀ᶠ S : Finset R in atTop, ∀ (L : Type) [Field L] [Algebra k L] (e : L →ₐ[k] R),
      ↑S ⊆ Set.range e → x ∈ Set.range (lift e) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ih jh =>
      filter_upwards [ih, jh] with S h h' L _ _ e he
      obtain ⟨x, hx⟩ := h _ e he
      obtain ⟨y, hy⟩ := h' _ e he
      exact ⟨x + y, by rw [map_add, hx, hy]⟩
  | tmul r a =>
      filter_upwards [eventually_finset_mem_atTop r] with S h L _ _ e he
      obtain ⟨x, hx⟩ := he h
      exact ⟨x ⊗ₜ[k] a, by rw [lift, map_tmul, hx]; rfl⟩

lemma eventually_tensor_matrix [Finite m] [Finite n] (x : Matrix m n (R ⊗[k] A)) :
    ∀ᶠ S : Finset R in atTop, ∀ (L : Type) [Field L] [Algebra k L] (e : L →ₐ[k] R),
      ↑S ⊆ Set.range e → ∃ y : Matrix m n (L ⊗[k] A), y.map (lift e) = x := by
  filter_upwards [eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_tensor (x i j)] with S h L _ _ e he
  choose y hy using fun i j => h i j L e he
  exact ⟨of y, Matrix.ext hy⟩

omit [Field R] in
lemma eventually_matrix [Finite m] [Finite n] (x : Matrix m n R) :
    ∀ᶠ S : Finset R in atTop, ∀ (L : Type) (e : L → R),
      ↑S ⊆ Set.range e → ∃ y : Matrix m n L, y.map e = x := by
  filter_upwards [eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_finset_mem_atTop (x i j)] with S h L e he
  choose y hy using fun i j => he (h i j)
  exact ⟨of y, Matrix.ext hy⟩

variable {L : Type} [Field L] [Algebra k L] (e : L →ₐ[k] R)

private lemma split :
    ∃ g : R →ₗ[k] L, Function.LeftInverse (g.rTensor A) (lift e) := by
  obtain ⟨g, hg⟩ := e.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr e.injective)
  refine ⟨g, fun x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | tmul x a =>
      have hx : g (e x) = x := DFunLike.congr_fun hg x
      rw [lift, map_tmul, LinearMap.rTensor_tmul, hx]
      rfl

lemma lift_injective : Function.Injective (lift (A := A) e) :=
  (split e).choose_spec.injective

lemma matrix_injective :
    Function.Injective (fun x : Matrix m n (L ⊗[k] A) => x.map (lift e)) :=
  Matrix.map_injective (lift_injective e)

lemma lift_left (x : L) :
    lift (A := A) e (includeLeft (S := k) x) = includeLeft (S := k) (e x) :=
  map_tmul _ _ _ _

lemma lift_algebraMap (x : L) :
    lift (A := A) e (algebraMap L _ x) = algebraMap R _ (e x) :=
  lift_left e x

lemma lift_right (x : A) : lift e (includeRight x) = includeRight x := by
  rw [lift, includeRight_apply, map_tmul, map_one]
  rfl

lemma lift_left_matrix (x : Matrix m n L) :
    (x.map (includeLeft (S := k))).map (lift (A := A) e) = (x.map e).map (includeLeft (S := k)) :=
  Matrix.ext fun _ _ => lift_left ..

lemma lift_algebraMap_matrix (x : Matrix m n L) :
    (x.map (algebraMap L _)).map (lift (A := A) e) = (x.map e).map (algebraMap R _) :=
  Matrix.ext fun _ _ => lift_algebraMap ..

lemma lift_mapₗ (f : A →ₗ[k] B) (x : L ⊗[k] A) :
    lift e (f.lTensor L x) = f.lTensor R (lift e x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | tmul _ _ => simp only [lift, map_tmul, LinearMap.lTensor_tmul, AlgHom.id_apply]

lemma lift_map (f : A →ₐ[k] B) (x : L ⊗[k] A) :
    lift e (Algebra.TensorProduct.map (.id k L) f x) =
    Algebra.TensorProduct.map (.id k R) f (lift e x) :=
  lift_mapₗ e f.toLinearMap x

lemma lift_mapₗ_matrix (f : A →ₗ[k] B) (x : Matrix m n (L ⊗[k] A)) :
    (x.map (f.lTensor L)).map (lift e) = (x.map (lift e)).map (f.lTensor R) :=
  Matrix.ext fun _ _ => lift_mapₗ ..

lemma lift_map_matrix (f : A →ₐ[k] B) (x : Matrix m n (L ⊗[k] A)) :
    (x.map (Algebra.TensorProduct.map (.id k L) f)).map (lift e) =
    (x.map (lift e)).map (Algebra.TensorProduct.map (.id k R) f) :=
  Matrix.ext fun _ _ => lift_map ..

lemma dvd_lift (a : A) (x : L ⊗[k] A) :
    includeRight a ∣ lift e x ↔ includeRight a ∣ x := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨g, hg⟩ := split (A := A) e
    refine ⟨g.rTensor A y, ?_⟩
    rw [← hg x, h]
    clear h
    induction y using TensorProduct.inductionOn with
    | add _ _ ih jh => simp only [map_add, mul_add, ih, jh]
    | tmul _ _ =>
        simp only [includeRight_apply, tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul]
  · intro h
    rw [← lift_right e]
    exact map_dvd _ h

private lemma mem_baseChange (U : Submodule k A) (f : L →ₗ[k] R)
    {x : L ⊗[k] A} (hx : x ∈ U.baseChange L) :
    f.rTensor A x ∈ U.baseChange R := by
  obtain ⟨x, rfl⟩ := hx
  refine ⟨f.rTensor U x, ?_⟩
  induction x using TensorProduct.inductionOn with
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | tmul _ _ => simp only [LinearMap.rTensor_tmul, LinearMap.baseChange_tmul]

lemma lift_mem (U : Submodule k A) (x : L ⊗[k] A) :
    lift e x ∈ U.baseChange R ↔ x ∈ U.baseChange L := by
  constructor
  · obtain ⟨g, hg⟩ := split (A := A) e
    intro h; rw [← hg x]
    exact mem_baseChange U g h
  · exact mem_baseChange U e.toLinearMap

end OAI.LinearAlgebra.Langlands.Descend
