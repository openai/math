module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Directions and product weights
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open Set

/-- Unnormalized right change in ordinary (not logarithmic) direction. -/
def change {I : Type} (H : (I → ℝ) → ℝ) (x v) :=
  derivWithin (fun t : ℝ => H (x + t • v)) (Ioi 0) 0

abbrev RightD (f : ℝ → ℝ) (d : ℝ) : Prop :=
  HasDerivWithinAt f d (Ioi 0) 0

variable {I J : Type}

/-- Weights on a product. -/
def grid (x : I → ℝ) (y : J → ℝ) : I × J → ℝ := fun p => x p.1 * y p.2

def tensorD (L : (I → ℝ) →L[ℝ] ℝ) (M : (J → ℝ) →L[ℝ] ℝ) :
    (I × J → ℝ) →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.pi (fun i => M.comp
    (ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i, j)))))

lemma tensorD_apply (L : (I → ℝ) →L[ℝ] ℝ) (M : (J → ℝ) →L[ℝ] ℝ) (v) :
    tensorD L M v = L (fun i => M (fun j => v (i, j))) := rfl

lemma tensorD_grid (L : (I → ℝ) →L[ℝ] ℝ) (M : (J → ℝ) →L[ℝ] ℝ) (x y) :
    tensorD L M (grid x y) = L x * M y := by
  rw [tensorD_apply]
  change L (fun i => M (x i • y)) = _
  rw [mul_comm, ← smul_eq_mul, ← map_smul]
  exact congrArg L (funext fun i => by rw [map_smul]; exact mul_comm _ _)

lemma grid_nonneg {x : I → ℝ} {y : J → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ grid x y := fun _ => mul_nonneg (hx _) (hy _)

lemma grid_mul_grid (x x' : I → ℝ) (y y' : J → ℝ) :
    grid x y * grid x' y' = grid (x * x') (y * y') :=
  funext fun _ => mul_mul_mul_comm ..

def Binary (x : I → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1

lemma Binary.clamp {x : I → ℝ} (h : Binary x) : x ∈ Icc 0 1 :=
  ⟨fun i => by rcases h i with e|e <;> simp [e], fun i => by rcases h i with e|e <;> simp [e]⟩

lemma Binary.grid_inf {x : I → ℝ} {y : J → ℝ}
    (hy : Binary y) (hx : x ∈ Icc 0 1) :
    grid x y = (x ∘ Prod.fst) ⊓ (y ∘ Prod.snd) := by
  ext ⟨i, j⟩
  change x i * y j = min (x i) (y j)
  rcases hy j with e|e
  · rw [e, mul_zero, min_eq_right (show 0 ≤ x i from hx.1 i)]
  · rw [e, mul_one, min_eq_left (show x i ≤ 1 from hx.2 i)]

/-- Two weights; identifier `false` first. -/
def duo {α : Type*} (a b : α) : Bool → α
  | false => a
  | true => b

@[simp] lemma duo_f {α : Type*} (a b : α) : duo a b false = a := rfl
@[simp] lemma duo_t {α : Type*} (a b : α) : duo a b true = b := rfl

@[fun_prop] lemma duo_cont {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => duo (a x) (b x)) :=
  continuous_pi (by rintro (_|_); exact ha; exact hb)

lemma duo_le {a b c d : ℝ} (h : a ≤ c) (k : b ≤ d) :
    duo a b ≤ duo c d := by rintro (_|_); exact h; exact k
lemma duo_nn {a b : ℝ} (h : 0 ≤ a) (k : 0 ≤ b) :
    0 ≤ duo a b := by rintro (_|_); exact h; exact k

lemma duo_scale (a b c : ℝ) : c • duo a b = duo (c * a) (c * b) :=
  funext (by rintro (_|_) <;> rfl)

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
