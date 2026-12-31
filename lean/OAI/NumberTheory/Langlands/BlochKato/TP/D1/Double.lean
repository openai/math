module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.UltraAdd
public import Mathlib.Algebra.Exact.Basic

/-!
# Duplicate and transfer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

abbrev Double (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module (src i).R (X i)] :=
  Bool → T.Obj X

variable {X Y Z W : I → Type}
 [∀ i, AddCommGroup (X i)] [∀ i, Module (src i).R (X i)]
 [∀ i, AddCommGroup (Y i)] [∀ i, Module (src i).R (Y i)]
 [∀ i, AddCommGroup (Z i)] [∀ i, Module (src i).R (Z i)]
 [∀ i, AddCommGroup (W i)] [∀ i, Module (src i).R (W i)]

def twice (f : ∀ i, X i →ₗ[(src i).R] Y i) :
    Double T X →ₗ[T.target.R] Double T Y where
  toFun x b := T.lin f (x b)
  map_add' x y := funext fun b => map_add (T.lin f) (x b) (y b)
  map_smul' r x := funext fun b => map_smul (T.lin f) r (x b)

variable {f : ∀ i, X i →ₗ[(src i).R] Y i} {g : ∀ i, Y i →ₗ[(src i).R] Z i}

lemma twice_inj (h : ∀ i, Injective (f i)) : Injective (twice T f) := by
  have hi : Injective (T.lin f) := T.injective_map (Point.Transfer.linearStable f) (.of_forall h)
  exact fun _ _ e => funext fun b => hi (congrFun e b)

lemma twice_epi (h : ∀ i, Surjective (f i)) : Surjective (twice T f) := by
  have hs : Surjective (T.lin f) := T.surjective_map (Point.Transfer.linearStable f) (.of_forall h)
  intro y
  choose x hx using fun b => hs (y b)
  exact ⟨x,funext hx⟩

lemma twice_bij (h : ∀ i, Bijective (f i)) : Bijective (twice T f) :=
  ⟨twice_inj T (fun i => (h i).1),twice_epi T (fun i => (h i).2)⟩

lemma twice_exact (h : ∀ i, Exact (f i) (g i)) : Exact (twice T f) (twice T g) := by
  have he : Exact (T.lin f) (T.lin g) := by
    rw [LinearMap.exact_iff, ← T.submodule_ker, ← T.submodule_range]
    exact congrArg T.submodule (funext fun i => LinearMap.exact_iff.mp (h i))
  intro y
  constructor
  · intro hy
    choose x hx using fun b => (he (y b)).mp (congrFun hy b)
    exact ⟨x,funext hx⟩
  · rintro ⟨x,rfl⟩
    exact funext fun b => he.apply_apply_eq_zero (x b)

variable (f g) in
lemma twice_comp :
    (twice T g).comp (twice T f) = twice T (fun i => (g i).comp (f i)) := by
  refine LinearMap.ext fun x => funext fun b => ?_
  change T.lin g (T.lin f (x b)) = T.lin (fun i => (g i).comp (f i)) (x b)
  apply T.ext
  filter_upwards [T.rep_lin f (x b), T.rep_lin g (T.lin f (x b)),
    T.rep_lin (fun i => (g i).comp (f i)) (x b)] with _ a b c
  rw [b,a,c]; rfl

lemma twice_tri {k : ∀ i, X i →ₗ[(src i).R] Z i}
    (h : ∀ i a, g i (f i a) = k i a) (x : Double T X) :
    twice T g (twice T f x) = twice T k x := by
  rw [← LinearMap.comp_apply, twice_comp,
    show (fun i => (g i).comp (f i)) = k from funext fun i => LinearMap.ext (h i)]

lemma twice_sq {j : ∀ i, X i →ₗ[(src i).R] W i} {k : ∀ i, W i →ₗ[(src i).R] Z i}
    (h : ∀ i a, g i (f i a) = k i (j i a)) (x : Double T X) :
    twice T g (twice T f x) = twice T k (twice T j x) := by
  rw [← LinearMap.comp_apply (twice T k), twice_comp]
  exact twice_tri T h x

lemma twice_id {e : ∀ i, X i →ₗ[(src i).R] X i}
    (h : ∀ i a, e i a = a) (x : Double T X) :
    twice T e x = x := by
  funext b
  change T.lin e (x b) = x b
  exact T.ext ((T.rep_lin e (x b)).mono fun _ a => a.trans (h ..))

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
