module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Copy

/-! # Associativity for composed transfer on batched objects -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace TanShift

open scoped TargetRingTC

variable {E : Point} (T : TanShift E)

section pi

variable (I : Type) [Finite I] (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module E.R (X i)]

def fanMap : T.copy (∀ i, X i) →ₗ[T.target.R] (∀ i, T.copy (X i)) :=
  LinearMap.pi fun i => T.extend (LinearMap.proj i)

theorem rep_fanMap (x : T.copy (∀ i, X i)) :
    ∀ᶠ σ in T.env, ∀ i, T.rep (T.fanMap I X x i) σ = T.rep x σ i :=
  eventually_all.mpr fun i =>
    T.rep_lin (X := fun _ => ∀ i, X i) (Y := fun _ => X i) (fun _ => LinearMap.proj i) x

lemma fan_bijective : Function.Bijective (T.fanMap I X) := by
  classical
  constructor
  · intro x y e
    apply T.ext
    filter_upwards [T.rep_fanMap I X x, T.rep_fanMap I X y] with σ h h'
    exact funext fun i => by rw [← h, ← h', e]
  intro x
  let := Fintype.ofFinite I
  let y (j : I) := T.extend (LinearMap.single _ X j) (x j)
  have h (i j) : T.fanMap I X (y j) i = if i=j then x i else 0 := by
    apply T.ext
    filter_upwards [T.rep_fanMap I X (y j), T.rep_zero (X := fun _ => X i),
      T.rep_lin (fun _ => LinearMap.single _ X j) (x j)] with σ h hz h'
    rw [h]
    change T.rep (y j) σ = _ at h'
    rw [h']
    by_cases e : i=j
    · subst i; simp
    · simp [e,hz]
  refine ⟨∑ j, y j, funext fun i => ?_⟩
  simp [map_sum, Finset.sum_apply,h]

/-- Copy distributes over finite products. -/
def copyPi : T.copy (∀ i, X i) ≃ₗ[T.target.R] (∀ i, T.copy (X i)) :=
  LinearEquiv.ofBijective (T.fanMap I X) (T.fan_bijective I X)

variable {I X}

theorem rep_copyPi (x : T.copy (∀ i, X i)) :
    ∀ᶠ σ in T.env, ∀ i, T.rep (T.copyPi I X x i) σ = T.rep x σ i :=
  T.rep_fanMap I X x

theorem rep_copyPi_symm (x : ∀ i, T.copy (X i)) :
    ∀ᶠ σ in T.env, ∀ i, T.rep ((T.copyPi I X).symm x) σ i = T.rep (x i) σ := by
  have h := T.rep_copyPi ((T.copyPi I X).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.mono fun _ h i => (h i).symm

end pi

variable {u : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable (U : Point.Transfer (fun _ => T.target) u s κ)

variable (k : ℕ → Cardinal.{0}) (big : ∀ᶠ n in u, Cardinal.mk T.target.M ≤ κ n)
    (small : ∀ᶠ n in u, k n ≤ size E)

local notation "Z" => T.composed U k big small
open Composite

variable (X : ℕ → Type) [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]

def forgetWrap (x : (Z).Obj X) : U.Obj (fun n => T.copy (X n)) := Wrap.val x

local notation "forget" => T.forgetWrap U k big small X

lemma forget_add (x y : (Z).Obj X) : forget (x+y) = forget x + forget y := by
  have h : ∀ᶠ ω in U.env, ∀ᶠ σ in T.env,
      T.rep (U.rep (forget (x+y)) ω) σ =
        T.rep (U.rep (forget x) ω) σ + T.rep (U.rep (forget y) ω) σ :=
    (Z).rep_add x y
  apply U.ext
  filter_upwards [h,U.rep_add (forget x) (forget y)] with ω h e
  rw [e]
  apply T.ext
  filter_upwards [h,T.rep_add (U.rep (forget x) ω) (U.rep (forget y) ω)] with σ h e
  exact h.trans e.symm

def unwrap : (Z).Obj X ≃ₗ[U.target.R] U.Obj (fun n => T.copy (X n)) :=
  let g : (Z).Obj X →+ U.Obj (fun n => T.copy (X n)) :=
    {toFun := forget
     map_add' := T.forget_add U k big small X
     map_zero' := by
       simpa using T.forget_add U k big small X 0 0}
  LinearEquiv.ofBijective (Point.Equivar.linear (f := g) (fun _ _ => rfl)) (Wrap.bijective _)

variable (I : ℕ → Type) [∀ n, Finite (I n)]

def bundleFan :
    U.Obj (fun n => T.copy (I n → X n)) ≃ₗ[U.target.R]
      U.Obj (fun n => I n → T.copy (X n)) :=
  LinearEquiv.ofBijective (U.lin (fun n => T.fanMap (I n) (fun _ => X n))) (by
    let g := fun n => T.fanMap (I n) (fun _ => X n)
    have h := Point.Transfer.linearStable (u := u) g
    exact ⟨U.injective_map h (Eventually.of_forall fun n => (T.fan_bijective _ _).1),
      U.surjective_map h (Eventually.of_forall fun n => (T.fan_bijective _ _).2)⟩)

def composedPi :
    (Z).Obj (fun n => I n → X n) ≃ₗ[U.target.R] U.Obj (fun n => I n → T.copy (X n)) :=
  (T.unwrap U k big small (fun n => I n → X n)).trans (T.bundleFan U X I)

theorem rep_composedPi (x : (Z).Obj (fun n => I n → X n)) :
    ∀ᶠ ω in U.env, ∀ᶠ σ in T.env, ∀ i : I (U.idx ω),
      (Z).rep x (ω,σ) i =
        T.rep (U.rep (T.composedPi U k big small X I x) ω i) σ := by
  let y := T.unwrap U k big small _ x
  have h : ∀ᶠ ω in U.env, U.rep (T.composedPi U k big small X I x) ω =
      T.fanMap _ _ (U.rep y ω) :=
    U.rep_lin (fun n => T.fanMap (I n) (fun _ => X n)) y
  filter_upwards [h] with ω h
  rw [h]
  exact (T.rep_fanMap _ _ (U.rep y ω)).mono fun σ h i => (h i).symm

end TanShift
end OAI.NumberTheory.Langlands.BlochKato.TP
