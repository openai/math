module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch

/-!
# Two accessories for batches in entropy zooms

Switch a finite coordinate out of a batch, and include a vector
at the designated index. Later used with clouds.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

open Function

variable {E : Point} (T : Zoom E)

section

variable (I : ℕ → Type) (J : Type)
  (X : ℕ → Type) [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]

/-- Projection of a batch onto a coefficient index. -/
def decanter (j : J) (n : ℕ) : (I n → J → X n) →ₗ[E.R] (I n → X n) :=
  LinearMap.pi fun i => LinearMap.proj j ∘ₗ LinearMap.proj i

def asDecants :
    T.Obj (fun n => I n → J → X n) →ₗ[T.target.R] (J → T.Obj (fun n => I n → X n)) :=
  LinearMap.pi fun j => T.lin (decanter I J X j)

private theorem rep_asDecants_apply (x j) :
    ∀ᶠ ω in T.env, T.rep (T.asDecants I J X x j) ω = fun i => T.rep x ω i j :=
  T.rep_lin (decanter I J X j) x

variable [Finite J]

theorem asDecants_injective : Injective (T.asDecants I J X) := by
  intro x y e
  apply T.ext
  filter_upwards [eventually_all.mpr (T.rep_asDecants_apply I J X x),
    eventually_all.mpr (T.rep_asDecants_apply I J X y)] with _ hx hy
  rw [e] at hx
  funext i j
  exact congrFun ((hx j).symm.trans (hy j)) i

theorem asDecants_surjective : Surjective (T.asDecants I J X) := by
  classical
  let := Fintype.ofFinite J
  intro y
  let back (j : J) (n : ℕ) : (I n → X n) →ₗ[E.R] (I n → J → X n) :=
    LinearMap.pi fun i => LinearMap.single _ _ j ∘ₗ LinearMap.proj i
  let z (j : J) := T.lin (back j) (y j)
  have s j : T.asDecants I J X (z j) = Pi.single j (y j) := by
    funext k
    apply T.ext
    filter_upwards [T.rep_asDecants_apply I J X (z j) k, T.rep_lin (back j) (y j),
      T.rep_zero (X := fun n => I n → X n)] with ω e h zero
    rw [e]
    change T.rep (z j) ω = _ at h
    rw [h]
    simp only [back, LinearMap.pi_apply, LinearMap.coe_comp, comp_apply,
      LinearMap.proj_apply, LinearMap.single_apply, Pi.single_apply]
    by_cases e : k = j
    · simp [e]
    · simp [e,zero]
      rfl
  refine ⟨∑ j, z j, ?_⟩
  simp only [map_sum, s]
  exact Finset.univ_sum_single y

/-- Pull a finite coordinate out of a transferred batch. -/
def decant :
    T.Obj (fun n => I n → J → X n) ≃ₗ[T.target.R] (J → T.Obj (fun n => I n → X n)) :=
  LinearEquiv.ofBijective _
    ⟨asDecants_injective T I J X, asDecants_surjective T I J X⟩

theorem decant_apply (x j) : T.decant I J X x j = T.lin (decanter I J X j) x := rfl

theorem rep_decant (x) :
    ∀ᶠ ω in T.env, ∀ j, T.rep (T.decant I J X x j) ω = fun i => T.rep x ω i j :=
  eventually_all.mpr (T.rep_asDecants_apply I J X x)

theorem decant_hz (a : HZ) (x) (j) :
    T.decant I J X (T.hz _ a x) j = T.hz _ a (T.decant I J X x j) :=
  T.lin_hz (decanter I J X j) a x

end

variable (I : Batch) {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]

/-- Inject at designated first component only. -/
def summon : T.Obj X →ₗ[T.target.R] T.Obj (fun n => I n → X n) :=
  T.lin (fun n => LinearMap.single _ (fun _ => X n) (I.first n))

theorem rep_summon (x : T.Obj X) : ∀ᶠ ω in T.env,
    T.rep (T.summon I x) ω = Pi.single (I.first (T.idx ω)) (T.rep x ω) :=
  T.rep_lin (fun n => LinearMap.single _ (fun _ => X n) (I.first n)) x

theorem summon_hz (a : HZ) (x : T.Obj X) :
    T.summon I (T.hz _ a x) = T.hz _ a (T.summon I x) :=
  T.lin_hz (fun n => LinearMap.single _ (fun _ => X n) (I.first n)) a x

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
