module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Linear limits

We fix an algebraic substitute for limits along a filter. It knows nothing about
the topology of the field; what matters is that it depends only on the germ,
fixes constants (if the filter is proper), and commutes with linear maps.

Used to construct a common section of time: the linear equations can be satisfied
on each finite subset, and taking 'limits' upgrades this to a simultaneous solution.
-/

public section
noncomputable section

namespace OAI.LinearAlgebra.Langlands

open Filter Module

variable (k : Type*) [Field k] {ι : Type*} (l : Filter ι)

private def constGerm : k →ₗ[k] Germ l k where
  toFun := Germ.const
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private def limitFunctional (f : ι → V) : Dual k (Dual k V) where
  toFun p := (constGerm k l).leftInverse (Germ.ofFun (p ∘ f))
  map_add' p q := map_add (constGerm k l).leftInverse
    (Germ.ofFun (p ∘ f)) (Germ.ofFun (q ∘ f))
  map_smul' c p := map_smul (constGerm k l).leftInverse c (Germ.ofFun (p ∘ f))

variable [FiniteDimensional k V] [FiniteDimensional k W]

/-- Apply a fixed linear retraction of the map from scalars to germs, coordinatewise. -/
def linGermLim (f : ι → V) : V :=
  (evalEquiv k V).symm (limitFunctional k l f)

private lemma limit_eval (p : Dual k V) (f : ι → V) :
    p (linGermLim k l f) = (constGerm k l).leftInverse (Germ.ofFun (p ∘ f)) :=
  apply_evalEquiv_symm_apply _ _ p (limitFunctional k l f)

private lemma eq_via_dual {x y : V} (h : ∀ p : Dual k V, p x = p y) : x = y :=
  (evalEquiv k V).injective <| LinearMap.ext h

lemma linGermLim_congr {f g : ι → V} (h : f =ᶠ[l] g) :
    linGermLim k l f = linGermLim k l g := by
  refine eq_via_dual k fun p => ?_
  rw [limit_eval, limit_eval]
  exact congrArg _ (Germ.coe_eq.mpr (h.fun_comp p))

lemma linGermLim_const [l.NeBot] (x : V) :
    linGermLim k l (fun _ => x) = x := by
  refine eq_via_dual k fun p => ?_
  rw [limit_eval]
  have : Function.Injective (constGerm k l) := fun _ _ h => Germ.const_inj.mp h
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr this) (p x)

lemma map_linGermLim (φ : V →ₗ[k] W) (f : ι → V) :
    φ (linGermLim k l f) = linGermLim k l (fun i => φ (f i)) := by
  refine eq_via_dual k fun p => ?_
  rw [limit_eval]
  exact limit_eval k l (p.comp φ) f

end OAI.LinearAlgebra.Langlands
