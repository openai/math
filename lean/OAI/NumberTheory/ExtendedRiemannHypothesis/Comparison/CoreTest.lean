module

public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds

/-!
# Core of a tag test

We pair a virtual spectral algebra with reduction and a map from the
algebra of label functions. Reduction here can incorporate applying
a field automorphism (e.g. inverse Frobenius of the chosen place), so
there's a single ring map to apply before using the algebra.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Data for testing tags (apart from the scale parameters). -/
structure CoreTest (K : Type) [Field K] [NumberField K]
    {k : Type} [Field k] {m : ℕ} (A : SpectralAlgebra k m) (E : Type) where
  /-- Reduction, possibly with automorphism. -/
  red : 𝓞 K →+* k
  /-- Map to the virtual algebra from label functions. -/
  φ : (E → k) →ₐ[k] A

namespace CoreTest

variable {K k : Type} [Field K] [NumberField K] [Field k] {m : ℕ}
variable {A : SpectralAlgebra k m} {E : Type} (t : CoreTest K A E)

/-- Interpret an integral signal in the virtual spectral algebra. -/
def eval : (E → 𝓞 K) →+* A :=
  t.φ.toRingHom.comp (RingHom.pi fun e => t.red.comp (Pi.evalRingHom _ e))

/-- First initial condition in a tag test (r:admissible). As for low holdings,
we allow the convex-deterministic closure of literal holdings. -/
def Available (V : View Plane E) : Prop :=
  ∀ ⦃u : Plane⦄ ⦃x : E → k⦄, V.center.Holds u x →
    ∀ ⦃P : Momentum⦄, ((3 / 4 : ℝ) : EReal) < P.coord u →
      A.Pass m (t.φ x) P

lemma eval_apply (x : E → 𝓞 K) : t.eval x = t.φ (t.red ∘ x) := rfl

lemma eval_const (c : 𝓞 K) : t.eval (fun _ => c) = algebraMap k A (t.red c) :=
  t.φ.commutes (t.red c)

lemma eval_smul (c : 𝓞 K) (x : E → 𝓞 K) :
    t.eval (c • x) = (t.red c) • t.eval x := by
  change t.eval ((fun _ => c) * x) = _
  rw [map_mul, eval_const, Algebra.smul_def]

variable {F : Type}

/-- Restrict a test from extended labels to base labels along a
projection. -/
def project (f : E → F) : CoreTest K A F where
  red := t.red
  φ := t.φ.comp (AlgHom.pi (fun e => Pi.evalAlgHom k _ (f e)))

@[simp]
lemma project_eval (f : E → F) (x : F → 𝓞 K) :
    (t.project f).eval x = t.eval (x ∘ f) := rfl

variable {t : CoreTest K A E} {V : View Plane E}

/-- Apply availability to an integral signal. -/
lemma Available.pass (h : t.Available V) {u : Plane} {x : E → 𝓞 K}
    (hx : V.center.Holds u x)
    {P : Momentum} (hP : ((3 / 4 : ℝ) : EReal) < P.coord u) :
    A.Pass m (t.eval x) P :=
  h (hx.map t.red) hP

/-- Restrict availability to base labels. -/
lemma Available.project (h : t.Available V) {W : View Plane F} {f : E → F}
    (hf : W.comap f ≤ V.center) : (t.project f).Available W :=
  fun _ _ hx _ hP => h (hx.pull_center hf) hP

lemma Available.mono (h : t.Available V) {W : View Plane E} (hw : W ≤ V.center) :
    t.Available W :=
  fun _ _ hx _ hP => h (hx.pull_center (f := id) hw) hP

end CoreTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
