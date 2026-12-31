module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel

/-!
# Forward composition helpers

Variants of the composition lemmas designed for more reliable elaboration
in term mode. If proofs `hf : CdAt M N k f x` and `hg : CdAt N P k g (f x)`
are available (inferable types), use `hf.andThen hg`. This avoids having to
infer the manifold from the carrier, and avoids brittle propagation of the
expected type if the function in the goal is not syntactically a composition.

Same for `HasJacAt`, `HasVelAt`, etc. For `jac`/`vel` chain rules:
`hf.jac_andThen hg` (at order 1), `hf.vel_andThen hg`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set
open scoped ContDiff Matrix
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {m n p : ℕ} {M : Mfd m} {N : Mfd n} {P : Mfd p} {k : ℕ∞ω}
  {f : M → N} {g : N → P} {s : Set M} {t : Set N} {x : M}
  {A : Mat n m} {B : Mat p n}

@[elab_without_expected_type]
lemma CdAt.andThen (hf : CdAt M N k f x) (hg : CdAt N P k g (f x)) :
    CdAt M P k (g ∘ f) x :=
  hg.comp x hf

@[elab_without_expected_type]
lemma CdWithinAt.andThen (hf : CdWithinAt M N k f s x) (hg : CdAt N P k g (f x)) :
    CdWithinAt M P k (g ∘ f) s x :=
  hg.comp_cdWithinAt x hf

@[elab_without_expected_type]
lemma CdWithinAt.andThen_within (hf : CdWithinAt M N k f s x)
    (hg : CdWithinAt N P k g t (f x)) (h : MapsTo f s t) :
    CdWithinAt M P k (g ∘ f) s x :=
  hg.comp x hf h

@[elab_without_expected_type]
lemma Cd.andThen (hf : Cd M N k f) (hg : Cd N P k g) :
    Cd M P k (g ∘ f) :=
  hg.comp hf

@[elab_without_expected_type]
lemma CdOn.andThen (hf : CdOn M N k f s) (hg : Cd N P k g) :
    CdOn M P k (g ∘ f) s :=
  hg.comp_cdOn hf

@[elab_without_expected_type]
lemma CdOn.andThen_on (hf : CdOn M N k f s) (hg : CdOn N P k g t) (h : MapsTo f s t) :
    CdOn M P k (g ∘ f) s :=
  hg.comp hf h

@[elab_without_expected_type]
lemma HasJacAt.andThen (hf : HasJacAt M N f A x) (hg : HasJacAt N P g B (f x)) :
    HasJacAt M P (g ∘ f) (B * A) x :=
  hg.comp x hf

@[elab_without_expected_type]
lemma HasJacWithinAt.andThen (hf : HasJacWithinAt M N f A s x)
    (hg : HasJacAt N P g B (f x)) :
    HasJacWithinAt M P (g ∘ f) (B * A) s x :=
  hg.comp_hasJacWithinAt x hf

@[elab_without_expected_type]
lemma HasJacWithinAt.andThen_within (hf : HasJacWithinAt M N f A s x)
    (hg : HasJacWithinAt N P g B t (f x)) (h : MapsTo f s t) :
    HasJacWithinAt M P (g ∘ f) (B * A) s x :=
  hg.comp x hf h

@[elab_without_expected_type]
lemma CdAt.jac_andThen (hf : CdAt M N 1 f x) (hg : CdAt N P 1 g (f x)) :
    jac M P (g ∘ f) x = jac N P g (f x) * jac M N f x :=
  jac_comp x hg hf

variable {c : ℝ → N} {u : Set ℝ} {a : ℝ} {v : V n}

@[elab_without_expected_type]
lemma HasVelAt.andThen (hc : HasVelAt N c v a) (hg : HasJacAt N P g B (c a)) :
    HasVelAt P (g ∘ c) (B *ᵥ v) a :=
  hg.comp_hasVelAt a hc

@[elab_without_expected_type]
lemma HasVelWithinAt.andThen (hc : HasVelWithinAt N c v u a)
    (hg : HasJacAt N P g B (c a)) :
    HasVelWithinAt P (g ∘ c) (B *ᵥ v) u a :=
  hg.comp_hasVelWithinAt a hc

@[elab_without_expected_type]
lemma HasVelWithinAt.andThen_within (hc : HasVelWithinAt N c v u a)
    (hg : HasJacWithinAt N P g B t (c a)) (h : MapsTo c u t) :
    HasVelWithinAt P (g ∘ c) (B *ᵥ v) u a :=
  hg.comp_hasVelWithinAt a hc h

@[elab_without_expected_type]
lemma CdAt.vel_andThen (hc : CdAt line N 1 c a) (hg : CdAt N P 1 g (c a)) :
    vel P (g ∘ c) a = jac N P g (c a) *ᵥ vel N c a :=
  vel_comp a hg hc

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
