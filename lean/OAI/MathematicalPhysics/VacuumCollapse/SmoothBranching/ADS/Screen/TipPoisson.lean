module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipEar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKDefs

/-!
# Poisson solution in indicial fields

Eigenvalue `k(k+1)` resonance costs one integration in the log variable;
on the Tate disk we solve even off resonance by converging triangular
iteration with the degree k angular resolvent.

No width or price lost on the solution. `NoteElliptic` gives also the
two extra derivatives, using local elliptic estimates.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

namespace Tip

/-- Spectral index of harmonic fields of degree k. -/
def ell (k : ℤ) : ℕ :=
  (max k (-k-1)).toNat

section
variable [Zoom] {E R : Type}

/-- Restrict to the unit sphere. -/
def restrict (u : KV 4 → E) (n : KS2) : E :=
  u (ktx 0 n.1)

variable [AddCommGroup E] [Module K E] [Prices E] [Arcs E]

/-- Spatial Euler operator. -/
def euler (f : KV 4 → E) (x : KV 4) : E :=
  ∑ i : Fin 3, x i.succ • Cal.D i.succ f x

/-- A harmonic field on the punctured domain. -/
def Harmonic (u : KV 4 → E) : Prop :=
  Set.EqOn (lap u) 0 punctured

variable [Cart E] [Reps E R]

/-- Normalized Poisson solution of degree k, on the punctured domain. -/
structure Solves (p : ℝ) (k : ℤ) (f u : KV 4 → E) : Prop where
  note : Note p k u
  lap_eq : Set.EqOn (lap u) f punctured
  normalized : KS2.project (ell k) (restrict u) = 0

/-- Solve `lap u = f`, given an indicial source of degree k−2.
Outside the punctured domain we set the answer to zero. -/
def poisson (k : ℤ) (f : KV 4 → E) : KV 4 → E :=
  punctured.indicator (Classical.epsilon (fun u => ∃ p : ℝ, 0 ≤ p ∧ Solves p k f u))

end

class PoissonTheory : Prop where
  euler_radial : ∀ [Zoom], ∀note E, ∀ {f : KV 4 → E} {t r : K} {n : KS2},
    HolAt f (ktx t (r • n.1)) →
    difZ (fun s => f (ktx t (s • n.1))) r r = euler f (ktx t (r • n.1))

  lap_polar : ∀ [Zoom], ∀note E, ∀ {f : KV 4 → E} {t r : K} {n : KS2},
    let x := ktx t (r • n.1)
    HolAt f x →
    r^2 • lap f x = euler (euler f) x + euler f x +
      KS2.lap (fun m => f (ktx t (r • m.1))) n

  lap_action : ∀ [Zoom], ∀note E, ∀ {f : KV 4 → E} {x} {Q : KMat 3 3},
    HolAt f (action Q x) → Qᵀ * Q = 1 → lap (fun y => f (action Q y)) x = lap f (action Q x)

  homogeneous : ∀ [Zoom], ∀note E, ∀ {p k} {u : KV 4 → E},
    Harmonic u → Note p k u → 0 ≤ p →
    ∀ x ∈ punctured, u x = srad x ^ k • restrict u (KSph.toSph (ksp x))

  euler_eq : ∀ [Zoom], ∀note E, ∀ {p k} {u : KV 4 → E},
    Harmonic u → Note p k u → 0 ≤ p → ∀ x ∈ punctured, euler u x = (k:K) • u x

  degree : ∀ [Zoom], ∀note E, ∀ {p k} {u : KV 4 → E},
    Harmonic u → Note p k u → 0 ≤ p → KS2.HasDegree (ell k) (restrict u)

  note_zero : ∀ [Zoom], ∀note E, ∀ {p k} {u : KV 4 → E},
    Harmonic u → Note p k u → 0 ≤ p → Note 0 k u

  degree_zero : ∀ [Zoom], ∀note E, ∀ {p} {u : KV 4 → E},
    Harmonic u → Note p 0 u → 0 ≤ p → ∃ c, ∀ x ∈ punctured, u x = c

  degree_neg_one : ∀ [Zoom], ∀note E, ∀ {p} {u : KV 4 → E},
    Harmonic u → Note p (-1) u → 0 ≤ p → ∃ c, ∀ x ∈ punctured, u x = (srad x)⁻¹ • c

  degree_one : ∀ [Zoom], ∀note E, ∀ {p} {u : KV 4 → E},
    Harmonic u → Note p 1 u → 0 ≤ p →
    ∃ c : Fin 3 → E, ∀ x ∈ punctured, u x = ∑ i : Fin 3, x i.succ • c i

  D : ∀ [Zoom], ∀note E, ∀ {p k} {u : KV 4 → E},
    Harmonic u → Note p k u → 0 ≤ p → ∀ i, Harmonic (Cal.D i u)

  solves : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E},
    Note p (k-2) f → 0 ≤ p → Solves p k f (poisson k f)

  eq_poisson : ∀ [Zoom], ∀note E, ∀ {p k} {f u : KV 4 → E},
    Solves p k f u → 0 ≤ p → Set.EqOn u (poisson k f) punctured

  price_poisson : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {q : ℝ},
    Note p (k-2) f → 0 ≤ p → InTune (k-2) q f → InTune k q (poisson k f)

  poisson_add : ∀ [Zoom], ∀note E, ∀ {p k} {f g : KV 4 → E},
    Note p (k-2) f → Note p (k-2) g → 0 ≤ p →
    poisson k (f + g) = poisson k f + poisson k g

  poisson_linear : ∀ [Zoom], ∀note E, ∀note F, ∀ {p k} {f : KV 4 → E},
    Note p (k-2) f → 0 ≤ p → ∀ (L : E →ₗ[K] F) (x : KV 4),
    poisson k (fun y => L (f y)) x = L (poisson k f x)

  poisson_action : ∀ [Zoom], ∀note E, ∀ {p k} {f : KV 4 → E} {Q : KMat 3 3},
    Note p (k-2) f → 0 ≤ p → Qᵀ * Q = 1 →
    ∀ x, poisson k (fun y => f (action Q y)) x = poisson k f (action Q x)

  poisson_congr : ∀ [Zoom], ∀note E, ∀ {k} {f g : KV 4 → E},
    Set.EqOn f g punctured → poisson k f = poisson k g

  lifts_poisson : ∀ [Zoom], ∀note E, ∀page X,
      ∀ {U : Set X} {p k} {f : X → KV 4 → E} {q : ℝ},
    0 ≤ p → (∀ u ∈ U, Note p (k-2) (f u)) → (∀ u ∈ U, InTune (k-2) q (f u)) →
    LiftsOn (Function.uncurry f) (U ×ˢ punctured) →
    LiftsOn (fun v => poisson k (f v.1) v.2) (U ×ˢ punctured)

  arc_poisson : ∀ [Zoom], ∀note E, ∀ {p k} {f : K → KV 4 → E} {q : ℝ},
    0 ≤ p → (∀ t ∈ delta, Note p (k-2) (f t)) → (∀ t ∈ delta, InTune (k-2) q (f t)) →
    (∀ x ∈ punctured, Arc (fun t => f t x)) →
    ∀ x ∈ punctured, Arc (fun t => poisson k (f t) x)

export PoissonTheory
  (euler_radial lap_polar lap_action poisson_congr lifts_poisson arc_poisson)
namespace Harmonic
export PoissonTheory
  (homogeneous euler_eq degree note_zero degree_zero degree_neg_one degree_one D)
end Harmonic
namespace Solves
export PoissonTheory (eq_poisson)
end Solves
end Tip

namespace Note
open Tip
export Tip.PoissonTheory (solves price_poisson poisson_add poisson_linear poisson_action)

variable [PoissonTheory] [Zoom] {E R : Type} [AddCommGroup E]
  [Module K E] [Prices E] [Arcs E] [Cart E] [Reps E R]
  [AddCommGroup R] [Module ℝ R] [RepsCart E R]
  {p : ℝ} {k : ℤ} {f g : KV 4 → E}

lemma poisson_neg (hf : Note p (k-2) f) (hp : 0 ≤ p) :
    poisson k (-f) = -poisson k f :=
  funext (hf.poisson_linear hp (-LinearMap.id))

lemma poisson_sub [EarTheory] (hf : Note p (k-2) f) (hg : Note p (k-2) g) (hp : 0 ≤ p) :
    poisson k (f - g) = poisson k f - poisson k g := by
  have hneg : Note p (k-2) (-g) := hg.neg
  rw [sub_eq_add_neg, hf.poisson_add hneg hp, hg.poisson_neg hp, sub_eq_add_neg]

lemma poisson_smul (hf : Note p (k-2) f) (hp : 0 ≤ p) (c : K) :
    poisson k (c • f) = c • poisson k f :=
  funext (hf.poisson_linear hp (c • LinearMap.id))

end Note

namespace Tip

class NoteElliptic : Prop where
  jet : ∀ [Zoom], ∀note E, ∀ {p k} {u : KV 4 → E} {q : ℝ},
    Note p k u → 0 ≤ p → InTune k q u → InTune (k-2) q (lap u) →
    ∀ x ∈ punctured, ∀ s : ℝ, ExactPrice (-s) (srad x) →
    ∀ n ≤ 2, ∀ v : Fin n → KV 4, Price 0 v →
    Price (q + (-(k:ℝ) + n)*s) (iterZ n u x v)
  grad : ∀ [Zoom], ∀note E, ∀ {p k} {u : KV 4 → E} {q : ℝ},
    Note p k u → 0 ≤ p → InTune k q u → InTune (k-2) q (lap u) →
    ∀ i, InTune (k-1) q (Cal.D i u)
  hess : ∀ [Zoom], ∀note E, ∀ {p k} {u : KV 4 → E} {q : ℝ},
    Note p k u → 0 ≤ p → InTune k q u → InTune (k-2) q (lap u) →
    ∀ i j, InTune (k-2) q (Cal.D i (Cal.D j u))
end Tip

namespace Note
export Tip.NoteElliptic (jet grad hess)
end Note

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
