module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Distribution and microlocal calculus

Interface for use e.g. in Hi/Hj. Real scalar field, finite-dimensional
spaces and Haar volumes throughout; wave front is symmetric even for
complex targets.

`Transverse` and `Averageable` are the hypotheses for representation-level
pullbacks and partial integrations, respectively. Hyper versions need not
seek estimates uniform on the representatives (nor all-orders internal
cleanliness) except for that use of these operations which requires them
to make sense in the first place.

Also define the point variant of wavefront cleanliness, `PClean`, using
tests with halo support. On an open set of covectors this criterion implies
`HClean`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Ultra Stab.Laser
open scoped Topology ContDiff FastInstances FastInstances.Normed

section

variable {E D F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Test with halo support and bounded jets. -/
structure HaloTest (a : Hy (E → F)) (x : E) : Prop where
  support : ∀ s ∈ 𝓝 x, Ev (Test a s)
  bound : ∀ y : Hy E, ∀ k, jnorm k a y ≲ 1

/-- Positive frequency wave. -/
def wave (K t : ℝ) := Complex.exp (Complex.I * (K : ℂ) * (t : ℂ))

/-- Average/integrate out one variable. -/
def avg [MeasureSpace D] (s : Set D) (f : E × D → F) (x : E) : F :=
  ∫ t in s, f (x,t)

variable [MeasureSpace E] [MeasureSpace D]

/-- Point halo wavefront criterion. -/
structure PClean (u : Hy (Sq (E → F))) (x : E) (ξ : E →L[ℝ] ℝ) : Prop where
  db : DB .base u x 1
  ne : ξ ≠ 0
  rapid : ∀ (σ : Scale) ⦃η : Hy (E →L[ℝ] ℝ)⦄, Near (𝓝 ξ) η →
    ∀ ⦃a : Hy (E → F →L[ℝ] ℂ)⦄, HaloTest a x →
      ‖pair u (fun y => wave σ.K (η y) • a y)‖ ≺[σ.poly] 1

/-- Internally smooth locally. -/
def HSmooth (u : Hy (Sq (E → F))) (x : E) : Prop :=
  ∃ s ∈ 𝓝 x, Ev (∀ y ∈ s, Smooth u y)

/-- Pullback is well defined on these representatives. -/
structure Transverse (u : Sq (D → F)) (f : E → D) (x : E) : Prop where
  sm : Sm f x
  weak : Weak u (f x)
  vertical : ∀ η : D →L[ℝ] ℝ, η ≠ 0 → η.comp (fderiv ℝ f x) = 0 → RF u (f x) η

/-- Transversality for hyper-distributions. -/
structure HTransverse (u : Hy (Sq (D → F))) (f : Hy (E → D)) (f₀ : E → D)
    (x : E) : Prop where
  cnear : CNear f f₀ x
  loc : ∃ s ∈ 𝓝 x, Ev (∀ y ∈ s, Transverse u f y)
  db : DB .base u (f₀ x) 1
  vertical : ∀ η : D →L[ℝ] ℝ, η ≠ 0 → η.comp (fderiv ℝ f₀ x) = 0 →
    HClean u (f₀ x) η

/-- Average over compact s is well defined on these representatives. -/
structure Averageable (u : Sq (E × D → F)) (s : Set D) (x : E) : Prop where
  compact : IsCompact s
  weak : ∀ t ∈ s, Weak u (x,t)
  vertical : ∀ t ∈ frontier s, ∀ η : D →L[ℝ] ℝ, η ≠ 0 →
    RF u (x,t) ((0 : E →L[ℝ] ℝ).coprod η)

/-- Average for hyper-distributions. -/
structure HAverageable (u : Hy (Sq (E × D → F))) (s : Set D) (x : E) : Prop where
  loc : ∃ U ∈ 𝓝 x, Ev (∀ y ∈ U, Averageable u s y)
  db : ∀ t ∈ s, DB .base u (x,t) 1
  vertical : ∀ t ∈ frontier s, ∀ η : D →L[ℝ] ℝ, η ≠ 0 →
    HClean u (x,t) ((0 : E →L[ℝ] ℝ).coprod η)

/-- Countable cofinality, e.g. base or polynomial budget. -/
def DCountable (b : Budget) : Prop :=
  ∃ f : ℕ → Hy ℝ, (∀ n, f n ≲[b] 1) ∧ ∀ c : Hy ℝ, c ≲[b] 1 → ∃ n, Ev (c ≤ f n)

end

/-! ## Calculus API -/

scoped macro:lead "∀ₙ " E:ident ", " t:term : term =>
  `(∀ {$E : Type} [NormedAddCommGroup $E] [NormedSpace ℝ $E]
      [FiniteDimensional ℝ $E], $t)

scoped macro:lead "∀ₘ " E:ident ", " t:term : term =>
  `(∀ₙ $E, ∀ [MeasureSpace $E] [BorelSpace $E]
      [Measure.IsAddHaarMeasure (volume : Measure $E)], $t)

class Calculus : Prop where
  -- Realization and gluing
  realizes : ∀ₘ E, ∀ₙ F, ∀ {s : Set E} {L : (E → F →L[ℝ] ℝ) → ℝ},
    ContinuousTest L s → IsOpen s →
    (∀ x ∈ s, Weak (realize L s) x) ∧ (∀ a, Test a s → pair (realize L s) a = L a)
  dotRealizes : ∀ₘ E, ∀ {I : Type} [Fintype I] {s : Set E} {L : (E → I → ℝ) → ℝ},
    ContinuousTest L s → IsOpen s →
    (∀ x ∈ s, Weak (dotRealize L s) x) ∧ (∀ a, Test a s → dotPair (dotRealize L s) a = L a)
  glue : ∀ₘ E, ∀ₙ F, ∀ {s : Set E} (_hs : IsOpen s) (u : E → Sq (E → F)),
    (∀ x ∈ s, Weak (u x) x) →
    (∀ x ∈ s, ∀ᶠ y in 𝓝 x, u x =ᵈ[y] u y) →
    ∃ v : Sq (E → F), ∀ x ∈ s, v =ᵈ[x] u x

  -- Regularization
  reg_cd : ∀ₘ E, ∀ₙ F, ∀ (u : Sq (E → F)) [RIdx], ContDiff ℝ ∞ (reg u)
  reg_same : ∀ₘ E, ∀ₙ F, ∀ {u : Sq (E → F)} {x}, Weak u x → reg u =ᵈ[x] u
  reg_rf : ∀ₘ E, ∀ₙ F, ∀ {u : Sq (E → F)} {x ξ}, Clean u x ξ → RF (reg u) x ξ

  -- Empty wave front
  smooth_of_clean : ∀ₘ E, ∀ₙ F, ∀ {u : Sq (E → F)} {x}, Weak u x →
    (∀ ξ, ξ ≠ 0 → Clean u x ξ) → Smooth u x
  tends_of_rf : ∀ₘ E, ∀ₙ F, ∀ {u : Sq (E → F)} {x}, Weak u x →
    (∀ ξ, ξ ≠ 0 → RF u x ξ) → TendsCAt ∞ tail @u (value u) x
  value_cb : ∀ₘ E, ∀ₙ F, ∀ {u : Hy (Sq (E → F))} {x}, HSmooth u x → DB .base u x 1 →
    (∀ ξ, ξ ≠ 0 → HClean u x ξ) → CB .base (value u) x 1

  -- Pullbacks
  pull_weak : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u : Sq (D → F)} {f : E → D} {x},
    Transverse u f x → Weak (u ∘ f) x
  pull_same : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u v : Sq (D → F)} {f : E → D} {x},
    Transverse u f x → Transverse v f x → u =ᵈ[f x] v →
      u ∘ f =ᵈ[x] v ∘ f
  pull_rf : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u : Sq (D → F)} {f : E → D} {x ξ},
    Transverse u f x → ξ ≠ 0 →
      (∀ η : D →L[ℝ] ℝ, η.comp (fderiv ℝ f x) = ξ → RF u (f x) η) →
        RF (u ∘ f) x ξ
  pull_clean : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u : Sq (D → F)} {f : E → D} {x ξ},
    Transverse u f x → ξ ≠ 0 →
      (∀ η : D →L[ℝ] ℝ, η.comp (fderiv ℝ f x) = ξ → Clean u (f x) η) →
        Clean (u ∘ f) x ξ
  pull_db : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u : Hy (Sq (D → F))} {f : Hy (E → D)} {f₀ x},
    HTransverse u f f₀ x → DB .base (u ∘ f) x 1
  pull_hclean : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u : Hy (Sq (D → F))} {f : Hy (E → D)} {f₀ x ξ},
    HTransverse u f f₀ x → ξ ≠ 0 →
      (∀ η : D →L[ℝ] ℝ, η.comp (fderiv ℝ f₀ x) = ξ → HClean u (f₀ x) η) →
        HClean (u ∘ f) x ξ
  pull_submersion : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {b} {u : Hy (Sq (D → F))} {f : Hy (E → D)}
      {f₀ : E → D} {x} {r : Hy ℝ},
    DB b u (f₀ x) r → CNear f f₀ x → Function.Surjective (fderiv ℝ f₀ x) →
      DB b (u ∘ f) x r

  -- Averaging
  avg_weak : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u : Sq (E × D → F)} {s x},
    Averageable u s x → Weak (avg s u) x
  avg_same : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u v : Sq (E × D → F)} {s x},
    Averageable u s x → Averageable v s x → (∀ t ∈ s, u =ᵈ[(x,t)] v) →
      avg s u =ᵈ[x] avg s v
  avg_rf : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u : Sq (E × D → F)} {s x} {ξ : E →L[ℝ] ℝ},
    Averageable u s x → ξ ≠ 0 →
    (∀ t ∈ s, RF u (x,t) (ξ.coprod 0)) →
    (∀ t ∈ frontier s, ∀ η, RF u (x,t) (ξ.coprod η)) →
      RF (avg s u) x ξ
  avg_clean : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u : Sq (E × D → F)} {s x} {ξ : E →L[ℝ] ℝ},
    Averageable u s x → ξ ≠ 0 →
    (∀ t ∈ s, Clean u (x,t) (ξ.coprod 0)) →
    (∀ t ∈ frontier s, ∀ η, Clean u (x,t) (ξ.coprod η)) →
      Clean (avg s u) x ξ
  avg_db : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u : Hy (Sq (E × D → F))} {s x},
    HAverageable u s x → DB .base (avg s u) x 1
  avg_hclean : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ {u : Hy (Sq (E × D → F))} {s x} {ξ : E →L[ℝ] ℝ},
    HAverageable u s x → ξ ≠ 0 →
    (∀ t ∈ s, HClean u (x,t) (ξ.coprod 0)) →
    (∀ t ∈ frontier s, ∀ η, HClean u (x,t) (ξ.coprod η)) →
      HClean (avg s u) x ξ

  -- Slicing formulas in the transverse case throughout
  pair_slice : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ₙ G,
    ∀ {u : Sq (E × D → F)} {a : E × D → F →L[ℝ] G} {s},
    Test a s →
    (∀ p ∈ s, Transverse u (fun x => (x,p.2)) p.1) →
    Continuous (fun t => pair (fun x => u (x,t)) (fun x => a (x,t))) ∧
    pair u a = ∫ t, pair (fun x => u (x,t)) (fun x => a (x,t))

  pair_avg_slice : ∀ₘ E, ∀ₘ D, ∀ₙ F, ∀ₙ G,
    ∀ {u : Sq (E × D → F)} {a : E → F →L[ℝ] G} {U} {s : Set D},
    IsCompact s → Test a U →
    (∀ x ∈ U, ∀ t ∈ s, Transverse u (fun y => (y,t)) x) →
    ContinuousOn (fun t => pair (fun x => u (x,t)) a) s ∧
    pair (avg s u) a = ∫ t in s, pair (fun x => u (x,t)) a

  avg_db_slice : ∀ₘ E, ∀ₘ D, ∀ₙ F,
    ∀ {u : Hy (Sq (E × D → F))} {b} {s : Set D} {x} {r : Hy ℝ},
    DCountable b → IsCompact s →
    (∃ U ∈ 𝓝 x, Ev (∀ y ∈ U, ∀ t ∈ s, Transverse u (fun z => (z,t)) y)) →
    (∀ t : Hy D, Ev (t ∈ s) → DB b (fun y => u (y,t)) x r) →
    DB b (avg s u) x r

  -- Bounds when reps vanish at boundary
  avg_db_interior : ∀ₘ E, ∀ₘ D, ∀ₙ F,
    ∀ {u : Hy (Sq (E × D → F))} {b} {s : Set D} {x} {r : Hy ℝ},
    IsCompact s →
    (∀ t ∈ s, DB b u (x,t) r) →
    (∀ t ∈ frontier s, ∃ U ∈ 𝓝 (x,t), Ev (∀ [RIdx], ∀ p ∈ U, u p = 0)) →
    DB b (avg s u) x r

namespace ContinuousTest
export Calculus (realizes dotRealizes)
end ContinuousTest

namespace Weak
export Calculus (reg_same smooth_of_clean tends_of_rf)
end Weak

namespace Clean
export Calculus (reg_rf)
end Clean

namespace HSmooth
export Calculus (value_cb)
end HSmooth

namespace Transverse
export Calculus (pull_weak pull_same pull_rf pull_clean)
end Transverse

namespace HTransverse
export Calculus (pull_db pull_hclean)
end HTransverse

namespace DB
export Calculus (pull_submersion)
end DB

namespace Averageable
export Calculus (avg_weak avg_same avg_rf avg_clean)
end Averageable

namespace HAverageable
export Calculus (avg_db avg_hclean)
end HAverageable

export Calculus (glue reg_cd pair_slice pair_avg_slice avg_db_slice avg_db_interior)

-- Instance on product volumes (for use under `open Distr`).

scoped instance {E D : Type}
    [AddGroup E] [TopologicalSpace E] [MeasureSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [SFinite (volume : Measure E)]
    [MeasurableAdd E]
    [AddGroup D] [TopologicalSpace D] [MeasureSpace D]
    [Measure.IsAddHaarMeasure (volume : Measure D)] [SFinite (volume : Measure D)]
    [MeasurableAdd D] :
    Measure.IsAddHaarMeasure (volume : Measure (E × D)) :=
  Measure.prod.instIsAddHaarMeasure volume volume

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
