module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllSSOps

/-!
# Gauge equation at the stationary screen

The rough Laplacian Dirichlet problem used alongside stationary screen
inversion (ADS qscreen). Like the square problem we work here in spatial
inversion symmetry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK
open scoped Matrix

section

variable [Zoom]

structure TraceOK (w : ℝ) (a : KS2 → KV 4) : Prop where
  reg : RegularZ w a Set.univ
  even : ∀ n, a (-n) = parity (a n)

structure Forcing (w : ℝ) (f : Vec) (a : KS2 → KV 4) : Prop where
  forcing : VecOK w f
  decay : ∃ q, BoundAF w 0 2.8 q f
  trace : TraceOK w a

structure Dirichlet (p : Pilot) (w : ℝ) (f : Vec) (a : KS2 → KV 4)
    (u : Vec) : Prop extends VecOK w u where
  decay : ∃ q, BoundAF w 0 0.8 q u
  eq_bulk : Set.EqOn (rough p u) f (extAF w)
  eq_trace : ∀ n, u (ring 3 n) = a n

/-- Solve a Dirichlet problem for covectors. -/
def solveVector (p : Pilot) (w : ℝ) (f : Vec) (a : KS2 → KV 4) : Vec :=
  Classical.epsilon (Dirichlet p w f a)

structure DirichletWorks (p : Pilot) (w : ℝ) : Prop where
  dirichlet {f a} :
    Forcing w f a → Dirichlet p w f a (solveVector p w f a)
  unique {f a} {u v : Vec} :
    Dirichlet p w f a u → Dirichlet p w f a v → Set.EqOn u v (extAF w)
  estimate {f a} {u : Vec} :
    Dirichlet p w f a u → ∀ {q}, BoundAF w 0 2.8 q f → BoundS 2 q a →
    BoundAF w 2 0.8 q u
  lifts {I R : Type} [Reps I R] {s : Set I} {f : I → Vec} {a : I → KS2 → KV 4} {q} :
    (∀ i ∈ s, Forcing w (f i) (a i) ∧ BoundAF w 0 2.8 q (f i) ∧ BoundS 2 q (a i)) →
    LiftsOn (Function.uncurry f) (s ×ˢ extAF w) →
    LiftsOn (Function.uncurry a) (s ×ˢ Set.univ) →
    LiftsOn (Function.uncurry (fun i => solveVector p w (f i) (a i))) (s ×ˢ extAF w)
  local_wide {f a} {u : Vec} :
    Dirichlet p w f a u → ∀ {x : KV 4} {b : ℝ}, 7 ≤ srad x → 0 ≤ b →
    Hol f (discAF b x) → Hol u (discAF b x)

end

class DirichletTheory : Prop where
  works : ∀ [Zoom] {p : Pilot} {w : ℝ}, Okay p w → DirichletWorks p w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS
