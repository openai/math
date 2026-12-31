module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Cut
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamGauge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Pure
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

/-!
# Realizing the wave model

See Cd3, Cf, Hj, Xp. Compare an actual station cube with the
probe model through the cap.

* The cube sits over a fixed rendered station, with tape
  the probe page cube plus adjustable-column correction.
* Without stability, if the corrections are tiny and the
  model matches on a suitable finite set of tests, it matches
  throughout the cap.
* At a stable station it suffices to verify a criterion
  detecting the column coefficients in linearized loops.
* In this case, if we have winds realizing the tag response
  through the cube, the match extends to the mode model.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Generic

open Set SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf} {n : ℕ}

/-! ## The actual cube -/

structure Row [Cusp.Engine] (τ σ : Take θ) : Prop where
  P : σ.P = τ.P
  setup : σ.setup = τ.setup
  cut : σ.cut = τ.cut
  damp : σ.damp = τ.damp
  rates : σ.rates = τ.rates
  off : σ.k = 0
  on : σ.On

structure Cast [Cusp.Engine] (τ : Take θ) (a b : Hy Single) (cols : Fin n → Page)
    (σ : HC (Take θ)) (d : HC (V n)) : Prop where
  root : Ev (vertex ∅ σ = τ)
  rows : Ev (OnCube two (Row τ σ))
  table : σ.image ≲g[poly, (Take.brightness θ).box (box two)] 1
  built (i) : Page.Built θ (cols i)
  tape : Ev (OnCube two
    (σ.tape = τ.tape + Page.long θ (pages a b) + Pure.wind cols d))
  regular : Regular two d
  zero : Ev (vertex ∅ d = 0)

/-- Actual realization of a voice through the cube. -/
structure WindCube [Tracks] (τ : Take θ) (v : Voice) (σ : HC (Take θ)) : Prop where
  ok : ∃ r, v.OK τ r
  plays : Ev (OnCube two (σ.Wind v.z (v.tag θ σ.tape) (v.song σ)))
  low (w : ℂ) :
    (v.song σ w).body ≲g[poly, (Body.volume θ (wide τ.P)).box (box two)] 1
  high (w : ℂ) :
    σ.slice 0 (v.song σ w) ≲g[poly,
      (stGauge θ ((θ.S : ℝ) + 2000 * θ.B)).box (box two)] 1

/-! ## Matching -/

/-- Work strictly within the outer cap level 1. -/
def Inside (M : Wedge.Mold) (x : Hy (V 4)) : Prop :=
  ∃ u : ℝ, u ∈ Ioo (-1) 1 ∧ Ev (x ∈ M.cap u)

structure QuietOn (M : Wedge.Mold) (time : Hy ℝ → Prop) (b : Hy (Body θ)) : Prop where
  field {x : Hy (V 4)} : Inside M x → time (x 0) →
    Ev (ContDiffAt ℝ (precision θ) b.u.uncurry x) ∧
    jnorm (precision θ) b.u.uncurry x ≺[poly] 1
  slots {t : Hy ℝ} : time t →
    Ev (ContDiffAt ℝ (precision θ) b.slots t) ∧
    jnorm (precision θ) b.slots t ≺[poly] 1

abbrev Quiet (M : Wedge.Mold) (b : Hy (Body θ)) := QuietOn M (fun _ => True) b

section
variable (τ : Take θ) (M : Wedge.Mold) (a b : Hy Single) (f : Hy Field)
  (cols : Fin n → Page) (σ : HC (Take θ)) (d : HC (V n))

def diff (t : Finset ℕ) : Hy (Body θ) := coef t (σ.body - model τ a b f)

/-- Match on all axes through set t. -/
def Mated (t : Finset ℕ) : Prop :=
  Match t d 0 ∧ ∀ u ⊆ t, Quiet M (diff τ a b f σ u)

/-- Criterion detecting the columns in a leading match-up error. -/
def Detects [Tracks] : Prop :=
  ∀ t ⊆ two, t.Nonempty → (∀ u, u ⊂ t → Mated τ M a b f σ d u) →
    ∀ (y : Hy (V n)) (z : Hy (Song θ)),
      Ev (τ.Loop (Pure.wind cols y) z) →
      z.body ≲g[poly, Body.volume θ univ] 1 →
      Close (coef t d) y →
      Quiet M (diff τ a b f σ t - z.body) →
      Close y 0

end

/-! ## Comparison -/

class CompareAPI [Cusp.Engine] [Tracks] [Stage] [Cut] : Prop where
  pbh {e : Cal.Env} {s : Show e.θ}
    (hs : Rendered e false s) :
    ∃ N, ∀ M : Wedge.Mold, M.Built s.ref →
      ∃ ps : Fin N → Pure.Probe e.θ 0,
        ∀ {a b : Hy Single} {f : Hy Field}
          {n : ℕ} {cols : Fin n → Page}
          {σ : HC (Take e.θ)} {d : HC (V n)},
          Joined s M a b f → Cast s.toTake a b cols σ d →
          Match two d 0 →
          (∀ t ⊆ two, ∀ i, (ps i).read (0, diff s.toTake a b f σ t) ≺[poly] 1) →
          Mated s.toTake M a b f σ d two
  compare {e : Cal.Env} {s : Show e.θ} {M : Wedge.Mold}
      {a b : Hy Single} {f : Hy Field}
      {n : ℕ} {cols : Fin n → Page}
      {σ : HC (Take e.θ)} {d : HC (V n)} :
    Rendered e true s → s.Stable → M.Built s.ref →
    Joined s M a b f → Cast s.toTake a b cols σ d →
    Detects s.toTake M a b f cols σ d →
    Mated s.toTake M a b f σ d two
  mode {e : Cal.Env} {s : Show e.θ} {M : Wedge.Mold}
      {a b : Hy Single} {f : Hy Field}
      {n : ℕ} {cols : Fin n → Page}
      {σ : HC (Take e.θ)} {d : HC (V n)}
      {v : Voice} {da db df : Hy (Cx Field)} :
    Rendered e true s → s.Stable → M.Built s.ref →
    Joined s M a b f → Cast s.toTake a b cols σ d →
    Linked s M a b f v da db df →
    WindCube s.toTake v σ →
    Mated s.toTake M a b f σ d two →
    ∀ w : ℂ, ∀ t ⊆ two,
      QuietOn M (fun (r : Hy ℝ) => r ≲ 1)
        (coef t ((v.song σ w).body - modeModel s.toTake v w da db df))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
