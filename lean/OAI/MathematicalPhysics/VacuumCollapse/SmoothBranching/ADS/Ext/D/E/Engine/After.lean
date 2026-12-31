module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageSolver

/-!
# More on the axial-era solve

Companion to `Engine.Furnace`. In particular:

* Consequences of just finishing a vacuum step, without any hypotheses
  on the vacuum solve itself (or its suitability for recovery).
* The `solve` and `finish` functions on arcs of inputs.
* Linearization estimates and the linear fixed point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Raw

variable [Zoom] {i ρ : Type} [Finite i] [Finite ρ]

namespace Hearth

variable (h : Hearth i) (f : Furnace i)

/-- The inflation obligations for finishing. -/
structure Steam (R : Space (Aux ρ)) (l : Load) : Prop where
  aura : f.oracle.Aura l (R.tensor h.space)
  aura_bare : f.oracle.Aura .bare (R.tensor h.space)
  mean {y} : h.HasAux R y → h.MetAux R (fun t a => Clock.mean (y t a))
  single (g : Aux ρ → Air → MF) : (∀ t, h.Accepts f .bare (g t)) →
    (h.frame f R).Single
      (fun p => f.dev p.2) (fun p => h.guard p.2) (fun p => Score.Q (g p.1 p.2))

/-- `Lit` minus the vacuum conditions. Appropriate for `finish`. -/
structure Warm (l : Load) : Prop where
  valid : f.oracle.Valid
  cap : 1 ≤ f.cap
  gain : 0 < h.gain
  le : h.gain ≤ f.oracle.w
  full : h.space.Full f.oracle.w
  angle {c} : h.ether c → Lifts (Function.uncurry c)
  ether : f.oracle.ether l ≤ h.ether
  ether_bare : f.oracle.ether .bare ≤ h.ether
  steam {ρ : Type} [Finite ρ] {P : Space (Aux ρ)} :
    P.Full f.oracle.w → h.Steam f P l

/-- Inputs for `finish`. -/
structure Done (l : Load) (g : Air → MF) (y : Air → MP i) : Prop where
  metric : h.Accepts f l g
  has : h.Has y
  symm (a z) : (y a z).IsSymm
  price : Price (f.oracle.floor l) y

/-- Output properties of `finish`. -/
structure Hot (l : Load) (g : Air → MF) (o : Output i) : Prop where
  ready (a θ) : f.oracle.Ready l a (g a + freeze (o.y a) θ)

  y : h.Has o.y
  F : h.Has o.F
  eff : h.Met o.eff
  H : h.Nice f o.H
  J : h.Nice f (fun a => inert (o.J a))
  G (ℓ) : h.Nice f (o.G ℓ)
  V (ℓ) : h.Nice f (fun a => inert (o.V ℓ a))
  session (a) :
    (f.dev a).Session Set.univ f.oracle.Ω f.oracle.w h.gain (h.guard a)
      (Score.Q (g a)) (Furnace.start (Score.Q (g a)) (o.H a))

  heat {p} : Price p o.y →
    (l = .bare ∨ p ≤ min (f.oracle.cost l)
      (min (f.oracle.cost l.prev) (f.oracle.cost l.prev.prev))) →
    Price (p - 10000 * f.oracle.w) (o.F - fun a => inert (Raw.E f.oracle.Λ (g a))) ∧
    (∀ a, Above f.oracle.Ω (p - 100 * f.oracle.w) (o.H a - inert (Score.Q (g a))))
  close {p} : Price p o.y →
    (l = .bare ∨ p ≤ min (f.oracle.cost l)
      (min (f.oracle.cost l.prev) (f.oracle.cost l.prev.prev))) →
    o.Close f.oracle.Ω (p - 20000 * f.oracle.w) (Output.base f.oracle.Λ g)
  pass {c r} : 0 ≤ c → 100 * f.oracle.w ≤ r →
    (∀ a, Above f.oracle.Ω (c + r + 1000 * f.oracle.w) (o.H a - inert (Score.Q (g a)))) →
    h.Passes f c r o

end Hearth

/-- Add a metric as a constant-in-clock correction. -/
def overlay (g : Air → MF) (y : Air → MP i) : Air → MP i :=
  fun a => inert (g a) + y a

/-- Skies of linearizations. -/
def driver (Λ : KC) (g : Air → MF) (y : Air → MP i) : Air → MP i :=
  fun a => Raw.lin Λ (g a) (y a)

/-- Analytic dependence on one parameter. -/
structure Output.OneArc (o : K → Output i) (Ω : Avg.Port) : Prop where
  y : Arc (fun t => (o t).y)
  F : Arc (fun t => (o t).F)
  eff : Arc (fun t => (o t).eff)
  H (a θ z) : z ∈ Ω → Arc (fun t => (o t).H a (θ, z))
  J (a z) : z ∈ Ω → Arc (fun t => (o t).J a z)
  G (ℓ a θ z) : z ∈ Ω → Arc (fun t => (o t).G ℓ a (θ, z))
  V (ℓ a z) : z ∈ Ω → Arc (fun t => (o t).V ℓ a z)

/-- Recurrence for solving against a linear forcing. -/
def Furnace.linearStep (f : Furnace i) (g : Air → MF)
    (u y : Air → MP i) : Air → MP i :=
  fun a => (f.ops a).C (y a) - (f.ops a).T (driver f.oracle.Λ g y a - u a)

/-! ## API -/

local macro "∀warm " i:ident ppSpace h:ident ppSpace f:ident ppSpace l:ident ", " e:term : term =>
  `(∀ [Zoom] {$i : Type} [Finite $i] {$h : Hearth $i} {$f : Furnace $i} {$l : Load},
    Hearth.Warm $h $f $l → $e)

local macro "∀done " i:ident ppSpace h:ident ppSpace f:ident ppSpace l:ident ppSpace g:ident
    ppSpace y:ident ", " e:term : term =>
  `(∀warm $i $h $f $l, ∀ {$g $y}, Hearth.Done $h $f $l $g $y → $e)

local macro "∀lit " i:ident ppSpace h:ident ppSpace f:ident ppSpace l:ident ", " e:term : term =>
  `(∀ [Zoom] {$i : Type} [Finite $i] {$h : Hearth $i} {$f : Furnace $i} {$l : Load},
    Hearth.Lit $h $f $l → $e)

class AfterTheory : Prop where
  hot : ∀done i h f l g y, h.Hot f l g (f.finish l g y)

  steam_finish : ∀warm i h f l, ∀ {ρ : Type} [Finite ρ] {R : Space (Aux ρ)} {g y},
    R.Full f.oracle.w → (∀ t, h.Done f l (g t) (y t)) → h.MetAux R g → h.HasAux R y →
    h.Amplified f R (fun t => f.finish l (g t) (y t))

  stability_finish : ∀done i h f l g y, ∀ {g' y' p},
    h.Done f l g' y' → Price p (g - g') → Price p (y - y') →
    (f.finish l g y).Close f.oracle.Ω (p - 10^5 * f.oracle.w) (f.finish l g' y')

  toggle_finish : ∀done i h f l g y, h.Warm f l.prev →
    (f.finish l g y).Close f.oracle.Ω (f.oracle.cost l - 10^5 * f.oracle.w)
      (f.finish l.prev g y)

  toggle_solve : ∀lit i h f l, h.Lit f l.prev → ∀ {k}, h.Paid f l k →
    (f.solve l k).Close f.oracle.Ω (f.oracle.cost l - 10^5 * f.oracle.w)
      (f.solve l.prev k)

  orbit_solve : ∀lit i h f l, ∀ {k y}, h.Paid f l k →
    h.Wave y → Price (f.oracle.floor l + f.oracle.w) y →
    let v := fun n => (f.step l k)^[n] y
    (∀ n, h.Wave (v n) ∧ Price (f.oracle.floor l) (v n)) ∧ Convs v (f.solve l k).y

  arc_finish : ∀warm i h f l, ∀ {g y},
    Arc g → Arc y → (∀ t ∈ delta, h.Done f l (g t) (y t)) →
    Output.OneArc (fun t => f.finish l (g t) (y t)) f.oracle.Ω

  arc_solve : ∀lit i h f l, ∀ {k},
    Arc k → (∀ t ∈ delta, h.Paid f l (k t)) →
    Output.OneArc (fun t => f.solve l (k t)) f.oracle.Ω

  /-- Comparison with the bare linearization at any suitable reference metric.
  Measures the gain even at a non-bare load. -/
  linearization : ∀done i h f l g y, ∀ {g' y' g₀ p},
    h.Done f l g' y' → (∀ a, f.oracle.Ready l a (g₀ a)) →
    Price p (overlay g y - overlay g' y') →
    Price (p + f.oracle.floor l - 10^5 * f.oracle.w)
      (f.serve l g y - f.serve l g' y' - driver f.oracle.Λ g₀ (overlay g y - overlay g' y'))

  has_driver : ∀warm i h f l, ∀ {g y p},
    h.Accepts f .bare g → h.Has y → (∀ a z, (y a z).IsSymm) → Price p y →
    h.Has (driver f.oracle.Λ g y)

  linear_solve : ∀lit i h f l, ∀ {g u p},
    h.Accepts f .bare g → h.Has u → (∀ a, Clock.mean (u a) = 0) → Price p u →
    let j := f.linearStep g u
    ∃ y, h.Wave y ∧ y = j y ∧ Price (p - f.oracle.w) y ∧
      Convs (fun n => j^[n] 0) y ∧ ∀ n, h.Wave (j^[n] 0)

namespace Hearth.Warm
export AfterTheory (hot steam_finish stability_finish toggle_finish arc_finish linearization
  has_driver)
end Hearth.Warm

namespace Hearth.Lit
export AfterTheory (toggle_solve orbit_solve arc_solve linear_solve)
end Hearth.Lit

/-! ## Helpers -/

namespace Hearth
variable {h : Hearth i} {f : Furnace i} {l : Load} {g : Air → MF} {y : Air → MP i}

theorem Lit.warm (hl : h.Lit f l) : h.Warm f l :=
  { hl with steam := by intro _ _ _ hr; exact { hl.amp hr with } }

theorem Warm.bare (hl : h.Warm f l) : h.Warm f .bare :=
  { hl with
    ether := hl.ether_bare
    steam := by intro _ _ _ hr; exact { hl.steam hr with aura := (hl.steam hr).aura_bare } }

theorem Warm.done_bare (hl : h.Warm f l) (hg : h.Done f l g y) : h.Done f .bare g y :=
  ⟨⟨hg.metric.1, fun a => hl.valid.bare_ready (hg.metric.2 a)⟩, hg.has, hg.symm,
    hg.price.mono (hl.valid.floor_bare _)⟩

theorem Warm.done_prev (hl : h.Warm f l) (hg : h.Done f l g y) : h.Done f l.prev g y :=
  ⟨⟨hg.metric.1, fun a => hl.valid.prev_ready (hg.metric.2 a)⟩, hg.has, hg.symm,
    hg.price.mono (hl.valid.floor_prev _)⟩

theorem Wave.osc (hy : h.Wave y) (a) : Clock.osc (y a) = y a := by
  rw [Clock.osc, hy.mean]
  exact sub_zero _

theorem Lit.wave_fine (hl : h.Lit f l) (hy : h.Wave y) (a) :
    (h.plan a).FineM (y a) := by
  rw [← hy.osc a]
  exact hl.fine hy.has a

variable [Axis.Theory]

theorem Lit.wave_symm (hl : h.Lit f l) (hy : h.Wave y) (a z) : (y a z).IsSymm :=
  hl.symm a (hl.wave_fine hy a).fineM_basic (hy.sliced a) z

theorem Lit.done (hl : h.Lit f l) (hg : h.Accepts f l g) (hy : h.Wave y)
    (hp : Price (f.oracle.floor l) y) : h.Done f l g y :=
  ⟨hg, hy.has, hl.wave_symm hy, hp⟩

theorem Lit.solve_done [BoilerTheory] (hl : h.Lit f l) {k} (hp : h.Paid f l k) :
    h.Done f l k.1 (f.solve l k).y :=
  hl.done hp.metric (hl.ticket hp).graded.y (hl.price_y hp)

end Hearth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
