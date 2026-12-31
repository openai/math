module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallChance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch

/-!
# The soft (radial evolution) channel in emission

In ADS demit, part of the station calculation is for components that
can be fast in the radial coordinate but are slow in all transverse
variables, including time. Use the tangential tests of the equations,
appropriate to evolution along a short radial interval. This file
records a solver and recovery principle.

* The radial coefficient for solving is nonsingular (on tangential fields)
  because the radial covector is non-null. Evolution is from greater
  depth to lesser depth.
* Recovery of the other components uses the Bianchi identity and that
  the solution agrees with legacy data at the upper end.
* In both uses, we work with an increment supported on the work region,
  so upper-end vanishing is encoded in support alone.
* Solving needs more refined widths than recovery. In particular, we
  record a test (`Probe`) giving *endpoint* radial width. It would be too
  costly to use the costliest width of the source along the path.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open Ultra Pict
open scoped ComplexConjugate
variable [Request] [Design] [Forecast] [Zoom]
variable (p : Frame)

/-- Gain available from short length. -/
def gain : ℝ := (p.len - p.tang) / 10

/-- Upper width cost. -/
def cap : ℝ := p.f * c 196

/-- Tangential part. -/
def tt (m : KM) : KM := Matrix.of fun i j =>
  if i = 2 ∨ j = 2 then 0 else m i j

/-- Tests, viewed at a pocket point. -/
def test (f : MF) (u : K4) : KM := tt (Pouch.pullDen p.b f u)

def slice (h : MF) : Prop :=
  ∀ u : K4, p.workX (u 2) → tt (Pouch.pull p.b h u) = Pouch.pull p.b h u

def venue : MF := fun X => (p.b.gCart X).map fun r : K => (r : KC)

structure Fits (f : MF) : Prop where
  symm (X) : (f X).IsSymm
  supp : Function.support f ⊆ p.work
  bounded : ∃ q, Price q f
  lifts : Lifts f
  wide (u) : p.workX (u 2) → p.wake (u 2) (u 3) →
    Hol (f ∘ p.b.pocketChart) (box (fun i => if i = 2 then cap p else p.tang) u)

/-- An upwards closed part of the work region, in pocket coordinates.
Used to recover the missing tests. -/
structure Top (U : Set K4) : Prop where
  work {u} : u ∈ U → p.workX (u 2)
  pos {u} : u ∈ U → 0 ≤ u 2
  thick {u v} : u ∈ U → v 2 = u 2 → High p.tang (v-u) → v ∈ U
  up {u x} : u ∈ U → u 2 ≤ x → p.workX x → Function.update u 2 x ∈ U

def Recover : Prop :=
  ∀ {f U q}, Fits p f → Top p U →
  (∀ u ∈ U, Price q (f (p.b.pocketChart u))) →
  (∀ u ∈ U, Price (q + 2 * gain p) (test p f u)) →
  (∀ u ∈ U, Price q (Raw.div (venue p) f (p.b.pocketChart u))) →
  (∀ u ∈ U, Price (q + gain p) (f (p.b.pocketChart u)))

/-- A sufficiently narrow observation, including for the lower taper.
Variable endpoint on a narrow probe through the work region.
`r`: radial cost. Angular variation at least a little narrower than
the width over which the floor can change. -/
structure Probe (u : K → K4) (r : ℝ) : Prop where
  arc : Arc u
  work : p.workX (u 0 2)
  wake : p.wake (u 0 2) (u 0 3)
  high (t) : t ∈ delta → High (2 * p.dfee) (u t - u 0)
  radial (t) : t ∈ delta → High r (u t 2 - u 0 2)
  edge : Low r p.width
  endpt : Low r (max |u 0 2| (p.neg (u 0 3)))

/-- Width requirement on a family for testing all the way to a probe endpoint.

Also test near the arc in TZY, but with the high transverse cost. In x,
we test only at constant values down the path and with radial probe cost on
the *last* part. -/
def Sends (u : K → K4) (r : ℝ) (f : K → MF) : Prop :=
  ∀ v : K → K4, Arc v →
  (∀ t ∈ delta, ∀ i, i ≠ 2 → High p.tang (v t i - u t i)) →
  ((∃ x, p.workX x ∧ u 0 2 ≤ x ∧ ∀ t ∈ delta, v t 2 = x) ∨
    (∀ t ∈ delta, High r (v t 2 - u 0 2))) →
  Arc (fun t => f t (p.b.pocketChart (v t)))

structure Works (Λ : KC) (sub : MF → MF) : Prop where
  fits {f} : Fits p f → Fits p (sub f)
  slice {f} : Fits p f → slice p (sub f)
  eqn {f u} : Fits p f → p.workX (u 2) → -(p.neg (u 3) / 2) ≤ u 2 →
    test p (Raw.L Λ (venue p) (sub f) + f) u = 0
  taper {f u} : Fits p f → p.workX (u 2) → u 2 ≤ -(p.neg (u 3)) →
    sub f (p.b.pocketChart u) = 0
  add {f g} : Fits p f → Fits p g → sub (f + g) = sub f + sub g
  smul {f} : Fits p f → ∀ a : KC, sub (a • f) = a • sub f
  turn {f g} : Fits p f → Fits p g → ∀ a : Sky,
    f = a.turn.pull g → sub f = a.turn.pull (sub g)
  pair {f g} : Fits p f → Fits p g → (∀ X i j, conj (f X i j) = g X i j) →
    ∀ X i j, conj (sub f X i j) = sub g X i j
  price {f q} : Fits p f → Price q f → Price q (sub f)
  price_top {f U q} : Fits p f → Top p U →
    (∀ u ∈ U, Price q (f (p.b.pocketChart u))) →
    ∀ u ∈ U, Price q (sub f (p.b.pocketChart u))
  arc {f u r} : (∀ t ∈ delta, Fits p (f t)) → Probe p u r → Sends p u r f →
    (∃ q, ∀ t ∈ delta, Price q (f t)) →
    Arc (fun t => sub (f t) (p.b.pocketChart (u t)))
  joint {α U : Type} [Reps α U] {f : α → MF} : (∀ a, Fits p (f a)) → (∃ q, Price q f) →
    Lifts (Function.uncurry f) → Lifts (Function.uncurry (sub ∘ f))
  width {τ : Type} [Finite τ] {f : Line τ} : (∀ k, Fits p (f k)) → (∃ q, Price q f) →
    Lifts (Function.uncurry f) →
    (∀ k u, p.workX (u 2) → p.wake (u 2) (u 3) →
      Hol (fun z : Key τ × K4 => f z.1 (p.b.pocketChart z.2))
        (disc (p.f * c 75) k ×ˢ box (fun i => if i = 2 then p.f * c 74 else p.tang) u)) →
    Width (p.f * c 75) (sub ∘ f)

class Hand [Request] [Design] [Forecast] [Block] where
  sub [Zoom] : Frame → KC → MF → MF
  works [Zoom] {q : Frame} {Λ : KC} : q.Valid → conj Λ = Λ → Price (-(geo q.y)) Λ →
    Works q Λ (sub q Λ)
  recover [Zoom] {q : Frame} : q.Valid → Recover q

export Hand (sub works recover)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft
