module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.CompactKernelsForParametrix
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.LocalFourierGaugeOnHorizontalPlots
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Glass
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Screen.Scope


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify

/-- Cell fields observed over one stroke. -/
structure Tape where
  a : ℝ
  b : ℝ
  dom : Set R3
  Z : ℝ → Pair
  u : ℝ → R3 → R3

section

open Brush
variable (p : TierBudgets)

def Op.radius : Op → ℝ
  | .talk => p.b ^ (0.8 : ℝ)
  | .shear _ => p.E⁻¹
  | _ => p.mist

def Op.amp : Op → Bool
  | .shear (.amplify _) => true
  | _ => false

def Op.isY : Op → Bool
  | .heat | .finish => true
  | _ => false

def Op.fee (o : Op) : ℝ :=
  if o.amp then p.E ^ (-0.9 : ℝ) else p.E ^ (-19 : ℝ)

def Op.offset (o : Op) (d : R3) : Prop :=
  ‖d‖ ≤ 100 ∧ (o.amp = true → d 1 = 0 ∧ d 2 = 0)

/-- The working ceiling for the pair: looser during a load scrub. -/
def temp (load : Bool) : ℝ :=
  if load then p.E ^ (3 : ℕ) else p.D ^ (-0.08 : ℝ)

namespace Tape

/-- Family of kernels indexed by center, start and stop time. -/
abbrev Fog := R3 → ℝ → ℝ → R3 → ℝ

variable {p : TierBudgets} (d : Tape)

abbrev I := Icc d.a d.b

def Room (X : R3) : Prop := ball X 200 ⊆ d.dom

/-- Difference from leading convolution through time t; j selects m or W. -/
def residue (g : Fog) (X : R3) (t : ℝ) (j : Bool) (x : R3) : R3 :=
  (d.Z t).get j x - act (g X d.a t) ((d.Z d.a).get j) x

variable (p)
/-- Raw transcript: no spectral gauges. -/
structure Raw (o : Op) (load : Bool) (g : Fog) : Prop where
  time : d.b - d.a ∈ Icc 0 1
  spatial {t} (ht : t ∈ d.I) (j) : ContDiffOn ℝ 2 ((d.Z t).get j) d.dom
  curl_eq {t} (ht : t ∈ d.I) : EqOn (curl (d.Z t).m) (d.Z t).W d.dom

  bound {t} (ht : t ∈ d.I) (j) {x} (hx : x ∈ d.dom) :
    ‖(d.Z t).get j x‖ ≤ temp p load
  «global» (ho : o ≠ .finish) {t} (ht : t ∈ d.I) (j) : ContDiff ℝ 2 ((d.Z t).get j)
  global_u (ho : o ≠ .finish) {t} (ht : t ∈ d.I) : ContDiff ℝ 1 (d.u t)

  kernel {X} (hX : d.Room X) {t} (ht : t ∈ d.I) {s} (hs : s ∈ Icc d.a t) :
    Wash (g X s t) (o.radius p) 1 ∧
    ∫ w, g X s t w = 1

  scrub (ho : o = .scrub) {X} (hX : d.Room X) :
    Wash (g X d.a d.b - p.washK) p.mist (p.T ^ (-0.9 : ℝ)) ∧
    Fine p (g X d.a d.b)

  heat (ho : o.isY) {X} (hX : d.Room X)
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {f : R3 → E} {x L} (hL : 0 ≤ L)
      (hf : ∀ y ∈ ball x p.mist, ∀ z ∈ ball x p.mist,
        ‖f y - f z‖ ≤ L * ‖y - z‖) :
    ‖act (g X d.a d.b) f x - p.heatY f x‖ ≤ p.T ^ (-0.9 : ℝ) * L

  joint {X} (hX : d.Room X) {t} (ht : t ∈ d.I) :
    ContinuousOn
      (fun z => act (g X z.1 t) (fun y => cross (d.u z.1 y) ((d.Z z.1).W y)) z.2)
      (Icc d.a t ×ˢ closedBall X 100)

  coarse {X} (hX : d.Room X) {t} (ht : t ∈ d.I) (j) {x} (hx : o.offset (x - X)) :
    ‖d.residue g X t j x‖ ≤ o.fee p
  response (ho : o.amp = false) {X} (hX : d.Room X) {t} (ht : t ∈ d.I)
      {x} (hx : ‖x - X‖ ≤ 100) :
    ‖d.residue g X t false x -
        ∫ s in d.a..t, act (g X s t) (fun y => cross (d.u s y) ((d.Z s).W y)) x‖ ≤
      p.V ^ (-0.0001 : ℝ)

  -- Simple endpoint bounds; after scrub restart W from just m.
  bound_step {X} (hX : d.Room X) (j) {M}
      (h : ∀ y ∈ ball X 1, ‖(d.Z d.a).get j y‖ ≤ M) :
    ‖(d.Z d.b).get j X‖ ≤ M + 1
  bound_scrub (ho : o = .scrub) {X} (hX : d.Room X) {M}
      (h : ∀ y ∈ ball X 1, ‖(d.Z d.a).m y‖ ≤ M) (j) :
    ‖(d.Z d.b).get j X‖ ≤ p.tierBudget 210000 * (M + 1)

end Tape
end

/-! ## Spectral estimates

Point-centered propagation: one marked plot and a single gauge. Even a location-sensitive
weight can be handled by taking overlapping regions and invoking the rule twice; you don't
have to define a weight varying with position. During communication the inner pressure
integral can reach across many rows, so one rule is reserved for propagation at two prices:
one common and one seat-specific, paying an extra factor only on the velocity input.
-/

section
open VortexLayer.Spec

def Pair.Cost (z : Pair) (w : Weight) (m : Mark) (X : R3) (H : ℝ) : Prop :=
  ∀ j, Bound w m X (z.get j) H

/-- Reach for a stroke, in cells; talk may use larger y displacements. -/
def Op.reach (o : Op) (p : TierBudgets) (X : R3) : Set R3 :=
  {x | ‖x - X‖ ≤ p.V ^ (0.645 : ℝ) ∧ (o ≠ .talk → |x 1 - X 1| ≤ p.V ^ (0.095 : ℝ))}

def Op.mark (o : Op) (m : Mark) : Prop :=
  (o = .scrub ∨ o.amp = true) → m = .x

namespace Tape

variable (p : TierBudgets)

def priceOK (H : ℝ) : Prop :=
  H ∈ Icc (p.D ^ (-0.1 : ℝ)) (p.E ^ (0.1 : ℝ))

variable (d : Tape)

/-- Full transcript. The additional (spectral) conclusions are not required during load. -/
structure Report (o : Op) (load : Bool) (g : Fog) : Prop extends d.Raw p o load g where

  propagate (hl : load = false) {m} (hm : o.mark m) {X} (hr : o.reach p X ⊆ d.dom)
      {w} (hw : Nice p w) {H} (hp : priceOK p H)
      (ha : ∀ x ∈ o.reach p X, (d.Z d.a).Cost w m x H) {t} (ht : t ∈ d.I) :
    (d.Z t).Cost w m X (2 * H) ∧
    (Bound w m X (d.u t) (p.tierBudget 229000 * p.E ^ (-27 : ℝ) * H)) ∧
    (∀ j, Bound w m X (d.residue g X t j) (p.E ^ (-0.5 : ℝ)))
  seat (hl : load = false) (ho : o = .talk)
      {m X} (hr : o.reach p X ⊆ d.dom) {w u} (hw : Nice p w) (hu : Nice p u)
      (hc : Cheaper u w (p.E ^ 27 * p.b ^ 105))
      {H} (hp : priceOK p H) (hb : H ≤ p.b ^ (-102 : ℝ))
      (ha : ∀ x ∈ o.reach p X, (d.Z d.a).Cost w m x H)
      (ha' : ∀ x ∈ Op.heat.reach p X, (d.Z d.a).Cost u m x H)
      {t} (ht : t ∈ d.I) :
    (d.Z t).Cost u m X (2 * H)

  create_x (hl : load = false) (ho : o = .scrub)
      {X} (hr : o.reach p X ⊆ d.dom) {w} (hw : Nice p w)
      (hc : Allows w (p.tierBudget 159995 * p.scrubK)) :
    (d.Z d.b).Cost w .x X (p.D ^ (-0.1 : ℝ))
  create_y (hl : load = false) (ho : o = .scrub ∨ o.isY = true)
      {X} (hr : o.reach p X ⊆ d.dom) {w} (hw : Nice p w)
      (hc : Allows w (p.tierBudget 159995 * p.scrubB)) :
    (d.Z d.b).Cost w .y X (p.D ^ (-0.1 : ℝ))

def Good (o : Op) (load : Bool) : Prop := ∃ g, d.Report p o load g

end Tape
end

/-! ## Obtaining a transcript

Uses screen pose and trajectory in physical variables.
In the impulse equation use the Cartan-form self forcing (`vel × curl m`).
-/

namespace Screen

variable {p : TierBudgets}

def pair (S : Screen) (s : Setting p) (F : Motion) (m : ℝ → R3 → R3) (t : ℝ) : Pair where
  m X := (p.a * s.h ^ 3)⁻¹ • transp (S.D F t X) (m t (S.place F t X))
  W X := p.a⁻¹ • (S.D F t X).inverse (curl (m t) (S.place F t X))

def vec (S : Screen) (F : Motion) (v : ℝ → R3 → R3) : ℝ → R3 → R3 :=
  fun t X => (S.D F t X).inverse (v t (S.place F t X))

end Screen

structure Projector where
  S : Screen
  F : Motion
  L : ℝ
  a : ℝ
  b : ℝ
  m : ℝ → R3 → R3

namespace Projector
variable {p : TierBudgets} (r : Projector)

def vel : ℝ → R3 → R3 := fun t => biotSavart r.L (curl (r.m t))

def tape (s : Setting p) : Tape where
  a := r.a
  b := r.b
  dom := r.S.dom
  Z := r.S.pair s r.F r.m
  u := r.S.vec r.F r.vel

abbrev I := Icc r.a r.b

/-- Good part of the ambient (only needs high spatial regularity on chart), and
defects there. -/
structure Driven (p : TierBudgets) (ν : ℝ) (v err : ℝ → R3 → R3) : Prop where
  visc : |p.V ^ 2 * ν - 1| ≤ p.V ^ (-0.001 : ℝ)
  reg : CxRPer 2 r.L v r.I

  jet {t} (ht : t ∈ r.I) (k) {X} (hX : X ∈ r.S.dom) :
    JetBoundAt k 2 (p.tierBudget 229000)⁻¹ (v t) (r.S.place r.F t X)
      (p.T ^ (-0.98 : ℝ) / p.V)
  err_reg : CxRPer 1 r.L err r.I
  err_tiny {t} (ht : t ∈ r.I) {X} (hX : X ∈ r.S.dom) :
    ‖err t (r.S.place r.F t X)‖ + ‖curl (err t) (r.S.place r.F t X)‖ ≤
      (p.bond 155100)⁻¹
  impulse : Impulses (fun _ => ν) (r.F.velocity + v)
    (fun t x => cross (r.vel t x) (curl (r.m t) x) + err t x) r.m r.I

/-- The physical hypotheses to read one stroke. `bound` and `speed` are prior estimates. -/
structure Valid (s : Setting p) (o : Op) (load : Bool)
    : Prop extends Screen.Regular r.S s.h where
  L : r.L ∈ Icc 1 (p.tierBudget 299000)
  time : r.b - r.a ∈ Icc 0 1
  pose : o.Shows s r.S r.F r.a r.b
  isLoad : load = true → o = .scrub
  cart (ho : o ≠ .finish) : r.S = cart p s.h
  reg : CxPer 3 r.L r.m r.I
  crude {t} (ht : t ∈ r.I) : bcNorm 3 (r.m t) ≤ p.tierBudget 299000
  driven : ∃ ν v err, r.Driven p ν v err

  bound {t} (ht : t ∈ r.I) (j) {X} (hX : X ∈ r.S.dom) :
    ‖((r.tape s).Z t).get j X‖ ≤ temp p load
  speed {t} (ht : t ∈ r.I) {X} (hX : X ∈ r.S.dom) :
    let w := r.vel t ∘ r.S.place r.F t
    ‖w X‖ + ‖fderiv ℝ w X‖ ≤
      temp p load * (p.D ^ (-0.01 : ℝ)) * s.N0 / p.V

end Projector

def Records (p : TierBudgets) : Prop :=
  ∀ {s : Setting p}, LegalPath s →
    ∀ {r : Projector} {o load}, r.Valid s o load → (r.tape s).Good p o load

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
