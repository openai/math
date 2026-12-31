module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Dust
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Observe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthNilSheet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcAsymptoticJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FourthAxialComplex

/-!
# Mixed source: proper systems and the informative setting

`Valid`: a mixed burst solving reduced equations with no proper sources;
not necessarily vacuum or even nearby-to-clean (dirty calculation).
`Lit`: clean nominal and first variation before changing gauge.
`Fits`, `DiscBound`: extra hypotheses for leading formulas.

We work in the chart of emission throughout. Mixed coefficients are
squarefree in **signed** slots.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open ER
open Ep (K)

instance : Zero Burst := ⟨⟨0, 0, 0⟩⟩

def Burst.constraint (u : Burst) (i : Slot) : X 4 → Four ℂ :=
  u.b.frozen.linCℂ u.b.g (u.wave {i})

variable [Epoch]

/-- All proper fields at one point in the squarefree differential ring.
The mixed wave at the top subset is *not* put in: it is its source we want. -/
def Burst.germ (u : ℋ Burst) (x : ℋ (X 4)) : Sheet (Nil Slot Germ) :=
  fun i => ⟨fun s =>
    if s = ∅ then Base.germ u.b x i
    else if s = Finset.univ then 0
    else Sheet.wave (fun j => K.jet x (fun y => u.wave s y j)) i⟩

def Burst.OnShell (u : ℋ Burst) (x : ℋ (X 4)) : Prop :=
  ∀ s, s ≠ ∅ → ∀ i : IdS,
    ((Burst.germ u x).F (Diff.jet _ _).nil i).coeff s =
      if s = Finset.univ then -K.jet x (fun y => u.force y i) else 0

structure Valid (e d : ℝ) (n : ℋ Base) (p : ℋ Polar) (u : ℋ Burst) (h : ℝ) : Prop where
  polar : Polar.Ok e d n p
  regular : Base.Regular u.b
  close (x : ℋ (X 4)) (hx : World x) : K.Bd (-1) (u.b.g x - n.g x)
  shape : Burst.Shape e d p u h
  shell (x : ℋ (X 4)) (hx : World x) : Burst.OnShell u x

def Burst.tangent [Cur] (δ : Base) (gain : ℝ) (arc : ℝ → Burst) : Burst where
  b := δ
  wave s := gain • K.pcoeff .arc (fun t => (arc t).wave s) 1
  force := gain • K.pcoeff .arc (fun t => (arc t).force) 1

/-- Differentiation on a tiny arc through actual calculations. -/
structure Motion (e d : ℝ) (p : ℋ Polar) (u v : ℋ Burst)
    (gain : ℋ ℝ) (arc : ℋ (ℝ → Burst)) : Prop where
  cost : K.Bd 100 gain
  valid (t : ℋ ℝ) (ht : K.Bd 0 t) : Valid e d u.b p (arc t) 10
  base_plot (x : ℋ (X 4)) (hx : World x) :
    K.Plot .arc (fun t => (arc t).b.pack x)
  single_plot (i : Slot) (x : ℋ (X 4)) (hx : World x) :
    K.Plot .arc (fun t => (arc t).wave {i} x)
  base (x : ℋ (X 4)) (hx : World x) : K.Negl ((arc 0).b.pack x - u.b.pack x)
  single (i : Slot) (x : ℋ (X 4)) (hx : World x) :
    K.Negl ((arc 0).wave {i} x - u.wave {i} x)
  base_var (x : ℋ (X 4)) (hx : World x) :
    K.Negl (gain • K.pcoeff .arc (fun t => (arc t).b.pack x) 1 - v.b.pack x)
  constraint (i : Slot) (x : ℋ (X 4)) (hx : World x) :
    K.Bd (-0.078 * Ep.b) (gain • K.pcoeff .arc (fun t => (arc t).constraint i x) 1)
  tangent : Ev (v = Burst.tangent v.b gain arc)

structure Lit (e d : ℝ) (p : ℋ Polar) (u v : ℋ Burst) (w : ℋ Window) : Prop where
  valid : Valid e d u.b p u 0.006
  window : Window.Ok p u.b v.b w
  constraint (i : Slot) (x : ℋ (X 4)) (hx : World x) :
    K.Bd (-1.976 * Ep.b) (u.constraint i x)
  motion : ∃ gain arc, Motion e d p u v gain arc

/-! ## Leading expressions -/

def readObs [Cur] (p : Polar) (u v : Burst) (w : Window) (a : Bool) : Obs :=
  observe u.b (p.eye a) (w.row (a, true)) v.b w.chart (w.dRow (a, true))

/-- Both incoming discrepancies. Fast signed modulation covector `ξ`
includes the multiplier L. `p` includes already the opposite bias slot.
For a negative fast carrier, conjugate and negate the frequency. -/
def incoming [Cur] (p : Polar) (u v : Burst) (w : Window) (x : X 4) : ℂ :=
  ∑ a : Bool,
    let o := readObs p u v w a
    let ξ := p.L • gradY (p.beta a) ((p.eye a).Y x)
    let q := o.p w.reset x
    (if p.positive a then q ξ else star (q (-ξ))) + Complex.I * (ξ ⬝ᵥ o.δY x)

def calibrate (p : Polar) (u : Burst) (w : Window) (t : Payload)
    (x : X 4) (j : IdS) : ℂ :=
  let dust := columnDust (invTen (u.b.g x)) ((p.eye false).cov x) ((p.eye true).cov x)
    (p.freq false x) (p.freq true x)
  (dust j : ℂ) * ∏ i : Slot,
    turn (p.pos i) (M (p.eye i.1) (w.row i) x) * t i ((p.eye i.1).Y x)

/-- Bounds for sharp discrepancy, at x and along nominal beam rays. -/
structure DiscBound (e d : ℝ) (p : ℋ Polar) (u v : ℋ Burst) (w : ℋ Window)
    (x : ℋ (X 4)) (r : ℝ) : Prop where
  floor : -0.65 ≤ r
  polynomial (a : Bool) (ξ : ℋ (X 3)) (hξ : K.Bd e ξ) :
    K.Sym d r (fun y => (readObs p u v w a).p w.reset y ξ) x
  label (a : Bool) (z : ℋ ℝ) (hz : Ev (|z| ≤ |x 1|)) :
    K.Sym d (r - e) (readObs p u v w a).δY ((p.eye a).atV x z)
  metric (a : Bool) (z : ℋ ℝ) (hz : Ev (|z| ≤ |x 1|)) :
    K.Sym d (r - e) (w.chart.metric u.b v.b) ((p.eye a).atV x z)

/-- The published force channels. -/
abbrev Printout := X 4 → Ink → ℂ

def newForce (s : Printout) (x : X 4) (i : IdS) : ℂ := s x (.new i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
