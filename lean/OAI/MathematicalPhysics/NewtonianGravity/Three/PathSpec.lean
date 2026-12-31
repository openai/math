module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CK.ArmsSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Contract
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Plug.Inner
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TerminalSpec

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Terminal

open Filter

def Solvable (D : Dim) {A : CB.Alphabet D.d} (E : CB.Engine A)
    (k : Knobs) : Prop :=
  ∀ (S : Setup D) (M speeds) (l : Lab E) (p : Lab.Physical D l)
    (t : TerminalSite D), Lab.Works S k M speeds l p t →
    ∀ (d : D.Dock) (r : CK.Arms D) (micro ch f),
      ChartsSpec S k l.j micro ch →
      r.Spec S k p d →
      Plug.InnerSpec S k l.j d ch f →
        ∃ term, (Terminal.mk t r.rule micro ch term).Spec S k

def Glue : Prop :=
  ∀ D : Dim, ∀ {A : CB.Alphabet D.d} (E : CB.Engine A),
    ∀ᶠ k in hierarchy, Solvable D E k

end OAI.MathematicalPhysics.NewtonianGravity.Three.Terminal

/-!
## Physical wing after delivery

Interface inside the last step of §CK. The input is a delivered WArgs (= physical
params, base and offset in W). Its location is close to a prescribed isolated
start of a trip; the output gives the wave readings and base at apocenter.
By the perturbed-slot results we can compare analytically to that trip.
This file specifies the estimates needed.

Coordinates as in the encounter theorem; in particular sticking positions are
already in flight units.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two Final Filter NC
open scoped Topology FastCore
variable {D : Dim}

namespace CKb

open CK

/-- Deck change at cut. -/
def deckRead (z : D.Inputs × RayCut.Pt D) : D.Inputs × RayCut.Pt D :=
  (z.1, D.deckBase z.2.1, z.2.2)

abbrev Flight (D : Dim) := ℕ → D.WArgs → RayCut.Pt D

namespace Flight

variable (t : TerminalSite D) (I : D.Idx) (k : Knobs) (W : ℕ → Crossing D)
  (a : Access D.d) (f : Flight D) (K : D.Env)

def lift (n) (p : D.WArgs) :=
  ((Arms.args n p).1, f n p)

/-- Wing input near a nominal start, environment in K. -/
structure ValidAt (n : ℕ) (p : D.WArgs) (x : Loc D.d) : Prop where
  env : ((Arms.args n p).1, p.2.1) ∈ K
  patch : x ∈ t.patch a
  near : dist ((Arms.args n p).loc I) (t.start a n x) ≤ scaleL n ^ (-6 * k.A)

def Valid (n : ℕ) (p : D.WArgs) : Prop :=
  ∃ x, ValidAt t I k a K n p x

structure Correct (J : Set (D.Inputs × RayCut.Pt D)) (n : ℕ) (p : D.WArgs) : Prop where
  image : lift f n p ∈ J
  deck_image : deckRead (lift f n p) ∈ J
  deck_state : RayCut.state I a.chart (deckRead (lift f n p)) =
    RayCut.state I a.chart (lift f n p)
  pass : D.Pass I (p.1.1.mass I) (scaleL n)⁻¹ (scaleL n ^ k.A) a.out
    ((W n).emb (Arms.args n p)) (RayCut.state I a.chart (lift f n p))
  symm (g : D.Symmetry) (hg : g.Diag)
      (hv : Valid t I k a K n (g.coords p)) :
    f n (g.coords p) = (g.base (f n p).1, (f n p).2)

/-- Comparison endpoint from the base at W and the nominal isolated readout. -/
def target (n : ℕ) (p : D.WArgs) (x : Loc D.d) : RayCut.Pt D :=
  let y := t.read a n x
  (D.yaw y.2 p.2.1, y.1)

/-- Compare on any analytic test varying WArgs and the nominal start a little,
retaining closeness. -/
def Estimates : Prop :=
  ∀ {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {l : Filter ι} {n : ι → ℕ} {z : ι → E} {v : ι → ℝ}
    {p : ι → E → D.WArgs} {x : ι → E → Loc D.d},
    Tendsto n l atTop →
    (∀ᶠ i in l, ValidAt t I k a K (n i) (p i (z i)) (x i (z i))) →
    AMov l z v p (fun i => scaleL (n i) ^ (-0.5 * k.A)) →
    AMov l z v x (fun i => scaleL (n i) ^ (-0.5 * k.A)) →
    AEst l z v
      (fun i y => (Arms.args (n i) (p i y)).loc I - t.start a (n i) (x i y))
      (fun i => scaleL (n i) ^ (-6 * k.A)) →
    AEst l z v (fun i y => f (n i) (p i y) - target t a (n i) (p i y) (x i y))
      (fun i => scaleL (n i) ^ (-5 * k.A)) ∧
    AEst l z v (fun i y => D.slowData (f (n i) (p i y)).1 - D.slowData (p i y).2.1)
      (fun i => scaleL (n i) ^ (-1 + k.A))

/-- Predictor with a final, fixed NC postprocessing step. Use raw slot predictions. -/
def Computable : Prop :=
  ∃ R : ℕ → Unit → D.Args → D.Box × ℝ → Prop, ∃ post : D.Args → RayCut.Pt D,
  ∃ J : Set D.Args, IsCompact J ∧ (∀ z ∈ J, NCAt post z) ∧
    Predict (k.lo 28500) (k.hi 28500) 100 R ∧
    ∀ᶠ n in atTop, ∀ p, Valid t I k a K n p →
      ∃ y, R n () (Arms.args n p) y ∧ ((Arms.args n p).1, y.1) ∈ J ∧
        post ((Arms.args n p).1, y.1) = f n p

structure Spec : Prop where
  read : ∀ᶠ n in atTop, ∀ x ∈ t.patch a,
    ABound (scaleL n ^ (-0.001 * k.A)) (t.read a n) x
      (scaleL n ^ (0.001 * k.A))
  correct {K : D.Env} (hK : Dim.Bounded I K) :
    ∃ J, IsCompact J ∧ J ⊆ RayCut.dom I a.chart ∧
      ∀ᶠ n in atTop, ∀ p, Valid t I k a K n p → Correct t I k W a f K J n p
  estimates {K : D.Env} (hK : Dim.Bounded I K) : Estimates t I k a f K
  computable {K : D.Env} (hK : Dim.Bounded I K) : Computable t I k a f K

end Flight
end CKb
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## The path at a terminal, using a prescribed intermediate offset (§CK.5)

The first inverse: parametrize by the scaled offset at the seam between
steering and delivery. Use this on:

* a full neighborhood for the inverse itself, to get relative Jacobian
  accuracy even in the narrowest directions;
* the prescribed seam offset for actually reaching the remote cut, with
  arbitrary Q in the unit ball, and X within 0.8 patch radius.

Here X measures the would-be root narrow position; it's not restricted to the
δ scale yet. The scaled offset is (Q, τ/(Mχ) X), with delivery magnification M.

This file specifies the results needed as input to the final inversion.
See `Path.Spec`'s use in `Normalized`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two Final Filter NC
open scoped Topology FastCore
variable {D : Dim}

namespace CKb
open CK

/-- Fixed data shared between modules. -/
structure Kit (D : Dim) where
  S : Setup D
  k : Knobs
  t : TerminalSite D
  rule : Rule D
  mag : ℕ → ℝ
  ch : ℕ → Setting D → D.Charts
  micro : ℕ

namespace Kit
variable (h : Kit D)

def width (n) := h.k.chi n / h.mag n
def delta (n) := h.t.τ n ^ 3 * h.width n
def thin (n) := h.t.τ n / (h.mag n * h.k.chi n)
def tilt (n) := scaleL n ^ (0.019 * h.k.A) * h.k.chi n

/-- Nominal argument for the column. -/
def target (a : Access D.d) (n : ℕ) (s : Setting D) (u : PC D.d) : Loc D.d :=
  (h.t.plant.p, h.rule.full n s a.out + h.width n • u.1, u.2)

def nominal (a : Access D.d) (n : ℕ) (s : Setting D) (u : PC D.d) :
    HyperLabel D.d × ℝ :=
  h.t.read a n (h.target a n s u)

def yaw (a : Access D.d) (n : ℕ) (s : Setting D) (u : PC D.d) : ℝ :=
  s.turn h.k n a.out + h.tilt n * u.1 (s.head.axis a.out) + (h.nominal a n s u).2

end Kit

/-- Physical parameters, base, and PC. -/
abbrev Port (D : Dim) := D.Coords (PC D.d)

/-- To scaled seam offset parameters. -/
def Kit.seam (h : Kit D) (n : ℕ) (p : Port D) : Port D :=
  (p.1, p.2.1, p.2.2.1, h.thin n • p.2.2.2)

/-- Path parametrization. -/
structure Path (D : Dim) where
  /-- Processor offset. Argument: seam offset. -/
  inv : ℕ → Setting D → Port D → D.Z
  /-- Terminal cut and wave readings. Argument: (Q,X). -/
  read : ℕ → Setting D → Port D → RayCut.Pt D

namespace Path

variable (r : Path D) (h : Kit D) (a : Access D.d) (K : D.Env)

/-- Processor offset (argument (Q,X)). -/
def z (n : ℕ) (s : Setting D) (p) := r.inv n s (h.seam n p)

def cut (n : ℕ) (s : Setting D) (p : Port D) :=
  (D.physical n p.1.1 p.1.2, r.read n s p)

def processor (n : ℕ) (s : Setting D) (p : Port D) :=
  (h.ch n s).emb a.out p.1.1 p.1.2 (p.2.1, r.z h n s p)

structure BaseValid (n : ℕ) (s : Setting D) (p : D.ActPt) : Prop where
  setting : s.Ready h.S h.k h.micro n
  near : h.S.Near h.t.j K n (scaleL n ^ (-6.5 * h.k.A)) p.1.1 p.1.2 p.2

def SeamValid (n : ℕ) (s : Setting D) (p : Port D) : Prop :=
  BaseValid h K n s (Dim.baseData p) ∧ ‖p.2.2‖ ≤ 2

structure Valid (n : ℕ) (s : Setting D) (p : Port D) : Prop where
  base : BaseValid h K n s (Dim.baseData p)
  bound : ‖p.2.2.1‖ ≤ 1
  narrow : dist p.2.2.2 a.X ≤ 0.8 * h.t.rad a

structure Correct (J : Set (D.Inputs × RayCut.Pt D)) (C : ℝ)
    (n : ℕ) (s : Setting D) (p : Port D) : Prop where
  unit : (h.ch n s).S p.1.1 p.1.2 p.2.1 ∈
    Set.Icc (C⁻¹ * Plug.normal h.k n) (C * Plug.normal h.k n)
  image : r.cut n s p ∈ J
  deck_image : deckRead (r.cut n s p) ∈ J
  deck_state : RayCut.state h.S.idx a.chart (deckRead (r.cut n s p)) =
    RayCut.state h.S.idx a.chart (r.cut n s p)
  pass : D.Pass h.S.idx (p.1.1.mass h.S.idx) (scaleL n)⁻¹ (scaleL n ^ (100 * h.k.A)) a.out
    (r.processor h a n s p) (RayCut.state h.S.idx a.chart (r.cut n s p))
  symm (g : D.Symmetry) (hg : g.Diag)
      (hv : Valid h a K n s (g.coords p)) :
    r.z h n s (g.coords p) = r.z h n s p ∧
    r.read n s (g.coords p) = (g.base (r.read n s p).1, (r.read n s p).2)
  forward {p'} (hv : Valid h a K n s p')
      (he : Dim.baseData p = Dim.baseData p') (hz : r.z h n s p = r.z h n s p') :
    r.read n s p = r.read n s p'

structure Estimates : Prop where
  inv {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {l : Filter ι} {n : ι → ℕ} {s : ι → Setting D} {x : ι → E} {v : ι → ℝ}
    {p : ι → E → Port D}
    (ht : Tendsto n l atTop)
    (hp : ∀ᶠ i in l, SeamValid h K (n i) (s i) (p i (x i)))
    (hb : AMov l x v (fun i y => Dim.baseData (p i y)) (fun i => scaleL (n i) ^ (-6.5 * h.k.A)))
    (hu : AMov l x v (fun i y => (p i y).2.2) 1) :
    AEst l x v (fun i y => r.inv (n i) (s i) (p i y) - (pairsPC _).symm (p i y).2.2)
      (fun i => scaleL (n i) ^ (-0.00017 * h.k.A))
  read {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {l : Filter ι} {n : ι → ℕ} {s : ι → Setting D} {x : ι → E} {v : ι → ℝ}
    {p : ι → E → Port D}
    (ht : Tendsto n l atTop)
    (hp : ∀ᶠ i in l, Valid h a K (n i) (s i) (p i (x i)))
    (hb : AMov l x v (fun i y => Dim.baseData (p i y)) (fun i => scaleL (n i) ^ (-6.5 * h.k.A)))
    (hu : AMov l x v (fun i y => (p i y).2.2.1) 1)
    (hx : AMov l x v (fun i y => (p i y).2.2.2) (fun i => scaleL (n i) ^ (-0.5 * h.k.A))) :
    AEst l x v (fun i y => (r.read (n i) (s i) (p i y)).2 -
        (h.nominal a (n i) (s i) (p i y).2.2).1)
      (fun i => scaleL (n i) ^ (-5 * h.k.A)) ∧
    AEst l x v (fun i y => (r.read (n i) (s i) (p i y)).1 -
        D.yaw (h.yaw a (n i) (s i) (p i y).2.2) (p i y).2.1)
      (fun i => scaleL (n i) ^ (-0.988 * h.k.A)) ∧
    AEst l x v (fun i y => D.slowData (r.read (n i) (s i) (p i y)).1 - D.slowData (p i y).2.1)
      (fun i => scaleL (n i) ^ (-1 + 20 * h.k.A))

structure Spec : Prop where
  correct {K : D.Env} (hK : Dim.Bounded h.S.idx K) :
    ∃ J, IsCompact J ∧ J ⊆ RayCut.dom h.S.idx a.chart ∧
      ∃ C > 0, ∀ᶠ n in atTop, ∀ s p, Valid h a K n s p → Correct r h a K J C n s p
  estimates {K : D.Env} (hK : Dim.Bounded h.S.idx K) :
    Estimates r h a K
  predict {K : D.Env} (hK : Dim.Bounded h.S.idx K) :
    Predict (h.k.lo 21500) (h.k.hi 21500) 100 (fun n s p y =>
      Valid h a K n s p ∧ y = (r.z h n s p, r.read n s p))

end Path
end CKb
end OAI.MathematicalPhysics.NewtonianGravity.Three
