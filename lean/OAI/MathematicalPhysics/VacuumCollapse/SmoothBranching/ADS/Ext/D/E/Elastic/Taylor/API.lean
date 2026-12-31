module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Stencil.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Rotor

/-!
# Compact transaction expansion: interface

F §D5, with ADS phase and density normalization.

Given any high frequency exponent and target accuracy, we can prescribe
a differential-polynomial launch correction, and a differential-polynomial
tail in the compact stress and missing equations with the accuracy
specified. This statement is about the raw local equations applied to
**separated** inputs; it is conditional on the wave amplitudes having
been constructed. It includes the explicit principal terms (via
`Stencil`), and so is suited for use with an algebraic controllability
argument.

* `N` frequency exponent.
* `H` precision.
* `Ticket` launch prescription, the same on every leg.
* `Suitable`: correct leading term for primaries.
* `Tickets`: compact tails for a whole packet shape.
* `Theory`: contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix
open Oven Place Stencil

/-! ## Launch prescription -/

/-- Two by two matrix of differential polynomials. -/
def Ticket := Fin 2 → Fin 2 → Rule LegKnob (List (Fin 2))

namespace Ticket

variable (t : Ticket)

abbrev Term := List (Fin 2) × MvPolynomial (LegKnob ⊕ Fin 3) ℂ

abbrev terms (a b : Fin 2) : List Term := t a b

def cost : LegKnob ⊕ Fin 3 → ℕ
  | .inl (.germ v) => germFee v
  | _ => 1

def termFee (p : Term) : ℕ :=
  max p.1.length (max p.2.totalDegree (p.2.vars.sup cost))

open scoped Classical in
/-- A common fee bounding all terms. -/
def fee : ℕ :=
  1 + Finset.univ.sup (fun a => Finset.univ.sup fun b =>
    (List.toFinset (t.terms a b)).sup termFee)

lemma fee_pos : 0 < t.fee := by unfold fee; omega

lemma bound {a b} {term : Term} (h : term ∈ t.terms a b) :
    term.1.length ≤ t.fee ∧ term.2.totalDegree ≤ t.fee ∧
    ∀ j, Sum.inl (LegKnob.germ j) ∈ term.2.vars → germFee j ≤ t.fee := by
  classical
  have e : termFee term ≤ t.fee := by
    unfold fee
    apply le_trans _ (Nat.le_add_left _ 1)
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ a))
    refine le_trans ?_ (Finset.le_sup (Finset.mem_univ b))
    exact Finset.le_sup (List.mem_toFinset.mpr h)
  obtain ⟨len, deg, sup⟩ : _ := (by simpa only [termFee, max_le_iff] using e)
  exact ⟨len, deg, fun j hj => (Finset.le_sup (f := cost) hj).trans sup⟩

/-- Corrected launch, giving the desired laboratory trace on the reference
section for polarization `a`. -/
def spark [Zoom] (N : ℕ) (s : Scene) (l : Rail) (a : Fin 2) (f : KV 2 → KC)
    (y : KV 2) : Fin 2 → KC :=
  fun b => (if a = b then f y else 0) +
    ↑s.τ * (t a b).eval (l.knows s N) (l.atRef s y) (partsD f y)

end Ticket

section
variable [Zoom]

def Rail.flatP (l : Rail) : SW.Vec K := ![1, -l.z, -l.x, l.cost]
def Rail.flatH (l : Rail) : Fin 2 → SW.Mat K := Gen.pol 1 1 ![-l.z, -l.x]

def Rail.lead (l : Rail) (s : Scene) (a : Fin 2) (f : KV 2 → KC) : Wave :=
  fun x => f (l.Y s x) • (l.flatH a).map KC.ofK

/-- Width conditions on the launch, and trace condition at the reference
section. -/
structure Lit (N : ℕ) (t : Ticket) (s : Scene) (l : Rail) (a : Fin 2)
    (f : KV 2 → KC) (y : Wave) : Prop where
  hol (x) (hx : x ∈ s.area) : Hol f (disc s.w (l.Y s x))
  bound (x) (hx : x ∈ s.area) : ∀ u ∈ disc s.w (l.Y s x), Price (-s.w) (f u)
  lab (x) (hx : x ∈ s.area) (hr : x 2 = s.sRef) :
    s.lab l.p y x = t.spark N s l a f (l.Y s x)

end

/-- Leading approximation for primaries. -/
def Suitable [FrameTheory] (N : ℕ) (t : Ticket) (c : ℕ) : Prop :=
  ∀ [Zoom] (s : Scene), s.Sound → c*s.w < s.d →
  ∀ (l : Rail), l.Valid s N →
  ∀ a f y, s.Primary s.w l.p y → Lit N t s l a f y →
    ∀ x ∈ s.area,
      Price (0.1*s.d) (y x - l.lead s a f x) ∧
      ∀ i, Price (0.1*s.d)
        ((s.t N : KC) • s.der l.p i y x -
          (KC.I * ↑l.weight * ↑(l.flatP i)) • l.lead s a f x)

/-! ## Packet knobs -/

variable {d : Dim} {k : Kind}

section
variable [Zoom]

def sampled (l : d.Leg k → Rail) : Symbol.Sample (d.Leg k) K :=
  Symbol.Sample.make (fun i => (l i).x) (fun i => (l i).z) (fun i => (l i).weight)

section
variable [Symbol.Boards]

def fuel (l : d.Leg k → Rail) : K :=
  MvPolynomial.aeval (sampled l) (Symbol.board d k).fuel

/-- Knobs as for `Minor.setting`. -/
def values (N : ℕ) (s : Scene) (l : d.Leg k → Rail) : Minor.Knob d k → K
  | .dial .tau => s.τ
  | .dial (.velocity p) => sampled l p
  | .dial (.curve i r v) => (l i).knows s N (.curve r v)
  | .dial (.shearA i) => (l i).shearA
  | .dial (.shearX i) => (l i).shearX
  | .germ v => s.germ v
  | .zeta => s.ζ
  | .reciprocal => (fuel l)⁻¹

def stamp (N : ℕ) (s : Scene) (l : d.Leg k → Rail) :
    Stamp d k (Minor.Knob d k) where
  s := sampled l
  zeta := s.ζ
  tau := s.τ
  values := values N s l

/-- Geometric hypotheses, including the plane gap and kinematic
conservation laws. -/
structure Ready [FrameTheory] (N : ℕ) (s : Scene) (l : d.Leg k → Rail) : Prop where
  sound : s.Sound
  valid (i) : (l i).Valid s N
  low : Low s.w (fuel l)
  conserved (e) : ((sampled l).edge e).moment Finset.univ = 0

end

/-! ## Equation receipts -/

def phases (l : d.Leg k → Rail) (e : d.Edge k) : d.Part → Freq :=
  fun j => (l (d.hit e j)).p

/-- Wedge solutions, open on one leg. No launch needed on that leg. -/
structure Opened (N : ℕ) (t : Ticket) (s : Scene) (l : d.Leg k → Rail)
    (e : d.Edge k) (w : d.Part → Fin 2) (f : d.Part → KV 2 → KC)
    (i : d.Part) (y : Finset d.Part → Wave) : Prop where
  receipt : s.Open s.w (phases l e) i y
  lit (j) : j ≠ i → Lit N t s (l (d.hit e j)) (w j) (f j) (y {j})

/-- Width conditions on a patch input. -/
structure Wet (s : Scene) (g : Pnt → KC) : Prop where
  hol (x) : x ∈ s.area → Hol g (disc s.w x)
  bound (x) : x ∈ s.area → Price (-s.w) (g x)

/-- Prescribed-debt solution. -/
structure Owes (s : Scene) (l : Rail) (b : Fin 2) (g : Pnt → KC) (y : Wave) : Prop where
  wet : Wet s g
  receipt : s.Debt s.w l.p (s.offset - l.p) y
  lab (x) : x ∈ s.area → s.lab l.p y x = Pi.single b (g x)

variable [Symbol.Boards]

/-- Pointwise compact transaction approximation on separated inputs. -/
structure Shows (N H : ℕ) (t : Ticket) (P : Tail d k (Minor.Knob d k))
    (s : Scene) (l : d.Leg k → Rail) : Prop where
  /-- Missing equation from wedge. -/
  mendW (e w f i b y) :
    Opened N t s l e w f i y →
    ∀ x ∈ s.area, Price (H*s.d)
      ((s.t N : KC)^2 *
        s.test (phases l e i) (s.pnl (phases l e) y (Finset.univ.erase i)) x b -
       P.mendW (stamp N s l) x e w i b (fun a =>
        ∏ j : {j // j ≠ i}, partsD (f j) ((l (d.hit e j)).Y s x) (a j)))
  /-- Stress from wedge. -/
  payW (e w f y μ ν) :
    (∀ i, Opened N t s l e w f i y) →
    ∀ x ∈ s.area, Price (H*s.d)
      ((s.t N : KC)^3 * s.src (phases l e) y Finset.univ x μ ν -
       P.payW (stamp N s l) x e w μ ν (fun a =>
        ∏ j, partsD (f j) ((l (d.hit e j)).Y s x) (a j)))
  /-- Missing equation from debt. -/
  mendK (i a b c g y) :
    Owes s (l i) b g y →
    ∀ x ∈ s.area, Price (H*s.d)
      ((s.t N : KC) * s.test (l i).p (s.lin (s.offset - (l i).p) y) x c -
       P.mendK (stamp N s l) x i a b c (partsD g x))
  /-- Stress from debt. -/
  payK (i a b f g y y' μ ν) :
    s.Primary s.w (l i).p y → Lit N t s (l i) a f y → Owes s (l i) b g y' →
    ∀ x ∈ s.area, Price (H*s.d)
      ((s.t N : KC)^2 * s.quad (l i).p (s.offset - (l i).p) y y' x μ ν -
       P.payK (stamp N s l) x i a b μ ν (fun o =>
         partsD g x o.1 * partsD f ((l i).Y s x) o.2))
  /-- Leading metric correction. -/
  payH (a b g μ ν) :
    Wet s g →
    ∀ x ∈ s.area, Price (H*s.d)
      (s.lin s.offset (fun u => g u • Symbol.Staff.unit a b) x μ ν -
       P.payH (stamp N s l) x a b μ ν (partsD g x))

end

/-- The tails approximate throughout the regime. -/
def Tickets [FrameTheory] [Symbol.Boards] (N H : ℕ) (t : Ticket)
    (P : Tail d k (Minor.Knob d k)) (c : ℕ) : Prop :=
  ∀ [Zoom] (s : Scene) (l : d.Leg k → Rail),
    Ready N s l → c*s.w < s.d → Shows N H t P s l

/-- Compact transaction expansion. -/
class Theory [FrameTheory] [Symbol.Boards] : Prop where
  run (N H : ℕ) (hN : 0 < N) :
    ∃ t : Ticket, (∃ c, Suitable N t c) ∧
      ∀ (d : Dim) (k : Kind), ∃ (P : Tail d k (Minor.Knob d k)) (c : ℕ),
        Tickets N H t P c

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor
