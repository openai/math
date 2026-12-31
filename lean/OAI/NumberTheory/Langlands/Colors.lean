module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Prism

/-!
# Color meters and mixed targets

Interface upstream of the prism criterion. A color is just an
axis choice; we use a family of meters, one per axis. On the
axis itself this meter agrees with the input unary meter; on
another axis the meter is zero. Since a mixed point splits into
two unary summands, this lets us assess its approximation quality
on each axis separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open Filter Topology CategoryTheory
open FundamentalCurve Forms Pairing
open scoped RealInnerProductSpace

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} (X : Axes K n)

/-- Scores for each choice of active axis. -/
structure Colors where
  score : Fin n → Scores X.A X.d.R

variable {X}

namespace Colors

variable (C : X.Colors)

abbrev meter (i) := (C.score i).meter k

/-- Individual color price. -/
abbrev fee (b : X.Actor) (i) := (Reading.fixed b.act).price (C.meter i)

/-- Total charges add; unary charges live on their own axis. -/
structure Valid : Prop where
  play (i) : Scores.Play X.d (C.score i)
  regular (i) : (C.meter i).Regular
  carries (i) : (C.meter i).Carries (C.meter i).height
  rat (i) {x} : X.s.rat x → (C.score i).rat x
  total {x} : X.s.rat x → X.s.height x = ∑ i, (C.score i).height x
  axis (i j) {x} : K.s.rat x →
    (C.score i).height (X.axis j x) = if i = j then K.s.height x else 0

end Colors

/-- An embedded unary action. -/
def Includes (b : X.Actor) (i : Fin n) {R : CommAlgCat.{0} k}
    (ρ : R →ₐ[k] K.R) (f : R ⟶ b.R) : Prop :=
  (∀ x, K.s.rat (ρ x)) ∧
    ∃ p : X.P.Move, ∀ x, b.act (f x) = X.d.move p (X.axis i (ρ x))

theorem includes (v : K.Valid) {b : X.Actor} {i f} (hf : X.Tracks b.act i f) :
    Includes b i (K.eval _ 1) f :=
  ⟨fun x => (v.strict _ _ x).rat,hf⟩

/-- Mixed target parameters for the probe criterion. -/
structure Trial (K : Kit k) (n : ℕ) where
  p : PairIdx n
  d : ℕ
  z : Bool → Fin d → K.V n
  B : ℕ
  B_pos : 0 < B
  c : Jet.Dial
  u : K.H
  v : K.H
  fu : Jet.Enough B (fun s r => z s r p.i) u
  fv : Jet.Enough B (fun s r => z s r p.j) v

namespace Trial

open Analysis.Langlands

open Jet

variable (t : Trial K n)

abbrev i := t.p.i
abbrev j := t.p.j

def goal : ℝ :=
  cash fun σ r => reading t.c K.H.quat t.u t.v (t.z σ r t.i) (t.z σ r t.j)

variable [Points k]

/-- Lower bound on physical costs at the two-color price. -/
def Expensive (C : X.Colors) (b : X.Actor) (ε : ℝ)
    (x : Bool → Fin t.d → Phi b.R) : Prop :=
  ∀ D, Phi.SquareLift (cash fun σ r => 2 • Square.sq ℚ (x σ r)) D →
    t.goal ≤ (t.B : ℝ)^2 * (C.fee b t.i |D| + C.fee b t.j |D|) + ε

end Trial

variable [Points k]

def _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.remainder (m : Metering K)
    {R : CommAlgCat.{0} k} (ρ : R →ₐ[k] K.R) (x : Phi R) (v : K.H) : ℝ :=
  (Reading.fixed ρ).q K.meter x + ‖v‖ ^ 2 - 2 * ⟪m.vmap ρ x,v⟫

/-- Approximate a point by a unary point via an included action. -/
def Near (m : Metering K) (b : X.Actor) (i : Fin n) (x : Phi b.R) (v : K.H) (δ : ℝ) : Prop :=
  ∃ (R : CommAlgCat.{0} k) (ρ : R →ₐ[k] K.R) (f : R ⟶ b.R) (p : Phi R),
    Includes b i ρ f ∧ x = Phi.map f p ∧ m.remainder ρ p v ≤ δ

/-- Approximate mixed points by sums of unary points. -/
def Trial.Approx (t : Trial K n) (m : Metering K) (b : X.Actor) (δ : ℝ)
    (x : Bool → Fin t.d → Phi b.R) : Prop :=
  ∀ σ r, ∃ y z, x σ r = y + z ∧
    Near m b t.i y (t.z σ r t.i) δ ∧ Near m b t.j z (t.z σ r t.j) δ

/-- The mixed target for detection. -/
def Colors.Mixed (C : X.Colors) (m : Metering K) : Prop :=
  ∀ (t : Trial K n) (a : X.Actor) {δ ε : ℝ}, 0 < δ → 0 < ε →
    ∃ (b : X.Actor), ∃ x, Nonempty (a.Over b) ∧ t.Approx m b δ x ∧ t.Expensive C b ε x

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
