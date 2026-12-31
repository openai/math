module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Grid.Band
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Frame

/-!
# Multisite packets: interface

A criterion for vertical harmonic comparison (`Teachable`), framed as
a challenge using coded interpolation along a `Spool`.

There are two independent parts to the challenge: *cost* (`Sound` for
scalar data and `Safe` for formal oscillator-variable data), and exact
*recovery* (`Leads`).

* When paying for a formal-variable gate, one cares about cost and
  access permissions on its entries.
* For recovery one plugs in what those variables denote and works just
  with polynomial identities.

Thus one can use the same formal packet/gate on multiple labels, even when
their signal values are different.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon

open OC Filter Oscillator

variable {p : ℕ} [Fact p.Prime] {s : Scale} {f : Frame s}

/-- Auxiliary wire's literal seats, at scale index i. -/
abbrev Chair (i : s.ι) := Fin (s.K i)

/-- Data at one remote packet. Axes: scale i, **center** seat k, **remote**
seat l.

After compression the k-dependence is dummy (read e.g. at k=l), so the data
can act diagonally on a K-seat wire. -/
abbrev Post (s : Scale) (A : Type) := (i : s.ι) → Chair i → Chair i → A

namespace Post

structure Sound (f : Frame s) (x : Post s (QpBar p)) (t : ℝ) : Prop where
  fixed : ∀ᶠ E in stages p, ∀ᶠ i in s.U, ∀ k l, x i k l ∈ E
  cost : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U, ∀ k l, Grade (x i k l) ((t - ε) * f.k i)

structure Safe (f : Frame s) {V : Type} (x : Post s (Poly p V)) (w : V → ℝ) (t : ℝ) :
    Prop where
  fixed : ∀ᶠ E in stages p, ∀ᶠ i in s.U, ∀ k l, Defined E (x i k l)
  degree : ∃ d : ℕ, ∀ᶠ i in s.U, ∀ k l, (x i k l).totalDegree ≤ d * s.K i
  cost : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U, ∀ k l, Gauss w (x i k l) ((t - ε) * f.k i)

end Post

abbrev Spot (J : Type) (i : s.ι) := Option (J × Chair i)

def render {J A : Type} {i : s.ι} (x : A) (y : J → Chair i → A) : Spot J i → A
  | none => x
  | some (j, l) => y j l

structure Spool (p : ℕ) [Fact p.Prime] (s : Scale) where
  J : Type
  [fin : Fintype J]
  encode : J → Post s (QpBar p)
  decode : J → Post s (QpBar p)
  grid {i : s.ι} : Chair i → Template.Grid (QpBar p) (Spot J i)
  step : s.ι → ℕ

attribute [instance] Spool.fin

namespace Spool

variable (P : Spool p s)
variable {A : Type} [AddCommGroup A] [Module (QpBar p) A]

/-- Multiplex (center-seat-dependent data into local diagonal data). -/
def zip (j : P.J) (x : Post s A) (i : s.ι) (l : Chair i) :=
  ∑ k, P.encode j i k l • x i k l

/-- Same with redundant axis to fit a `Post`. -/
def mux (j : P.J) (x : Post s A) : Post s A :=
  fun i _ => P.zip j x i

/-- Transfer at bandwidth d. -/
def Leads (d : ℕ) (x : s.ι → A) (y : P.J → Post s A) : Prop :=
  ∀ᶠ i in s.U, ∀ k : Chair i,
    (P.grid k).Band (d * P.step i) (render (x i) (fun j => y j i k))

structure Works (f : Frame s) (rent : ℝ) (m : ℕ) : Prop where
  encode (j) : Post.Sound f (P.encode j) (-rent)
  decode (j) : Post.Sound f (P.decode j) (-rent)
  mux {A : Type} [AddCommGroup A] [Module (QpBar p) A] {d} {x : s.ι → A} {y} :
    P.Leads d x y → P.Leads (d + 1) x (fun j => P.mux j (y j))
  recover {A : Type} [AddCommGroup A] [Module (QpBar p) A] {x : s.ι → A} {y} :
    P.Leads m x y → ∀ᶠ i in s.U, ∀ h k : Chair i,
    (if h = k then x i else 0) = ∑ j, ∑ l,
      (P.decode j i h l * P.encode j i k l) • y j i k l

end Spool

variable {H T : Type}

/-- Instantaneous data for a challenge. -/
structure Reading (p : ℕ) [Fact p.Prime] (H T : Type) where
  input : H → QpBar p
  score : T → ℝ
  wall : ℝ

def Reading.Bound (a : Reading p H T) (B : ℝ) : Prop :=
  (∀ x, ‖a.input x‖ ≤ B) ∧ (∀ i, |a.score i| ≤ B) ∧ |a.wall| ≤ B

/-- Harmonic tones: affine combinations of score and wall. -/
inductive Tone : (Reading p H T → ℝ) → Prop where
  | const (c) : Tone (fun _ => c)
  | score (t) : Tone (fun a => a.score t)
  | wall : Tone (fun a => a.wall)
  | add {g h} : Tone g → Tone h → Tone (fun a => g a + h a)
  | mul (c : ℝ) {g} : Tone g → Tone (fun a => c * g a)

/-- A varying request power with its known default weights and grade ceiling. -/
structure Script (p : ℕ) [Fact p.Prime] (s : Scale) (H : Type) where
  X : Type
  [finite : Finite X]
  poly : Poly p (X ⊕ H)
  weight : X → ℝ
  ceiling : ℝ
  power : s.ι → ℕ

attribute [instance] Script.finite

namespace Script

variable (a : Script p s H)
open MvPolynomial

def Linear : Prop :=
  ∃ d : ℕ, ∀ᶠ i in s.U, a.power i ≤ d * s.K i

abbrev Vars := a.X ⊕ Unit

def signal (u : H → QpBar p) : Poly p a.X :=
  aeval (Sum.elim MvPolynomial.X (C ∘ u)) a.poly

def plug (u : H → QpBar p) : Poly p a.Vars →ₐ[QpBar p] Poly p a.X :=
  aeval (Sum.elim MvPolynomial.X (fun _ => a.signal u))

/-- A transfer in formal variables, chargeable at the power times
any allowed grade (with scale normalization). -/
def Granted (f : Frame s) (P : Spool p s) (u : H → QpBar p) (v : P.J → H → QpBar p) : Prop :=
  ∃ y : P.J → Post s (Poly p a.Vars),
    P.Leads 1 (fun i => a.signal u ^ a.power i)
      (fun j i k l => a.plug (v j) (y j i k l)) ∧
    ∀ j g t, g ≤ a.ceiling →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.U, (t - ε) * f.k i ≤ a.power i * g)
      → Post.Safe f (y j) (Sum.elim a.weight (fun _ => g)) t

end Script

/-- A scalar transfer usable as a gauge for price comparison. -/
def Pulse (f : Frame s) (P : Spool p s) (cost : P.J → ℝ) : Prop :=
  ∃ y : P.J → Post s (QpBar p), P.Leads 1 (fun _ => 1) y ∧
    ∀ j, Post.Sound f (y j) (cost j)

def Incubates (f : Frame s) (a : Reading p H T) (crowd : Set (Reading p H T)) : Prop :=
  ∀ {R G : Type} [Finite R] [Finite G]
    (r : R → Script p s H) (_ : ∀ i, (r i).Linear)
    (g : G → Reading p H T → ℝ) (_ : ∀ i, Tone (g i)),
    ∀ ε : ℝ, 0 < ε →
    ∃ (rent : ℝ) (D : ℕ), ∀ m : ℕ, 0 < m →
      ∃ (P : Spool p s) (b : P.J → Reading p H T),
        P.Works f rent m ∧ Fintype.card P.J ≤ D * m ∧ (∀ j, b j ∈ crowd) ∧
        (∀ i, (r i).Granted f P a.input (fun j => (b j).input)) ∧
        (∀ i, Pulse f P (fun j => g i a - g i (b j) - ε))

abbrev Pay (p : ℕ) [Fact p.Prime] (H T : Type) :=
  (H → QpBar p) → (T → ℝ) → EReal

/-- Uniform precision suffices on bounded boxes. -/
def Stable (pay : Pay p H T) : Prop :=
  ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ u v s, (∀ x, ‖u x‖ ≤ B) → (∀ x, ‖v x‖ ≤ B) → (∀ i, |s i| ≤ B) →
      (∀ x, dist (u x) (v x) ≤ δ) → pay u s = pay v s

/-- Comparison challenge. -/
def Teachable (f : Frame s) (pay : Pay p H T) : Prop :=
  ∀ (B : ℝ) (a : Reading p H T) (crowd : Set (Reading p H T)), a.Bound B →
    (∀ b ∈ crowd, b.Bound B) → Incubates f a crowd →
    (∀ b ∈ crowd, pay b.input b.score ≤ b.wall) → pay a.input a.score ≤ a.wall

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon
