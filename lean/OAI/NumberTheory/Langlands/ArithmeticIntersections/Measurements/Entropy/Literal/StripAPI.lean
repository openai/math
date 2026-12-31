module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Syntax

/-! Response and alignment calculus for literal K recipes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology
open Thin Desk
open scoped Classical
set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}

/-- Rearranging the scales of a step, and copying selected observations
of inputs in tuple groups, at an intermediate and a final destination. -/
structure Pod {I : Type} [Finite I] {u : I → Bundle V} (s : Step u)
    (A : Frame) {J : Type} (K : J → Type) where
  f : s.frame.C → A.C
  src (j : J) (k : K j) : I
  rod (j : J) (k : K j) : Rod V (u (src j k)).file.A.C (u (src j k)).file.L
  pole (j : J) : Pole
  e (j : J) (k : K j) : ℝ
  mid (j : J) : Dial A.C
  top (j : J) : Dial A.C

variable {I : Type} [Finite I] {u : I → Bundle V}

/-- The rod can move freely from the port of this input:
either there were no added records/sensors or the occurrences are separate. -/
def Step.Free (s : Step u) (i)
    (r : Rod V (u i).file.A.C (u i).file.L) :=
  s.added = 0 ∨ ({r} + {(u i).port} : Quiver V _ _) ≤ (u i).file.q

/-- Upper bound on the limiting price of sending a signal forward;
typically the signal is already held at y. -/
def File.Sends (F : File V) (y : Dial F.A.C) (X : Code F.L) (o : Pole) (e : ℝ) : Prop :=
  ∀ {ρ}, F.A.Realizes ρ → ∀ {d : ℝ}, 0 ≤ d → ∀ {b}, d * e < b →
    ∀ᶠ σ in through,
      (F.pad ρ σ ⊔ axis X (y (σ ∘ ρ) + d * o.sign)).rate - (F.pad ρ σ).rate < b

namespace Pod

variable {s : Step u} {A : Frame} {J : Type} {K : J → Type} (P : Pod s A K)

def carried (j : J) (k : K j) := s.pass (P.src j k) (P.rod j k)

def y (j : J) (k : K j) := Dial.wire P.f (P.carried j k).y

def tupleCode (j : J) := ⨆ k, (P.carried j k).code

def wing (j : J) : Rod V A.C s.L := Rod.post (P.top j) (P.tupleCode j)
def rear (j : J) : Rod V A.C s.L := Rod.post (P.mid j) (P.tupleCode j)

def extra : Quiver V A.C s.L := ∑ᶠ j, ({P.wing j} + {P.rear j})

def file (cap : ℝ) : File V where
  A := A
  L := s.L
  q := s.file.q.send P.f id 0 + P.extra
  cap := cap

def group : Quiver V s.frame.C s.L := ∑ᶠ j, ∑ᶠ k, {P.carried j k}

def delta (j : J) (k : K j) (ρ : A.C → ℕ) (σ : Scale) : ℝ :=
  (P.top j (σ ∘ ρ) - P.y j k (σ ∘ ρ)) * (P.pole j).sign

structure Valid : Prop where
  realizes {ρ} : A.Realizes ρ → s.frame.Realizes (ρ ∘ P.f)
  response (j) (k) : (u (P.src j k)).file.Response (P.rod j k) (P.pole j) (P.e j k)
  back (j) (k) : (u (P.src j k)).file.Back false
    ((u (P.src j k)).file.q - {P.rod j k}) (P.rod j k) (P.pole j)
  free (j) (k) : s.Free (P.src j k) (P.rod j k)
  disjoint : P.group ≤ s.file.q
  front (j) (k) {ρ} : A.Realizes ρ →
    ∀ᶠ σ in through, 0 ≤ (P.mid j (σ ∘ ρ) - P.y j k (σ ∘ ρ)) * (P.pole j).sign

  far (j) {ρ} : A.Realizes ρ →
    Tendsto (fun σ ↦ (P.top j (σ ∘ ρ) - P.mid j (σ ∘ ρ)) * (P.pole j).sign)
      through atTop
  fresh (j) (k) {ρ} : A.Realizes ρ → ∀ σ τ : Scale,
    (∀ n, (∀ i c, ρ (P.f (s.slot i c)) < n) → σ n = τ n) → P.delta j k ρ σ = P.delta j k ρ τ

/-- Alignment keeps the deficits and retains the responses both of copied tuples
and of other records. -/
structure Settled (cap : ℝ) : Prop where
  deficit (p) : (P.file cap).deficit p = s.file.deficit p
  response (j) : (P.file cap).Response (P.wing j) (P.pole j) (∑ᶠ k, P.e j k)
  sends (j k) {X e} : X ≤ (P.rod j k).code →
    (u (P.src j k)).file.Sends (P.rod j k).y X (P.pole j) e →
    (P.file cap).Sends (P.top j) (X.pull (s.pr (P.src j k))) (P.pole j) e
  retains {r o e} : s.file.Response r o e → P.group + {r} ≤ s.file.q →
    (P.file cap).Response (r.send P.f id 0) o e

end Pod

/-- After stripping all scales of a file. -/
structure File.Edged (F : File V) : Prop where
  sep : F.q.Separates
  deficit_tends (p) {ρ} : F.A.Realizes ρ →
    Tendsto (fun σ ↦ (F.pad ρ σ).loss p) through (𝓝 (F.deficit p))
  summable : Summable F.deficit
  sends {r o e rigid W} : F.Response r o e → F.Back rigid W r o → W ≤ F.q →
    F.Sends r.y r.code o e
  response_of_one {r o e} :
    r ∈ F.q → r.x = 0 → r.flags = [] → ∀ {ρ}, F.A.Realizes ρ →
    (∀ d : ℝ,
      Tendsto (fun σ ↦ (F.q.moved r (σ ∘ ρ) (d * o.sign)).rate - (F.pad ρ σ).rate)
        through (𝓝 (d*e))) →
    F.Response r o e

structure Step.Settled (s : Step u) : Prop where
  deficit_ge (p) : (∑ᶠ i, (u i).file.deficit p) ≤ s.file.deficit p
  nil : s.added = 0 → s.file.phi = ∑ᶠ i, (u i).file.phi
  pass_response (i) {r o e} : (u i).file.Response r o e → s.Free i r →
    s.file.Response (s.pass i r) o e
  pod {A : Frame} {J : Type} [Finite J] {K : J → Type} [∀ j, Finite (K j)]
    (P : Pod s A K) : P.Valid → ∀ cap, P.Settled cap

class StripLaw (V : Venue) (special : File V → Prop) : Prop where
  edged {F : File V} : Generated special F → F.Edged
  settled {I : Type} [Finite I] {u : I → Bundle V}
    (s : Step u) : (∀ i, Generated special (u i).file) → s.Settled

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
