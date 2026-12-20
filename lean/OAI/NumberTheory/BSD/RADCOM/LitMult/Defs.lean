module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Base
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.DeckDefs
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Gauge
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.OverX

/-!
# Literal multipliers: definitions and predicates

* `Curve.wLine`: width on the standard infinite-axis power ("world").
* `Curve.dLine`: at D² times the width.
* `Line.LE`: uniform gauge bound.
* `Line.Nice`: finite bound 1 and arch log bound c.
* `LitMult.Good W m c`: witness to admissibility, arch cost c.
* `LitMult.Adm W m`: admissible (no PSD hypothesis).
* `LitMult.ImgLE`, `LitMult.ImgLEAt`: input for generic or
  reduced image containments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Filter AG

abbrev Curve.wLine (E : Curve) (W : HMat ℕ) : Line E.world :=
  E.width kbI color W

abbrev Curve.dLine (E : Curve) (D : ℕ) (W : HMat ℕ) : Line E.world :=
  E.wLine (D^2 • W)

namespace AG.Line

variable {X : Space KB} [X.Group] {r : RP} (L : Line X)

def LE (v : Abs r) (s : X.Fn) (B : ℝ) : Prop :=
  ∀ x, L.size v s x ≤ B

def Small (v : Abs r) (s : X.Fn) : Prop :=
  s ∈ L.sects ∧ L.LE v s 1

structure Nice (s : X.Fn) (c : ℝ) : Prop where
  mem : s ∈ L.sects
  le {r : RP} (v : Abs r) : L.LE v s (archLoss r (Real.exp c))

end AG.Line

namespace LitMult

variable {E : Curve}

/-- Admissibility & cost c. Eventually defined over a fixed number
field and bounded by exp(c D²) archimedean and 1 nonarchimedean,
with a fixed bounded loss in both. -/
structure Good (W : HMat ℕ) (m : LitMult E) (c : ℝ) : Prop where
  allowed : W.Allowed
  mem : ∀ᶠ D in divFilter, m D ∈ (E.dLine D W).sects
  over : ∃ F : NF, ∀ᶠ D in divFilter, (m D).Over F
  bound : ∃ n : ℕ, 0 < n ∧ ∀ᶠ D in divFilter, ∀ ⦃r⦄ (v : Abs r),
    (E.dLine D W).LE v (m D) (kCost r n * archLoss r (Real.exp (c * D ^ 2)))

def Adm (W : HMat ℕ) (m : LitMult E) : Prop := ∃ c, Good W m c

variable {ι : Type} [Fintype ι]

def ImgLE (A d : HMat ℕ) (m : LitMult E) (e : ι → HMat ℕ) (t : ι → LitMult E) : Prop :=
  ∀ᶠ D in divFilter, ∀ f ∈ (E.dLine D (A - d)).sects,
    ∃ g : ι → E.world.Fn, (∀ i, g i ∈ (E.dLine D (A - e i)).sects) ∧
      m D * f = ∑ i, t i D * g i

def ImgLEAt {q : Nat.Primes} (v : Abs (some q)) (b : ℝ)
    (A d : HMat ℕ) (m : LitMult E) (e : ι → HMat ℕ) (t : ι → LitMult E) : Prop :=
  ∀ᶠ D in divFilter, ∀ f, (E.dLine D (A - d)).Small v f →
    ∃ g : ι → E.world.Fn, (∀ i, (E.dLine D (A - e i)).Small v (g i)) ∧
      (E.dLine D A).LE v (m D * f - ∑ i, t i D * g i) (Real.exp (-b * D ^ 2))

/-- Rigidified pull along a finite matrix substitution. -/
def pull (W : HMat ℕ) (B : QMat ℕ ℕ) (m : LitMult E) : LitMult E :=
  fun D => E.widthPull kbI color color (D^2 • W) B (m D)

open CategoryTheory AG.Space in
/-- Translation by a fixed torsion point. -/
def deck (W : HMat ℕ) (t : pt KB ⟶ E.world) (m : LitMult E) : LitMult E :=
  fun D => E.deck kbI color (D^2 • W) t (m D)

end LitMult
end OAI.NumberTheory.BSD.RADCOM
