module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CompareWeights

/-!
# Gauge axioms for cutoff families

Estimates used to effect division of Laurent series by a cutoff
transition, extend steps to meromorphic and Betti columns, and
control strong arithmetic residues independently of any subdivisions.

* Fixed: inverse band maps good on polynomial windows at any
  fixed place; subinterval readings cheap (lift to section with
  moderate prices) at polynomial poles of fixed support. Used after
  sending a framed Tide from an integral category into a category with
  strong-denominator control.
* Variable: finite-place inverse band maps good on arbitrary moderate
  windows. Steps cheap at arbitrary moderate poles. Shrink bound:
  after sufficient pole increase at the archimedean place, the cutoff
  transition is effectively invertible.

To accommodate long windows we keep the latter bounds on band inverses
and shrinking separate from the ones for readings.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open CategoryTheory BSD.Bound Wide

variable {I J V : Type}

namespace Wide

/-- Polynomial poles, fixed finite support. -/
structure TightPole (u : I → ℝ) (a : I → Pole V) : Prop where
  supp : ∃ s : Finset V, ∀ i, (a i).support ⊆ s
  eval (v : V) : Poly u (fun i => a i v)

end Wide

universe v u₀
variable [Nontrivial V] {v : V} {C : Type u₀} [Category.{v} C] [Preadditive C]

def Tide.Regular.back {X : Tide V C} (rX : X.Regular) {q r} (h : q ≤ r) (w k l) :
    ((X.X r).band w).B k l ⟶ ((X.X q).band w).B k l :=
  have := rX h w k l
  inv (X.alphaBand h w k l)


namespace XTide

variable (T : TameSys C) (h : V → ℝ) (u : I → ℝ)

abbrev High (X : I → XTide v C) (q : I → ℝ) (a : I → Pole V) : Prop :=
  ∀ i, ((X i).X (q i)).High (a i)

/-- Reading with section lift. -/
def Cheap {X : I → XTide v C} {q r t : I → ℝ} {a : I → Pole V}
    (A : ∀ i, (X i).toTide.Atlas) (hqr : q ≤ r)
    (hr : High X r a) (ht : High X t a) : Prop :=
  ∃ f : ∀ i, ((X i).X (t i)).E (a i) ⟶ ((X i).X (r i)).E (a i),
    T.GoodMap u f ∧ ∀ i,
    f i ≫ ((A i).step (hqr i)).read.atE _ (hr i) =
      ((A i).step (hqr i)).read.atE _ (ht i)

open BSD.P3.Vol in
/-- Decay under pole increases. No requirement to estimate `f` because
it automatically inherits weight zero given other estimates. -/
def Shrinks [CostCat C] (X : I → XTide v C)
    {q r : I → ℝ} {a b : I → Pole V} (hqr : q ≤ r) (K : I → ℝ)
    (ha : High X r a) (hb : High X q b) (hab : a ≤ b) : Prop :=
  ∃ f : ∀ i, ((X i).X (r i)).E (a i) ⟶ ((X i).X (q i)).E (b i),
    Weight u (fun i => -(b i v - a i v) / K i)
      (fun i => ((X i).X _).inc (ha i) (hab i) -
        f i ≫ (X i).alpha (hqr i) (hb i) ((ha i).mono (hab i)))


def FixedBandTest {X : I → XTide v C} (rX : ∀ i, (X i).Regular) : Prop :=
  ∀ {q r} (hqr : q ≤ r) (w : V) (_ : w ≠ v) {k l}, Poly u k → Poly u l →
    T.GoodMap u (fun i => (@rX i).back hqr w (k i) (l i))

def FlexBandTest {X : I → XTide v C} (rX : ∀ i, (X i).Regular) : Prop :=
  ∀ {q r}, Poly u q → Poly u r → ∀ (hqr : q ≤ r)
    {w : I → V}, Moderate u (h ∘ w) → (∀ i, w i ≠ v) →
    ∀ {k l}, Moderate u k → Moderate u l →
    T.GoodMap u (fun i => (@rX i).back (hqr i) (w i) (k i) (l i))

def FixedStepTest {X : I → XTide v C} (A : ∀ i, (X i).toTide.Atlas) : Prop :=
  ∀ {q r t} (hqr : q ≤ r), r ≤ t →
    ∀ {a}, TightPole u a → High X (fun _ => q) a →
    ∀ (hr : High X (fun _ => r) a) (ht : High X (fun _ => t) a),
    Cheap T u A (fun _ => hqr) hr ht

def FlexStepTest {X : I → XTide v C} (A : ∀ i, (X i).toTide.Atlas) : Prop :=
  ∀ {q r t}, Poly u q → Poly u r → Poly u t →
    ∀ (hqr : q ≤ r), r ≤ t →
    ∀ {a}, SmallPole h u a → High X q a →
    ∀ (hr : High X r a) (ht : High X t a),
    Cheap T u A hqr hr ht


/-- Division budget (physical cutoff `exp r`, with floor one). -/
def budget (c r : ℝ) : ℝ := max 1 (c * Real.exp r)

open BSD.P3.Vol in
def ChargeTest [CostCat C] (c : ℝ) (X : I → XTide v C) : Prop :=
  ∀ {q r}, Poly u q → Poly u r → ∀ (hqr : q ≤ r)
    {a b}, SmallPole h u a → SmallPole h u b →
    ∀ (ha : High X r a) (hb : High X q b) (hab : a ≤ b),
    Shrinks u X hqr (fun i => budget c (r i)) ha hb hab


def FixedBand {X : I → XTide v C} (rX : ∀ i, (X i).Regular) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (s : J → I), Poly w (u ∘ s) →
    FixedBandTest T w (fun j => rX (s j))

namespace FixedBand
variable {T u} {X : I → XTide v C} {rX : ∀ i, (X i).Regular}

theorem here (H : FixedBand T u rX) : FixedBandTest T u rX := H id (.refl _)

theorem reindex (H : FixedBand T u rX) (s : J → I) :
    FixedBand T (u ∘ s) (fun j => rX (s j)) :=
  fun _ _ t e => H (s ∘ t) e

theorem mono (H : FixedBand T u rX) {w} (e : Poly w u) : FixedBand T w rX :=
  fun _ _ t d => H t (d.trans (e.comp _))

end FixedBand

def FlexBand {X : I → XTide v C} (rX : ∀ i, (X i).Regular) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (s : J → I), Poly w (u ∘ s) →
    FlexBandTest T h w (fun j => rX (s j))

namespace FlexBand
variable {T h u} {X : I → XTide v C} {rX : ∀ i, (X i).Regular}

theorem here (H : FlexBand T h u rX) : FlexBandTest T h u rX := H id (.refl _)

theorem reindex (H : FlexBand T h u rX) (s : J → I) :
    FlexBand T h (u ∘ s) (fun j => rX (s j)) :=
  fun _ _ t e => H (s ∘ t) e

theorem mono (H : FlexBand T h u rX) {w} (e : Poly w u) : FlexBand T h w rX :=
  fun _ _ t d => H t (d.trans (e.comp _))

end FlexBand

def FixedStep {X : I → XTide v C} (A : ∀ i, (X i).toTide.Atlas) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (s : J → I), Poly w (u ∘ s) →
    FixedStepTest T w (fun j => A (s j))

namespace FixedStep
variable {T u} {X : I → XTide v C} {A : ∀ i, (X i).toTide.Atlas}

theorem here (H : FixedStep T u A) : FixedStepTest T u A := H id (.refl _)

theorem reindex (H : FixedStep T u A) (s : J → I) :
    FixedStep T (u ∘ s) (fun j => A (s j)) :=
  fun _ _ t e => H (s ∘ t) e

theorem mono (H : FixedStep T u A) {w} (e : Poly w u) : FixedStep T w A :=
  fun _ _ t d => H t (d.trans (e.comp _))

end FixedStep

def FlexStep {X : I → XTide v C} (A : ∀ i, (X i).toTide.Atlas) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (s : J → I), Poly w (u ∘ s) →
    FlexStepTest T h w (fun j => A (s j))

namespace FlexStep
variable {T h u} {X : I → XTide v C} {A : ∀ i, (X i).toTide.Atlas}

theorem here (H : FlexStep T h u A) : FlexStepTest T h u A := H id (.refl _)

theorem reindex (H : FlexStep T h u A) (s : J → I) :
    FlexStep T h (u ∘ s) (fun j => A (s j)) :=
  fun _ _ t e => H (s ∘ t) e

theorem mono (H : FlexStep T h u A) {w} (e : Poly w u) : FlexStep T h w A :=
  fun _ _ t d => H t (d.trans (e.comp _))

end FlexStep

def Charge [BSD.P3.Vol.CostCat C] (c : ℝ) (X : I → XTide v C) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (s : J → I), Poly w (u ∘ s) →
    ChargeTest h w c (fun j => X (s j))

namespace Charge
variable {h u} [BSD.P3.Vol.CostCat C] {c : ℝ} {X : I → XTide v C}

theorem here (H : Charge h u c X) : ChargeTest h u c X := H id (.refl _)

theorem reindex (H : Charge h u c X) (s : J → I) :
    Charge h (u ∘ s) c (fun j => X (s j)) :=
  fun _ _ t e => H (s ∘ t) e

theorem mono (H : Charge h u c X) {w} (e : Poly w u) : Charge h w c X :=
  fun _ _ t d => H t (d.trans (e.comp _))

end Charge

end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
