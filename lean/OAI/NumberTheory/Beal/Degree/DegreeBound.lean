module

public import OAI.NumberTheory.Beal.Degree.Power
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.Combinatorics.WeakComposition
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics
open Real Filter Cone
open scoped Topology BigOperators

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

/-- Bounds needed on zoom and metric exponent. -/
def Rate {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ) : Prop :=
  Tendsto b u atTop ∧
    ∃ C : ℝ, ∀ᶠ ω in u, b ω * (-log ((L ω).av p.val)) ≤ C

/-- The flattened index ultrafilter. -/
abbrev flat (B : Type) {Ω : Type} (u : Ultrafilter Ω) : Ultrafilter (Ω × LocalModel.ι B) :=
  u.bind fun ω => (LocalModel.U B).map (Prod.mk ω)

section determinant
variable {J I : Type} [Fintype J]
variable {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)

/-- Price of fresh single input with powers at the lines j, scores s j before
division by zoom. Includes the floor tap. -/
def oneCost (S : Sector) (d : Plane) (h : J → Plane) (s : J → ℝ) : Asymptotic (flat B u) :=
  Asymptotic.mk _ fun z =>
    let l := L z.1
    let line j := Leg.power l.lab ((l.lab.scl (s j / b z.1)) • l.lift z.2)
    (Body.tap l.lab d id + ∑ j, (line j).atSite (h j)).cost (Env.atom S _)

def Exposed [DecidableEq J] (S : Sector) (d : Plane) (h : J → Plane)
    (s a : J → ℝ) : Prop :=
  ∀ j : J, ∃ f, HasDerivAt f (-a j) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
    oneCost u L b S d h (s + Pi.single j t) - oneCost u L b S d h s =
      Asymptotic.const _ (f t)

/-- Legs on all inputs jointly. -/
abbrev Legs (J I : Type) (L : Ω → LocalModel B p) :=
  ∀ z : Ω × LocalModel.ι B, J → Leg (L z.1).lab (I → (L z.1).R z.2)

variable [Fintype I]

def multiCost (S : I → Sector) (d : Plane) (h : J → Plane) (M : Legs J I L) :
    Asymptotic (flat B u) := Asymptotic.mk _ fun z =>
  (Body.tap (L z.1).lab d id + ∑ j, (M z j).atSite (h j)).cost
    (Env.pi fun i => Env.atom (S i) _)

/-- Scaled lifts on the multi-input environment. -/
def valAt (s : I → J → ℝ) (z : Ω × LocalModel.ι B) (j : J) (i : I) :
    (I → (L z.1).R z.2) → B :=
  fun x => (L z.1).lab.scl (s i j / b z.1) * (L z.1).lift z.2 (x i)

def plain (s : I → J → ℝ) : Legs J I L :=
  fun z j => ∑ i, Leg.power (L z.1).lab (valAt L b s z j i)

/--
`Bonus` is monomial membership: prices gain `g` (so valuations lose `g`)
on top of the ordinary input scores.
-/
def Bonus (s : I → J → ℝ) (M : Legs J I L)
    (g : Ω → J → (I → ℕ) → ℝ) : Prop :=
  ∀ᶠ z in flat B u, ∀ j k,
    (L z.1).lab.scl (-g z.1 j k) • ∏ i, valAt L b s z j i ^ k i ∈ (M z j).space

end determinant

/-- Extractable degree for Segre bonus. -/
def segreCount {K : ℕ} (k : Bool × Fin K → ℕ) : ℕ :=
  min ((∑ i, k (false,i)) - K) (∑ i, k (true,i))

/--
Determinant estimate consequence for the Segre application.
Here s, a and e can vary by line but not input; d is the floor site,
h j the site of all queries at line j. a j is the exposure for every
input at line j (i.e. negative derivative of single-input price in score).
The `Bonus` hypothesis calls for monomial membership with gain
`e j / b * segreCount`. Zero-e lines need no gains.
-/
class SegreTheory : Prop where
  bound {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
      {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
      (rate : Rate u L b)
      {J : Type} [Fintype J] [DecidableEq J]
      {K : ℕ} (S : Bool × Fin K → Sector) (d : Plane) (h : J → Plane)
      (s a e : J → ℝ)
      (M : Legs J (Bool × Fin K) L)
      (hs : ∀ j, 0 < s j)
      (hes : ∀ j, e j ≤ s j) (he : ∀ j, 0 ≤ e j) (ha : ∀ j, 0 ≤ a j)
      (hex : ∀ i, Exposed u L b (S i) d h s a)
      (bonus : Bonus u L b (fun _ => s) M (fun ω j k => e j / b ω * segreCount k)) :
    Asymptotic.const _ ((2*(K:ℝ) - √(2*(K:ℝ)))/2 * ∑ j, e j * a j) ≤
      multiCost u L S d h M - multiCost u L S d h (plain L b (fun _ => s))

/--
The pricing-penalty inequality. Applies to an arbitrary context under the
typedness and strict valuation hypotheses on the power argument Z. The
conclusion charges the weak composition loss bound `G` (continuous at the required
point only) and charges for the floor tap by including that tap on the right.
-/
class PenaltyTheory : Prop where
  bound {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
      {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
      (rate : Rate u L b)
      {X : Ω → Type} [∀ ω, Finite (X ω)] [∀ ω, Nonempty (X ω)]
      (A : ∀ ω, Env (X ω)) (c : ∀ ω, Body (L ω).lab (X ω))
      (S : Sector) (Z : ∀ ω, X ω → B)
      (d h s : ℝ) (hd : d < h) (hs : 0 < s)
      (pen : Ω → ℕ → ℝ) (G : ℝ × ℝ → ℝ) (ct : ContinuousAt G (0, (h-d)*S.mass/s))
      (ok : ∀ᶠ ω in u, (c ω).Sep ∧ (A ω).Typed S (Z ω) ∧
        (∀ x, (L ω).av (Z ω x) < exp (-(s / b ω))) ∧
        pen ω 0 = 0 ∧ Monotone (pen ω) ∧
        ∀ n [NeZero n] k, (𝔼 w : WeakComposition n k, pen ω (w.val 0)) ≤ G (1/b ω, (k:ℝ)/n/b ω)) :
    Asymptotic.mk u (fun ω =>
      (c ω + (Leg.series _ (Z ω) 0).atSite (up h)).cost (A ω)) ≤
      Asymptotic.mk u (fun ω =>
        (c ω + (Leg.series _ (Z ω) (pen ω)).atSite (up h) +
          Body.tap _ (up d) (Z ω)).cost (A ω)) +
      Asymptotic.const u (G (0, (h-d)*S.mass/s))

end OAI.NumberTheory.Beal.Degree
