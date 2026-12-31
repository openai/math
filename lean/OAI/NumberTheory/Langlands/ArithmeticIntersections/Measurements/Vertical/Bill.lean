module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Kit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Quote

/-!
# Bills and robust costs (core interface)

* `bill`: oscillator extraction plus arbitrary finite stock use.
* `total`: takes account of an external probe (background).
* `Bounded`: a kit extension with two-sided bounds on price increment in all contexts.
* `Spend`: tracks the difference of upper and lower bounds.
* `Charge`: one-sided cost bound for adding offers (zero automatic lower bound).
* `Available`: can freely add one offer to the stock.

These are at component scale (already `k`-limit, before external ultralimit).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open OC Oscillator

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

namespace Offer

/-- Index `true` means the offer is taken. -/
abbrev token (a : Offer s p N L) : Stamp s p N L :=
  .single a.site (fun b : Bool => if b then a.score else 0)
    (fun l b => if b then a.val l else 1)

/-- Powers through a finite cap. -/
abbrev powers (a : Offer s p N L) (n : ℕ) : Stamp s p N L :=
  .single a.site (fun j : Fin (n+1) => (j.val : ℝ) * a.score)
    (fun l j => a.val l ^ j.val)

end Offer

/-- Prepend the tokens of a list of offers to a contextual stamp,
innermost factor first. -/
def roll : List (Offer s p N L) → Stamp s p N L → Stamp s p N L
  | [], T => T
  | a :: w, T => roll w (a.token.pair T)

/-- Every offer of the list is in the given stock. -/
def UsesStock (S : Set (Offer s p N L)) (w : List (Offer s p N L)) : Prop :=
  ∀ a ∈ w, a ∈ S

variable [Finite L] (c : LocalScene p N)

/-- Quotation with arbitrary offers from stock. -/
def bill (K : Kit c.s p N L) (T : Stamp c.s p N L) : Probe c.D.data L :=
  ⨆ w, ⨆ (_ : UsesStock K.stock w), c.frame.quote c.reader K.osc (roll w T)

variable (P : Probe c.D.data L) (K : Kit c.s p N L)

/-- Total with an opaque background probe. -/
def total (T : Stamp c.s p N L) : Probe c.D.data L := P * bill c K T

/-- Robust bounds on price increment. The contexts tested are:
1. labels pulled back throughout along `g`;
2. independent kit extension `H` after pullback (introduces no new names in common
   with `J`);
3. arbitrary test stamp `T` in that extension.
The background probe goes through the transaction unchanged.
-/
structure Bounded (J : Kit c.s p N L) (lo hi : ℝ) : Prop where
  source : K.Good
  target : J.Good
  sub : K.Sub J
  bounds {M : Type} [Finite M] (g : M → L)
    {H : Kit c.s p N M} (good : H.Good) (subH : (K.pull g).Sub H)
    (apart : (K.pull g).Apart H (J.pull g))
    {T : Stamp c.s p N M} (legal : T.Legal H.osc) :
    (total c (P.pull g) H T).shift lo ≤
      total c (P.pull g) (H.union (J.pull g)) T ∧
    total c (P.pull g) (H.union (J.pull g)) T ≤
      (total c (P.pull g) H T).shift hi

/-- Budget to get from the old kit to a new one. It is only the difference
of upper and lower costs that counts. -/
def Spend (J : Kit c.s p N L) (ε : ℝ) : Prop :=
  ∃ lo, Bounded c P K J lo (lo + ε)

/-- Robust cost to add offers. -/
structure Charge (S : Set (Offer c.s p N L)) (d : ℝ) : Prop where
  good : K.Good
  legal : K.Legal S
  bound {M : Type} [Finite M] (g : M → L)
    {H : Kit c.s p N M} (goodH : H.Good) (subH : (K.pull g).Sub H)
    {T : Stamp c.s p N M} (legalT : T.Legal H.osc) :
    total c (P.pull g) (H.add ((fun a => a.pull g) '' S)) T ≤
      (total c (P.pull g) H T).shift d

/-- No cost to add one offer (with arbitrary multiplicities). -/
def Available (a : Offer c.s p N L) : Prop :=
  Charge c P K {a} 0

/-- Strong supply: free to add the full request. -/
def Supply (x : Book N) (Z : Signal p L) (b : ℝ) : Prop :=
  Charge c P K (full c.frame x Z b) 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
