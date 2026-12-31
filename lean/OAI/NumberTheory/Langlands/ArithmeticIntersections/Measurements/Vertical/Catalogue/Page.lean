module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Record

/-!
# Literal finite syntax for polynomial data

A dictionary for component pricing by extraction (#Y:extract in Measurements).

* `Page` describes records, oscillators and powers requests. Fixed (non-power)
  requests can go in the ambient stamp argument `T` to the extraction.
* `Page.Good` checks transitions against records **actually on the page**.
* `Page.filled` specifies the literal extraction stamp (one leg per record,
  one leg per powers request, each labelled by a finite list of exponents).
  Lists use any finite index type.
* `Page.kit` implements the page in `Kit` notation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue

open Oscillator Literal OC
open scoped NNRat

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

/-- A record leg. Single-bit version as well to present a singleton stock. -/
inductive Icon (N L : Type)
  | symbol (x : Book N) {I : Type} [Finite I] (v : L → I)
  | bit (x : Book N) (u : Set L)

namespace Icon

def stamp : Icon N L → Stamp s p N L
  | symbol x v => .record x v
  | bit x u => .record x (bitOf u)

def stock : Icon N L → Set (Offer s p N L)
  | symbol x v => slate x v
  | bit x u => {Offer.record x u}

def Agrees (x : Book N) (l k : L) : Icon N L → Prop
  | symbol y v => x = y → v l = v k
  | bit y u => x = y → (l ∈ u ↔ k ∈ u)

end Icon

def Agree (rs : List (Icon N L)) (x : Book N) (l k : L) : Prop :=
  ∀ r ∈ rs, r.Agrees x l k

def icons : List (Icon N L) → Stamp s p N L → Stamp s p N L
  | [], T => T
  | r :: rs, T => r.stamp.pair (icons rs T)

/-- Powers request (site, polynomial, intercept). -/
inductive Demand (s : Scale) (p : ℕ) [Fact p.Prime] (N L : Type)
  | whole (x : Book N) (v : Waves s p L) (b : ℝ)
  | span (x : Book N) (Z : Signal p L) (b : ℝ)

/-- Open-label polynomial array at time t. -/
structure Fits (M : Osc p L) (t : ℝ) (v : Waves s p L) : Prop where
  tame : ∀ l, Tame s (fun i => {v l i})
  here : ∀ l i, M.Here t l (v l i)

namespace Demand

def Legit (M : Osc p L) : Demand s p N L → Prop
  | whole _ v _ => ∃ t, Fits M t v
  | span _ Z _ => ∃ t, ∀ l, M.Here t l (Z l)

def stock (f : Frame s) : Demand s p N L → Set (Offer s p N L)
  | whole x v b => {⟨x, b, v⟩}
  | span x Z b => full f x Z b

def site : Demand s p N L → Book N
  | whole x _ _ | span x _ _ => x

/-- Finite lists of exponents; `point` toggles requiring the inclusion of 0. -/
structure Exponents (point : Bool) (X : Type) [Zero X] where
  I : Type
  [finite : Finite I]
  ask : I → X
  zero : point = true → ∃ i, ask i = 0

attribute [instance] Exponents.finite

def Menu (point : Bool) : Demand s p N L → Type 1
  | whole .. => Exponents point ℕ
  | span .. => Exponents point ℚ≥0

variable {point : Bool}

def tray (f : Frame s) : (d : Demand s p N L) → d.Menu point → Tray s p L
  | whole _ v b, (m : Exponents point ℕ) => {
      I := m.I
      score := fun i => m.ask i * b
      val := fun i => v ^ m.ask i }
  | span _ Z b, (m : Exponents point ℚ≥0) => {
      I := m.I
      score := fun i => m.ask i * b
      val := fun i => power f (m.ask i) Z }

def stamp (f : Frame s) (d : Demand s p N L) (m : d.Menu point) : Stamp s p N L :=
  (d.tray f m).stamp d.site

end Demand

def Menus (point : Bool) : List (Demand s p N L) → Type 1
  | [] => PUnit
  | d :: ds => d.Menu point × Menus point ds

def requests (f : Frame s) {point : Bool} :
    (ds : List (Demand s p N L)) → Menus point ds → Stamp s p N L → Stamp s p N L
  | [], _, T => T
  | d :: ds, (m, ms), T => requests f ds ms ((d.stamp f m).pair T)

def allStock {α : Type*} (g : α → Set (Offer s p N L)) (xs : List α) :
    Set (Offer s p N L) :=
  ⋃ x ∈ xs, g x

structure Page (s : Scale) (p : ℕ) [Fact p.Prime] (N L : Type) where
  osc : Osc p L
  recs : List (Icon N L)
  wants : List (Demand s p N L)

namespace Page

variable (P : Page s p N L)

structure Good : Prop where
  valid : P.osc.Good (fun t => Agree P.recs (0, t))
  legit : ∀ d ∈ P.wants, d.Legit P.osc

def filled (f : Frame s) {point : Bool} (m : Menus point P.wants) (T : Stamp s p N L) :
    Stamp s p N L :=
  icons P.recs (requests f P.wants m T)

def kit (f : Frame s) : Kit s p N L :=
  ⟨P.osc, allStock Icon.stock P.recs ∪ allStock (Demand.stock f) P.wants⟩

end Page

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue
