module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Vertical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Page

/-!
An explicit version of vertical Jensen. Here price uses literal
requests as in Y:extract; with varying scores also on the spectator's
small legs; and on recorded-symbol legs if desired.

Our list order convention for powers requests groups fixed-signal
requests then varying-signal requests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open Catalogue

variable {H T : Type} {c : LocalScene p N}

/-- A record leg (even allowing its own scores to vary). -/
structure Memo (N L T : Type) where
  x : Book N
  I : Type
  [finite : Finite I]
  v : L → I
  score : (T → ℝ) → I → ℝ
  scores : ∀ i, Scoring (fun s => score s i)

attribute [instance] Memo.finite

def Memo.info (r : Memo N L T) : Icon N L := .symbol r.x r.v

/-- The scored record legs as a probe. -/
def records [Finite L] (c : LocalScene p N) (s : T → ℝ)
    (rs : List (Memo N L T)) : Probe c.D.data L :=
  (rs.map fun r => c.D.score r.x r.v (r.score s)).prod

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

/-- Passive spectator, excluding the explicit records. -/
structure Extra (c : LocalScene p N) (L T : Type) where
  A : Ports c.C
  B : Ports c.C
  I : Type
  [finite : Finite I]
  F : Tensor.Format (Book N) I
  g : L → I → Mor A.obj B.obj
  score : (T → ℝ) → I → ℝ
  scores : ∀ i, Scoring (fun s => score s i)
  legal : ∀ s, Legal c.good A B F (score s) g

attribute [instance] Extra.finite

def Extra.cash [Finite L] (e : Extra c L T) (s : T → ℝ) : Probe c.D.data L :=
  c.D.token e.A e.B e.F (e.score s) e.g

/-- A powers request with fixed entries. Initial score in `d` ignored. -/
structure Wish (c : LocalScene p N) (L T : Type) where
  d : Demand c.s p N L
  score : (T → ℝ) → ℝ
  scores : Scoring score

def Wish.want (w : Wish c L T) (s : T → ℝ) : Demand c.s p N L :=
  match w.d with
  | .whole x v _ => .whole x v (w.score s)
  | .span x Z _ => .span x Z (w.score s)

def Line.want (r : Line p L H T) (c : LocalScene p N)
    (u : H → QpBar p) (s : T → ℝ) : Demand c.s p N L :=
  .span (0, r.time) (r.request u) (r.score s)

/-- A component price family in literal syntax; `L` labels,
`H` scalar inputs and `T` score parameters, all to be finite.
Replaces static stamp tag scores. -/
structure Album (c : LocalScene p N) (L H T : Type) where
  osc : Osc p L
  recs : List (Memo N L T)
  valid : osc.Good (fun t => Agree (recs.map Memo.info) (0, t))

  wishes : List (Wish c L T)
  legit : ∀ w ∈ wishes, w.d.Legit osc
  lines : List (Line p L H T)
  live : ∀ r ∈ lines, ∀ j,
    osc.Live r.time (Agree (recs.map Memo.info) (0, r.time)) (r.z j)

  static : Stamp c.s p N L
  legal : static.Legal osc
  score : (T → ℝ) → static.tag.Val → ℝ
  format : ∀ s, static.tag.fmt.LocalSum (score s)
  scores : ∀ i, Scoring (fun s => score s i)

  extra : Extra c L T
  offset : ℝ

namespace Album

variable (a : Album c L H T)

abbrev stamp (s : T → ℝ) : Stamp c.s p N L :=
  { a.static with tag := { a.static.tag with score := a.score s, ok := a.format s } }

def wants (u : H → QpBar p) (s : T → ℝ) : List (Demand c.s p N L) :=
  a.wishes.map (·.want s) ++ a.lines.map (·.want c u s)

def fill (u : H → QpBar p) (s : T → ℝ) {point : Bool} (m : Menus point (a.wants u s)) :
    Stamp c.s p N L :=
  requests c.frame _ m (a.stamp s)

variable [Finite L]

def background (s : T → ℝ) : Probe c.D.data L :=
  a.extra.cash s * records c s a.recs

/-- Price: supremum at literal menus and caps; plus offset. -/
def price (point : Bool) (u : H → QpBar p) (s : T → ℝ) : EReal :=
  (⨆ m : Menus point (a.wants u s), ⨆ w : Caps,
    (a.background s * c.frame.cap c.reader a.osc noPenalty w (a.fill u s m)).price)
  + a.offset

end Album

def AlbumClaim : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {N L H T : Type} [Nontrivial N]
    (c : LocalScene p N) {I},
    Bridge c.D c.budget I c.reader → Compatible c.D.toPrice c.good c.budget I →
    ∀ [Finite L] [Finite H] [Finite T] (a : Album c L H T) (point : Bool),
      (∀ u s (m : Menus point (a.wants u s)) (w : Caps),
        let S := a.fill u s m
        Valid c.budget (c.frame.src a.osc noPenalty w S)
          (c.frame.dst a.osc noPenalty w S) S.tag (c.frame.entries a.osc w S)) ∧
      Salon.Vertical (a.price point)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
