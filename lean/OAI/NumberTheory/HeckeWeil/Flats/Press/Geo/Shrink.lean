module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Motion

/-!
# Shrink geometry and stencil

One box per pack. Sites `a` with placement paths to cells. Old cables
end up internal to cells. Supplies can use a new direction per edge.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Shrink

abbrev Site (D : Type) := Option D × Option D
abbrev Edge (D : Type) := Site D × Site D

variable {k : ℕ} {D B Y : Type}

/--
Placement path. `(none, x)`: for bodies with motion label `x`.
`(some d, y)`: outgoing exits for cables to neighbor in direction `d`
and motion label `y` there.
-/
def place (m : Bool) (a : Site D) : List (Port D) :=
  (a.1.toList ++ if m then a.2.toList else []).map (fun d => (d, false))

def center : Site D := (none, none)

lemma still m : place m (center (D := D)) = [] := by cases m <;> rfl

lemma place_dest m d j :
    place m (some d, j) = (d, false) :: place m (none, (j : Option D)) := rfl

def endpt (e : Edge D) (t : Bool) : Site D := if t then e.2 else e.1

/-- Identical placement path in either mode merits half cap. -/
def cap (e : Edge D) : ℚ :=
  if ∃ m, place m e.1 = place m e.2 then 1 / 2 else 1

variable (D) [Fintype D] [Nonempty D]

def market : Market where
  S := alphabet (Site D)
  A := alphabet (Edge D)
  endpt := endpt
  cost := cap
  pos _ := by unfold cap; split <;> norm_num
  size := by
    change 2 ≤ Fintype.card (Site D)
    have := Fintype.card_pos (α := D)
    simp only [Fintype.card_prod, Fintype.card_option]
    nlinarith
  connected x _ h step y := step (x, y) h
  ε := epsilon
  εpos := epsPos

abbrev H := Bool × Edge D

-- Tags: old cable (outgoing site and original slot) or supply (edge).
def shape (k : ℕ) : Shape where
  market := market D
  R := alphabet Unit
  L := alphabet Unit
  C := alphabet (Site D)
  T := alphabet ((Site D × Vec k) ⊕ (Edge D))

variable {D}

def undo (l : List (Port D)) := l.reverse.map rev

/-- From placement of one site to placement of another at the same box. -/
def path (h : H D) := undo (place h.1 h.2.1) ++ place h.1 h.2.2

def here : H D := (false, center, center)

def nextD (d : D) : H D := (false, center, some d, none)

/-- Scale forecasts by packet size so each head has this approximate volume. -/
def forecast (u : ℕ) (μ : Port D → ℝ) (d : D) := 2 ^ u * μ (d, false)

variable (u : ℕ) (w : Window k D (H D))

/-- Motion label (for slot `i` at location given by `h`). -/
def label (h : H D) (i : Vec k) : Option D :=
  paint (heads k u) (forecast u (w.μ h)) (top u i)

def offset (d : Port D) (i : Vec k) : Vec k :=
  w.shift here d + i

def own (i : Vec k) : Site D := (none, label u w here i)

/-- Look up motion label at neighbor, translating slot. -/
def dest (i : Vec k) (d : D) : Site D :=
  (some d, label u w (nextD d) (offset w (d, false) i))

/-- Supply emits when placement paths differ. -/
def emit (m : Bool) (e : Edge D) : Option (Edge D) :=
  if place m e.1 = place m e.2 then none else some e

def rule : Local (shape D k) k D (Edge D) (H D) where
  layout _ := {
    active := fun _ => true
    body := own u w
    exit := fun i d => if d.2 then own u w i else dest u w i d.1
  }
  owner _ := ()
  -- Follow edge in either orientation.
  dart m _ d := ((m, endpt d.1 d.2, endpt d.1 (!d.2)), ())
  -- In slot `a`, pull that site by walking back along its placement path.
  pull m _ a := ((m, a, center), (), a)
  routes m _ := {
    old := fun i d =>
      (none, Sum.inl (if d.2 then ((some d.1, label u w here i), offset w d i)
        else (dest u w i d.1, i)))
    supply := fun e => (emit m e, Sum.inr e)
  }

def stencil : Stencil (shape D k) k D (Edge D) where
  H := alphabet (H D)
  path := path
  rule := rule u

variable [Fintype B] [Fintype Y] [AddCommGroup Y]

abbrev win (f : Fabric D B (Y × Vec k)) (b : B) : Window k D (H D) :=
  (stencil u).window f b

def pattern (f : Fabric D B (Y × Vec k)) :=
  (stencil u).pattern f

lemma slots_all (f : Fabric D B (Y × Vec k)) b :
    slots (pattern u f) b = univ := by
  change ({ _i : Vec k | true = true } : Finset _) = _
  simp

lemma here_mean (f : Fabric D B (Y × Vec k)) b :
    (win u f b).μ here = f.mean b := rfl

lemma next_mean (f : Fabric D B (Y × Vec k)) b d :
    (win u f b).μ (nextD d) = f.mean (f.graph.dart b (d, false)).1 := rfl

lemma charge (f : Fabric D B (Y × Vec k)) b e :
    routed (((pattern u f).plan false).routes b) e +
    routed (((pattern u f).plan true).routes b) e ≤ 2 * (cap e : ℝ) := by
  change (if (emit false e).isSome then (1 : ℝ) else 0) +
    (if (emit true e).isSome then (1 : ℝ) else 0) ≤ _
  by_cases h₀ : place false e.1 = place false e.2 <;>
    by_cases h₁ : place true e.1 = place true e.2 <;>
    norm_num [emit, cap, h₀, h₁, Option.isSome]

lemma count (f : Fabric D B (Y × Vec k)) :
    N f (pattern u f) * 2 ^ k = (f.n : ℝ) := by
  simp only [N, occ, Busy, slots_all, univ_nonempty, and_true]
  change (∑ z : (B × Unit) × Y, if f.live z.1.1 then (1 : ℝ) else 0) * _ = _
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  simp [Fabric.n]
  ring

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Shrink
