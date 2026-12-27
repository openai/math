module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Board
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Disk realization

* `Canvas`: Entire series
* `Lens`: exponential precision site
* `Water`: germs on closed disks on that site

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal

namespace Disk

variable {P : Plaza} {L : Alphabet P} (B : Board L ℂ)

/-- Entire-series criterion (operator-valued, in cost topology).
For every `c`, on the nth coefficient we have exponentially small
cost at log-radius `-c*n` plus a polynomial allowance in
`log(1+n)` and the cost confidence parameter. -/
def Entire {X Y : B.C} (a : ℕ → (X ⟶ Y)) : Prop :=
  ∀ c : ℝ, B.Weigh (fun n : ℕ => lg n) (fun n => -(c * n)) a

/-- The *full* entire-series category (on this Board), formal
composition. We give shifts too — coefficients after substituting
`z + r*ζ`. In particular coefficient zero there is evaluation at `z`.
The specification asks for convergence for each coefficient of each shift.
-/
structure Canvas where
  C : Type 1
  [cat : LargeCategory C]
  [pre : Preadditive C]
  base : C ≃ B.C
  coeff {X Y : C} : (X ⟶ Y) → ℕ → (base X ⟶ base Y)
  inj (X Y : C) : Function.Injective (coeff (X := X) (Y := Y))
  full (X Y : C) (a : ℕ → (base X ⟶ base Y)) :
    (∃ f : X ⟶ Y, coeff f = a) ↔ Entire B a
  coeff_id (X : C) (n) : coeff (𝟙 X) n = if n = 0 then 𝟙 _ else 0
  coeff_add {X Y} (f g : X ⟶ Y) : coeff (f + g) = coeff f + coeff g
  coeff_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) (n) :
    coeff (f ≫ g) n = ∑ j ∈ Finset.range (n+1), coeff f j ≫ coeff g (n-j)
  shift {X Y} (f : X ⟶ Y) (z r : ℂ) : ℕ → (base X ⟶ base Y)
  shift_sum {X Y} (f : X ⟶ Y) (z r : ℂ) (n : ℕ) :
    HasSum (fun m : ℕ => ((m.choose n : ℂ) * z^(m-n) * r^n) • coeff f m)
      (shift f z r n)

attribute [instance] Canvas.cat Canvas.pre

/-- Precision index (nonprincipal ultrafilter on the naturals). -/
structure Index where
  u : Ultrafilter ℕ
  free : (u : Filter ℕ) ≤ atTop

/-- Exponential precision environment. Site is ultrapower with
loss scaled by 1/n. Specifically the tests are sequences; arrows
are sequences modulo equality along the ultrafilter. Loss is
ultralimit of loss/n. Covers are defined from losses and silence
as in TestSite.

We reuse Alphabet for the presentation of the abelian category of
reduced sheaves. The signal/label fields at precision are irrelevant. -/
structure Lens (L : Alphabet P) (i : Index) where
  Q : Plaza
  R : Alphabet Q
  seq : R.S.T ≃ (ℕ → L.S.T)
  join {U V} : (∀ n, seq U n ⟶ seq V n) → (U ⟶ V)
  join_eq {U V} (a b : ∀ n, seq U n ⟶ seq V n) :
    join a = join b ↔ ∀ᶠ n in i.u, a n = b n
  run {U V} : (U ⟶ V) → ∀ n, seq U n ⟶ seq V n
  run_spec {U V} (f : U ⟶ V) : join (run f) = f
  id (U) : join (fun _ => 𝟙 _) = 𝟙 U
  comp {U V W} (a : ∀ n, seq U n ⟶ seq V n) (b : ∀ n, seq V n ⟶ seq W n) :
    join (fun n => a n ≫ b n) = join a ≫ join b
  silent {U V} (a : ∀ n, seq U n ⟶ seq V n) :
    R.S.silent (join a) ↔ ∀ᶠ n in i.u, L.S.silent (a n)
  loss {U V} (a : ∀ n, seq U n ⟶ seq V n) :
    Tendsto (fun n => L.S.loss (a n) / n) i.u (𝓝 (R.S.loss (join a)))

/-- Closed disk (including points). -/
structure Closed where
  c : ℂ
  r : ℝ
  nn : 0 ≤ r

def Closed.set (d : Closed) : Set ℂ := Metric.closedBall d.c d.r

/-- Concentric chart strictly larger than d; k positive integer.
Variable normalized to unit disk. Jets are polynomials of degree
≤ kN at precision N; slack chosen so truncation is harmless upon
shrinking. -/
structure Chart (d : Closed) where
  r : ℝ
  pos : 0 < r
  k : ℕ
  kpos : 0 < k
  slack : d.r < r * Real.exp (-(1/k))

variable {d : Closed}
def Shrinks (p q : Chart d) : Prop :=
  q.r < p.r * Real.exp (-(1/p.k)) ∧ p.k ≤ q.k

abbrev size (p : Chart d) (N) := p.k * N + 1

variable {B} (C : Canvas B) {i : Index} (W : Lens L i)

abbrev Lens.len (Y : W.Q.Δ) : ℝ≥0∞ := W.R.S.entropy (W.R.F.obj Y)

def Loc {U : W.R.S.T} (P : ∀ V, (V ⟶ U) → Prop) : Prop :=
  ∃ S ∈ W.R.S.J U, ∀ V (a : V ⟶ U), S a → P V a

/-- Raw sequence of jets. -/
abbrev Word (p : Chart d) (X : C.C) (U : W.R.S.T) :=
  ∀ n, Fin (size p n) → Sec L (B.draw.obj (C.base X)) (W.seq U n)

variable {C W} {p : Chart d} {X Y : C.C} {U V : W.R.S.T}

/-- Radius bound with sublinear log-slack; used for `b=0`
(moderate; allowed as representatives), and `b=-1` (tiny). -/
def Rate (b : ℝ) (x : Word C W p X U) : Prop :=
  ∃ s : ℕ → ℝ, Tendsto (fun n => s n / n) i.u (𝓝 0) ∧
    ∀ᶠ n in i.u, ∀ j, B.ball (C.base X) (Real.exp (b*n + s n)) (x n j)

/-- Restriction of representatives (using chosen runs; only
ultrafilter-almost-everywhere matters). -/
def pull (a : V ⟶ U) (x : Word C W p X U) : Word C W p X V :=
  fun n j => res L (W.run a n) (x n j)

/-- Shrink chart on representatives: rescale polynomial. -/
def enter (q : Chart d) (x : Word C W p X U) : Word C W q X U :=
  fun n j =>
    if h : j.val < size p n then
      readout L (B.scalar (C.base X) (((q.r / p.r : ℝ) : ℂ)^j.val)) (x n ⟨j.val,h⟩)
    else 0

/-- Action on representatives: truncate product jet. -/
def move (f : X ⟶ Y) (x : Word C W p X U) : Word C W p Y U :=
  fun n j => ∑ k : Fin (size p n),
    if k ≤ j then
      readout L (B.draw.map (C.shift f d.c p.r (j.val-k.val))) (x n k)
    else 0

variable (C W)

/-- Germ functors on the precision site.

We specify germs directly on sections by representatives. Every
germ locally has a representative (some chart and some moderate
sequence of jets there). Refinement follows `enter`; restriction
follows `pull`. The inputs killed are exactly those *locally*
becoming tiny in a smaller chart. This pins the space: any two
charts admit common shrinking; to compare classes, move to one
chart and take the difference. Choices in `pull` don't matter,
as any two runs agree along the ultrafilter; representatives
vanishing along the ultrafilter automatically have zero class.
The action is also pinned: the moved family needn't be moderate
directly, but is locally moderate; there the formula is exact.
-/
structure Water where
  O : Closed → C.C ⥤ W.Q.Δ
  [additive (d : Closed) : (O d).Additive]

  put {d : Closed} {p : Chart d} {X : C.C} {U : W.R.S.T} (x : Word C W p X U) :
    Rate 0 x → Sec W.R ((O d).obj X) U

  add {d : Closed} {p : Chart d} {X : C.C} {U : W.R.S.T} (x y : Word C W p X U) (hx hy) :
    ∃ h, put (x+y) h = put x hx + put y hy

  natural {d : Closed} {p : Chart d} {X : C.C} {U V : W.R.S.T} (x : Word C W p X U) (hx) (a : V ⟶ U) :
    ∃ h, put (pull a x) h = res W.R a (put x hx)

  shrink {d : Closed} {p q : Chart d} {X : C.C} {U : W.R.S.T} (x : Word C W p X U) (hx) :
    Shrinks p q → ∃ h, put (enter q x) h = put x hx

  killed {d : Closed} {p : Chart d} {X : C.C} {U : W.R.S.T} (x : Word C W p X U) (hx) :
    put x hx = 0 ↔
      Loc W (U := U) fun _ a => ∃ q, Shrinks p q ∧ Rate (-1) (enter q (pull a x))

  represents (d : Closed) (X : C.C) (U : W.R.S.T) (y : Sec W.R ((O d).obj X) U) :
    Loc W fun V (a : V ⟶ U) =>
      ∃ (p : Chart d) (x : Word C W p X V) (h : Rate 0 x), put x h = res W.R a y

  acts {d : Closed} {p : Chart d} {X Y : C.C} {U : W.R.S.T} (x : Word C W p X U) (hx) (f : X ⟶ Y) :
    Loc W fun _ a =>
      ∃ h, put (pull a (move f x)) h =
        res W.R a (readout W.R ((O d).map f) (put x hx))

attribute [instance] Water.additive

end Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
