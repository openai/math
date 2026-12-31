module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Menu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOrder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeKernels

/-!
# Interaction of ruled packets

For reflective proof (ADS hmem and hcell especially). Estimates for
the flat interaction and the through action in the special case that
the packets run along rulings, with angular-frequency data.

* `Wing`: a leg, meaning paired ket and bra data. They use the same
  ruling and the same frequency profile. Helicity match is recorded
  separately. Four-linear actions accept two legs.
* `Fold`: data for one such action value. `Fold.cut` is based
  on the exact interaction; `Fold.table` is the leading form,
  a log profile interaction including (for opposite rulings of one
  chamber) a quadrature potential term.
* `WeaveTheory`: action estimates. In particular to two derivatives
  in frequency, and usable with one entry localized on patch scale — so
  the variational estimates can give *pointwise* control of residuals.
  Also analyticity and some selection-rule gain, and bounds or exact
  vanishing for unpaired interactions.

Here "leading" always in physical slot variables, by explicit
transformation of amplitudes into `std` variables. All pricing
uses ℓ as scale with exact exponent `r` and permits losses controlled
by the mild exponent `m` (see `Margin`). Main error is one order (r).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Size and longitude-localization -/

/-- Allowed loss for weaving. -/
def floss (m : ℝ) : ℝ := 10^120 * m

structure Margin (r m : ℝ) (ℓ : K) : Prop extends Pitch r m ℓ where
  margin : 10 * floss m < r

/-- Also impose the mild amplitude normalization. -/
structure Leaf.Easy (x : Leaf) (r m : ℝ) (ℓ : K) : Prop extends x.Mild r m ℓ where
  amp : Price (-m) x.U

/-- Test localized (apart from an extra-cost tail) on longitude window
of size ℓ. -/
def Pinched {B : Type} [Prices B] (r m : ℝ) (u : K → B) : Prop :=
  ∃ α : K, ∀ ψ, Price (r-m) (wrapAngle (ψ-α)) ∨ Price (r-m) (u ψ)

/-- Price requirement, gaining a power of ℓ in case of localization. -/
def DepthPrice (r m p : ℝ) (localization : Prop) (x : KC) : Prop :=
  Price (p - floss m) x ∧ (localization → Price (p+r - floss m) x)

/-- Motion cost of a leaf. The stamp itself isn't required to move
slowly under such a motion! -/
structure Glides (p : ℝ) (x : K → Leaf) : Prop where
  arc : Arc x
  frame (t : K) : t ∈ delta → Price p ((x t).L.frm.val - (x 0).L.frm.val)
  time (t : K) : t ∈ delta → Price p ((x t).L.τ - (x 0).L.τ)
  rad (t : K) : t ∈ delta → Price p ((x t).L.β - (x 0).L.β)
  slope (t : K) : t ∈ delta → Price p ((x t).g - (x 0).g)
  lip (t : K) : t ∈ delta → ∀ ψ, Price p (difZ ((x t).g - (x 0).g) ψ 1)

/-! ## Data -/

/-- Two ruling lines in the same frame, either equal, opposite, or
belonging to chambers separated in time at cost 0. -/
structure Line.With (a b : Line) : Prop where
  frame : a.frm = b.frm
  cases_geom : a = b ∨ (a.τ = b.τ ∧ a.β = -b.β) ∨ ExactPrice 0 (a.τ - b.τ)

@[ext (iff := false)] structure Wing where
  L : Line
  g : K → K
  hel : Fin 2
  hel' : Fin 2
  u : Pattern KC
  v : Pattern KC

namespace Wing

variable (a : Wing)

def ket : Leaf := ⟨a.L, a.hel, a.g, a.u⟩

def bra : Leaf := ⟨a.L, a.hel', a.g, a.v⟩

def bowl : Bowl := a.ket.bowl

def windBy (h : K → K) : Wing := { a with g := a.g + h }

/-- Same normal inversion parity in ket and bra. -/
def Mirror : Prop :=
  ∃ s : KC, (s = 1 ∨ s = -1) ∧
    (∀ ψ y, a.u ψ (-y) = s * a.u ψ y) ∧ (∀ ψ y, a.v ψ (-y) = s * a.v ψ y)

def Pinch (r m : ℝ) : Prop := Pinched r m a.u ∨ Pinched r m a.v

structure Easy (r m : ℝ) (ℓ : K) : Prop where
  ketEasy : a.ket.Easy r m ℓ
  braEasy : a.bra.Easy r m ℓ

/-- Data independent of longitude. -/
def Uniform : Prop :=
  ∀ ψ, a.g ψ = a.g 0 ∧ a.u ψ = a.u 0 ∧ a.v ψ = a.v 0

end Wing

/-- Choice of interaction. -/
inductive Fabric
  | flat | through

def Fabric.entry (k : Fabric) (ℓ : K) (x y z w : Leaf) : KC :=
  let f : Rad → Rad → Rad → Rad → KC :=
    match k with
    | .flat => afO 0
    | .through => throughBox
  f (x.packet ℓ) (y.packet ℓ) (z.packet ℓ) (w.packet ℓ)

/-- Leading matrix element of the through action, in
`Bowl.std` variables; compare `flatEntry`. -/
def thruEntry (u w z v : Pattern KC) : KC :=
  ∫ᶻ ψ, kip2 (z ψ) (thruDelay (stdM w v) ψ • u ψ) ∂circleZ

@[ext (iff := false)] structure Fold where
  a : Wing
  b : Wing

namespace Fold

variable (x : Fold)

def cut (k : Fabric) (ℓ : K) : KC :=
  k.entry ℓ x.a.ket x.b.ket x.a.bra x.b.bra

def Match : Prop := x.a.hel = x.a.hel' ∧ x.b.hel = x.b.hel'

/-- Predicted value, to use when `Match`. -/
def table (k : Fabric) (ℓ : K) : KC :=
  let a := x.a.bowl
  let b := x.b.bowl
  let f :=
    match k with
    | .flat => flatEntry ℓ a b
    | .through => thruEntry
  f (a.std x.a.u) (b.std x.b.u) (a.std x.a.v) (b.std x.b.v)

def Pinch (r m : ℝ) : Prop := x.a.Pinch r m ∨ x.b.Pinch r m

structure Easy (r m : ℝ) (ℓ : K) : Prop where
  geometry : x.a.L.With x.b.L
  left : x.a.Easy r m ℓ
  right : x.b.Easy r m ℓ

def aligned (i j : Fin 2) : Fold :=
  ⟨{x.a with hel := i, hel' := i}, {x.b with hel := j, hel' := j}⟩

/-- Pose variation. For moving simple crossings we only support pose
differentiation with one of the wings uniform in longitude. -/
structure Motion (x : K → Fold) (p : ℝ) : Prop where
  aket : Glides p (fun t => (x t).a.ket)
  abra : Glides p (fun t => (x t).a.bra)
  bket : Glides p (fun t => (x t).b.ket)
  bbra : Glides p (fun t => (x t).b.bra)
  steer : (x 0).a.L.τ = (x 0).b.L.τ ∨
    (∀ t ∈ delta, (x t).a.L.τ - (x t).b.L.τ = (x 0).a.L.τ - (x 0).b.L.τ ∧
      (x t).a.L.β + (x t).b.L.β = (x 0).a.L.β + (x 0).b.L.β) ∨
    (∀ t ∈ delta, (x t).a.Uniform) ∨ (∀ t ∈ delta, (x t).b.Uniform)

/-! ### Derivative estimates -/

abbrev Freqs := (K → K) × (K → K)

structure Allows (r m : ℝ) (h : K → K) : Prop where
  ribbon : Ribbon (r+m) h
  bound : Price (-m) h
  mean_zero : integralZ circleZ h = 0

def Allowed (r m : ℝ) (h : Freqs) : Prop :=
  Allows r m h.1 ∧ Allows r m h.2

/-- Both perturbations localized (e.g. perturb just one leg). -/
def pinching (r m : ℝ) (h : Freqs) : Prop :=
  Pinched r m h.1 ∧ Pinched r m h.2

def windBy (h : Freqs) : Fold := ⟨x.a.windBy h.1, x.b.windBy h.2⟩

/-- Derivative varying both frequencies; amplitudes fixed. -/
def beat (f : Fold → KC) (h : Freqs) (z : Fold) : KC :=
  difZ (fun t : K => f (z.windBy (t • h))) 0 1

structure Rates (r m p : ℝ) (f : Fold → KC) : Prop where
  value : DepthPrice r m p (x.Pinch r m) (f x)
  first {h : Freqs} : Allowed r m h →
    DepthPrice r m p (x.Pinch r m ∨ pinching r m h) (beat f h x)
  mixed {h g : Freqs} : Allowed r m h → Allowed r m g →
    DepthPrice r m p (x.Pinch r m ∨ pinching r m h ∨ pinching r m g)
      (beat (beat f h) g x)

end Fold

/-! ## Scatter -/

/-- Four leaves with a mismatch in the first pair. -/
structure Unequal (r m : ℝ) (ℓ : K) (x y z w : Leaf) : Prop where
  xEasy : x.Easy r m ℓ
  yEasy : y.Easy r m ℓ
  zEasy : z.Easy r m ℓ
  wEasy : w.Easy r m ℓ
  gap (ψ : K) : Low m (x.f ψ - z.f ψ)

/-- Scatter within a single ruling. -/
structure Scatter (r m : ℝ) (ℓ : K) (x y z w : Leaf) : Prop
    extends Unequal r m ℓ x y z w where
  y_line : y.L = x.L
  z_line : z.L = x.L
  w_line : w.L = x.L
  stamp_balance : x.g + y.g = z.g + w.g

/-! ## Weaving -/

/-- Main conclusions on interaction, at a pitch. -/
structure Woven (r m : ℝ) (ℓ : K) (k : Fabric) : Prop where
  prices {x : Fold} : x.Easy r m ℓ → x.Match →
    x.Rates r m 0 (fun z => z.table k ℓ) ∧
    x.Rates r m r (fun z => z.cut k ℓ - z.table k ℓ)
  arc {x : K → Fold} : (∀ t ∈ delta, (x t).Easy r m ℓ) →
    Fold.Motion x (floss m) →
    Arc (fun t => (x t).cut k ℓ) ∧ Arc (fun t => (x t).table k ℓ)
  mirror {x : Fold} : x.Easy r m ℓ → x.Match →
    x.a.Mirror → x.b.Mirror → ∀ i j,
    DepthPrice r m (2*r) (x.Pinch r m)
      (x.cut k ℓ - (x.aligned i j).cut k ℓ)
  flip {x : Fold} : x.Easy r m ℓ → ¬ x.Match →
    DepthPrice r m (4*r) (x.Pinch r m) (x.cut k ℓ)
  split {x y z w : Leaf} : Unequal r m ℓ x y z w →
    ∀ {L : Line}, x.L.With L →
      y.L ∈ ({x.L,L} : Set Line) → z.L ∈ ({x.L,L} : Set Line) →
      w.L ∈ ({x.L,L} : Set Line) →
      (y.L ≠ x.L ∨ z.L ≠ x.L ∨ w.L ≠ x.L) →
      k.entry ℓ x y z w = 0
  scatter {x y z w : Leaf} : Scatter r m ℓ x y z w →
    DepthPrice r m (4*r)
      (Pinched r m x.U ∨ Pinched r m y.U ∨ Pinched r m z.U ∨ Pinched r m w.U)
      (k.entry ℓ x y z w)
  arc_scatter {x y z w : K → Leaf} :
    (∀ t ∈ delta, Scatter r m ℓ (x t) (y t) (z t) (w t)) →
    Glides (floss m) x → Glides (floss m) y → Glides (floss m) z → Glides (floss m) w →
    Arc (fun t => k.entry ℓ (x t) (y t) (z t) (w t))

class WeaveTheory : Prop where
  woven : ∀ [Zoom] {r m : ℝ} {ℓ : K}, Margin r m ℓ → ∀ k, Woven r m ℓ k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
