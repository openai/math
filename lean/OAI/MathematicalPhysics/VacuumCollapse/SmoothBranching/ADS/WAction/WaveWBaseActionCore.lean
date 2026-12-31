module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Duo

/-!
# Compact Einstein variations

The local differential operators for the action construction in the
reflecting problem: in particular ADS qecho (Legendre and variational
formulas), qscreen (work), qres (Ward identities).

Notation: `z` is the defining function, `g` the **compact** metric.
We take spacetime dimension four, cosmological constant −3. The physical
metric is `phys z g = z⁻² g`. The three equations we keep track of:

* `N z g`, compact Ricci defect: `z² (Ricci + 3 metric)` physical;
* `B z g`, compact Einstein: `z² Einstein` physical; trace reversal
  of `N`;
* `S z μ g`, compact Einstein density: `z² density` physical; `2μ`
  times `B` raised with the **compact** metric.

Here `μ` is the volume density of the **compact** metric, taken as an
argument. For real metrics use `EE.Spot.vol g`. It is useful to allow
other densities too: e.g. a complex volume differing by a scalar factor.

We also use `J z μ g h`, the flux term in the Lagrangian first
variation, compactified as well. Thus varying `g` in direction `h`,
the expected formula for the physical Lagrangian density is

```
δL = z⁻⁴ S : h + ∂·(z⁻³ J(h))
```

with the naive pairing and plain coordinate divergence; and with `μ`
tracking the volume through the variation. `W z μ g h k` is the curl
of `J` in metric space: `δ_h J(k) − δ_k J(h)`.

We need the variations of `N, B, S` through order three, and of `W`
through order two. In our notation

* `d`, `d2`, `d3` indicate derivatives with respect to the compact metric.
  The volume density, if present, is always implicitly varied too.
* No factorials: `d3N z g h k l` is the *mixed* third-order coefficient
  in `N(z, g + a h + b k + c l)`, i.e., the coefficient of `a b c`.
* E.g., `dW z μ g l h k` means metric variation in direction `l`
  (`h` and `k` kept fixed).

All the operators are defined directly in terms of the jets at the point,
so, in particular, no division by `z` is needed for them.

The underlying polynomials are built from the EE ones (`Reflect.Exterior.B.EE`).
We expose them here in the namespace `Raw`. The derivatives with respect to
the metric are computed using dual numbers, which works over ℚ-algebras,
including over the dual numbers themselves. This also lets us use them even
in the complex-valued setting, or over a ring of germs.

We occasionally use these formulas outside dimension four and with other
conventions: e.g., `green μ g h k` is the *ordinary*, **un**weighted Green
current (`g` physical metric and `h`, `k` variations thereof here).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cal Filter Ext
open Ext.EE (duo duoM)
open scoped Matrix DualNumber

/-- Choice of equation: Ricci (`N`), Einstein (`B`), density (`S`). -/
inductive Kind
  | ric | ein | den

namespace Raw

/-! ## Polynomials -/

/-- Metric two-jet. In context, it may be weighted or unweighted. -/
abbrev MJ (ι R : Type) :=
  Matrix ι ι R × (ι → Matrix ι ι R) × (ι → ι → Matrix ι ι R)

/-- Input data: metric jet, inverse, volume density. -/
abbrev State (ι R : Type) := MJ ι R × Matrix ι ι R × R

variable {ι R : Type}

def duoJ (h k : MJ ι R) : MJ ι R[ε] :=
  (duoM h.1 k.1, fun i => duoM (h.2.1 i) (k.2.1 i),
    fun i j => duoM (h.2.2 i j) (k.2.2 i j))

variable [Fintype ι] [CommRing R] [Algebra ℚ R]

/-- Lift a metric jet into the dual numbers as a constant. -/
def constJ (h : MJ ι R) : MJ ι R[ε] :=
  duoJ h 0

/-- Volume variation, using ordinary matrix trace; agrees with
`EE.linVol` for symmetric inverse. -/
def dvol (μ : R) (u h : Matrix ι ι R) : R :=
  EE.half * μ * (u * h).trace

/-- Lift a state to `s + ε δ_h s`. -/
def tangent (s : State ι R) (h : MJ ι R) : State ι R[ε] :=
  (duoJ s.1 h, duoM s.2.1 (EE.linInv s.2.1 h.1), duo s.2.2 (dvol s.2.2 s.2.1 h.1))

section

variable (o : Kind) (s : State ι R) (h k l : MJ ι R)

/-- Compact equation. For unweighted jets this gives the respective
unweighted operator. -/
def T : Matrix ι ι R :=
  match o with
  | .ric => EE.ricci s.2.1 s.1.2.1 s.1.2.2 + (3 : R) • s.1.1
  | .ein => EE.einstein (-3) s.1.1 s.2.1 s.1.2.1 s.1.2.2
  | .den => EE.density (-3) s.2.2 s.1.1 s.2.1 s.1.2.1 s.1.2.2

def dT : Matrix ι ι R :=
  (T o (tangent s h)).map TrivSqZeroExt.snd

def d2T : Matrix ι ι R :=
  (dT o (tangent s h) (constJ k)).map TrivSqZeroExt.snd

def d3T : Matrix ι ι R :=
  (d2T o (tangent s h) (constJ k) (constJ l)).map TrivSqZeroExt.snd

abbrev N := T .ric s
abbrev dN := dT .ric s h
abbrev d2N := d2T .ric s h k
abbrev d3N := d3T .ric s h k l

abbrev B := T .ein s
abbrev dB := dT .ein s h
abbrev d2B := d2T .ein s h k
abbrev d3B := d3T .ein s h k l

abbrev S := T .den s
abbrev dS := dT .den s h
abbrev d2S := d2T .den s h k
abbrev d3S := d3T .den s h k l

def J : ι → R :=
  EE.boundary s.2.2 s.2.1 s.1.2.1 h.1 h.2.1

/-- `dJ s h k` is variation along `h` with `k` fixed. -/
def dJ : ι → R := fun i =>
  (J (tangent s h) (constJ k) i).snd

def W : ι → R :=
  dJ s h k - dJ s k h

end

def dW (s : State ι R) (l h k : MJ ι R) : ι → R := fun i =>
  (W (tangent s l) (constJ h) (constJ k) i).snd

def d2W (s : State ι R) (l m h k : MJ ι R) : ι → R := fun i =>
  (dW (tangent s l) (constJ m) (constJ h) (constJ k) i).snd

/-- Compact jet to weighted jet. For physical metric `g`, the compact
jet is that of `z² g`; the weighted jet is `z² (g, z dg, z² ddg)`. -/
def weight (z : R) (dz : ι → R) (ddz : Matrix ι ι R) (J : MJ ι R) : MJ ι R :=
  let g := J.1
  let dg := J.2.1
  (g,
   fun i => z • dg i - (2 * dz i) • g,
   fun i j => z^2 • J.2.2 i j - (2 * z) • (ddz i j • g + dz j • dg i + dz i • dg j) +
     (6 * dz i * dz j) • g)

end Raw

/-! ## Local calculus -/

/-- Spacetime tensor. Real coordinates, possibly complex components. -/
abbrev Tensor (ι F E : Type) := (ι → F) → Matrix ι ι E

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
variable [Field F] [Field E] [Algebra F E] [Algebra ℚ E] [Spots F E]

local notation "V" => ι → F
local notation "M" => Matrix ι ι E

def phys (z : (ι → F) → F) (g : Tensor ι F E) (x : ι → F) : M :=
  ((z x)^2)⁻¹ • g x

def physVol (z : (ι → F) → F) (μ : (ι → F) → E) (x : ι → F) : E :=
  ((z x)^4)⁻¹ • μ x

def dz (E : Type) [Field E] [Algebra F E] [Spots F E]
    (z : V → F) (x : V) (i : ι) : E :=
  D i (fun y => algebraMap F E (z y)) x

def ddz (E : Type) [Field E] [Algebra F E] [Spots F E]
    (z : V → F) (x : V) : Matrix ι ι E :=
  Matrix.of fun i j => D i (fun y => dz E z y j) x

def jet (g : Tensor ι F E) (x : V) : Raw.MJ ι E :=
  (g x, EE.Spot.dm g x, EE.Spot.ddm g x)

variable (o : Kind) (z : (ι → F) → F) (μ : (ι → F) → E) (g : Tensor ι F E)

section

variable (h k l : Tensor ι F E) (x : ι → F)

def wjet : Raw.MJ ι E :=
  Raw.weight (algebraMap F E (z x)) (dz E z x) (ddz E z x) (jet g x)

/-- Compact state. -/
def data : Raw.State ι E :=
  (wjet z g x, (g x)⁻¹, μ x)

def T : M :=
  Raw.T o (data z μ g x)

def dT : M :=
  Raw.dT o (data z μ g x) (wjet z h x)

def d2T : M :=
  Raw.d2T o (data z μ g x) (wjet z h x) (wjet z k x)

def d3T : M :=
  Raw.d3T o (data z μ g x) (wjet z h x) (wjet z k x) (wjet z l x)

abbrev N := T .ric z 0 g x
abbrev dN := dT .ric z 0 g h x
abbrev d2N := d2T .ric z 0 g h k x
abbrev d3N := d3T .ric z 0 g h k l x

abbrev B := T .ein z 0 g x
abbrev dB := dT .ein z 0 g h x
abbrev d2B := d2T .ein z 0 g h k x
abbrev d3B := d3T .ein z 0 g h k l x

abbrev S := T .den z μ g x
abbrev dS := dT .den z μ g h x
abbrev d2S := d2T .den z μ g h k x
abbrev d3S := d3T .den z μ g h k l x

def J : ι → E :=
  Raw.J (data z μ g x) (wjet z h x)

/-- Variation along `h` with `k` fixed. -/
def dJ : ι → E :=
  Raw.dJ (data z μ g x) (wjet z h x) (wjet z k x)

def W : ι → E :=
  Raw.W (data z μ g x) (wjet z h x) (wjet z k x)

/-- Ordinary Green current. No weights. -/
def green : ι → E :=
  Raw.W (jet g x, (g x)⁻¹, μ x) (jet h x) (jet k x)

end

def dW (l h k : Tensor ι F E) (x : V) : ι → E :=
  Raw.dW (data z μ g x) (wjet z l x) (wjet z h x) (wjet z k x)

def d2W (l m h k : Tensor ι F E) (x : V) : ι → E :=
  Raw.d2W (data z μ g x) (wjet z l x) (wjet z m x) (wjet z h x) (wjet z k x)

/-! ### Divergences and Lie derivatives -/

/-- Compact divergence of a **covariant** source.
This is the operator in Bianchi when `B = z⁴ H`. -/
def divC (H : Tensor ι F E) (x : V) : ι → E :=
  z x • EE.Spot.divCov g H x + EE.pair (g x)⁻¹ (H x) • dz E z x

/-- Compact divergence of a **contravariant density** source.
This is the operator in Bianchi when `S = z⁴ H`. -/
def divB (H : Tensor ι F E) (x : V) : ι → E :=
  z x • EE.Spot.divDen g H x + EE.pair (g x) (H x) • ((g x)⁻¹ *ᵥ dz E z x)

/-- Lie derivative of a compact tensor, with `a = X(z)/z` supplied
explicitly so as to accommodate smooth data at `z = 0`. For a
metric or metric perturbation (or any covariant tensor), use
`wLie .ric`. For the three compact operators, use the same `o`
as in `T`, etc. -/
def wLie (X : V → ι → E) (a : V → E) (h : Tensor ι F E) (x : V) : M :=
  match o with
  | .ric | .ein => EE.Spot.lieCov X h x - (2 * a x) • h x
  | .den => EE.Spot.lieDen X h x - (2 * a x) • h x

/-- Smooth symmetric variation near the point. -/
structure SymAt [Streets F] (h : Tensor ι F E) (x : V) : Prop where
  nice : niceM h x
  symm : ∀ᶠ y in hood x, (h y).IsSymm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction
