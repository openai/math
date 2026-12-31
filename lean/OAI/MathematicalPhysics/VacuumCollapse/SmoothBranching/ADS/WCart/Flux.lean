module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoAmbient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionFG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Dirac

/-!
# Cartan forms and Weyl system

Operators for the periodic forced solve for linearized Einstein
(ADS qecho), and free modes (qres). Here is the strategy.

Write the background in compact disk coordinates with defining
function `z`. The source `H` for a compact perturbation `h` is a
covariant two-tensor; equation

```
dB(h) = z⁴ H
```

in the conventions of WAction (Bianchi compatibility `divC H = 0`).
We want normal perturbations (third-order vanishing at the wall,
normalizable boundary behavior).

The Weyl variable `W` is a covariant four-tensor given in the
orthonormal frame of the compact background (right frame).
We want

```
linWeyl(h) = z • disk W
```

with the linearization for the **compact** metric, `disk` converting
to disk coordinates. The chiral equation for `W` is

```
dirac (chiral χ W) = source χ H
```

for both chiralities. This formulation is key for the periodic solve;
`source` is a local first-order operator. At the wall we match each
chirality to the mirror-reflected opposite chirality.

Once we have such a `W`, we still need a metric perturbation.
We use the hyperboloid: the map `X = Hyp.X` from spacetime into
ambient five-space with metric `η` of signature `--+++` embeds
the **physical** background locally. While `X` blows up at the
wall, `n = z X` is regular there.

Encode the full linearized curvature in

```
flux H W
```

an ambient-skew-matrix-valued two-form on spacetime. The chiral
equation yields closedness; matching yields vanishing tangential
restriction at the wall. We can then solve by taking a primitive
`a` and returning `seed a` as compact perturbation. With a good
primitive at the wall, we should also get normal boundary behavior.

Conversely the form of a perturbation `h` is `form h`, a canonical
primitive for its curvature data. In particular if both `H` and
`W` are zero we get pure gauge recovery by taking a primitive `b`
for `form h` and returning a vector field `generator b`.

All these operators will be used on the closed disk, assuming smooth
extensions. They are local; the actual primitive constructions, and
the PDE solution for the chiral system, are separate steps.

**Conventions.** The ambient-skew matrix is given **covariantly**:
its action on a vector is by contracting in the second slot and
raising the first with `η⁻¹ = η`.  A k-form has k spacetime
coordinate indices, taking values in these matrices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix Cal Ext
open FG (Disk)
open Collar (V4 M4 z)
open Hyp (V5 M5)

abbrev Form1 (E : Type) := Fin 4 → M5 E
abbrev Form2 (E : Type) := Matrix (Fin 4) (Fin 4) (M5 E)

variable {F E : Type} [Field F] [Field E] [Algebra F E]

local notation "incl" => algebraMap F E

/-! ## Weyl tensors in the frame -/

/-- Pull back a covariant four-tensor. -/
def pull (A : M4 E) (R : R4 E) : R4 E := fun i j k l =>
  ∑ a, ∑ b, ∑ c, ∑ d, A a i * A b j * A c k * A d l * R a b c d

/-- Convert a frame four-tensor to disk coordinates. -/
def disk (x : V4 F) (W : R4 E) : R4 E :=
  pull ((Hyp.coframe x).map incl) W

/-- Convert a disk four-tensor to frame. -/
def frameR (x : V4 F) (R : R4 E) : R4 E :=
  pull ((Hyp.frame x).map incl) R

/-- Reflection across the plane perpendicular to unit spatial vector `v`.
Should fix the Weyl tensor at a wall point with spatial direction `v`. -/
def Reflects (v : V3 E) (W : R4 E) : Prop :=
  pull (Collar.border (refM v)) W = W

/-! ## Chiral source -/

def sch (x : V4 F) (H : M4 E) : M4 E :=
  let g := FG.base E x
  (2 : E)⁻¹ • H - (EE.pair g⁻¹ H / 6) • g

section Source

variable [Spots F E]

/-- Bare frame derivative. -/
def fd (f : V4 F → E) (x : V4 F) (i : Fin 4) : E :=
  ∑ j, Hyp.frame x j i • D j f x

def fdM {α β : Type} (f : V4 F → Matrix α β E) (x : V4 F) (i : Fin 4) : Matrix α β E :=
  of fun a b => fd (fun y => f y a b) x i

def fdB (b : V4 F → RHS E) (x : V4 F) (i : Fin 4) : RHS E :=
  (fdM (fun y => (b y).1) x i, fun a => fd (fun y => (b y).2 a) x i)

/-- Connection matrix of the frame, in direction frame `i`. -/
def conn : Fin 4 → M4 E :=
  Fin.cases 0 fun i => Collar.block 0 0 0 (-xGen i)

def cd (T : V4 F → M4 E) (x : V4 F) (i : Fin 4) : M4 E :=
  fdM T x i - (conn i)ᵀ * T x - T x * conn i

def schFrame (H : Disk F E) (x : V4 F) : M4 E :=
  let A := (Hyp.frame x).map incl
  Aᵀ * sch x (H x) * A

/-- Source curl in the frame. -/
def srcCurl (H : Disk F E) (x : V4 F) (a i j : Fin 4) : E :=
  let g := Hyp.η4 (F := E)
  let v := incl ∘ ((Hyp.frame x)ᵀ *ᵥ Hyp.v x)
  let T := schFrame H x
  let T' := cd (schFrame H) x
  let tv := T *ᵥ (g *ᵥ v)
  incl (z x) * (T' i a j - T' j a i)
    + 3 * (v i * T a j - v j * T a i)
    - (g a i * tv j - g a j * tv i)

/-- Weyl source three-form. In the frame, the exterior covariant derivative
of `W` in its last two slots should equal **minus** `current`. -/
def current (H : Disk F E) (x : V4 F) (a b i j k : Fin 4) : E :=
  let g := Hyp.η4 (F := E)
  let L := srcCurl H x
  let U := fun r s => g r i * L s j k + g r j * L s k i + g r k * L s i j
  U b a - U a b

/-- Right-hand side of the chiral equation, both evolution and constraint. -/
def source (χ : E) (H : Disk F E) (x : V4 F) : RHS E :=
  let C := current H x
  let P := fun (a : Fin 3) i j k =>
    C 0 a.succ i j k - χ * C (fstC a).succ (sndC a).succ i j k
  let R := of fun a b => P a 0 (fstC b).succ (sndC b).succ
  ((χ / 2) • (R + Rᵀ), fun a => χ * P a 1 2 3)

def ChiralEq (χ : E) (H : Disk F E) (W : V4 F → R4 E) (x : V4 F) : Prop :=
  dirac χ (chiral χ (W x)) (fdM (fun y => chiral χ (W y)) x) = source χ H x

end Source

/-! ## Ambient Cartan form -/

/-- Ricci block added to Weyl curvature. -/
def ricBlock (x : V4 F) (H : M4 E) : R4 E := fun i j k l =>
  let g := FG.base E x
  let T := sch x H
  g i k * T j l - g j k * T i l - g i l * T j k + g j l * T i k

/-- The linearized physical curvature defect, all slots lowered and
multiplied by z. Given in disk coordinates. -/
def full (x : V4 F) (H : M4 E) (W : R4 E) : R4 E :=
  disk x W + z x • ricBlock x H

section Ambient

variable [Cal.Circle F]

/-- Push a skew pair into ambient space, in each slot via `e` from
`Hyp` with a compact metric raising, multiplying by z. -/
def push (x : V4 F) (A : M4 E) : M5 E :=
  let N := Hyp.eta *ᵥ (incl ∘ Hyp.n x)
  let U := Hyp.eta * (Hyp.dn x).map incl * (FG.base E x)⁻¹
  let V := (incl (z x) / 2) • U - vecMulVec N (incl ∘ Hyp.vsharp x)
  let B := V * A * Uᵀ
  B - Bᵀ

def fluxAt (x : V4 F) (H : M4 E) (W : R4 E) : Form2 E :=
  of fun k l => push x (of fun i j => full x H W i j k l)

/-- Ambient two-form encoding curvature. -/
def flux (H : Disk F E) (W : V4 F → R4 E) (x : V4 F) : Form2 E :=
  fluxAt x (H x) (W x)

/-- The compact covector `⟨b n, dn⟩` (raising implicit on `b`). -/
def pitch (x : V4 F) (b : M5 E) : V4 E :=
  ((Hyp.dn x).map incl)ᵀ *ᵥ (b *ᵥ (incl ∘ Hyp.n x))

def seedAt (x : V4 F) (a : Form1 E) : M4 E :=
  of fun i j => pitch x (a i) j + pitch x (a j) i

/-- Construct metric perturbation from primitive. -/
def seed (a : V4 F → Form1 E) : Disk F E :=
  fun x => seedAt x (a x)

/-- Construct gauge vector field from primitive. -/
def generator (b : V4 F → M5 E) (x : V4 F) : V4 E :=
  (FG.base E x)⁻¹ *ᵥ pitch x (b x)

/-- Ratio `Y(z)/z` for the vector field `generator b`. -/
def rate (b : V4 F → M5 E) (x : V4 F) : E :=
  -((incl ∘ Hyp.pair 0 0 (Hyp.spatial x)) ⬝ᵥ (b x *ᵥ (incl ∘ Hyp.n x)))

variable [Spots F E] [Algebra ℚ E]

/-- Half the physical metric perturbation. -/
def alpha (h : Disk F E) (x : V4 F) : M4 E :=
  (2 : E)⁻¹ • FG.stripM 2 h x

/-- Curl of `alpha` (physical covariant derivative), multiplied by z.
Convention here: first slot of `alpha` held out, derivative slot last. -/
def beta (h : Disk F E) (x : V4 F) (i : Fin 4) : M4 E :=
  let g := FG.base E x
  let A := alpha h x
  let A' := EE.Spot.nabla (FG.base E) (alpha h) x
  let Av := A *ᵥ (incl ∘ Hyp.vsharp x)
  let B := of fun j k =>
    incl (z x) * A' k i j + incl (Hyp.v x k) * A i j - g k i * Av j
  B - Bᵀ

/-- Canonical primitive for a metric perturbation. -/
def form (h : Disk F E) (x : V4 F) : Form1 E := fun i =>
  let N := Hyp.eta *ᵥ (incl ∘ Hyp.n x)
  let U := Hyp.eta * (Hyp.dn x).map incl * (FG.base E x)⁻¹
  let B : M5 E := vecMulVec N (U *ᵥ alpha h x i)
  (B - Bᵀ) + push x (beta h x i)

end Ambient

/-! ## Conventions for forms -/

def eval1 (a : Form1 E) (X : V4 F) : M5 E :=
  ∑ i, X i • a i

def eval2 (b : Form2 E) (X Y : V4 F) : M5 E :=
  ∑ i, ∑ j, (X i * Y j) • b i j

def pull1 (A : M4 E) (U : M5 E) (a : Form1 E) : Form1 E := fun i =>
  Uᵀ * eval1 a (Aᵀ i) * U

def pull2 (A : M4 E) (U : M5 E) (b : Form2 E) : Form2 E :=
  of fun i j => Uᵀ * eval2 b (Aᵀ i) (Aᵀ j) * U

def Skew (m : M5 E) : Prop :=
  mᵀ = -m

def Skew1 (a : Form1 E) : Prop :=
  ∀ i, Skew (a i)

/-- Skew ambient matrices **and** skew 2-form. -/
def Skew2 (b : Form2 E) : Prop :=
  (∀ i j, Skew (b i j)) ∧ ∀ i j, b i j = -b j i

/-- Zero tangential restriction at the wall with spatial normal `w`. -/
def TraceZero (w : V3 F) (b : Form2 E) : Prop :=
  ∀ X Y : V4 F, w ⬝ᵥ Collar.tail X = 0 → w ⬝ᵥ Collar.tail Y = 0 → eval2 b X Y = 0

def Radial (a : V4 F → Form1 E) (x : V4 F) : Prop :=
  eval1 (a x) (Collar.put 0 (Collar.tail x)) = 0

variable [Spots F E]

def d0 (m : V4 F → M5 E) (x : V4 F) : Form1 E :=
  EE.Spot.dm m x

def d1 (a : V4 F → Form1 E) (x : V4 F) : Form2 E :=
  of fun i j => d0 (fun y => a y j) x i - d0 (fun y => a y i) x j

def Closed (b : V4 F → Form2 E) (x : V4 F) : Prop :=
  ∀ i j k, d0 (fun y => b y j k) x i +
            d0 (fun y => b y k i) x j +
            d0 (fun y => b y i j) x k = 0

/-! ## Smoothness notation -/

abbrev niceR (W : V4 F → R4 E) (x : V4 F) : Prop :=
  ∀ i j k l, nice (fun y => W y i j k l) x

abbrev nice1 (a : V4 F → Form1 E) (x : V4 F) : Prop :=
  ∀ i, niceM (fun y => a y i) x

abbrev nice2 (b : V4 F → Form2 E) (x : V4 F) : Prop :=
  ∀ i j, niceM (fun y => b y i j) x

def niceRHS (b : V4 F → RHS E) (x : V4 F) : Prop :=
  niceM (fun y => (b y).1) x ∧ niceV (fun y => (b y).2) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart
