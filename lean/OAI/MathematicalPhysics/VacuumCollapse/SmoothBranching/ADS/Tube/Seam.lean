module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Split
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Passage through the radiating region: statement

The passage of two families of concentrated high frequency waves through a
radiating compactified slab, for the split conformal field equations.

This plays the role of Proposition "Continuation on the compactified slab"
(ADS, beginning of file atube): an exact evolution result, suitable
for application between the capped data and exit in the reference
collapse reversal. We phrase it as a standalone continuum PDE
theorem. The admissible initial histories use the physical-space
profile bounds; in the hard slots we don't even need the extra initial
gauge normalization by retarded multipliers. Rather than specifying
a gauge/projected system in the theorem, we give conclusions about
the full split equations (in particular exactness of the solution
throughout a vacuum domain). Of the many output
bounds we register here only those used externally.

See also `CEFE.Split`: the ADS letters I, B, F, c correspond,
respectively, to `I`, `U`, `b`, `a`. Our residual `T` always uses the
divergence form **including** in the last row.

Conventions:

* Work in an ultrapower; estimates on arbitrary hyperpoints stand
  for uniform estimates, including when the points vary with other
  indices. `Hy α` denotes hyperquantities, `Ev` eventual truth;
  see the files under `SmoothBranching.Ultra`.
* Spacetime coordinates are labeled 0 through 3, time first. Fields
  on our unit three-torus are written as spatially periodic lifts.
  Field representatives are defined for all times; we will require
  smoothness globally but impose the PDE and rate estimates **on**
  the slab (including its boundaries).
* The known history, up to an error negligible to all orders, is given
  in overlapping profiles: background + soft (mean of the fast
  oscillations) + hard (oscillating) terms. The phase charts guide
  the concentrated waves. We require at most subpower-many charges
  of controlled winding; we allow overlap and interactions at the start.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open CEFE Ultra
open Filter Topology
open scoped Matrix ContDiff FastInstances FastInstances.Normed

abbrev Fld (E : Type) := V 4 → E
abbrev HF (E : Type) := Hy (Fld E)
abbrev Word := List (Fin 4)
abbrev Axis := Fin 4 → ℤ
abbrev Charge := Bool → Axis
abbrev CX (E : Type) := E × E

variable {E : Type}

def T (u : Fld Split) : Fld Res := fun x => resDivAt u x 0

/-- All ordinary fields at one parameter. See `Ready`. -/
class Load where
  /-- Forward ray charts, one for each family. -/
  chart : Bool → Fld (V 4)
  /-- Regular comparison solution through the slab. -/
  refSol : Fld Split
  /-- Smaller values denote the protected exterior and torus extension. -/
  side : Fld ℝ
  /-- Residual target for evolution. -/
  target : Fld Res
  /-- The known first part of the slab and the exterior sector,
  arbitrarily extended. -/
  history : Fld Split
  /-- Smooth part of known soft history minus reference. -/
  calm : Fld Split
  /-- Soft profiles in history, tapered in time. -/
  haze : Bool → Fld Split
  /-- Hard profiles in history, before phase. -/
  tones : Charge → Fld (CX Split)

export Load (chart refSol side target history calm haze tones)

/-- Setup.

* Base small parameter `w` (ADS h); negative powers price losses.
* Early-time scale exponent `b`, sheet chart radius `r`.
* Distinguished `crossing` time.
* Charge truncation `depth`, `winding` integer turns on each phase.
* Parameter type and inputs depending continuously on it.

The data we use in estimates are usually at *one* parameter (`Pick`).
This suffices for uniformity since we can take any hyperparameter.
-/
class Setup where
  w : Hy ℝ
  pos [UIdx] : 0 < w
  lt [UIdx] : w < 1
  tiny : w ≺ 1
  b : ℝ
  b_pos : 0 < b
  b_le : b ≤ 0.000001
  r : ℝ
  r_pos : 0 < r
  r_le : r ≤ 1
  crossing : Hy ℝ
  depth : Hy ℕ
  winding : Hy (Bool → Axis →+ ℤ)
  Par : Type
  [space : TopologicalSpace Par]
  [compact : CompactSpace Par]
  [inhabited : Nonempty Par]
  data : Hy (Par → Load)

export Setup (w b r crossing depth winding Par data)
attribute [instance_reducible] Setup.space
attribute [instance] Setup.space Setup.compact Setup.inhabited

variable [Setup]

/-- An arbitrary choice of parameter. -/
class Pick where
  param : Hy Par

export Pick (param)

instance instLoadPick [Pick] [UIdx] : Load := data param

/-- Vary over the parameter family. -/
def vary [UIdx] {α : Type} (x : [Load] → α) : Par → α := fun p => @x (data p)

/-! ## Estimates -/

/-- Budget of subpower losses. -/
def loss : Budget := Budget.subpow 0 w⁻¹

/-- Upper bound of size w^(a−o(1)). -/
def Size [Norm E] (a : ℝ) (x : Hy E) : Prop :=
  ‖x‖ ≲[loss] w ^ a

def Tiny [Norm E] (x : Hy E) : Prop :=
  ∀ a, Size a x

/-- Negligible through each standard derivative on a region. -/
def Negl [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Hy (Set (V 4))) (f : HF E) : Prop :=
  ∀ (l : Word) (x : Hy (V 4)), Ev (x ∈ s) → Tiny (pds l f x)

/-! ## Fields and parameter continuity -/

def lat (k : Fin 3 → ℤ) : V 4 :=
  tx 0 (fun i => (k i : ℝ))

def SpacePer (f : Fld E) : Prop :=
  ∀ x k, f (x + lat k) = f x

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Fine (f : Fld E) : Prop where
  cd : ContDiff ℝ ∞ f
  periodic : SpacePer f

def Cts (f : Par → Fld E) : Prop :=
  ∀ p x, TendsCAt ∞ (𝓝 p) f (f p) x

structure Family (f : Par → Fld E) : Prop where
  cts : Cts f
  periodic (p : Par) : SpacePer (f p)

end

structure Inputs [UIdx] : Prop where
  chartCts (s : Bool) : Cts (vary (chart s))
  refFamily : Family (vary refSol)
  sideFamily : Family (vary side)
  targetFamily : Family (vary target)
  historyFamily : Family (vary history)
  calmFamily : Family (vary calm)
  hazeFamily (s : Bool) : Family (vary (haze s))
  tonesFamily (k : Charge) : Family (vary (tones k))

/-! ## Regions -/

def τ [UIdx] : ℝ := w ^ b
def firstTime [UIdx] : ℝ := crossing - 2 * τ
def topTime : ℝ := 0.25

def slabTo [UIdx] (t : ℝ) : Set (V 4) :=
  {x | x 0 ∈ Set.Icc firstTime t}

def slab [UIdx] : Set (V 4) := slabTo topTime

/-- The early-time exception to sheet separation lasts until here. -/
def separated [UIdx] : ℝ := crossing + w ^ (b / 3)

def sector [Load] [UIdx] (a c : ℝ) : Set (V 4) :=
  {x ∈ slab | side x ≤ a ∨ x 0 ≤ crossing - c * τ}

/-- Larger known region (errors negligible). -/
def buffered [Load] [UIdx] : Set (V 4) := sector 5 1

/-- Here matching is exact. -/
def known [Load] [UIdx] : Set (V 4) := sector 1 1.75

def active [Load] [UIdx] : Set (V 4) := {x ∈ slab | 0 ≤ side x}

def pastCone [UIdx] (x : V 4) : Set (V 4) :=
  {y ∈ slab | ‖sp x - sp y‖ ≤ 0.0005 * (x 0 - y 0)}

/-! ## Ray geometry -/

def transverse (z : V 4) : V 2 := sp (sp z)

def disc (a : ℝ) : Set (V 4) := {z | ‖transverse z‖ < a}

def deck (k : ℤ) : V 4 := Pi.single 1 (2 * Real.pi * k)

/-- A ray chart on the open disc of radius r, all times. Its first
spatial coordinate is an optical phase. -/
structure RayChart (g : Fld (V 4)) : Prop where
  time (z) : g z 0 = z 0
  turn (z k) : g (z + deck k) = g z
  bound : ∀ z ∈ disc r, ‖sp (g z)‖ ≤ 0.4
  det : ∀ z ∈ disc r, (jacmat g z).det ≠ 0
  inj : ∀ z ∈ disc r, ∀ z' ∈ disc r, g z' = g z → ∃ k, z' = z + deck k

section

variable [Load]

def tube (s : Bool) (a : ℝ) : Set (V 4) :=
  {x | ∃ z ∈ disc a, ∃ k, x = chart s z + lat k}

open Classical in
def back (s : Bool) (x : V 4) : V 4 :=
  if h : ∃ z ∈ disc r, ∃ k, x = chart s z + lat k then h.choose else 0

def frame (x : V 4) : Mat 4 4 := (refSol x).cof

def pairing (x u v : V 4) : ℝ := mdot (frame x *ᵥ u) (frame x *ᵥ v)

def sideNormal (x : V 4) : V 4 := parts side x ᵥ* (frame x)⁻¹

structure Geometry [UIdx] : Prop where
  ray (s : Bool) : RayChart (chart s)
  clear (s : Bool) : ∀ z ∈ slab, z ∈ disc r → 6 ≤ side (chart s z)
  optical (s : Bool) : ∀ z ∈ slab, z ∈ disc r →
    ∀ i : Fin 4, i ≠ 1 →
      pairing (chart s z) (pd 0 (chart s) z) (pd i (chart s) z) = 0
  separate (s s' : Bool) : ∀ z ∈ slab, separated ≤ z 0 →
    z ∈ disc r → ∀ z' ∈ disc r, chart s z = chart s' z' → s ≠ s' →
      w ^ (0.6 : ℝ) ≤ ‖transverse z‖ + ‖transverse z'‖

end

/-- In a compact subset. -/
def Within {X : Type} [TopologicalSpace X] (p : X → Prop) (x : Hy X) : Prop :=
  ∃ s : Set X, IsCompact s ∧ (∀ y ∈ s, p y) ∧ Ev (x ∈ s)

def q₀ : ℝ := 0.00001
def q : ℝ := 0.0001

/-- Derivative costs allowed above a fixed order. -/
def Tame [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Hy (Set (V 4))) (f : HF E) : Prop :=
  ∀ (l : Word) (x : Hy (V 4)), Ev (x ∈ s) →
    ‖pds l f x‖ ≲ w ^ (-q₀ * ↑(l.length - 20 : ℕ))

structure Margins [Pick] : Prop where
  chartTame (s : Bool) : Tame (slab ∩ disc r) (chart s)
  refTame : Tame slab refSol
  sideTame : Tame slab side
  frameMargin (x : Hy (V 4)) : Ev (x ∈ slab) →
    Within (fun f => Thread f 0) (frame x)
  sideMargin (x : Hy (V 4)) : Ev (x ∈ slab ∧ side x ∈ Set.Icc 0 5) →
    Within timelike (sideNormal x)
  discMargin (s : Bool) (z : Hy (V 4)) : Ev (z ∈ slab ∩ disc r) →
    1 ≲ (jacmat (chart s) z).det
  transverseMargin (s s' : Bool) (z z' : Hy (V 4)) : s ≠ s' →
    Ev (z ∈ slab ∩ disc r ∧ z' ∈ disc r ∧ chart s z = chart s' z') →
      1 ≲ pairing (chart s z) (pd 0 (chart s) z) (pd 0 (chart s') z')
  transition (s s' : Bool) (z z' : Hy (V 4)) (l : Word) : s ≠ s' →
    Ev (z ∈ slab ∩ disc r ∧ z' ∈ disc r ∧ chart s z = chart s' z') →
    (∀ i ∈ l, i < 2) →
    ‖pds l (transverse ∘ back s' ∘ chart s) z‖ ≲[loss]
      w ^ (-q₀ * l.length) * (w + ‖transverse z‖ + ‖transverse z'‖)

/-! ## Profile bounds -/

def rate [UIdx] (p : ℝ) (z : V 4) : ℝ :=
  max (w ^ (-p)) (w + ‖transverse z‖)⁻¹

def cost [UIdx] (p : ℝ) (z : V 4) (i : Fin 4) : ℝ :=
  if i < 2 then w ^ (-p) else rate p z

def InTube [Load] [Zero E] (s : Bool) (f : Fld E) : Prop :=
  ∀ x ∉ closure (tube s (r / 2)), f x = 0

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Size with isotropic derivative cost exponent p. -/
structure Smooth (p v : ℝ) (f : HF E) : Prop where
  fine : Ev (Fine f)
  est (l : Word) (x : Hy (V 4)) : Ev (x ∈ slab) →
    Size (v - p * l.length) (pds l f x)

/-- Profile of degree j in one sheet chart. E.g., degree one
costs inverse distance down to distance w, with tangent cost
exponent p. -/
structure Rod [Pick] (p : ℝ) (s : Bool) (j : ℕ) (v : ℝ)
    (f : HF E) : Prop where
  fine : Ev (Fine f)
  supp : Ev (InTube s f)
  est (l : Word) (z : Hy (V 4)) : Ev (z ∈ slab ∩ disc r) →
    ‖pds l (f ∘ chart s) z‖ ≲[loss]
      w ^ v * rate p z ^ j * (l.map (cost p z)).prod

/-- Profile concentrated down to the smallest scale. -/
structure Speck [Pick] (p : ℝ) (s : Bool) (v : ℝ) (f : HF E) : Prop
    extends Rod p s 0 v f where
  rapid (z : Hy (V 4)) : Ev (z ∈ slab ∩ disc r) →
    ¬ Size 1 (transverse z) → Tiny (f (chart s z))

end

/-! ## Charged expansions -/

def realMod [SMul ℝ E] [Sub E] (a : ℝ) (z : CX E) : E :=
  Real.cos a • z.1 - Real.sin a • z.2

def conjC [Neg E] (z : CX E) : CX E := (z.1, -z.2)

def mapC {F : Type} (f : E → F) (z : CX E) : CX F := (f z.1, f z.2)

/-- Lists with hard charges only (zero charge coefficient always zero). -/
abbrev Hard (E : Type) := Charge → Fld (CX E)

def Mixed (k : Charge) : Prop :=
  ∀ s, k s ≠ 0

section

variable [UIdx] [Load]

/-- Carrier angle; only used on fields supported on all required charts.
For the history take zero correction functions `c`. -/
def angle (c : Bool → Fld ℝ) (k : Charge) (x : V 4) : ℝ :=
  ∑ s : Bool, winding s (k s) * (back s x 1 + c s (back s x))

def perform [SMul ℝ E] [AddCommGroup E]
    (c : Bool → Fld ℝ) (a : Hard E) : Fld E :=
  fun x => ∑ᶠ k, realMod (angle c k x) (a k x)

def base : Fld Split := calm + ∑ s : Bool, haze s

def opening : Fld Split :=
  refSol + base + perform 0 tones

structure ExactHistory : Prop where
  reference : ∀ x ∈ active, T refSol x = 0
  low : ∀ x ∈ slab, (refSol x).a = 0
  taperHaze (s : Bool) (x : V 4) : crossing ≤ x 0 → haze s x = 0
  taperTones (k : Charge) (x : V 4) : crossing ≤ x 0 → tones k x = 0
  calmCenter (s : Bool) (z : V 4) : z ∈ slab → transverse z = 0 →
    (calm (chart s z)).e = 0
  knownT : known.EqOn (T history) target

end

structure HardBasic [AddCommGroup E] (a : Hard E) : Prop where
  mean : a 0 = 0
  reality (k : Charge) (x : V 4) : a (-k) x = conjC (a k x)

structure Winding : Prop where
  many : 1 ≺ Nat.cast depth
  subpower : Size 0 (Nat.cast (R := ℝ) depth)
  turns (s : Bool) (k : Hy Axis) : Ev (k ≠ 0 ∧ ‖k‖ ≤ depth) →
    Int.cast (winding s k) ≐[loss] w ^ (-2 : ℝ)

def LittleRange [Zero E] (a : Hy (Hard E)) : Prop :=
  ∀ k : Hy Charge, Ev (a k ≠ 0) → ‖k‖ ≺ Nat.cast depth

structure InputsAt [Pick] : Prop extends Margins where
  exactHist : Ev ExactHistory
  geom : Ev Geometry
  agrees : Negl buffered (history - opening)
  full : Negl buffered (T history - target)
  targetTiny : Negl active target
  calmEst : Smooth q 1.99 calm
  hazeI (s : Bool) : Rod q s 0 2 (Split.I ∘ haze s)
  hazeU (s : Bool) : Rod q s 0 2 (Split.U ∘ haze s)
  hazeB (s : Bool) : Rod q s 1 2 (Split.b ∘ haze s)
  hazeA (s : Bool) : Rod q s 1 2 (Split.a ∘ haze s)
  basic : Ev (HardBasic tones)
  little : LittleRange tones
  toneI (s : Bool) (k : Hy Charge) : Ev (k s ≠ 0) →
    Speck q s 2 (mapC Split.I ∘ tones k)
  toneU (s : Bool) (k : Hy Charge) : Ev (k s ≠ 0) →
    Speck q s 2 (mapC Split.U ∘ tones k)
  toneB (s : Bool) (k : Hy Charge) : Ev (k s ≠ 0) →
    Speck q s 2 (mapC Split.b ∘ tones k)
  toneA (s : Bool) (k : Hy Charge) : Ev (k s ≠ 0) →
    Speck q s 0 (mapC Split.a ∘ tones k)
  mixedE (s : Bool) (k : Hy Charge) : Ev (Mixed k) →
    Speck q s 3 (mapC Split.e ∘ tones k)
  mixedA (s : Bool) (k : Hy Charge) : Ev (Mixed k) →
    Speck q s 1 (mapC Split.a ∘ tones k)

/-- Hypotheses of the continuation theorem. -/
class Ready : Prop where
  location : Ev (crossing ∈ Set.Icc 0 0.2)
  winds : Winding
  inputs : Ev Inputs
  atPick [Pick] : InputsAt

/-! ## Conclusion -/

structure ExactThrough [Load] [UIdx] (u : Fld Split) : Prop where
  matchesHistory : known.EqOn u history
  vacuum (x : V 4) : x ∈ slab → (∀ y ∈ pastCone x, target y = 0) →
    T u x = 0

def Away [Load] [UIdx] (d : ℝ) (x : V 4) : Prop :=
  ∀ s : Bool, x ∉ tube s (w ^ d)

/-- Bounds for the difference from the reference. -/
structure ThroughBounds [Pick] (f : HF Split) : Prop where
  all : Smooth 2 0 f
  low (x : Hy (V 4)) : Ev (x ∈ slab) →
    Size 1.9 (f x).I ∧ Size 1.9 (f x).U ∧ Size 1 (f x).b
  first (x : Hy (V 4)) (i : Fin 4) : Ev (x ∈ slab) →
    Size 0 (pd i f x).I ∧ Size 0 (pd i f x).U
  better (x : Hy (V 4)) (i : Fin 4) : Ev (x ∈ slab ∧ Away 0.8 x) →
    Size 1 (f x).a ∧ Size 1 (pd i f x).I ∧ Size 1 (pd i f x).U
  away (l : Word) (x : Hy (V 4)) : Ev (x ∈ slab ∧ Away 0.001 x) →
    Size (1.9 - 0.001 * l.length) (pds l f x)

structure ThroughAt [Pick] (u : HF Split) : Prop where
  exactThrough : Ev (ExactThrough u)
  bounds : ThroughBounds (u - refSol)
  agrees : Negl (sector 4 1.25) (u - history)
  residual : Negl slab (T u - target)

structure Through (u : Hy (Par → Fld Split)) : Prop where
  family : Ev (Family u)
  atPick [Pick] : ThroughAt (u param)

/-- Tube continuation theorem. -/
class Continuation : Prop where
  solve [Setup] [Ready] : ∃ u : Hy (Par → Fld Split), Through u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
