module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.SeamLamp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Setup for producing seam waves

**Internal to seam constructions.**
`Pass` fixes a safe seam tile through a short slab; `A : Pass R` serves
as a parameter throughout. `A.lot` packet-scale footprint.
`A.wide` broader footprint for constructing a leading profile over the packet.

* `Profile`: one leading field; `Lead`: array normalized at center.
* `receiver`: real matrix of leading readings; `Action`: gain bound
  in the varying metric (includes the scale `rho`).
* `Filled`: correction to a WKB column.
* `palette`: coloring map; `lamp`: complexified and colored receiver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open ER ER.Raw
open Ep (K)

variable [Epoch]

structure Pass (R : Region) where
  c : Clock
  good : c.Good R
  m : ℝ
  tile : ℋ R.Tile
  s : ℋ ℝ
  safe : Ev (R.safeAt (0.75*c.δ) (X.cons s (R.grid.phase tile).1))
  freq : K.Mag m (len (R.grid.phase tile).2)
  ratio : 2500*R.mesh ≤ m
  scale : 0 < blur ∧ blur < R.soft

namespace Pass
variable {R : Region} (A : Pass R)

section
variable [Cur]

def a : Atom R .c := mainAtom A.s A.tile (Shape.c.pair false 0) 0

def lot : WKB.Lot := A.a.lot A.c.d

def wide : WKB.Lot := { A.lot with
  D := Metric.closedBall A.a.z.1 (K.val ^ (-R.soft)) }

def ξ : X 4 → X 4 := WKB.cov A.lot.φ

/-- Normalized scalar mass weight. -/
def weight (x : X 4) : ℝ :=
  √(Seam.mass (tensor R.host) A.s A.a.p x)

def window (x : X 4) : ℝ :=
  R.grid.bump A.tile.1 (Seam.foot (tensor R.host) A.s (x, A.a.p))

/-- Carrier multiplication. -/
def wave {ι : Type} : (X 4 → ι → ℂ) → X 4 → ι → ℂ :=
  WKB.wave A.lot.φ A.a.M

end

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Amp (b : ℝ) (v : ℋ (X 4 → F)) := WKB.Amp K A.lot R.mesh b v

abbrev Null (v : ℋ (X 4 → F)) := (WKB.slab K A.lot).Null v

/-- Single-copy residual accuracy condition in the working slab. -/
def Tiny (f : ℋ (X 4 → F)) : Prop :=
  ∀ x : ℋ (X 4), Ev (|x 0 - A.s| ≤ 9*A.c.d) →
    ∀ q : ℝ, Ev (R.Vac R.host x (K.val ^ (-2*R.soft)) q) →
      K.Bd (q + 20*A.m) (f x)

end

end Pass

abbrev waveEq (R : Region) (k : Shape) [Cur] := k.wave R.frozen R.host

abbrev linC (R : Region) [Cur] := R.frozen.linCℂ R.host
abbrev lie (R : Region) [Cur] := R.frozen.Jℂ R.host

/-!
## Real leading profiles

One leading field per slot of a block, supported on the broader footprint,
normalized at the exact center. We do this **before** scaling by frequency,
complexifying and multiplying by a narrow window. Leading fields follow a
root transport: the X-vector transport for restoring-vector columns, reduced
transport for constraint or shear columns, auxiliary transport for standalone
systems.
-/

def driver (k : Shape) (b : k.Block) : Shape :=
  @Shape.visit (fun _ _ => Shape) .c .x .red .red .x k b

abbrev Lens (k : Shape) (b : k.Block) := Fin (k.dim b)

abbrev RootV (k : Shape) (b : k.Block) := (driver k b).Idx → ℝ

/-- Leading reading in real components. For constraint this reads
the principal symbol (without `iM`). -/
def sampling (k : Shape) (b : k.Block) (g : Ten ℝ) (ξ : X 4) (e : Basis2 ℝ) :
    RootV k b →ₗ[ℝ] (Lens k b → ℝ) :=
  Shape.visit .id .id (symC_linear (invTen g) ξ).mk' (readTT_linear e).mk' .id k b

/-- Only shear profiles require a restriction. -/
def accepts (k : Shape) (b : k.Block) (g : Ten ℝ) (ξ : X 4) :
    Submodule ℝ (RootV k b) :=
  Shape.visit ⊤ ⊤ ⊤ (LinearMap.ker (symC_linear (invTen g) ξ).mk') ⊤ k b

/-- Metric on readings. -/
def metric (n : Norms) (k : Shape) (b : k.Block) : Mat (k.dim b) :=
  Shape.visit (unpack n.2) (unpack n.1) (unpack n.2) (Mat.one 2) (unpack n.1) k b

/-- With scale. Will use its Cholesky frame directly to color readings. -/
def dyeMetric [Cur] (R : Region) (k : Shape) (b : k.Block) (x : X 4) : Mat (k.dim b) :=
  R.rho x ^ 2 • metric (R.norms x) k b

def dye [Cur] (R : Region) (k : Shape) (b : k.Block) (x : X 4) (v : Lens k b → ℝ) :=
  (dyeMetric R k b x).bil v v

namespace Pass
variable {R : Region} (A : Pass R)

/-- Matrix of leading readings with the mass weight. -/
def receiver [Cur] (k : Shape) (b : k.Block) (u : Lens k b → X 4 → RootV k b)
    (x : X 4) (e : Basis2 ℝ) : Mat (k.dim b) :=
  fun i j => A.weight x * sampling k b (R.host x) (A.ξ x) e (u j x) i

def energy [Cur] (k : Shape) (b : k.Block) (u : Lens k b → X 4 → RootV k b)
    (x : X 4) (e : Basis2 ℝ) (z : Lens k b → ℝ) : ℝ :=
  dye R k b x ((A.receiver k b u x e).mv z)

structure Profile (k : Shape) (b : k.Block) (u : ℋ (X 4 → RootV k b)) : Prop where
  broad : WKB.Amp K A.wide R.soft 0 u
  solution : Ev (Set.EqOn (WKB.T (waveEq R (driver k b)) A.lot.φ u) 0 A.lot.all)
  valid : Ev (∀ x ∈ A.lot.all, u x ∈ accepts k b (R.host x) (A.ξ x))

/-- Normalized profile array. -/
structure Lead (k : Shape) (b : k.Block) (u : ℋ (Lens k b → X 4 → RootV k b)) : Prop where
  profile (i : Lens k b) : A.Profile k b (u i)
  normalized : Ev (∃ e, Screen (R.host A.a.pt) (A.ξ A.a.pt) e ∧ ∀ z,
    A.energy k b u A.a.pt e z = z ⬝ᵥ z)

section
variable [Cur]

/-- Pure energy comparison. -/
structure Gain (g s t r r' : ℝ) : Prop where
  fw : s ≤ t → r' ≤ Real.exp (2*g*(t-s)) * r
  bw : t ≤ s → r ≤ Real.exp (2*g*(s-t)) * r'
  fw2 : r' ≤ 2*r
  bw2 : r ≤ 2*r'

def Action (k : Shape) (b : k.Block) (u : Lens k b → X 4 → RootV k b) : Prop :=
  ∀ t ∈ A.lot.b.I,
    let x := Seam.endpt (tensor R.host) A.s A.a.z t
    ∀ e, Screen (R.host x) (A.ξ x) e → ∀ z,
      Gain (k.rate R) A.s t (z ⬝ᵥ z) (A.energy k b u x e z)

/-- Sample at a sight; complexified. -/
def sample (k : Shape) (b : k.Block) (x : X 4) (e : Basis2 ℝ) (y : RootV k b) :
    Lens k b → ℂ :=
  fun i => sampling k b (R.host x) (A.ξ x) e y i

end

/-!
## Filling one leading-profile column

From a real profile to a narrow column for one copy of the system.
Unlike `Book`, this still works on `lot.all`, not cutting off time.
Weights have already been included in the wave.
-/

/-- Conditions for shear and gauge columns. -/
def purity (k : Shape) (b : k.Block) (z : ℋ (X 4 → Four ℂ)) :
    (ℋ (X 4 → k.Idx → ℂ)) → Prop :=
  Shape.visit
    (fun _ => True)
    (fun _ => True)
    (fun _ => True)
    (fun v =>
      A.Amp (-A.m/2) v ∧ A.Null (linC R (A.wave v)))
    (fun v =>
      A.Amp (-A.m/2) z ∧ A.Null (linC R (A.wave v)) ∧
      Ev (Set.EqOn (A.wave v) (lie R (A.wave z)) A.lot.all)) k b

/-- Expected leading reading from a profile. -/
def leading [Cur] (k : Shape) (b : k.Block) (u : X 4 → RootV k b) (e : Basis2 ℝ) (x : X 4) :
    Lens k b → ℂ :=
  WKB.carrier A.lot.φ A.a.M x • (√A.a.M)⁻¹ • A.window x • A.sample k b x e (u x)

/-- A column wave leading with this profile. `v` is its amplitude.
`z` is the gauge vector amplitude (unused off the gauge block). -/
structure Filled (k : Shape) (b : k.Block) (u : ℋ (X 4 → RootV k b))
    (v : ℋ (X 4 → k.Idx → ℂ)) (z : ℋ (X 4 → Four ℂ)) : Prop where
  amp : A.Amp A.m v
  tiny : A.Tiny (Twin.single (waveEq R k) (A.wave v))
  purity : A.purity k b z v
  lead (x : ℋ (X 4)) (e : ℋ (Basis2 ℝ)) : Ev (x ∈ A.lot.all) → K.Bd blur e →
    K.Bd (-A.m) (readBlock R k b (A.wave v) (A.wave z) e x - A.leading k b u e x)

end Pass

/-!
## Palette

A real coframe in the metric of each fiber, and its complex-linear
extension on slots. No dependence on screen or frequency.
-/

def complexMap {n : ℕ} (m : Mat n) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  Matrix.mulVecLin (Matrix.of fun i j => ↑(m i j))

open Classical in
/-- Complexification as an isomorphism (only used for nonsingular matrices). -/
def complexify {n : ℕ} (m : Mat n) : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
  if h : Function.Bijective (complexMap m) then
    (LinearEquiv.ofBijective _ h).toContinuousLinearEquiv
  else .refl ..

abbrev iso (n : ℕ) := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toContinuousLinearEquiv

section
variable [Cur]

def frame (R : Region) (k : Shape) (b : k.Block) (x : X 4) :=
  (dyeMetric R k b x).chol

def palette (R : Region) (k : Shape) : Palette k :=
  fun b x => (complexify (frame R k (ofLex b).2 x)).trans (iso _)

/-- Lamp from a lead array. -/
def Pass.lamp {R : Region} (A : Pass R) (k : Shape) (b : k.Pair)
    (u : Slot k b → X 4 → RootV k (ofLex b).2) (z : Sight) : Color k b ≃L[ℂ] Color k b :=
  (iso _).symm.trans ((complexify (A.receiver k (ofLex b).2 u z.center z.screen)).trans
    (palette R k b z.refPt))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run
