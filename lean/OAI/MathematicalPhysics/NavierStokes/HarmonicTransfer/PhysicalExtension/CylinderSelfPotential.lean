module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.Tiles
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadingJetsThroughBore
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Eval
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotentialDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Definition
public import OAI.Analysis.AsymptoticField.FourierTransform.Definition
public import Mathlib.Topology.MetricSpace.Ultra.Pi
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes

/-!
# Cylinder self-potential

The same cylinder potential gives both the vacuum-wall maps and the
jet diagnostic in Paper II. `bulk` takes flat-cylinder flux and potential
traces (`g, P` respectively). The physical radial velocity on the unit
cylinder will be `red g`, i.e., the input gives its axial primitive on
angular mode zero, with rescaling on the high carriers. `P` is actual
(unreduced) potential. `bulk` is a continuous linear operator defined on
all pairs. When the inputs satisfy compatibility `red P = flatPot s g`,
it returns a harmonic potential realizing both traces on the unit cylinder.

The operator is instantaneous in time; `bulk_sub_le` controls it by a
spatial slice estimate even across time intervals.
`bulk_support` shows high carriers do not penetrate into the deep bore,
or out into deep exterior, or axially beyond the slab of support (given
by a norm bound `M ≥ 1`).

See `../PhysicalExtensionPatch.lean` for wall continuation in the abstraction `Patch`
(to permit adding incident fields to self fields before continuing).
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalExtension

open Analysis.AsymptoticField Set ExteriorPotential Packet
open scoped FastCol FastPack

variable [Scale]

/-- Encoder as in `polarVec`, complex version. -/
def velocity (x : AsymptoticVector3) (f : Dir → 𝓒) : Fin 3 → 𝓒 :=
  ![f .w * x 0 - f .a * x 1, f .w * x 1 + f .a * x 0, f .z]

/-- Euler operator in the plane. -/
def dilate (φ : AsymptoticVector3 → 𝓒) (x : AsymptoticVector3) : 𝓒 :=
  x 0 * cgrad univ φ x 0 + x 1 * cgrad univ φ x 1

/-- Box about axial coordinate `z`, in the collar. -/
def box (z : 𝓡) : Set AsymptoticVector3 :=
  {x | ‖x 2 - z‖ ≤ depth ∧ ‖area x - 1 / 2‖ ≤ depth}

/-- Local spatial germ carrying traces at a time.
Both traces (`P`, `W`) are unreduced. -/
structure Patch {τ : Tile 𝓡} (t z : 𝓡) (P W : Sheet τ) (φ : AsymptoticVector3 → 𝓒) : Prop where
  reg : RegularOn φ (box z)
  jets : ∃ C, ∀ x ∈ box z, JetBound {v | ‖v‖ ≤ depth} φ x C
  harm : ∀ x ∈ box z, clap univ φ x = 0
  dirichlet (q θ : 𝓡) : ‖q - z‖ ≤ depth →
    φ (polar q θ (1 / 2)) = eval (t, q) θ P
  neumann (q θ : 𝓡) : ‖q - z‖ ≤ depth →
    dilate φ (polar q θ (1 / 2)) = eval (t, q) θ W

/-- Which version of the wall flux controls the velocity. -/
def supply {τ : Tile 𝓡} : Side → Sheet τ → Sheet τ
  | .inner, g => relax g
  | .outer, g => red g

def spinBase (m : ℤ) (x : AsymptoticVector3) : 𝓒 :=
  x 0 + (if 0 ≤ m then cI else -cI) * x 1

/-- Monomial of weight `m` under rotations. -/
def spin (m : ℤ) (x : AsymptoticVector3) := spinBase m x ^ m.natAbs

/-- Velocity in terms of the shape function, in (axial, area) coordinates. -/
def shapeVel (m : ℤ) (H : 𝓡 × 𝓡 → 𝓒) (x : AsymptoticVector3) : Fin 3 → 𝓒 :=
  if m = 0 then
    let p := (x 2, area x)
    let h := -dirDerivWithin univ (1, 0) H p / 2
    ![h * x 0, h * x 1, H p + (area x : 𝓒) * dirDerivWithin univ (0, 1) H p]
  else cgrad univ (fun v => spin m v * H (v 2, area v)) x

variable [ExRad]

/-- Bore shape function given the (possibly integrated) wall flux.
For mode zero this gives the stream function divided by area; for other
modes, the potential divided by a transverse monomial. -/
def shapeH (m : ℤ) (f : 𝓡 → 𝓒) (p : 𝓡 × 𝓡) : 𝓒 :=
  cmul (Flat.amp .inner ExRad.R ExteriorPotential.Λ m p.2) f p.1

class Operator where
  /-- Self-potential; see module doc. -/
  bulk {τ : Tile 𝓡} (s : Side) :
    (Sheet τ × Sheet τ) →L[𝓒] TrigonometricField (τ.prod (cartTile s))
  /-- Interior self-velocity in one mode. Input: physical radial velocity on the
  unit cylinder (one label), except mode zero where one takes its axial primitive.
  With the vacuum equations' reduction conventions: one label of `relax g`. -/
  bulkSpeed {τ : Tile 𝓡} (m : ℤ) (j : Fin 3) :
    TrigonometricField (τ.prod zTile) →L[𝓒] TrigonometricField (τ.prod (cartTile .inner))

export Operator (bulk bulkSpeed)

variable [Operator] [Vacuum]

/-- Flat compatibility on a time slice. -/
def Compatible {τ : Tile 𝓡} (s : Side) (t : 𝓡) (g P : Sheet τ) : Prop :=
  ∀ (i : Label) (z : 𝓡), red P i (t, z) = flatPot s g i (t, z)

/-- Spatial carrier condition for a high input along a time slice. -/
def Carrier (f : 𝓡 → 𝓒) : Prop :=
  ∃ (k : 𝓡) (A : ℝ), 1 < ‖k‖ ∧ ∀ z,
    JetBound {v | ‖v‖ ≤ 1} (fun z' => wave (-(k * z')) * f z') z A

omit [ExRad] [Operator] [Vacuum] in
lemma Carrier.of_ZSlow {τ : Tile 𝓡} {t} (ht : t ∈ τ.dom) {w : Width} {i : Label} (hi : ¬i.low)
    {f : TrigonometricField (τ.prod zTile)} (hf : TrigonometricField.ZSlow w i f) :
    Carrier fun z => f (t, z) := by
  obtain ⟨A, hA⟩ := hf
  have hx (z) : (t, z) ∈ (τ.prod zTile).dom := ⟨ht, trivial⟩
  refine ⟨_, A, w.one_lt_norm_κ hi, fun z => ?_⟩
  have hj := (TrigonometricField.rateAt_right_iff_cjet zero_lt_one (hx z)).mp
    ((hA _ (hx z)).mono (eRate_pos ..).le
      ((eRate_le ..).trans ((zRate_le ..).trans w.zMax_le)) le_rfl)
  rw [inv_one] at hj
  refine hj.congr (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [TrigonometricField.zenv_apply_of_cap
    (b := τ.prod zTile) _ _ (fun _ hv => hv.2) _ (hx u), neg_mul]
  rfl

class Laws [Meters] : Prop where
  norm_bulk_le {τ : Tile 𝓡} (s : Side) (g P : Sheet τ) :
    ‖bulk s (g, P)‖ ≤ Real.exp 1 * max ‖g‖ ‖P‖
  bulk_sub_le (s : Side) {τ τ' : Tile 𝓡} {t t' : 𝓡}
      (ht : t ∈ τ.dom) (ht' : t' ∈ τ'.dom)
      {g P : Sheet τ} {g' P' : Sheet τ'} {A : ℝ}
      (hg : ∀ i z, ‖g i (t, z) - g' i (t', z)‖ ≤ A)
      (hP : ∀ i z, ‖P i (t, z) - P' i (t', z)‖ ≤ A)
      {x} (hx : x ∈ (cartTile s).dom) :
    ‖bulk s (g, P) (t, x) - bulk s (g', P') (t', x)‖ ≤ Real.exp 1 * A
  bulk_star {τ : Tile 𝓡} (s : Side) (g P : Sheet τ) :
    bulk s (star g, star P) = star (bulk s (g, P))
  bulk_dt {τ : Tile 𝓡} (s : Side) (g P : Sheet τ) :
    bulk s (dt g, dt P) = TrigonometricField.pd (1, 0) (bulk s (g, P))

  bulk_harmonic {τ : Tile 𝓡} {t : 𝓡} (ht : t ∈ τ.dom) {s : Side}
      {g P : Sheet τ} (h : Compatible s t g P)
      {x} (hx : x ∈ (cartTile s).dom) :
    clap univ (fun X => bulk s (g, P) (t, X)) x = 0
  bulk_patch {τ : Tile 𝓡} {t : 𝓡} (ht : t ∈ τ.dom) {s : Side}
      {g P : Sheet τ} (h : Compatible s t g P) (z : 𝓡) :
    Patch t z P (red g) (fun X => bulk s (g, P) (t, X))
  bulk_observe {τ : Tile 𝓡} {t : 𝓡} (ht : t ∈ τ.dom)
      {g P : Sheet τ} (h : Compatible .inner t g P)
      {f : Skt} {w : Width} (hf : ZSlow w f)
      {t' : 𝓡} (ht' : t' ∈ timeTile.dom)
      (hg : ∀ i z, g i (t, z) = f i (t', z)) {d : ℕ} (l : ObsKey d) :
    observe d (cgrad univ (fun X => bulk .inner (g, P) (t, X))) 0 l =
      readProbe l f t'
  bulk_support {τ : Tile 𝓡} {t : 𝓡} (ht : t ∈ τ.dom) {s : Side}
      {g P : Sheet τ} (h : Compatible s t g P)
      (high : ∀ i, Carrier (fun z => g i (t, z)))
      {M : ℝ} (hM : 1 ≤ M)
      (hs : ∀ i z, M < ‖z‖ → g i (t, z) = 0 ∧ P i (t, z) = 0)
      {x} (hx : x ∈ (cartTile s).dom)
      (hfar : M < ‖x 2‖ ∨ area x ≤ 1 / 4 ∨ 1 ≤ area x) :
    bulk s (g, P) (t, x) = 0
  grad_bound {τ : Tile 𝓡} {t} (ht : t ∈ τ.dom)
      {s : Side} {g P : Sheet τ} (h : Compatible s t g P) {A : ℝ}
      (hg : ∀ i z, ‖supply s g i (t, z)‖ ≤ A)
      (hd : ∀ i z, ‖dz (supply s g) i (t, z)‖ ≤ A)
      {x} (hx : x ∈ (cartTile s).dom) :
    ‖cgrad univ (fun x => bulk s (g, P) (t, x)) x‖ ≤ A

  norm_speed_le {τ : Tile 𝓡} (m j) (f : TrigonometricField (τ.prod zTile)) :
    ‖bulkSpeed m j f‖ ≤ Real.exp 1 * ‖f‖
  speed_star {τ : Tile 𝓡} (m j) (f : TrigonometricField (τ.prod zTile)) :
    bulkSpeed m j (star f) = star (bulkSpeed (-m) j f)
  speed_div {τ : Tile 𝓡} (m) (f : TrigonometricField (τ.prod zTile)) :
    ∑ j, TrigonometricField.pd (0, asymptoticUnitVec j) (bulkSpeed m j f) = 0
  speed_symm {τ : Tile 𝓡} (m i j) (f : TrigonometricField (τ.prod zTile)) :
    TrigonometricField.pd (0, asymptoticUnitVec i) (bulkSpeed m j f) =
      TrigonometricField.pd (0, asymptoticUnitVec j) (bulkSpeed m i f)
  speed_shape {τ : Tile 𝓡} (m j) (f : TrigonometricField (τ.prod zTile)) {t} (ht : t ∈ τ.dom)
      {x} (hx : x ∈ (cartTile .inner).dom) :
    bulkSpeed m j f (t, x) = shapeVel m (shapeH m (fun z => f (t, z))) x j
  speed_observe (m) (f : TrigonometricField slab) {t} (ht : t ∈ timeTile.dom) {d} (l : ObsKey d) :
    observe d (fun x j => bulkSpeed m j f (t, x)) 0 l = probe l m f t
  speed_sum {τ : Tile 𝓡} {t} (ht : t ∈ τ.dom)
      {g P : Sheet τ} (h : Compatible .inner t g P)
      {x} (hx : x ∈ (cartTile .inner).dom) (j) :
    HasSum (fun i => bulkSpeed (Label.m i) j ((relax g) i) (t, x))
      (cgrad univ (fun x => bulk .inner (g, P) (t, x)) x j)

export Laws (norm_bulk_le bulk_sub_le bulk_star bulk_dt bulk_harmonic bulk_patch
  bulk_observe bulk_support grad_bound norm_speed_le speed_star speed_div speed_symm
  speed_shape speed_observe speed_sum)

end HarmonicTransfer.PhysicalExtension

end

end OAI.MathematicalPhysics.NavierStokes
