module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Visit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Shade
public import OAI.Analysis.AsymptoticField.Length


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Set Analysis.AsymptoticField Asymptotic.Wind MovingDomain
open scoped FastCol Matrix Matrix.Norms.Elementwise

theorem Mask.not_hides_clear (t : Hyper ℕ) : ¬(Asymptotic.Hyper.hides Mask.clear) t := by
  unfold Asymptotic.Hyper.hides Mask.clear
  transfer i
  decide

variable [Scale]

/-!
## Tail shell analytic primitives

A shell has a broad/other flag, normalized radius `ρ`, and integer angular grid count
`m^b`. The weight looks at the source (`y'`), transverse integration offset `h`, and
normalized physical source-observation displacement.
All broad shells share one weight function, and all others share another.
-/

abbrev WeightArg := (AsymptoticVector2 × AsymptoticVector2) × AsymptoticVector3

/-- Universal profiles chosen for a given coil model. -/
structure Profile where
  /-- Radius broad. -/
  U : 𝓡
  /-- Largest radius non-broad. -/
  R : 𝓡
  /-- Domain size for integration variables. -/
  box : 𝓡
  /-- Horizontal saturation outside working strip. -/
  sat : AsymptoticVector2 → AsymptoticVector2
  /-- Normalized Hessian profile including apertures. -/
  weight : Bool → WeightArg → AsymptoticMatrix3

/-- Angular parameter (`τ`) integration half-width. -/
def Profile.span (P : Profile) (bro : Bool) : 𝓡 :=
  if bro then (2 * P.U)⁻¹ else P.box

structure Profile.Good (P : Profile) : Prop where
  U_norm : ‖P.U‖ = 1
  one_le_U : 1 ≤ P.U
  R_pos : 0 < P.R
  R_norm : ‖P.R‖ = 1
  R_le : P.R ≤ 1
  box_pos : 0 < P.box
  box_norm : ‖P.box‖ = 1
  sat_id (y) : (∀ i, |y i| ≤ 19 / 20) → P.sat y = y
  sat_mem (y i) : |P.sat y i| ≤ 1
  sat_ni : NearlyInternal P.sat
  sat_disc : DiscMap 𝓡 univ {v | ‖v‖ ≤ 1} P.sat 1
  weight_ni (bro) : NearlyInternal (P.weight bro)
  weight_disc (bro) : DiscMap 𝓡 univ {v | ‖v‖ ≤ 1} (P.weight bro) 1
  h_support ⦃bro y' h v⦄ : P.weight bro ((y', h), v) ≠ 0 → ∀ i, |h i| ≤ P.box

lemma Profile.Good.U_pos {P} (h : Profile.Good P) : 0 < P.U :=
  zero_lt_one.trans_le h.one_le_U

/-- Displacement under a map per unit step, with the zero-step value
set to the derivative. -/
def adh {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (f : X → Y) (p d : X) (r : 𝓡) : Y :=
  if r = 0 then fderiv 𝓡 f p d else r⁻¹ • (f (p + r • d) - f p)

/-- One shell at a traversal at depth `a`. The grid count is `m^b`,
the horizontal integration scale `r`, and the radius in normalized room coordinates
`ρ = r * d⁻¹ * α^(a-b)`. -/
abbrev Lens := Hyper ℕ × 𝓡 × 𝓡

namespace Lens

abbrev b (j : Lens) := j.1
abbrev r (j : Lens) := j.2.1
abbrev d (j : Lens) := j.2.2

def broad (P : Profile) (a : Hyper ℕ) : Lens := (a, 1, P.U⁻¹)
def far (P : Profile) (b : Hyper ℕ) : Lens := (b, 1, P.R⁻¹)
def near (r : 𝓡) : Lens := (0, r, 1)

structure Fits (j : Lens) (P : Profile) (bro : Bool) (a : Hyper ℕ) : Prop where
  le : j.b ≤ a
  nonneg : 0 ≤ j.r
  le_one : j.r ≤ 1
  far : 0 < j.b → j.r = 1
  d_mem : j.d ∈ ({1, P.U⁻¹, P.R⁻¹} : Set 𝓡)
  broad : bro = true → j = Lens.broad P a

end Lens

/-! ## Memories -/

/-- Pass from angle offsets to absolute angles at longitude z.
Truncation to depth is to keep this nearly internal on all indices. -/
@[simps!]
def Visit.atZ (v : Visit) (s : Single) (z : 𝓡) : Visit :=
  v.turn fun t => s.len (min t v.depth) * z

/-- Analytic variation of visit data across the open unit disc. -/
structure Visit.Slide (v : 𝓡 → Visit) (a : Hyper ℕ) (width : ℝ) : Prop where
  depth : ∀ z, ‖z‖ < 1 → (v z).depth = a
  ni : ∀ z, ‖z‖ < 1 → NearlyInternal (v z).angle
  angle : ∀ t, t ≤ a → BDisc (fun z => (v z).angle t - (v 0).angle t) 1
  time : BDisc (fun z => (v z).time - (v 0).time) width

def Lens.rho (j : Lens) (s : Single) (a : Hyper ℕ) : 𝓡 :=
  j.r * j.d⁻¹ * s.wid (a - j.b)

/-- Data fixing geometry and kernels, except for a basic overall dilation
`base` (absent from normalized geometry and kernels). -/
structure Memory where
  s : Single
  P : Profile
  b : Backdrop

namespace Memory
variable (M : Memory)

structure Good : Prop where
  profile : M.P.Good
  backdrop : M.b.Good

/-- A damped memory with endpoint `k`. -/
def echo (μ : Mask) (k : Hyper ℕ) (f : Hyper ℕ → AsymptoticVector2) : AsymptoticVector2 := by
  classical
  exact k.range.sum fun t =>
    if (Asymptotic.Hyper.hides μ) t then 0 else M.s.wid (k - 1 - t) • f t

/-- Transverse mark, at **absolute** visit angles. Horizontal location on
the chart *after* folding (physical case on inner strip). -/
def mark (μ : Mask) (v : Visit) (y : AsymptoticVector2) : AsymptoticVector2 :=
  M.s.wid v.depth • M.P.sat y +
    M.echo μ v.depth fun t => M.s.c (v.angle t)

/-- Change of the horizontal output of the fold per unit folded longitude
(at fixed horizontal input, physical case). Also takes absolute angles. -/
def slope (μ : Mask) (v : Visit) : AsymptoticVector2 :=
  M.echo μ v.depth fun t =>
    adh M.s.c (v.angle t) (M.s.len (v.depth - t))⁻¹ 0

/-- Slope shear. -/
def shear (d : AsymptoticVector2) : AsymptoticMatrix3 :=
  1 + Matrix.of fun i j => if j = 2 then mk3 d 0 i else 0

def axes (room : Bool) (time : 𝓡) (y d : AsymptoticVector2) (z : 𝓡) : AsymptoticMatrix3 :=
  jacobianWithin univ (M.b.ψ room time) (mk3 (M.P.sat y) z) * shear d

/-- Normalized axis matrix. Takes **absolute** visit angles. -/
def frame (μ : Mask) (v : Visit) (room : Bool) (y : AsymptoticVector2) : AsymptoticMatrix3 :=
  M.axes room v.time (M.mark μ v y) (M.slope μ v) (v.angle v.depth)

/-- Horizontal column scale. -/
def h (base : 𝓡) (a : Hyper ℕ) : 𝓡 :=
  base * M.s.size a * M.s.wid a

def scale (base : 𝓡) (a : Hyper ℕ) (j : Fin 3) : 𝓡 :=
  if j = 2 then base * M.s.size a * M.s.len a else M.h base a

/-- Axis matrix. Takes visit angle **offsets**. -/
def A (base : 𝓡) (μ : Mask) (v : Visit) (room : Bool) (p : AsymptoticVector3) : AsymptoticMatrix3 :=
  Matrix.of fun i j =>
    M.frame μ (v.atZ M.s (p 2)) room (hor p) i j * M.scale base v.depth j

/-- Designed as the inverse of `A`: see `AxisOK` in Physical. -/
def B (base : 𝓡) (μ : Mask) (v : Visit) (room : Bool) (p : AsymptoticVector3) : AsymptoticMatrix3 :=
  Matrix.of fun i j =>
    (M.scale base v.depth i)⁻¹ * (M.frame μ (v.atZ M.s (p 2)) room (hor p)).adjugate i j

/-- Mark displacement on crossing to a shell source.

The label displacement is `(r h, s₀ + ρ m⁻ᵃ τ)`, with grid shift
`s₀ = l/mᵇ`; normally `φ t = mᵗ s₀`. The expression gives
mark displacement per unit ρ, in the physical case (so ρ positive; no mask,
`sat` inactive at observer and source). The first term is displacement
due to transverse shift and grid shift. (When b=0 its memory is
empty; otherwise r=1.) The second is displacement due to the
longitude increment `ρ m⁻ᵃ τ`.

Defined also for synthetic grid phases `φ` to facilitate averaging. -/
def delta (μ : Mask) (v : Visit) (j : Lens) (φ : Hyper ℕ → 𝓡)
    (h : AsymptoticVector2) (τ : 𝓡) : AsymptoticVector2 :=
  j.d • (M.s.wid j.b • h +
    M.echo μ j.b fun t => M.s.c (v.angle t + φ t) - M.s.c (v.angle t)) +
  M.echo μ v.depth fun t =>
    adh M.s.c (v.angle t + φ t) ((M.s.len (v.depth - t))⁻¹ * τ) (j.rho M.s v.depth)

/-- Normalized room displacement. Non-broad shells (`bro = false`)
are only for same-room interactions; broad shells include cross terms. -/
def disp (μ : Mask) (v : Visit) (bro obs src : Bool) (j : Lens)
    (φ : Hyper ℕ → 𝓡) (y h : AsymptoticVector2) (τ : 𝓡) : AsymptoticVector3 :=
  let x := mk3 (M.mark μ v y) (v.angle v.depth)
  adh (M.b.ψ src v.time) x (mk3 (M.delta μ v j φ h τ) τ) (j.rho M.s v.depth) +
    if bro then j.d • (M.b.ψ src v.time x - M.b.ψ obs v.time x) else 0

/-- Shell kernel matrix, at **absolute** visit angles. -/
def kernel (μ : Mask) (v : Visit) (bro obs src : Bool) (j : Lens)
    (φ : Hyper ℕ → 𝓡) (y h : AsymptoticVector2) (τ : 𝓡) : AsymptoticMatrix3 :=
  M.P.weight bro ((y + j.r • h, h),
    M.disp μ v bro obs src j φ y h τ)

/-- Normalized room position, at **absolute** visit angles. -/
def position (μ : Mask) (v : Visit) (room : Bool) (y : AsymptoticVector2) :=
  M.b.ψ room v.time (mk3 (M.mark μ v y) (v.angle v.depth))

end Memory

/-!
## Memory spectra

Three independent semantics: mask dependence; gap rates; sparse
frequency in one twist. Each tests scalar outputs at absolute angles,
including kernel integrands. See

* `Memory.Good.mask_samples` (`Carry`)
* `Memory.Good.gap_samples` (`Gap`)
* `Memory.Good.sparse` (`Narrow`), supplying a non-aliasing twist grid.
-/

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]

/-- Coherent synthetic kernel phases. Congruence rather than equality
is useful when deep phases have a full-turn ambiguity from a grid. -/
structure Hole.Fixed (o : Hole I) (φ : I → Hyper ℕ → 𝓡) (a : Hyper ℕ) : Prop where
  ni (i) : NearlyInternal (φ i)
  angle (i j) : ∀ t < a, φ i (o.ins i t) - φ j (o.ins j t) ∈ cInt

namespace Memory

variable (M : Memory)

/-- Frame and position samples; inverse-length atom on frozen data. -/
structure Tags (sh : Shade I) (μ : I → Mask) (v : I → Visit) : Prop where
  frame (room y k l) : sh.fit (fun i => M.frame (μ i) (v i) room y k l) 0
  pos (room y k) : sh.fit (fun i => M.position (μ i) (v i) room y k) 0
  den (room y w d) :
    sh.fit (fun i => Plummer.rad d (M.frame (μ i) (v i) room y *ᵥ w)) 0

/-- Tests of scalar outputs at fixed horizontal label and other frozen data
(including fixed lens and grid phases here; see `VarSamples` for
variable depths in a gap experiment). -/
structure Samples (sh : Shade I) (μ : I → Mask) (v : I → Visit) : Prop
    extends Tags M sh μ v where
  kernel (bro obs src) {j : Lens} (hf : ∀ i, j.Fits M.P bro (v i).depth)
    {φ} (hp : NearlyInternal φ) (y h) {τ} (ht : |τ| ≤ M.P.span bro) (k l) :
    sh.fit (fun i => M.kernel (μ i) (v i) bro obs src j φ y h τ k l) 0

/-- Sparse law of all single-interval twists. -/
structure Sparse (sh : Shade 𝓡) : Prop where
  samples (μ : Mask) {v : Visit} : M.s.fits v.depth → NearlyInternal v.angle →
    ∀ l {r}, M.s.fits r →
      M.Samples sh (fun _ => μ) (fun z => v.turn (M.s.ripple l r z))
  cos {j} : M.s.fits j → sh.fit (fun z => ccos (2 * cpi * (M.s.len j * z))) 0
  sin {j} : M.s.fits j → sh.fit (fun z => csin (2 * cpi * (M.s.len j * z))) 0

/-- Absolute angles and masks at one event across a gap experiment. -/
structure Take (o : Hole I) (μ : I → Mask) (v : I → Visit) (a : Hyper ℕ) : Prop where
  masked : o.Masked μ a
  depth (i) : (v i).depth = o.ins i a
  fit (i) : M.s.fits (v i).depth
  ni (i) : NearlyInternal (v i).angle
  angle (i j) : ∀ t ≤ a, (v i).angle (o.ins i t) = (v j).angle (o.ins j t)
  time (i j) : (v i).time = (v j).time

structure VarSamples (sh : Shade I) (o : Hole I) (μ : I → Mask)
    (v : I → Visit) (a : Hyper ℕ) : Prop extends Tags M sh μ v where
  kernel (bro obs src) {j : I → Lens} (hf : ∀ i, (j i).Fits M.P bro (v i).depth)
    {b r d} (hj : ∀ i, j i = (o.ins i b, r, d))
    {φ} (hp : o.Fixed φ a) (y h) {τ} (ht : |τ| ≤ M.P.span bro) (k l) :
    sh.fit (fun i => M.kernel (μ i) (v i) bro obs src (j i) (φ i) y h τ k l) 0

end Memory
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
