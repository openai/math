module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectExperiment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderPiece
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectDataScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus

/-!
# Input and entry marker for a propagation from the center

ADc1–3, ADj, ADl. Use three modes:

* outward to the past (quiet)
* outward to a future window
* outward from a fold, through the last cut

`Trial` is a fixed AF reference run with a target window. We will
follow a trial from insertion through propagation and reflection.
`AC` compares inputs on horizontal compacta. For a fold, only
an annulus through the horizon section matters; also track that section
at entry. In all modes, on an outer collar the input agrees with the
ambient exterior, so the full entry data extend using that exterior
(`plug`). The exterior far away may still be changed; when recording
the entry we use it in its updated form.

The propagation outputs provide `Piece`s. Keep an exact mark of the
entry hypersurface with core-scale coordinates x. The induced physical
data with this parametrization are m-scaled entry data. Time orientation
of the piece is always outward, so reversed for quiet. We also keep
the wall marking here with origin at center time, before any final change
of boundary frame and possible time orientation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter Ultra
open scoped Real Topology ContDiff Matrix.Norms.Elementwise

/-! ## The static test -/

inductive Mode
  | quiet
  | future
  | fold
deriving DecidableEq

def Mode.pol : Mode → Pol
  | .quiet => .past
  | _ => .future

def Mode.smooth : Mode → Bool
  | .fold => false
  | _ => true

/-- Regularity for propagation to a given order of estimates.
For either regular mode, retain actual smoothness. -/
def Mode.order (mode : Mode) (q : ℕ) : ℕ∞ω :=
  if mode.smooth then ∞ else q

structure Trial where
  mode : Mode
  b : Box
  /-- Horizontal, future oriented (for a fold, folded data). -/
  seed : Data
  sec : sph 2 → ℝ
  δ : ℝ
  target : Set cyl

/-- Outward-oriented reference data. -/
def Trial.d (T : Trial) : Data :=
  if T.mode = .quiet then fun x => (T.seed.h x, -T.seed.k x)
  else T.seed

/-- Input comparison domain in horizontal coordinates. -/
def Trial.inlet (T : Trial) : Set (V 3) :=
  {x | rad x < 1.5 * T.b.R ∧ (T.mode = .fold → T.sec (sph.toSph x) - T.δ < rad x)}

structure Trial.Valid (T : Trial) (q : ℕ) : Prop where
  radius : 20000 < T.b.R
  tail : ∀ x, T.b.R ≤ rad x → T.seed x = Data.schwarzschild 1 x
  past : T.mode = .quiet → T.b.Past T.seed
  future : T.mode = .future → T.b.Future T.seed
  fold : T.mode = .fold → T.b.Fold q T.seed T.sec
  delta : T.mode = .fold → 0 < T.δ
  lower : T.mode = .fold → ∀ θ, 0.05 < T.sec θ - T.δ
  upper : T.mode = .fold → ∀ θ, T.sec θ ≤ 0.125
  margin : T.mode = .fold → ∀ x, tx 0 x ∈ T.b.K → T.sec (sph.toSph x) - T.δ < rad x
  compact : IsCompact T.target
  subset : T.target ⊆ (T.b.wave T.mode.pol).dom

/-! ## Actual input -/

/-- Inlet fields. Outward-oriented physical data in core length units
(one unit = m AdS units). `sec` gives actual entrance section for a fold. -/
structure Sample where
  d : Data
  sec : sph 2 → ℝ

section

variable [Request] [Design]

/-- Exterior prescription from a Canvas-chart compact metric (AdS units,
already outward-oriented), also in core length units. -/
def base [Moment] (g : V 4 → Mat 4 4) : Data :=
  Coord.sliceData (Canvas.phys m (Canvas.dilate m g)) 0

/-- Full entry prescription given same or updated exterior. -/
def Trial.plug [Moment] (T : Trial) (s : Sample) (g : V 4 → Mat 4 4) : Data :=
  fun x => if rad x ≤ 1.3 * T.b.R then s.d x else base g x

/-- Data regularity, vacuum and convergence test. The product-filter condition
gives uniform regularity on a fixed neighborhood even at infinite order. -/
structure TracksAt [Scene] (k : ℕ∞ω) (d : Hy Data) (d₀ : Data) (x : V 3) : Prop where
  tends : TendsCAt k uf (@d) d₀ x
  regular : ∀ᶠ z in uf ×ˢ 𝓝 x,
    letI : UIdx := z.1
    ContDiffAt ℝ k d z.2 ∧ d.VacAtΛ (-3 * m ^ 2) z.2

/-- AF comparison of inputs, including exact agreement on an outer collar. -/
structure Trial.AC [Scene] (T : Trial) (q : ℕ) (s : Hy Sample) (g : Hy (V 4 → Mat 4 4)) :
    Prop where
  data : ∀ x ∈ T.inlet, TracksAt (T.mode.order q) s.d T.d x
  sec : T.mode = .fold → ∀ x : V 3, x ≠ 0 →
    TendsCAt q uf (fun i => (@s i).sec ∘ sph.toSph) (T.sec ∘ sph.toSph) x
  agree : Ev (∀ x, rad x ∈ Ico (1.25 * T.b.R) (1.5 * T.b.R) → s.d x = base g x)

/-! ## Piece marker -/

structure Entry where
  p : Piece
  B : Set (V 3)
  e : V 3 → p.M

variable [Moment]

def wr : ℝ := π / 2 / m

def entryDisk : Set (V 3) := {x | rad x ≤ wr}

structure Entry.Ok (e : Entry) (k : ℕ∞ω) (d : Data) : Prop where
  ok : e.p.Ok k
  foot : e.p.Foot k e.B e.e
  subset : e.B ⊆ entryDisk
  face : ∀ x ∈ e.B, e.p.W.Ω (e.e x) = 0 ↔ rad x = wr
  rim : ∀ θ : sph 2, wr • θ.1 ∈ e.B
  mark : ∀ θ : sph 2, e.p.W.mark (e.e (wr • θ.1)) = (0, θ)
  data : ∀ x ∈ e.B, rad x < wr → e.p.W.g.data e.e x = d.scale m x

/-- Entry success, with `y` the actual exterior. For a fold, we do not
issue from a full disk; we must cover an outer annulus with margin. -/
structure Trial.Lands (T : Trial) (k : ℕ∞ω) (s : Sample) (y : V 4 → Mat 4 4) (e : Entry) :
    Prop where
  ok : e.Ok k (T.plug s y)
  full : T.mode ≠ .fold → e.B = entryDisk
  miss : T.mode = .fold → 0 ∉ e.B
  cover : T.mode = .fold → ∀ x ∈ entryDisk, s.sec (sph.toSph x) ≤ rad x →
    e.B ∈ 𝓝[entryDisk] x

end

/-! ## Persistence -/

def Entry.transport (e : Entry) (R : Piece) (a : e.p.M → R.M) : Entry :=
  ⟨R, e.B, a ∘ e.e⟩

class InletAPI : Prop where
  valid_mono {T : Trial} {q q' : ℕ} :
    T.Valid q → q' ≤ q → T.Valid q'
  ac_mono [Request] [Design] [Scene] {T : Trial} {q q' : ℕ}
      {s : Hy Sample} {g : Hy (V 4 → Mat 4 4)} :
    T.AC q s g → q' ≤ q → T.AC q' s g

class EntryAPI : Prop where
  mono [Request] [Design] [Moment] {T : Trial} {k k' : ℕ∞ω} {s y e} :
    T.Lands k s y e → 30 ≤ k' → k' ≤ k → T.Lands k' s y e
  paste [Request] [Design] [Moment] {T : Trial} {k : ℕ∞ω} {s y} {e : Entry} {Q R D f g a b} :
    T.Lands k s y e → e.p.Paste Q R k D f g a b → T.Lands k s y (e.transport R a)

/-! ## Supplying smooth input -/

/-- Place seed data into an exterior at core scale (ADc3).
Takes as input only local smooth vacuum and convergence on
exterior compacta. Returns exact data on those scales; outside
a fixed radius the exterior data are kept unchanged. -/
class InsertAPI : Prop where
  insert [Request] [Design] [Scene] {s : AFSeed} {d₀ : Hy Data}
      (seed : s.Static)
      (ext : ∀ x, s.R < rad x → TracksAt ∞ d₀ (Data.schwarzschild 1) x) :
    ∃ d : Hy Data, (∀ x, TracksAt ∞ d s.d x) ∧ Ev (∀ x, 1.2 * s.R ≤ rad x → d x = d₀ x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct
