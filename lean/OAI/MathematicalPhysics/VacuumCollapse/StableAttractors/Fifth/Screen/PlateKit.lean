module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Ground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenVariation

/-!
# One-mode theorem specification

Wave and raw slice outputs at a single spot for a single frequency,
with arbitrary bounded calibrating payload. Plus the toolkit for
working on the outgoing slice.

This is an interface between slice readout (`RetKit → Focal`) and
calibration (`Picard`) + superposition (`Broadcast`). The class
collects also the estimates passed through (wave regularity, mesh,
etc.), so the latter stages can be built without importing
`RetKit` or `Focal`. `API` assembles.

See `Palette` for the fields (notably the
conormal solution `U` and slice amplitude `out`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K l)
open ER Packet Canon PS
open scoped Matrix Matrix.Norms.Elementwise
open Ep (RefTime printVar linLowLF tplDrive)

variable [Epoch] {c : Tint}

/-! ## Slice symbols -/

/-- Good slice symbol: cap estimates plus plot dependence in tuned
frequency (in particular the radial test). -/
structure Pane (p : ℋ (Canvas c)) (d : ℝ) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℋ (Z3 → E)) : Prop where
  sym {z : ℋ Z3} (hz : Region p z) : K.ASym c.cap d f z
  plot {m : PlotKind} {k : ℋ (ℝ → X 3)} (hk : Tune p m k)
      {x : ℋ (X 3)} (hx : Here x) :
    K.Plot m (fun t => f (x, k t))

section
variable [Cur]

abbrev MatSym (ι κ : Type) := Z3 → Matrix ι κ ℂ

/-- Act by a slice symbol on a single-frequency amplitude. -/
def play (c : Tint) (k : X 3) {ι κ : Type} [Fintype κ]
    (a : MatSym ι κ) (v : X 3 → κ → ℂ) (x : X 3) : ι → ℂ :=
  (scope c).plan.prod 1 a (fun z => v z.1) (x, k)

def lifting (c : Tint) (v : Low) (i : ℤ) : MatSym IdS BIndex :=
  fun z => (scope c).lift (Ep.printGlass c.sender i v.lf) 1 (slice z)

def velocity (c : Tint) (v : Low) (i : ℤ) : MatSym IdS IdS :=
  fun z => (scope c).vel (Ep.printGlass c.sender i v.lf) 1 (slice z)

def wipe (c : Tint) (i : ℤ) (l : LF) : MatSym (Fin 2) (Fin 2) :=
  fun z => Ep.reset c.r i l 1 (slice z)

end

structure WipeLaw (p : ℋ (Canvas c)) : Prop where
  pane (i : ℋ ℤ) {l : ℋ LF} (hl : Ep.PrintDir l) :
    Pane p 2 (wipe c i l)
  add (i : ℋ ℤ) {l l' : ℋ LF} (hl : Ep.PrintDir l) (hl' : Ep.PrintDir l')
      {z : ℋ Z3} (hz : Region p z) :
    K.Negl (wipe c i (l + l') z - (wipe c i l z + wipe c i l' z))
  smul (i : ℋ ℤ) {l : ℋ LF} (hl : Ep.PrintDir l) {t : ℋ ℝ} (ht : K.Bd 0 t)
      {z : ℋ Z3} (hz : Region p z) :
    K.Negl (wipe c i (t • l) z - t • wipe c i l z)
  sync {τ : RefTime} {l l' : ℋ LF} (hl : Ep.PrintDir l) (hl' : Ep.PrintDir l')
      (he : τ.Agrees Ep.lfView l l') {i : ℋ ℤ} (hi : τ.has (Ep.mark i))
      {z : ℋ Z3} (hz : Region p z) :
    K.Negl (wipe c i l z - wipe c (i + τ.epochs) l' z)

/-! ## One mode -/

section
variable [Cur]

def constraint (u : BIndex → ℂ) : Fin 4 → ℂ := fun i => u (.c i)

namespace Seat

variable (q : Seat c) (k : X 3) (b : Glyph)

/-- Mesh superposition of pixel forces (of any channel type). -/
def blend {ι : Type} (f : Forces ι) (x : X 4) : ι → ℂ :=
  ell k ^ 3 • ∑ σ, ∑ j ∈ mesh, q.weight j • f (q.sample k b σ j) x

/-- Lifted slice displacement amplitude. -/
def lifted (v : Low) (i : ℤ) : X 3 → IdS → ℂ :=
  play c k (lifting c v i) (q.out k b v i)

/-- Nominal physical. -/
def y (i : ℤ) (x : X 3) : Pair :=
  physical (q.out k b (scene c) i x)

/-- Reduced variation of physical (for the early colors): subtract
reset acting on the nominal physical output (before any slot calibration). -/
def red (i : ℤ) (l : LF) (x : X 3) : Pair :=
  printVar l (fun L => physical (q.out k b (L, 0) i x)) -
    play c k (wipe c i l) (q.y k b i) x

end Seat

end

/-- Estimates on the conormal field (before Picard). Reconstruction
is for `factor k • U`: the factor accommodates the half order of
the branch reader, so a tame calibration payload gives tame `out`
in the nominal test. -/
structure ModeWave (q : ℋ (Seat c)) (k : ℋ (X 3)) (b : ℋ Glyph)
    (v : ℋ Low) (i : ℋ ℤ) : Prop where
  sol : Ret.Sol c.x (Ep.printBase c.sender i v.lf).p
    (q.blend k b (actual c v i)) (q.U k b v i)
  reg : Ret.Priced c.x 5000 (q.U k b v i)
  val {x : ℋ (X 3)} (hx : Here x) :
    K.Negl (factor k • q.U k b v i (X.cons 0 x) -
      ex (x ⬝ᵥ k) • q.lifted k b v i x)
  vel {x : ℋ (X 3)} (hx : Here x) :
    K.Negl (factor k • pd 0 (q.U k b v i) (X.cons 0 x) -
      ex (x ⬝ᵥ k) • play c k (velocity c v i) (q.lifted k b v i) x)

structure Snippet (c : Tint) (m : ℋ Pixel) : Prop where
  ready : Spot.Ready c m.spot
  amp (d : Bool) (y : ℋ (X 3)) :
    K.Sym (c.x - c.rf) 0 ((m.atom d).amp c (m.base.fastDir d)) y

/-- Growth exponent to charge for the outgoing slice symbol:
the calibration setting pays nothing; general inputs pay 60 plus
a drive cost (which is zero in early colors).
When using `cases`, give the input type `ModePrice c @v d` to avoid
matching problems from eta expansion. -/
inductive ModePrice (c : Tint) : (v : ℋ Low) → (d : ℝ) → Prop
  | nominal : ModePrice c (scene c) 0
  | general {v : ℋ Low} (hv : Low.Good v) (a : ℝ) (ha : a ≤ 1000)
      (cost : (c = .act ∧ LowDrive.Good (-a) v.drive) ∨ (c ≠ .act ∧ a = 0)) :
      ModePrice c v (60+a)

/-- Guarantees at a seat, one mode, arbitrary tame capped payload. -/
structure Mode (q : ℋ (Seat c)) (k : ℋ (X 3)) (b : ℋ Glyph) : Prop where
  -- Nominal slice amplitude and calibration
  principal (i : ℋ ℤ) {x : ℋ (X 3)} (hx : Near q.page x) :
    K.Bd (-0.1*l) (q.y k b i x - b x • q.M)
  con (i : ℋ ℤ) {x : ℋ (X 3)} (hx : Here x) :
    K.Bd (-1.94*Ep.b) (constraint (q.out k b (scene c) i x))

  -- Outgoing amplitude
  sym {v : ℋ Low} {d : ℝ} (hv : ModePrice c v d) (i : ℋ ℤ)
      {x : ℋ (X 3)} (hx : Here x) :
    K.Sym c.h d (q.out k b v i) x
  transfer (hc : c = .act) {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ)
      {r : ℋ ℝ} (hr : K.Bd 500 r) (p : ℝ) (hp : 0 ≤ p)
      (close : ∀ j : ℋ Spout, Ev (∃ s ∈ q.aim.slots, q.aim.loom s = .late j) →
        K.Pays p (v.drive j i - r • tplDrive j i))
      {x : ℋ (X 3)} (hx : Here x) :
    K.Bd (60-p) (q.out k b v i x - r • q.out k b (v.lf, tplDrive) i x)

  -- Wave, plot and covariance
  wave {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) : ModeWave q k b v i
  plot {v : ℋ (ℝ → Low)} (hv : ∀ t : ℋ ℝ, K.Bd 0 t → Low.Good (v t))
      (hp : Low.Plots .arc v) (i : ℋ ℤ) :
    (∀ x : ℋ (X 4), Ret.Slab x → K.Plot .arc (fun t => q.U k b (v t) i x)) ∧
    (∀ x : ℋ (X 3), Here x → K.Plot .arc (fun t => q.out k b (v t) i x))
  sync {v v' : ℋ Low} (hv : Low.Good v) (hv' : Low.Good v')
      {τ : RefTime} (lf : τ.Agrees Ep.lfView v.lf v'.lf)
      (drive : c = .act → LowDrive.Sync τ v.drive v'.drive)
      {i : ℋ ℤ} (hi : τ.has (Ep.mark i)) :
    (∀ x : ℋ (X 4), Ret.Slab x →
      K.Negl (q.U k b v i x - q.U k b v' (i + τ.epochs) x)) ∧
    (∀ x : ℋ (X 3), Here x →
      K.Negl (q.out k b v i x - q.out k b v' (i + τ.epochs) x))

  -- Variation
  dCon (hc : c ≠ .act) (i : ℋ ℤ) {h : ℋ TenF} (hh : Ep.Clean h)
      {x : ℋ (X 3)} (hx : Here x) :
    K.Bd (-0.065*Ep.b)
      (printVar (linLowLF h) (fun L => constraint (q.out k b (L, 0) i x)))
  sharp (hc : c ≠ .act) (i : ℋ ℤ) {h : ℋ TenF} (hh : Ep.Clean h)
      {e : ℝ} (lo : -0.44 ≤ e) (hi : e ≤ 10) (sz : Ep.SZ e i (linLowLF h))
      {x : ℋ (X 3)} (hx : Near q.page x) :
    K.Bd (e + c.loss) (q.red k b i (linLowLF h) x)

  -- Emission
  sample (σ : ℋ Bool) {j : ℋ ℕ} (hj : Ev (j ∈ mesh)) :
    Snippet c (q.sample k b σ j)
  sample_left (σ : ℋ Bool) (j : ℋ ℕ) :
    Ev ((q.sample k b σ j).atom false = q.left j)

-- `(q.sample k b σ j).atom true` defeq `(q.pix k b true 1).atom true`

def wedge (u v : Pair) := u 0 * v 1 - v 0 * u 1

/-- Outgoing mode toolkit. -/
class PlateKit : Prop where
  scene_good (c : Tint) : Low.Good (scene c)
  drive : LowDrive.Good (-1) tplDrive

  box {c : Tint} {p : ℋ (Canvas c)} (hp : Ready p) :
    K.Bd 0 (Aim.offset p.aim.loom) ∧ K.Mag 0 (Aim.radius p.aim.loom)
  column {c : Tint} {q : ℋ (Seat c)} (hq : Seated q) :
    K.Bd 0 q.M
  det {c : Tint} {p : ℋ (Canvas c)} (hp : Ready p)
      {i j : Fin 3} (hi : Ev (i ∈ p.aim.slots)) (hj : Ev (j ∈ p.aim.slots)) (ne : i ≠ j) :
    K.Mag 0 (wedge (p.seat i).M (p.seat j).M)

  card : K.Bd 1 (mesh.card : ℋ ℝ)
  weight {c : Tint} {q : ℋ (Seat c)} (hq : Seated q) (j : ℋ ℕ) :
    K.Bd 0 (q.weight j)

  mode {c : Tint} {q : ℋ (Seat c)} (hq : Seated q)
      {k : ℋ (X 3)} (hk : Wide q.page k) {b : ℋ Glyph} (hb : UnitInk c b) :
    Mode q k b
  tune {c : Tint} {q : ℋ (Seat c)} (hq : Seated q)
      {m : PlotKind} {k : ℋ (ℝ → X 3)} (hk : Tune q.page m k)
      {b : ℋ (ℝ → Glyph)} (hb : InkPath c m b)
      {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) {x : ℋ (X 3)} (hx : Here x) :
    K.Plot m (fun t => q.out (k t) (b t) v i x)

  disc {c : Tint} {q : ℋ (Seat c)} (hq : Seated q) (hc : c = .Q)
      {b : ℋ Glyph} (hb : UnitInk c b)
      (i : ℋ ℤ) {h : ℋ TenF} (hh : Ep.Clean h)
      {e : ℝ} (lo : -0.44 ≤ e) (hi : e ≤ 10) (sz : Ep.SZ e i (linLowLF h)) :
    K.Bd (e - 0.02*Ep.q)
      (q.red q.aim.ξ b i (linLowLF h) q.aim.z -
        q.aim.disc i (linLowLF h) q.j • q.y q.aim.ξ b i q.aim.z)

  lift {c : Tint} (p : ℋ (Canvas c))
      {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) :
    Pane p 1 (lifting c v i)
  vel {c : Tint} (p : ℋ (Canvas c))
      {v : ℋ Low} (hv : Low.Good v) (i : ℋ ℤ) :
    Pane p 1 (velocity c v i)
  wipe_law {c : Tint} (p : ℋ (Canvas c)) : WipeLaw p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Screen
