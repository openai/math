module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Plane.FifthScatterPlaneDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterGain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeat

/-!
# Principal rule data

Internal definitions for Splitter, event weight, and print frame.
We use TT coordinates in actual orthonormal null frames extremely
close to the chart frames after gate tuning. This gives exact
polarization identities even when prices are extremely shifted.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss

set_option autoImplicit false

open Fifth ER
open scoped Matrix

/-! ### Corrected frames -/

abbrev Pair := Mat 4 × X 4

open Filter Topology in
def Rectifies (B : Pair → Mat 4) : Prop :=
  let c : Pair := (nullMink, (Mat.one 4).tp 0)
  B c = Mat.one 4 ∧ CAt ⊤ B c ∧
    ∀ᶠ p in 𝓝 c, p.1.Symm → p.1.bil p.2 p.2 = 0 →
      NullFrame p.1 (B p) ∧ (B p).tp 0 = p.2

def rectify : Pair → Mat 4 := Classical.epsilon Rectifies

/-- Metric and frequency, with adapted null frame `F`.
Its first vector is a multiple of the dual frequency vector. -/
structure Stage where
  g : Ten ℝ
  p : X 4
  F : Mat 4

def Stage.e (S : Stage) : Basis2 ℝ :=
  ![S.F.tp 1, S.F.tp 2]

def Stage.n (S : Stage) : X 4 :=
  (dotProduct S.p (S.F.tp 3))⁻¹ • S.F.tp 3

def Stage.read (S : Stage) : Ten ℂ → Amp :=
  Plane.read S.e

def Stage.rep (S : Stage) (a : Amp) : Ten ℂ :=
  Raw.liftTT (fun i => S.g i) (Plane.complexify S.e) (Plane.inverseSplit a)

/-! ### Transmission -/

/-- Coordinates of a transported screen in a target frame. -/
def turn (S T : Stage) (P : Mat 4) : Mat 2 :=
  fun i j => Raw.bil T.g (T.e i) (P.mv (S.e j))

def spin (R : Mat 2) (h : Hel) : ℂ :=
  let z : ℂ := ⟨R 0 0, R 1 0⟩
  (if h = .pos then z else star z)^2

/-- Data of tensor propagation from a source to destination. -/
structure Relay where
  src : Stage
  dst : Stage
  parallel : Mat 4
  gain : ℝ
  E : Matrix IdS IdS ℝ
  C : Matrix (Fin 4) (Fin 4) ℝ
  X : Matrix (Fin 4) (Fin 4) ℝ

def Relay.send (r : Relay) (h : Ten ℂ) : Ten ℂ :=
  r.E.map Complex.ofReal *ᵥ h

def Relay.rotation (r : Relay) : Mat 2 :=
  turn r.src r.dst r.parallel

def Relay.weight (r : Relay) (h : Hel) : ℂ :=
  r.gain * spin r.rotation h

/-- Lift adapted to damping: launch at source, not locally.
Right inverse to reading by the exact TT propagation law. -/
def Relay.lift (r : Relay) (a : Amp) : Ten ℂ :=
  r.send (r.src.rep (fun h => (r.weight h)⁻¹ * a h))

def Relay.Splits (r : Relay) (S : Splitter) : Prop :=
  ⇑S.read = r.dst.read ∧ ⇑S.rep = r.dst.rep ∧ ⇑S.mount = r.lift

/-! We allow splitters even on an invalid slot. -/

theorem split_star (x : Two ℂ) :
    Plane.split (star x) = Amp.mirror (Plane.split x) := by
  funext h
  cases h <;> simp [Plane.split, Amp.mirror, Hel.flip]
  ring

theorem join_mirror (x : Amp) :
    Plane.inverseSplit (Amp.mirror x) = star (Plane.inverseSplit x) := by
  rw [← Plane.inverseSplit_split (star _), split_star, Plane.split_inverseSplit]

theorem splitter_nonempty : Nonempty Splitter := by
  let i : Fin 2 → IdS := fun j => s(j.castSucc.castSucc, j.castSucc.castSucc)
  have hi : Function.Injective i := by
    intro x y h
    simpa [i] using h
  obtain ⟨r, hr⟩ := hi.hasLeftInverse
  let R : Ten ℂ →L[ℂ] Amp :=
    (Plane.helicities.toLinearMap.comp (LinearMap.funLeft ℂ ℂ i)).toContinuousLinearMap
  let W : Amp →L[ℂ] Ten ℂ :=
    ((LinearMap.funLeft ℂ ℂ r).comp Plane.helicities.symm.toLinearMap).toContinuousLinearMap
  have rt (a : Amp) : R (W a) = a := by
    change Plane.split (Plane.inverseSplit a ∘ r ∘ i) = a
    rw [hr.id, Function.comp_id, Plane.split_inverseSplit]
  have wt (a : Amp) : W (Amp.mirror a) = star (W a) := by
    change (Plane.inverseSplit _) ∘ r = _
    rw [join_mirror]; rfl
  exact ⟨R, W, W, rt, rt, fun h => split_star (h ∘ i), wt, wt⟩

def Relay.splitter (r : Relay) : Splitter :=
  have := splitter_nonempty
  Classical.epsilon r.Splits

/-! ### Frames near gate ends -/

/-- Model setup for one duct end (gate). -/
structure Pad where
  sill : Sill
  label : Label

def chart (s : Sill) (x : X 4) : Mat 4 :=
  s.omega x • jac s.coords x

def Pad.target (P : Pad) (x : X 4) : Mat 4 :=
  (chart P.sill x).inv.mm P.label.frame

variable [Epoch] [Cur]

/-- Clip to a slightly enlarged width. -/
def clip {n : ℕ} (x : X n) : X n :=
  let R := H.val ^ (0.0001 : ℝ)
  Real.smoothTransition (2 - (x ⬝ᵥ x) / R^2) • x

def Pad.frame (P : Pad) (d : Duct) (x : X 4) : Mat 4 :=
  let F := P.target x
  let k := P.sill.omega x • d.k (tensor g0) x
  F.mm (rectify ((tensor g0 x).pull F, F.inv.mv k))

def Pad.stage (P : Pad) (d : Duct) (t : ℝ) (y : X 3) : Stage :=
  let x := d.emb (X.cons t y)
  ⟨g0 x, d.cov x, P.frame d x⟩

def Pad.seat (P : Pad) (d : Duct) : X 3 → Stage :=
  P.stage d P.sill.time

/-- Relay in a duct, with optional real normalization factor. -/
def relay (d : Duct) (u v : ℝ) (y : X 3) (S T : Stage) (b : ℝ) : Relay :=
  ⟨S, T, d.parallel g0 u v y, b * d.gain g0 u v y,
    b • d.prop .red frozenStar g0 u v y,
    b • d.prop .c frozenStar g0 u v y,
    b • d.prop .x frozenStar g0 u v y⟩

def Pad.short (P : Pad) (d : Duct) (u v : ℝ) (y : X 3) : Relay :=
  relay d u v y (P.stage d u y) (P.stage d v y) 1

def slot (g : Addr) (j : ℤ) (L : Label) : Pad :=
  ⟨sillAt g j, L⟩

def here (p : Port) (j : ℤ) : Pad := slot p.gate j (optic.label p)

def there (p : Port) (j : ℤ) : Pad :=
  here (board.dst p) (j + board.shift p)

/-- Normalized wire transmission. -/
def long (p : Port) (j : ℤ) (y : X 3) : Relay :=
  let d := duct p j
  let P := here p j
  let Q := there p j
  relay d P.sill.time Q.sill.time y (P.seat d y) (Q.seat d y)
    (Real.exp (-mark (board.shift p)))

def sender (s : Socket) : Port :=
  (layout.send s).1.port (layout.send s).2

/-- The socket splitter. Clip the width label before reading at the receipt,
to get an everywhere well-defined smooth multiplier. -/
def splitter (s : Socket) (Y : X 3) : Splitter :=
  let p := sender s
  if s ∈ layout.gives then
    (long p 0 (H.val⁻¹ • (optic.tx p).back (clip Y))).splitter
  else Classical.choice splitter_nonempty

/-- Continuation to an arbitrary point (for print frames), using the
screen parallel transported from the launch stage at birth. -/
def remote (d : Duct) (P : Pad) (x : X 4) : Stage :=
  let y := d.labels x
  let r := d.parallel g0 P.sill.time (d.time x) y
  ⟨g0 x, d.cov x, r.mm (P.seat d y).F⟩

def printStage (p : Port) (j : ℤ) := remote (duct p j) (here p j)

/-! ### Event weight -/

/-- Gate with epoch index. -/
structure Hall where
  g : Gate
  j : ℤ

namespace Hall
variable (b : Hall)

abbrev label : Addr → Label := b.g.label
abbrev cell := Cell.gate b.g b.j
abbrev tube (i : Addr) : Duct := b.cell.tube (b.cell.port i)
abbrev pad (i : Addr) := slot b.g.addr b.j (b.label i)
abbrev sill := sillAt b.g.addr b.j

/-- Clock time encoding a width event. -/
def time (z : X 4) : ℝ :=
  b.sill.time + H.val⁻¹ * b.sill.coframe.inv.mv z 0

def labelAt (i : Addr) (z : X 4) : X 3 :=
  (b.label i).proj.mv z

/-- Actual point on outgoing ray at the encoded event.
In width units this agrees (for subpower events) with z to high power accuracy. -/
def event (i : Addr) (z : X 4) : X 4 :=
  (b.tube i).emb (X.cons (b.time z) (H.val⁻¹ • b.labelAt i z))

def into (i : Addr) (x : X 4) : Relay :=
  let d := b.tube i
  (b.pad i).short d b.sill.time (d.time x) (d.labels x)

def back (i : Addr) (x : X 4) : Relay :=
  let d := b.tube i
  (b.pad i).short d (d.time x) b.sill.time (d.labels x)

def send (i : Addr) (y : X 3) : Relay :=
  long (b.g.port i) b.j (H.val⁻¹ • y)

def factor (i : Addr) (y : X 3) (h : Hel) : ℂ :=
  if i ∈ b.g.links then (b.send i y).weight h else 1

/-- Event weight in the principal row integral. Contributions:
wire (if link) × event-to-birth seat × plane coefficient × incoming
seat-to-event relays. Clip the event for global symbol estimates. -/
def weight (r : Far.Row) (z : X 4) (hv : Fin r.n → Hel) (ho : Hel) : ℂ :=
  let w := clip z
  let x := b.event r.out w
  b.factor r.out (b.labelAt r.out w) ho *
  (b.back r.out x).weight ho *
  (r.collision b.label).coeff hv ho *
  ∏ i, Far.signAct i ((b.into (r.leaf i) x).weight (hv i))

end Hall

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss
