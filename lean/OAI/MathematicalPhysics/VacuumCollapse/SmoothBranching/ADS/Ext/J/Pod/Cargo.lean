module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.RecipeCustoms

/-!
# Raw station expressions

We complete the syntax for the raw expressions in ADS jbelt:
the bare density and current are computed over the encoded series ring.
This file:

* `Drive.station` (encoded `Drive.slate`), `Drive.den`, `Drive.bare`.
* `Route` API for working with relations between spectral components
  in two computations.
* Contract `CargoTheory`: validity of such calculations
  (spectral width and encoding quality of inputs, jet structure,
  leading coefficient). Also pricing the mismatch due to
  off-diagonal derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

namespace Sheet

variable {ι R : Type} [Finite ι] [CommRing R] [Algebra ℚ R]
variable (a : Sheet (Series ι R))

-- Avoid reduction of determinants etc. in the kernel and unifier.

opaque sealedD : { z // z = a.den } := ⟨_, rfl⟩
opaque sealedT : { z // z = a.theta } := ⟨_, rfl⟩

def density := a.sealedD.val
def current := a.sealedT.val

theorem density_eq : a.density = a.den := a.sealedD.prop
theorem current_eq : a.current = a.theta := a.sealedT.prop

end Sheet

section
variable [Zoom] [Request] [Design] [Forecast]

variable {σ : Type} [Finite σ] {s : Stage} {b : Book}

/-! ## Encoded density and current -/

abbrev Wire (σ : Type) := Roll (Tag σ)

def send (s : Stage) {b : Book} (f : Wick σ b) : Wire σ :=
  ⟨fun d => spool s b (f d)⟩

def unspool (s : Stage) (b : Book) (x : Wire σ) : Wick σ b :=
  fun d => monitor s b (x d)

abbrev Sheet.encode (s : Stage) (a : Sheet (Wick σ b)) : Sheet (Wire σ) :=
  a.map (send s)

abbrev Sheet.decodeDen (s : Stage) (a : Sheet (Wick σ b)) :
    Matrix (Fin 4) (Fin 4) (Wick σ b) :=
  (a.encode s).density.map (unspool s b)

abbrev Sheet.decodeTheta (s : Stage) (a : Sheet (Wick σ b)) (v : MJ (Wick σ b)) :
    Fin 4 → Wick σ b :=
  fun i => unspool s b ((a.encode s).current (v.map (send s)) i)

def rollBy (b : Book) (l : b.Wave → K) (m : Ink b.Wave) : KC :=
  KC.I * m.word.dot l

def roll (l : b.Wave → K) (f : Wick σ b) : Wick σ b :=
  fun d m => rollBy b l m • f d m

namespace Drive

variable (R : Drive s b)

def station (g : Shelf σ b MF) :=
  (R.slate g).encode s

def turn (l : b.Wave → K) (g : Shelf σ b MF) : MJ (Wick σ b) :=
  (R.jet g).map (roll l)

def den (g : Shelf σ b MF) : Shelf σ b MF :=
  fun d m i X => Matrix.of fun j k => (R.slate g).decodeDen s j k d m i X

def bare (g : Spool σ b) : Flow σ b :=
  fun l e d m i X j =>
    (R.slate (g e)).decodeTheta s (R.turn l (g e)) j d m i X

def kiln : Engine Empty s b where
  toDrive := R
  density := R.den
  bare := R.bare
  load _ _ _ _ _ := 0
  ward _ _ _ _ _ _ := 0
  mop _ _ _ _ _ := 0

end Drive

/-- Station syntax of an engine. -/
structure Engine.Fitted (R : Engine σ s b) : Prop where
  density : R.density = R.den
  current : R.bare = R.toDrive.bare

theorem Drive.kiln_fitted (R : Drive s b) : R.kiln.Fitted := ⟨rfl, rfl⟩

end

/-! ## Specifying shipments -/

structure MJ.Every {V : Type} (P : V → Prop) (v : MJ V) : Prop where
  g (a b) : P (v.g a b)
  dg (i a b) : P (v.dg i a b)
  ddg (i j a b) : P (v.ddg i j a b)

structure Sheet.Every {V : Type} (P : V → Prop) (u : Sheet V) : Prop
    extends toMJEvery : MJ.Every P u.toMJ where
  di : P u.di
  base : P u.base
  lam : P u.lam

structure MJ.Pairs {V W : Type} (P : V → W → Prop) (v : MJ V) (w : MJ W) : Prop where
  g (a b) : P (v.g a b) (w.g a b)
  dg (i a b) : P (v.dg i a b) (w.dg i a b)
  ddg (i j a b) : P (v.ddg i j a b) (w.ddg i j a b)

structure Sheet.Pairs {V W : Type} (P : V → W → Prop) (u : Sheet V) (v : Sheet W) : Prop
    extends MJ.Pairs P u.toMJ v.toMJ where
  di : P u.di v.di
  base : P u.base v.base
  lam : P u.lam v.lam

section
variable [Zoom] [Request] [Design] [Forecast]
variable {σ : Type} [Finite σ] {s : Stage} {b : Book}

/-- Spectrum suitable for encoding. -/
def ReadyToShip (s : Stage) (f : Wick σ b) : Prop :=
  ∀ d, d.size ≤ s.shelves → Stocked s b d.size (f d)

structure Sheet.Stamped (s : Stage) (u : Sheet (Wick σ b)) : Prop
    extends u.Every (ReadyToShip s) where
  good : (u.encode s).Good

def Shipped (s : Stage) (b : Book) (x : Wire σ) : Prop :=
  ∀ d, d.size ≤ s.shelves → Spun s b d.size (x d)

def Token.Moving : Token → Prop
  | .pace _ | .shift => True
  | _ => False

/-- One or two tags due to derivative insertions. -/
def TickCost (k : Degree σ) :=
  ∃ t : Token, t.Moving ∧
    (k = Degree.ofToken t ∨
      ∃ u : Token, u.Moving ∧ k = Degree.ofToken t + Degree.ofToken u)

def Paint (s : Stage) (r : Row b) (w : ℝ) (e : ℤˣ) (f : Wick σ b) :=
  ∀ d, d.size ≤ s.shelves → Canvas s r w e d (f d)

def MJ.readJet (v : MJ (Wick σ b)) (d : Degree σ) (m : Ink b.Wave) (i : Beat) (X : K4) :=
  v.map (fun f => f d m i X)

def spotJet (f : MF) (X : K4) : MJ KC where
  g := f X
  dg := EE.Spot.dm f X
  ddg := EE.Spot.ddm f X

def spotBase (G : Rest) (X : K4) : Sheet KC where
  toMJ := spotJet G.gc X
  di := (G.gc X).det⁻¹
  base := G.mu X
  lam := G.lam

namespace Drive

variable (R : Drive s b)

/-- Accounting for off-diagonal derivative terms. -/
structure Wears (g : Shelf σ b MF) (d : Degree σ)
    (m : Ink b.Wave) (i : Beat) (p : ℝ) : Prop where
  dg (j) :
    Price p ((fun X => ((R.jet g).readJet d m i X).dg j) -
      R.undress (lens s d) m i
        (fun X => EE.Spot.dm (R.dress (lens s d) m i (g d m i)) X j))
  ddg (j k) :
    Price p ((fun X => ((R.jet g).readJet d m i X).ddg j k) -
      R.undress (lens s d) m i
        (fun X => EE.Spot.ddm (R.dress (lens s d) m i (g d m i)) X j k))

structure Manifest (w : ℝ) (e : ℤˣ) (f : Shelf σ b MF) : Prop
    extends Sheet.Stamped s (R.slate f) where
  paint : (R.slate f).Every (Paint s R.row w e)
  head (X α) : (R.station f).map (fun x => x 0 α X) = spotBase R.pen X
  metric : EE.IsMetricJet (R.station f).g (R.station f).dg (R.station f).ddg

structure Cargo (w : ℝ) (σ : Type) [Finite σ] : Prop where
  through (e d) : Plate s R.row w e d (R.through e (d : Degree σ))
  ship {e} {f : Wick σ b} : Paint s R.row w e f → ReadyToShip s f
  D {e} {f : Wick σ b} : Paint s R.row w e f → ∀ j, Paint s R.row w e (R.D j f)
  roll {f : Wick σ b} : ReadyToShip s f → ∀ {l}, Rot s b l → ReadyToShip s (roll l f)
  manifest {e} {g : Shelf σ b MF} :
    (∀ d, Plate s R.row w e d (g d)) → g 0 = R.constant e (0 : Degree σ) →
      R.Manifest w e g
  wears {e} {g : Shelf σ b MF} :
    (∀ d, Plate s R.row w e d (g d)) →
      ∀ d m i p, d.size ≤ s.shelves → ∀ {W : Wage b}, W.Pays R.row →
        (∀ d' k, d' + k = d → TickCost k →
          Price (p + s.fy (s.v 100) - W.sum s k 0) (g d' m)) →
        R.Wears g d m i p

end Drive

end

/-- Laws for encoding the raw metric data. -/
class CargoTheory [Request] [Design] [Forecast] : Prop where
  cargo [Zoom] {s : Stage} {b : Book} {R : Drive s b} {w : ℝ} :
    R.Valid w → ∀ σ [Finite σ], R.Cargo w σ

variable [Zoom] [Request] [Design] [Forecast]
variable {σ : Type} [Finite σ] {s : Stage} {b : Book}

theorem Drive.Valid.cargo [CargoTheory] {R : Drive s b} {w : ℝ} (h : R.Valid w) :
    R.Cargo w σ :=
  CargoTheory.cargo h σ

/-! ## Routes

Propagate relations on beat spectra through encoding and decoding
of the densities and boundary values. Closure obligations
are in `Customs`: as there, this may include inspection fees (or
use a relation insensitive to the fee, in which case the
lemmas can simply be applied at 0).
-/

variable [RecipeTheory]

theorem ReadyToShip.shipped (hs : s.Valid) {f : Wick σ b} (h : ReadyToShip s f) :
    Shipped s b (send s f) :=
  fun d hd => (h d hd).spun hs hd

theorem ReadyToShip.read (hs : s.Valid) {f : Wick σ b} (h : ReadyToShip s f)
    {d : Degree σ} (hd : d.size ≤ s.shelves) :
    unspool s b (send s f) d = f d :=
  (h d hd).monitor_spool hs hd

omit [RecipeTheory] in
theorem Shipped.ready {x : Wire σ} (h : Shipped s b x) :
    ReadyToShip s (unspool s b x) :=
  fun d hd => (h d hd).stocked

structure Route (s : Stage) (σ τ : Type) [Finite σ] [Finite τ] (b b' : Book) where
  face : Face (Tag σ) (Tag τ)
  U : Set (Degree σ)
  φ : Atom b → Atom b'
  q : Rate₂ (Tag σ) b
  stage : s.Valid
  inj : Function.Injective φ
  customs : Customs s U q

namespace Route

variable {τ : Type} [Finite τ] {b' : Book}
variable (r : Route s σ τ b b')

def Trades (p : ℕ) (f : Wick σ b) (g : Wick τ b') :=
  ∀ d, d ∈ r.U → ∀ m, r.q p d m (f d m) (g (r.face.idx d) (m.map r.φ))

def rel := (r.customs.circuit r.stage r.inj).rel r.face

def Allows (p : ℕ) :=
  Saves₂ s r.U r.q (5 * p)

omit [RecipeTheory] in
theorem zero : r.Allows 0 := fun hu _ _ => r.customs.merge (k := 0) (l := 0) hu

theorem trench : Trench r.rel :=
  (r.customs.circuit r.stage r.inj).trench r.face

variable {p : ℕ}

theorem rebate (hp : r.Allows p) : Rebate r.rel (5 * p) :=
  (r.customs.circuit r.stage r.inj).rebate r.face (r.customs.bonus r.stage r.inj hp)

theorem read {x : Wire σ} {y : Wire τ} (h : r.rel.r p x y) :
    r.Trades p (unspool s b x) (unspool s b' y) :=
  fun d hd => (h d hd).2.2

theorem ships {f : Wick σ b} {g : Wick τ b'} (hf : ReadyToShip s f)
    (hg : ReadyToShip s g) (h : r.Trades p f g) :
    r.rel.r p (send s f) (send s g) := by
  intro d hd
  have c := r.customs.cap hd
  have c' := le_trans (r.face.size d).le c
  refine ⟨hf.shipped r.stage d c, ?_, ?_⟩
  · have sh := hg.shipped r.stage _ c'
    rw [r.face.size] at sh
    exact sh
  change ∀ m, r.q _ _ _ (unspool s b (send s f) d m)
    (unspool s b' (send s g) (r.face.idx d) (m.map r.φ))
  simpa only [hf.read r.stage c, hg.read r.stage c'] using h d hd

variable {a : Sheet (Wick σ b)} {a' : Sheet (Wick τ b')}
variable (ha : a.Stamped s) (ha' : a'.Stamped s)
variable (hp : r.Allows p) (h : a.Pairs (r.Trades p) a')
include ha ha' h

theorem booklet : Trench.Booklet r.rel p (a.encode s) (a'.encode s) where
  ga := ha.good
  gb := ha'.good
  di := r.ships ha.di ha'.di h.di
  base := r.ships ha.base ha'.base h.base
  lam := r.ships ha.lam ha'.lam h.lam
  g i j := r.ships (ha.g i j) (ha'.g i j) (h.g i j)
  dg k i j := r.ships (ha.dg k i j) (ha'.dg k i j) (h.dg k i j)
  ddg k l i j := r.ships (ha.ddg k l i j) (ha'.ddg k l i j) (h.ddg k l i j)

include hp

theorem wireDen :
    r.rel.mat (90 * p) (a.encode s).density (a'.encode s).density := by
  rw [Sheet.density_eq, Sheet.density_eq]
  exact Trench.den r.trench (r.rebate hp) (r.booklet ha ha' h)

theorem den (i j) :
    r.Trades (90 * p) (a.decodeDen s i j) (a'.decodeDen s i j) :=
  r.read (r.wireDen ha ha' hp h i j)

variable {v : MJ (Wick σ b)} {w : MJ (Wick τ b')}
variable (hv : v.Every (ReadyToShip s)) (hw : w.Every (ReadyToShip s))
variable (t : v.Pairs (r.Trades p) w)
include hv hw t

theorem wireTheta :
    r.rel.vec (60 * p)
      ((a.encode s).current (v.map (send s)))
      ((a'.encode s).current (w.map (send s))) := by
  rw [Sheet.current_eq, Sheet.current_eq]
  exact Trench.theta r.trench (r.rebate hp) (r.booklet ha ha' h)
    (fun i j => r.ships (hv.g i j) (hw.g i j) (t.g i j))
    (fun k i j => r.ships (hv.dg k i j) (hw.dg k i j) (t.dg k i j))

theorem theta (i) :
    r.Trades (60 * p) (a.decodeTheta s v i) (a'.decodeTheta s w i) :=
  r.read (r.wireTheta ha ha' hp h hv hw t i)

end Route

namespace Sheet.Stamped

private def any (hs : s.Valid) : Route s σ σ b b where
  face := Face.refl _
  φ := id
  U := {d | d.size ≤ s.shelves}
  q _ _ _ _ _ := True
  stage := hs
  inj := Function.injective_id
  customs :=
    { down := MI.down_size _
      cap h := h
      zero _ := trivial
      one := trivial
      half := trivial
      add _ _ _ := trivial
      neg _ _ := trivial
      mono _ _ _ := trivial
      merge _ := fun _ _ _ _ _ _ _ _ => trivial }

omit [RecipeTheory] in
private theorem any_v (hs : s.Valid) (v : MJ (Wick σ b)) :
    v.Pairs ((any hs).Trades 0) v :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩

omit [RecipeTheory] in
private theorem any_a (hs : s.Valid) (a : Sheet (Wick σ b)) :
    a.Pairs ((any hs).Trades 0) a :=
  ⟨any_v hs _, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

variable {a : Sheet (Wick σ b)} (hs : s.Valid) (h : a.Stamped s)
include hs h

theorem den (i j) :
    Shipped s b ((a.encode s).density i j) :=
  fun d hd => ((any hs).wireDen h h (any hs).zero (any_a hs _) i j d hd).1

theorem theta {v : MJ (Wick σ b)} (hv : v.Every (ReadyToShip s)) (i) :
    Shipped s b ((a.encode s).current (v.map (send s)) i) :=
  fun d hd => ((any hs).wireTheta h h (any hs).zero (any_a hs _) hv hv
    (any_v hs _) i d hd).1

end Sheet.Stamped

/-! ## Convenience -/

namespace Drive.Valid

variable {R : Drive s b} {w : ℝ}
variable [CargoTheory]

omit [RecipeTheory] in
theorem through (h : R.Valid w) (e) (d : Degree σ) :
    Plate s R.row w e d (R.through e d) :=
  h.cargo.through e d

omit [RecipeTheory] in
theorem through_manifest (h : R.Valid w) (e) :
    R.Manifest w e (R.through (σ := σ) e) :=
  h.cargo.manifest (h.through e) (R.through_zero _)

omit [RecipeTheory] in
theorem turn {e} {g : Shelf σ b MF} (h : R.Valid w) (m : R.Manifest w e g)
    {l} (hl : Rot s b l) :
    (R.turn l g).Every (ReadyToShip s) :=
  { g i j := h.cargo.roll (m.g i j) hl
    dg k i j := h.cargo.roll (m.dg k i j) hl
    ddg k r i j := h.cargo.roll (m.ddg k r i j) hl }

end Drive.Valid

omit [RecipeTheory] in
theorem Engine.Cut.manifest [CargoTheory] {R : Engine σ s b} {w : ℝ}
    {g : Spool σ b} (c : R.Cut w g) (h : R.toDrive.Valid w) (e) :
    R.Manifest w e (g e) :=
  h.cargo.manifest (c.fine e) (c.base e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
