module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Germ
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
public import OAI.NumberTheory.Langlands.LatticeModifications.BoothService
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lights.Autumn
import OAI.NumberTheory.Langlands.Earnings

/-!
# Authenticating the cap at the very still where it is used
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Autograph

open LatticeModifications AG AG.Space FieldSetup Wall Supply Rush Lander Author Emission

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
  [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
  [TileOrientation p.val l.ground.k g.n g.setup.Emb]
  [HaveLocale] [WTProgram (l.roster Unit)]

variable [Serre.Available.{0}]
variable [MarkProper p.val l.ground.k g.n g.setup.Emb]

variable (r : Sash g l floor) (o : x.Slot H)
  {y : ℕ → g.setup.QuakeShape} (t : Terrain l y) (j : ℕ) (f : Face) (k : Census)
  {W : ℝ}

/-- Canonical shutter. Its bare direct Venue *is* the terminal. -/
abbrev shutter (h : 1 ≤ W) :=
  r.photo (o.stop h t (P.film.pad f t)) j f

/-- Chamber calibration input: the actual seed cycle, half dimension. -/
abbrev tile (w : l.Weight) : g.HolderClass l :=
  MarkCH.inject _ (g.seed l) (l.weightsUnit w)

/-- Certification that still fee is the flag measurement.
-/
structure Cover (w : l.Weight) (fee :
    (P.film.terminal (bareDepot K .direct) f f t W).C.Obj → ℂ) : Prop where
  wide : 1 ≤ W
  prom : r.Prom t j f
  issued : (shutter r o t j f wide).Issued (k.emblem l)
  ready : r.A.WTReady
  reading (X) :
    fee X = WTProgram.run r.A (g.arcDial l f (t.sched.paint f)) ()
      (g.clock.totalDim / 2) 0 (((shutter r o t j f wide).bounty .direct).stamp X) (tile w)

variable {r o t j f k}
variable [TileOrientationLaws p.val l.ground.k g.n g.setup.Emb]
    [ChainOrientationLaws p.val l.ground.k g.n g.setup.Emb]
    [PairProper p.val l.ground.k g.n g.setup.Emb]
    [ProperCancel (Space l.ground.k)]

theorem cover
    (rdy : r.Hired k) (v : o.Serves (k.emblem l))
    (fit : t.Fits f) (prom : r.Prom t j f)
    (w : l.Weight) (h : 1 ≤ W) :
    Cover r o t j f k w ((r.honor (g.grant l w) .direct o).fee f f t W) where
  wide := h
  prom := prom
  issued := rdy.issue v h (v.evergreen.spots prom.nonempty (by rfl) fit) prom.toHolds
  ready := rdy.ready
  reading X := by
    rw [r.honor_fee _ _ _ _ prom.slots _ h, g.grant_seed]
    rfl

theorem cover_lag
    (rdy : r.Hired k) (v : o.Serves (k.emblem l))
    (w : l.Weight) (h : 1 ≤ W) {a : Spark g} (short : a.Short)
    {lag} (pos : 0 ≤ lag) :
    let t := g.plainLag l lag a.colors
    Cover r o t a.slot a.face k w
      ((r.honor (g.grant l w) .direct o).fee a.face a.face t W) := by
  have light := Service.spark_lights p short (show a.face ⊆ a.face from by rfl)
  have slot : a.face.slots = {a.slot} := by simp [Spark.face]
  obtain ⟨fit,prom,-⟩ := light.autumn r pos slot
  exact cover rdy v fit prom w h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Autograph
