module

public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PaidShow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Autograph
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Offering
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Multiplex
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Service
import OAI.NumberTheory.Langlands.LatticeModifications.MultiplexDay
import OAI.NumberTheory.Langlands.LatticeModifications.LaunchClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseTill
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateClosure

/-!
# Authenticating the creator measurement in any Offering
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications AG AG.Space FieldSetup Wall Supply Rush Lander Author Emission _root_.Filter
open scoped AG.Concrete LatticeModifications.Concrete

variable [Zenith]

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

namespace Autograph

open CategoryTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  [LocalCore C] [SemTensor C] [TailTensor C]
  (r : Sash g l floor) (o : x.Slot H) (k : Census)
  {W : ℝ}

/-- Credentials for a WT measurement on the tile cycle. -/
structure Lens [MarkProper p.val l.ground.k g.n g.setup.Emb]
    {y : ℕ → g.setup.QuakeShape} (t : Terrain l y) (j : ℕ) (f : Face)
    (w : l.Weight) (price : (P.film.terminal (bareDepot K .direct) f f t W).C.Obj → ℂ) :
    Prop extends Cover r o t j f k w price where
  enlisted : (o.booth wide).Enlisted (k.emblem l)
  cinema : (shutter r o t j f wide).stand.Cinema .direct g.clock.totalDim

abbrev LensExists {y : ℕ → g.setup.QuakeShape} (t : Terrain l y) (j : ℕ) (f : Face)
    (w : l.Weight) (price : (P.film.terminal (bareDepot K .direct) f f t W).C.Obj → ℂ) :=
  ∃ _ : MarkProper p.val l.ground.k g.n g.setup.Emb, Lens r o k t j f w price

theorem lens
    (film : x.Producer H (k.emblem l))
    (rdy : r.Hired k) (v : o.Serves (k.emblem l))
    (w : l.Weight) (h : 1 ≤ W) {a : Spark g} (short : a.Short)
    {lag} (pos : 0 ≤ lag) :
    let t := g.plainLag l lag a.colors
    LensExists r o k t a.slot a.face w
      ((r.honor (g.grant l w) .direct o).fee a.face a.face t W) := by
  obtain ⟨_,mp,_,_,_,pc,_⟩ := compact_charge (l.roster Unit)
  have : MarkProper p.val l.ground.k g.n g.setup.Emb := mp
  have : ProperCancel (Space l.ground.k) := pc
  have : Rush.frame.CI := ⟨_, tendsto_nat_floor_atTop.comp pawn_top⟩
  have c := cover_lag rdy v w h short pos
  exact ⟨inferInstance, c, film.toMailbox.enlisted (o.booth_range _),
    (film.in_range (o.booth_range _)).cinema c.issued.admitted _⟩

variable {r o k} [MarkProper p.val l.ground.k g.n g.setup.Emb]
    {y : ℕ → g.setup.QuakeShape} {t : Terrain l y} {j : ℕ} {f : Face}
    {w : l.Weight} {price : (P.film.terminal (bareDepot K .direct) f f t W).C.Obj → ℂ}

/-- Activate the WT ingredients; in particular this
identifies the Fee with evaluation of the measured polynomial. -/
theorem Lens.show_value (a : Lens r o k t j f w price) :
    ∃ _ : ReelBase (l.roster Unit), Lab.BookLaw ∧ SealLaw ∧
    (l.roster Unit).Valid ∧ ChowPointAPI (l.roster Unit).k ∧
    ProperCancel (Space (l.roster Unit).k) ∧
    let degree := g.clock.totalDim / 2
    let dial := g.arcDial l f (t.sched.paint f)
    let recipes : WT.Prescription r.A f () := (WT.charged (l.roster Unit)).sign r.A dial () degree 0
    WT.Chamber r.A dial () degree 0 recipes ∧
      WT.Compact r.A dial () degree 0 ∧
      ∀ X,
        let showtime := (shutter r o t j f a.wide).matinee .direct X
        showtime.Valid ∧
        price X = MvPolynomial.eval 0
          (WT.feature (Canvas.smooth _) recipes showtime (tile w)) := by
  obtain ⟨_,_,reel,v,ch,pc,launch⟩ := compact_charge (l.roster Unit)
  have := Lab.BookLaw.proved
  have := sealLaw
  have := tillLaw
  have := Price.InitialAPI.proved
  have := Collapse.rateTheorem
  refine ⟨reel, inferInstance, inferInstance, v, ch, pc, ?_⟩
  have := a.ready.unary
  exact ⟨(launch.sound a.ready).room _ a.prom.valid _ _ _,
    launch.compact ⟨a.ready.body, r.k.epoch.armed⟩ a.ready.portrait a.prom.valid _ _ _,
    fun X => ⟨a.cinema.matinee_valid X, (a.reading X).trans
      (Concrete.show_value launch a.ready a.prom.valid a.cinema _ _ _ X _)⟩⟩

end Autograph

/-- Authentication of the fee in any Offering, for almost every Take. -/
def CapDate (d : HalfDay) : Prop :=
  ∀ o : Offering d, ∀ᶠ i in takes.f,
    Autograph.LensExists
      (o.p.sash o.r.d o.r.good)
      (o.p.slot o.r.d o.r.good)
      d.c
      (terrain (venue o.r) o.r.m.p i)
      o.r.m.p.slot
      o.r.m.p.face
      (o.b.weight (d.W.scope o.r.d o.r.good))
      (W := width o.r.c i)
      (fee o.r (o.e.estate d.W o.p) i)

theorem cap_date : ∀ᶠ d in HalfDay.season, CapDate d := by
  filter_upwards [HalfDay.tendsto_day.eventually Day.producer, HalfDay.hired, HalfDay.serves]
    with d prod hired serves o
  have tape := prod o.r.d.p (d.g.strong _ o.r.good) o.r.d.eval
    (d.W.scope _ _) (o.p.warranty o.r.d o.r.good)
  filter_upwards [Draw.wide rounds (fun _ => o.r.c)] with i wide
  exact Autograph.lens _ _ _ tape (hired o.p o.r.d _) (serves o.p _ _)
    (o.b.weight _) wide o.r.m.short
    (lag := turns d.g i.1 ∘ (loose d.g).pack)
    (fun _ => Int.natCast_nonneg _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
