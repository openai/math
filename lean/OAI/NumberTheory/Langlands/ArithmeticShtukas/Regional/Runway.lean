module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.StereoBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Elevator
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Amber
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Repeat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Motion
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.SocketWalk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Landfall.Landing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.RepeatSpeed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Rise

/-!
# Two motion drills: elevator and beacon

In either case compare the bookings—their meetings are literal successors
and the agendas satisfy a pact or encore. Thus resonances cross the motion
at high width. Then extract the draw crossing at low width.

The final tactic steps may introduce extra arguments (to the pointwise
widening laws). This and the private helpers keep expensive Era frame
identifications out of some elaboration problems.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

section

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [VelocityKit.{0}] [Reamp.{0}]
  {W : Agora g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {X : WireSys W.bg.N} {P : Seat W.toPalace X U}
variable {z : Booking W.toPallas (fun _ => X) U V}
variable {s : Sign} {fc : Col → g.clock.Color} {j : ℚ}

open Choreo Cuisine Tide Stereo

lemma ascend [Solver]
    (e : Elevator W.shop)
    {l h : ℝ} {α : P.Dancer}
    {s' : Sign} {m}
    {β : Choreo.Score (peer (P.career s.pair.face) s'.pair m)}
    {μ ν : PIT.Qty → ℝ}
    (left : P.Voucher z.toMood s fc j l h α)
    (rise : Rise U s.pair.face P.m s'.pair.face m)
    (aligned : s.Aligned s')
    {N}
    (right : Claim (peer (P.career s.pair.face) s'.pair m) P.buttons
      (fun _ => g.clock.totalDim) (s'.band j l) (s'.band j h) μ ν N β)
    {r}
    (encore : Encore s.pair.face U z.run r)
    (same : (z.meeting s fc j).next r = N) :
    RiseCross P.years s.pair.face P.m m (s.band j l).Wide α β := by
  apply left.toDraw.enlarge right.toDraw rise
    (aligned.wide rise.face rise.slots _ _) (aligned.wide rise.face rise.slots _ _)
  subst N
  exact e.remote (K := P.career s.pair.face) rise left.resonates
    (right.resonates.mono (aligned.wide rise.face rise.slots _ _)) encore

end

section

open LatticeModifications Supply Anchor Emission Stereo Cuisine Tide

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  [Serre.Available.{0}] [GenericKit.{0}] [VelocityKit.{0}]
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}

lemma call (movie : Beacon s)
    {K : Career s U W} {M : Meeting S W}
    {wide μ} {b : U.Branch V} {L : Career s V Y}
    {P : Projector K.lot L.lot b} {k}
    {r : Mission.Run Y M.o M.l (fun _ => M.a)}
    {ν x y} (step : Stereo.Step K L P k)
    (left : K.Resonates M wide μ x)
    (right : L.Resonates (M.next r) wide ν y)
    (pact : Pact K.f b k M.run r) :
    Sails step.plugged wide x y := by
  intro u t v w v' z
  rw [← left.invoice_eq _ w v]
  exact (movie.remote step left.toBroker right pact).1 u t v w v' z

end

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig
open Latitude Clearance
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  (W : Hanger g)

open Choreo Cuisine Tide Stereo

section

variable (L : Daylight g.setup)

omit [VelocityKit] [Reamp] in
private lemma next {I : Type} {X : I → WireSys W.bg.N}
    {M : Meeting g.setup X} {r}
    {x y w} (hx : M.b.x = x) (hy : M.b.z = y) (hw : M.b.w = w) :
    M.next r = (⟨M.o, M.l, M.a, r, ⟨x, y, M.b.root, w, M.b.j⟩⟩ : Meeting g.setup X) := by
  cases hx; cases hy; cases hw; rfl

variable [Solver] {W} (e : Elevator W.shop)

include e

public theorem rrise : ArcR W L := by
  intro I U c x d m s j fc p hq t c' x' d' m' s' fc' t'
    l h α y p₁ p₂ grow aligned rise v v'
  have en := p.encore W.toPallas hq t t' grow
  intro _ _ _ _ _ w swell
  exact ascend e v rise aligned v' (en.mono p₁.hot.subset)
    (next W aligned.x aligned.y (p₁.speed p₂ grow aligned)) w swell

public theorem grise : ArcG W L := by
  intro I J U V S r x d m s j fc a hq b k t x' d' m' s' fc' t'
    l h α y p₁ p₂ grow aligned rise v v'
  have en := a.encore W.toPallas S r (W.τ r) hq b k t t' grow
  intro _ _ _ _ _ w swell
  exact ascend e v rise aligned v' (en.mono p₁.hot.subset)
    (next W aligned.x aligned.y (p₁.speed p₂ grow aligned)) w swell

end

public theorem flight [RankQuotients.{0}] [Solver] (movie : Beacon W.shop) :
    Fly W := by
  intro I J U V S r x d m s j fc a hq b k t wind y d' m' c t'
    l h α β land done air left right plug
  have pact := land.pact W.toPallas S (W.τ r) hq t t' s.pair.face
  intro _ _ _ _ _ _ _ strip wide swell
  exact left.toDraw.lens right.toDraw air
    (call movie (done_step done air) left.resonates right.resonates pact) strip wide swell

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
