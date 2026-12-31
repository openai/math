module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalKRawE
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Music
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Panel
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK

/-!
# Running the match

Assemble the exterior cell and interior cells with the controller exchange.
We run the abstract engine:

* one nonlinear path through the exterior and all interiors;
* a linear response at any limited path parameter and accepted targets;
* each response matched exactly across the edges, as is the path.

The nonlinear path is a single choice that works for *all* such
linearizations.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.GlobalK

open Filter
open scoped Topology ContDiff

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast
open SmoothBranching.Ultra Exterior Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Polar.Shop

variable [Base] [Layout] [Plan] [Keys]

/-- The interior solutions in raw form. -/
class RawI where
  path (e : Cal.Env) (i : Fin (Base.count e)) : Hy (Cue e → Polar.Shop.State)
  response {e : Cal.Env} (r : Request e) (i : Fin (Base.count e)) (j : Bool) : Hy Polar.Shop.State

def focus (e : Cal.Env) (i : Fin (Base.count e)) : Polar.Shop.Spot :=
  ⟨key e,i⟩

namespace RawI

variable [Kit] [RawE] [RawI] {e : Cal.Env}

structure Good [Album.Base] (e : Cal.Env) (i : Fin (Base.count e)) : Prop where
  origin : Ev (path e i 0 = 0)
  result (p : Hy (Cue e)) (hp : Limited p) :
    (focus e i).Result (Base.level e i p.1) p (path e i)
  meet (p : Hy (Cue e)) (hp : Limited p) :
    Ev ((key e).Face i (key e).low ((focus e i).project (path e i p)) (RawE.view p i))
  reply (r : Request e) (hr : r.Accepted) (hl : r.kind ≠ .nonlinear) (j : Bool) :
    (focus e i).Reply (r.cast.role i j) (path e i r.point) (response r i j) ∧
    Ev ((key e).Face i (key e).low ((focus e i).project (response r i j)) (RawE.dview r i j))

class API [Album.Base] [Requested] : Prop where
  good {e : Cal.Env} (he : Requested.valid e) (i : Fin (Base.count e)) : Good e i

end RawI

namespace Lab

variable [Kit] [Staff] [Album.Base] [Bouquet]
variable {e : Cal.Env}

def gain (e : Cal.Env) (i : Fin (Base.count e)) : Cue e →L[ℝ] ℝ :=
  (Base.level e i).comp (ContinuousLinearMap.fst ..)

def team (e : Cal.Env) : Company (key e) (Cue e) (Kit.R e) Polar.Shop.State (Request e) where
  ext := Kit.cell e
  inn i := (focus e i).cell (Bouquet.amp e i) (gain e i)
  nl := Request.nl
  nonlinear := Request.nlRole
  seed := Bouquet.seed e

def play (e : Cal.Env) : Hy (Cue e → (team e).Raw) :=
  @Classical.epsilon (Hy (Cue e → (team e).Raw)) _ ((team e).sheet.Captured (key e))

def respond (r : Request e) : Hy (team e).Pair :=
  @Classical.epsilon (Hy (team e).Pair) _ (((team e).thread r r.cast).AllRates (play e r.point))

@[instance_reducible]
def makeE : RawE where
  path e := fun p => (play e p).1
  response r := fun j => (respond r j).1

@[instance_reducible]
def makeI : RawI where
  path e i := fun p => (play e p).2 i
  response r i j := (respond r j).2 i

attribute [local instance] makeE makeI

omit [Kit] [Staff] [Bouquet] in
private lemma solo {r : Request e} (hr : r.Accepted) (hl : r.kind ≠ .nonlinear) (i) (j) :
    (focus e i).Solo (gain e i) r.point (r.cast.role i j) where
  limited := hr.limited
  kind := hl
  gain := .of_forall rfl
  smooth := hr.ok.force.profile.mono fun h => (h (probe j)).cd
  bound x hx := hr.ok.force.jet (probe j) x (.const _) hx

variable [Requested] [Plan.API] [TableAPI] [Wick] [BouquetAPI]

variable [Builder] [Tracks] [Pole.Lamp] [DeskAPI]

private lemma interior (he : Requested.valid e) (i) :
    (focus e i).Promise width width (Bouquet.dev e i) (Bouquet.amp e i)
      (gain e i) (fun p => (Request.nlRole p).role i) ((team e).inn i) :=
  Builder.promise
    ⟨core he,narrow_sub,narrow_sub,(BouquetAPI.good he i).local_seed,
      DeskAPI.pocket he (Bouquet.settings he) i⟩
    ⟨fun _ => rfl,fun _ => .of_forall rfl⟩

variable [Kit.API]

private lemma builds (he : Requested.valid e) : (team e).Builds where
  core := core he
  kind _ _ := rfl
  outer := Kit.API.builds he
  inner i := (interior he i).builds

private lemma played (he : Requested.valid e) :
    (team e).sheet.Captured (key e) (play e) :=
  Classical.epsilon_spec ((team e).build (builds he))

private lemma responds (he : Requested.valid e) {r : Request e}
    (hr : r.Accepted) (hl : r.kind ≠ .nonlinear) :
    (team e).Responds r r.cast
      (fun q => (key e).receipt q.1 width width (Bouquet.dev e q.1) (r.gain q.1))
      (Bouquet.exchange r) r.point where
  limited := hr.limited
  kind := hl
  med _ := (key e).mediates width width (Bouquet.dev e) r.gain
  outer := Kit.API.responds he hr hl
  inner q := (interior he q.1).responds (solo hr hl q.1 q.2)

private lemma responded (he : Requested.valid e) {r : Request e}
    (hr : r.Accepted) (hl : r.kind ≠ .nonlinear) :
    ((team e).thread r r.cast).AllRates (play e r.point) (respond r) :=
  Classical.epsilon_spec ((team e).respond (builds he) (responds he hr hl) (played he))

theorem makeEAPI : RawE.API where
  captured {e} he := (team e).captured_out (played he)
  rates {e} he {_} hr hl := (team e).rates_out (responded he hr hl)

theorem makeIAPI : RawI.API where
  good {e} he i :=
    let cap := (team e).captured_in i (played he)
    { origin := cap.origin
      result p hp := (interior he i).result (p := p) cap hp
      meet _ hp := (team e).captured_met (played he) hp i
      reply _ hr hl j :=
        let rates := responded he hr hl
        ⟨(interior he i).reply cap (solo hr hl i j) ((team e).rates_in (i,j) rates),
          (team e).rates_met rates j i⟩ }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.GlobalK.Lab.makeE Stabilization.Branching.Stab.Laser.GlobalK.Lab.makeI
  Stabilization.Branching.Stab.Laser.GlobalK.Lab.makeEAPI Stabilization.Branching.Stab.Laser.GlobalK.Lab.makeIAPI

end Lab

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK
