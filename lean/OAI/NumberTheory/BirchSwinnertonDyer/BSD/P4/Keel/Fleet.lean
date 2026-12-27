module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel.Dock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb.PortExact


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel
open _root_.CategoryTheory CategoryTheory Limits Opposite Reverb Common P3.Raw Strict SharedCat

variable {C : Context} {S : Finset Nat.Primes} {V : Voyage C}

def display (S : Finset Nat.Primes) {U : Type*} [Category* U]
    {G : U ⥤ CochainComplex (Curr C) ℤ}
    {L : Place ℚ → U ⥤ CochainComplex (Curr C) ℤ}
    (j : ∀ v, G ⟶ L v) : U ⥤ Plumb S (Curr C) where
  obj x :=
    { G := G.obj x
      B := (L (SPlace.arch S)).obj x
      L q := (L (SPlace.rat q q.prop)).obj x
      arch := (j _).app x
      fin _ := (j _).app x }
  map f :=
    { G := G.map f
      B := (L _).map f
      L _ := (L _).map f
      arch := (j _).naturality f
      fin _ := (j _).naturality f }
  map_id _ := Plumb.hom_ext (G.map_id _) ((L _).map_id _) (fun _ => (L _).map_id _)
  map_comp _ _ := Plumb.hom_ext (G.map_comp ..) ((L _).map_comp ..)
    (fun _ => (L _).map_comp ..)

namespace Voyage.Room

variable (r : V.Room (.glob S))

abbrev dock : Dock V (ContinuousMonoidHom.id (GalS ℚ S)) :=
  ⟨_, r, ratGlob S, rfl⟩

local notation "gd" => Atlas.globDial ℚ S
local notation "ld" => Atlas.locDial (rational S)
local notation "archV" => Subtype.val (SPlace.arch S)
local notation "finV" => (fun q : S => Subtype.val (SPlace.rat q (Subtype.property q)))

/-- Localization with matched dials. -/
abbrev loc (v : Place ℚ) :
    r.dock.course (Atlas.globDial ℚ S) ⟶
      (V.localDock v).course ((rational S).locDial v) where
  app M := (r.dock.rig gd M).hawser ((V.localDock v).rig (ld v) M) ((rational S).locRoute M v)
  naturality M N f := (r.dock.rig gd M).hawser_square (r.dock.rig gd N)
    ((V.localDock v).rig (ld v) M) ((V.localDock v).rig (ld v) N)
    (gRoute f) ((rational S).locRoute N v) ((rational S).locRoute M v) (lRoute f v) rfl

lemma loc_square (v : Place ℚ) (M : FRep (GalS ℚ S)) :
    (r.dock.axis gd M).Square ((V.localDock v).axis (ld v) M)
      (coilMap V.D V.e ((rational S).locRoute M v)) ((r.loc v).app M) :=
  (r.dock.rig gd M).square ((V.localDock v).rig (ld v) M) ((rational S).locRoute M v)

/-- Raw recurrence localization diagram. -/
abbrev fleet := display S r.loc

abbrev axes (M : FRep (GalS ℚ S)) :
    Axes Pro.const (score V.D V.e M) (r.fleet.obj M) where
  G := r.dock.axis gd M
  B := (V.localDock _).axis (ld archV) M
  L q := (V.localDock _).axis (ld (finV q)) M
  arch := r.loc_square archV M
  fin q := r.loc_square (finV q) M

lemma square {M N : FRep (GalS ℚ S)} (f : M ⟶ N) :
    (r.axes M).Square (r.axes N) (scoreMap V.D V.e f) (r.fleet.map f) where
  G := r.dock.square gd f
  B := (V.localDock _).square (ld archV) f
  L q := (V.localDock _).square (ld (finV q)) f

lemma ses_fleet {L M N : FRep (GalS ℚ S)} {f : L ⟶ M} {g : M ⟶ N}
    (h : FRep.SES f g) (x : Plumb.Port S) :
    IsSES ((r.fleet ⋙ Plumb.port _ x).map f) ((r.fleet ⋙ Plumb.port _ x).map g) :=
  Plumb.ses_port (r.fleet.map f) (r.fleet.map g)
    (r.dock.ses_course gd h) ((V.localDock _).ses_course (ld archV) h)
    (fun q => (V.localDock _).ses_course (ld (finV q)) h) x

variable (p : Nat.Primes)

/-- Integral recurrence localization diagram. -/
abbrev fleetLimit :=
  display S (fun v => (extend p).map (r.loc v))

variable {p}

lemma ses_fleetLimit {L M N : LRep p (GalS ℚ S)} {f : L ⟶ M} {g : M ⟶ N}
    (h : CRep.StrictSES f.hom g.hom) (x : Plumb.Port S) :
    IsSES ((r.fleetLimit p ⋙ Plumb.port _ x).map f)
      ((r.fleetLimit p ⋙ Plumb.port _ x).map g) :=
  Plumb.ses_port ((r.fleetLimit p).map f) ((r.fleetLimit p).map g)
    (r.dock.ses_cruise gd h) ((V.localDock _).ses_cruise (ld archV) h)
    (fun q => (V.localDock _).ses_cruise (ld (finV q)) h) x

def track (M : LRep p (GalS ℚ S)) : Track (signal V.D V.e S) p where
  M := M.obj
  Y := (levels p r.fleet).obj M
  t :=
    { pt := (r.fleetLimit p).obj M
      π :=
        { app n :=
            { G := leg p (r.dock.course gd) M n.unop
              B := leg p ((V.localDock _).course (ld archV)) M n.unop
              L q := leg p ((V.localDock _).course (ld (finV q))) M n.unop
              arch := (leg_square p (r.loc archV) M n.unop).symm
              fin q := (leg_square p (r.loc (finV q)) M n.unop).symm }
          naturality _ _ f := Plumb.hom_ext ((r.dock.cone gd M).π.naturality f)
            (((V.localDock _).cone (ld archV) M).π.naturality f)
            (fun q => ((V.localDock _).cone (ld (finV q)) M).π.naturality f) } }
  conv :=
    { G := r.dock.converges gd M
      B := (V.localDock _).converges (ld archV) M
      L q := (V.localDock _).converges (ld (finV q)) M }
  axes n := r.axes (reduced M.obj n)
  squares f := r.square (descend M.obj f)

lemma track_natural {M N : LRep p (GalS ℚ S)} (f : M ⟶ N) (n : ℕ) :
    (r.fleetLimit p).map f ≫ (r.track N).t.π.app (op n) =
      (r.track M).t.π.app (op n) ≫ r.fleet.map (reducedMap f.hom n) :=
  Plumb.hom_ext (naturality_leg p (r.dock.course gd) f n)
    (naturality_leg p ((V.localDock _).course (ld archV)) f n)
    (fun q => naturality_leg p ((V.localDock _).course (ld (finV q))) f n)

variable {u : Spread p V.D.W}

/-- Integral evaluation on raw recurrence, for given pact. The source
uses homogeneous cochains, amplified. -/
def evaluate (P : Pact (signal V.D V.e S) u) :
    LRep.forget p (GalS ℚ S) ⋙ Plumb.ambient _ _ (Ref.canon ℚ) ⋙ Plumb.map u.U ⟶
      r.fleetLimit p where
  app M := P.ev (r.track M)
  naturality M N f := by
    change (Plumb.map u.U).map ((Plumb.ambient S _ (Ref.canon ℚ)).map
      (show (r.track M).M ⟶ (r.track N).M from f.hom)) ≫ P.ev (r.track N) =
      P.ev (r.track M) ≫ (show (r.track M).t.pt ⟶ (r.track N).t.pt from (r.fleetLimit p).map f)
    exact P.natural (T := r.track M) (T' := r.track N) f.hom ((r.fleetLimit p).map f)
      (fun n => r.fleet.map (reducedMap f.hom n)) (r.track_natural f)
      (fun n => r.square (reducedMap f.hom n))

lemma levels_evaluate (P : Pact (signal V.D V.e S) u) (M : LRep p (GalS ℚ S)) :
    Levels ((r.evaluate P).app M) p :=
  P.levels (r.track M)

end Voyage.Room
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel
