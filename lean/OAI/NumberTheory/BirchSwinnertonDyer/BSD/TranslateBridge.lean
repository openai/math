module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Boarding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PhaseShift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Detection


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

set_option maxHeartbeats 30000
open Divide

namespace P2.Dab

variable {I T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable {X X' : Sh I T C} {Y Y' : Sh I T E}
variable {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}

/-- Factor push along a decomposition of the coefficient change. -/
def splitAfter (e : H = F ⋙ G) (p : Dab H X Y) : Dab G ((Sh.push F).obj X) Y := by
  subst H
  exact ⟨p.iso⟩

variable (e : H = F ⋙ G) (p : Dab H X Y) (q : Dab H X' Y') {d : T}

variable [Finite I] [LinearOrder I] [Abelian C] [Abelian D] [Abelian E]

lemma split_sat (f : Sat X X' d) :
    (p.splitAfter e).sat (q.splitAfter e) (f.push F) = p.sat q f := by
  subst H
  apply (sat_eq ..).mpr
  exact (sat_eq p q f _).mp rfl

lemma split_map (f : X ⟶ X') :
    (p.splitAfter e).map (q.splitAfter e) ((Sh.push F).map f) = p.map q f := by
  subst H
  apply (map_eq ..).mpr
  exact (map_eq p q f _).mp rfl

lemma sat_inverted {f : Sat X X' d} {a} {g : Sat X' X a} (h : f.InvertedBy g) :
    (p.sat q f).InvertedBy (q.sat p g) :=
  ⟨h.nonneg, by rw [← sat_comp,h.left,sat_relax,sat_id],
    by rw [← sat_comp,h.right,sat_relax,sat_id]⟩

end P2.Dab

namespace P6.Translate

variable {I T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Finite I] [LinearOrder I] [Abelian C] [Abelian D] [Abelian E]

/-- Coherent base change of decks. -/
structure Runway (F : C ⥤ D) (X : Deck T (Chart I ⥤ C)) (Y : Deck T (Chart I ⥤ D)) where
  dab ps : Dab F (X.slot ps) (Y.slot ps)
  drop {ps qs} (p : Press ps qs) : (dab ps).map (dab qs) (X.drop p) = Y.drop p

namespace Runway

variable {X X' : Deck T (Chart I ⥤ C)} {Y Y' : Deck T (Chart I ⥤ D)}
  {Z Z' : Deck T (Chart I ⥤ E)}
variable {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}

abbrev trans [PreservesFiniteLimits F] [PreservesFiniteColimits F] (p : Runway F X Y) (q : Runway G Y Z) :
    Runway (F ⋙ G) X Z where
  dab ps := (p.dab ps).trans (q.dab ps)
  drop _ := by rw [Dab.trans_map,p.drop,q.drop]

abbrev plain [PreservesFiniteLimits F] [PreservesFiniteColimits F] {x : Sh I T C}
    {y : Sh I T D} (p : Dab F x y) :
    Runway F (.plain x) (.plain y) where
  dab := p.slot
  drop h := p.map_res (h.restrict _)

abbrev exitDeck [PreservesFiniteColimits F] (p : Runway H X Z) (e : H = F ⋙ G) :
    Runway G (X.push F) Z where
  dab ps := (p.dab ps).splitAfter e
  drop _ := (Dab.split_map ..).trans (p.drop _)

variable (p : Runway F X Y) (q : Runway F X' Y') {ps qs : List (Cut T)} {a : T}

abbrev send : Sat (X.slot ps) (X'.slot ps) a → Sat (Y.slot ps) (Y'.slot ps) a :=
  (p.dab ps).sat (q.dab ps)

lemma dip_send (e : Press ps qs) (f : Sat (X.slot ps) (X'.slot ps) a) :
    dip e (p.send q f) = p.send q (dip e f) := by
  apply dip_eq_of
  have h := congrArg ((p.dab ps).sat (q.dab qs)) (dip_append f e)
  rwa [Dab.sat_append _ (q.dab ps),Dab.sat_prepend _ (p.dab qs),p.drop,q.drop] at h

lemma exit_send [PreservesFiniteColimits F] (s : Runway H X Z)
    (t : Runway H X' Z') (e : H = F ⋙ G) (f : Sat (X.slot ps) (X'.slot ps) a) :
    (s.exitDeck e).send (t.exitDeck e) (f.push F) = s.send t f :=
  Dab.split_sat e _ _ _

end Runway
end P6.Translate

namespace P4.WX
open P6.Translate

variable {C : Context} {W : WX C}
variable {w v : W.α → Wrd W.I} {ps : List (Cut W.T)} {d : W.T}
variable {D : Type*} [Category.{0} D] [Preadditive D]
variable {p : W.Paint D} {g : Glass C.R} {F : W.vpG g ⥤ D} [F.Additive]

lemma Paint.Via.sat_eval (h : p.Via g F) (f : ∀ i, WOp (w i) (v i)) :
    (h.da w ps).sat (h.da v ps) (W.evalG g ps d f) = p.push (W.station.eval ps d f) := by
  unfold evalG Tray.pushSat
  rw [Tray.castSat_dab]
  exact (Dab.canon_comp_slot_sat (W.XG_trans (.clear _) g w).symm (W.XG_trans ..).symm
    (h.pa w) (h.pa v) h.obs.symm _).symm

/-- Sky (exact Arch) slots to ink. -/
abbrev viewfinder (W : WX C) (w : W.α → Wrd W.I) :
    Runway (𝟭 _) (sky W w) (.plain (W.ink.pa w)) :=
  (Runway.plain (Dab.canon (W.ink_via.pa w))).exitDeck (Functor.comp_id _).symm

abbrev glow (s : Sat ((sky W w).slot ps) ((sky W v).slot ps) d) :
    Sat (W.ink.slot w ps) (W.ink.slot v ps) d :=
  (W.viewfinder w).send (W.viewfinder v) s

lemma glow_eval (f : ∀ i, WOp (w i) (v i)) :
    glow ((W.evalG (.rat _) ps d f).push W.changeArch) =
      W.ink.push (W.station.eval ps d f) :=
  (Dab.split_sat (Functor.comp_id _).symm ..).trans (W.ink_via.sat_eval f)

/-- Bring a time prescription from sky to ink, on a jointly marked slot. -/
lemma glow_steam (m : Lane W) (a : ℝ)
    (s : Time.Sunlit ((sky W w).slot ps)) (b : Time.Watches ((sky W w).slot ps) m.y m.x)
    (t : Time.Sunlit (W.ink.slot w ps)) (c : Time.Watches (W.ink.slot w ps) m.y m.x) :
    glow (Sat.ofNat (m.steam a _)) = Sat.ofNat (m.steam a (W.ink.slot w ps)) := by
  unfold glow Runway.send
  rw [Dab.sat_ofNat]
  apply congrArg Sat.ofNat
  apply (Dab.map_eq ..).mpr
  exact m.steam_nat a s b t c _

end P4.WX

namespace P6.Rail

open Translate

variable {I : Type} {u : I → ℝ}
variable {C : Context} {s : Finset ℝ}
variable (P : Rail u) (z : C.Zone s)

abbrev dissolve : ((z.wx u).arch.atPrec P.N).Cat ⥤ P.Cat C s :=
  (P.pm C s).static.functor

local instance : (P.dissolve z).Additive :=
  inferInstanceAs (P.pm C s).static.functor.Additive

@[instance_reducible] def melt (P : Rail u) (z : C.Zone s) :
    (z.wx u).arch.Cat ⥤ P.Cat C s :=
  P.soft C s

local instance : (melt P z).Additive :=
  inferInstanceAs (P.soft C s).Additive

lemma mist_dissolve : melt P z = (z.wx u).mist P.N ⋙ P.dissolve z := rfl

lemma change_dissolve : (𝟭 _) ⋙ Obj.change (melt P z) =
    (z.wx u).changeMist P.N ⋙ Obj.change (P.dissolve z) :=
  (Functor.id_comp _).trans ((Obj.change_congr (P.mist_dissolve z)).trans (Obj.change_comp ..))

/-- Sky (exact Arch) to PM slots. -/
abbrev gentle (P : Rail u) (z : C.Zone s) (w) :
    Runway ((𝟭 _) ⋙ Obj.change (melt P z)) (sky (z.wx u) w)
      (.plain ((P.paint z).pa w)) :=
  ((z.wx u).viewfinder w).trans
    (.plain (.canon (((z.ink u).further_extend (P.soft C s)).pa w)))

/-- Sea (hard precision) to PM slots. -/
abbrev runway (w) :
    Runway (Obj.change (P.dissolve z)) (sea (z.wx u) P.N w)
      (.plain ((P.paint z).pa w)) :=
  (gentle P z w).exitDeck (P.change_dissolve z)

variable {z} {w v : (z.wx u).α → Wrd (z.wx u).I}
variable {ps : List (Cut (z.wx u).T)} {d : (z.wx u).T}

abbrev land (f : Oar (W := z.wx u) P.N w v ps d) :
    Sat ((P.paint z).slot w ps) ((P.paint z).slot v ps) d :=
  (P.runway z w).send (P.runway z v) f

lemma land_dip {qs : List (Cut (z.wx u).T)} (e : Press ps qs) (f : Oar (W := z.wx u) P.N w v ps d) :
    P.land (dip e f) = (P.land f).descend (e.restrict _) (e.restrict _) :=
  (Runway.dip_send ..).symm

lemma land_comp (f : Oar (W := z.wx u) P.N w v ps d) {b t} (g : Oar (W := z.wx u) P.N v t ps b) :
    P.land (f.comp g) = (P.land f).comp (P.land g) :=
  Dab.sat_comp ..

lemma land_inverted {f : Oar (W := z.wx u) P.N w v ps d} {a} {g : Oar (W := z.wx u) P.N v w ps a} (i : f.InvertedBy g) :
    (P.land f).InvertedBy (P.land g) :=
  Dab.sat_inverted _ _ i

lemma land_fog (f : Sat ((sky (z.wx u) w).slot ps) ((sky (z.wx u) v).slot ps) d) :
    P.land (fog (W := z.wx u) P.N f) = P.softSat z (WX.glow f) := by
  refine ((gentle P z w).exit_send (gentle P z v) (P.change_dissolve z) f).trans ?_
  exact Dab.trans_sat ..

lemma land_run (f : ∀ i, WOp (w i) (v i)) :
    P.land (run (W := z.wx u) P.N ps d f) =
      (P.paint z).push ((z.wx u).station.eval ps d f) := by
  refine (P.land_fog _).trans ?_
  rw [WX.glow_eval]
  exact (P.soft_further z).push _

end P6.Rail

namespace P4.Divide.Coast

variable {C : Context}
open P6 Time

section Exact

variable {W : WX C}
variable (c : Coast W) (p : Edge W.b.u)

/-- Integral lever on the test edge. -/
abbrev lever : Sat (WX.Paint.origin W c.X [c.m.e p])
    (WX.Paint.origin W c.Y [c.m.e p]) c.m.beam.val :=
  W.station.eval [c.m.e p] c.m.beam.val (Meets.shipOp c p)

abbrev leverOn : Sat (WX.Paint.origin W c.X (c.atSea p))
    (WX.Paint.origin W c.Y (c.atSea p)) c.m.beam.val :=
  (c.lever p).descend (Press.head.restrict _)
    ((Press.head (ps := c.rim)).restrict _)

/-- Exponential part, in ink. -/
abbrev tailwind : W.ink.slot c.Y (c.atSea p) ⟶ W.ink.slot c.Y (c.atSea p) :=
  c.m.steam (-1) _

/-- Forward prescription on a beacon, in ink. -/
abbrev gust :=
  (W.ink.push (c.leverOn p)).comp (.ofNat (c.tailwind p))

variable {p}

lemma inkWeather (hp : Beacon c.q p) :
    Sunlit (W.ink.slot c.Y (c.atSea p)) ∧
    Watches (W.ink.slot c.Y (c.atSea p)) c.m.y c.m.x :=
  let s := Phase.ink_sunlit c.m.light _ (c.clear hp.short c.validY)
  ⟨s,s.watches (c.m.route hp.short) (QSlot.killed _ List.mem_cons_self)
    ⟨_,QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩

end Exact

variable {I : Type} {u : I → ℝ} {s : Finset ℝ} {z : C.Zone s}
variable (c : Coast (z.wx u)) (P : Rail u)
variable {p : Edge (z.wx u).b.u}

abbrev tilt (p : Edge (z.wx u).b.u) :=
  P.softSat z (c.gust p)

abbrev drift (w) := (P.paint z).slot w c.rim

/-- A two-way tariff-paid transfer, at soft precision. -/
structure Ferry (a : Cut (z.wx u).P) where
  there : Sat (c.drift P c.X) (c.drift P c.Y) (c.fee a).val
  back : Sat (c.drift P c.Y) (c.drift P c.X) 0
  inverted : there.InvertedBy back
  right {p : Edge (z.wx u).b.u} : Beacon c.q p →
    (back.descend (Press.more.restrict _) (Press.more.restrict _)).InvertedBy (c.tilt P p)

lemma land_wake (hp : Beacon c.q p) :
    P.land (c.wake P.N p) = P.softSat z (.ofNat (c.tailwind p)) :=
  (P.land_fog _).trans (congrArg (P.softSat z) (WX.glow_steam _ _
    ((c.clear hp.short c.validY).radiant c.m.light) (c.watches hp.short c.validY)
    (c.inkWeather hp).1 (c.inkWeather hp).2))

lemma land_lever :
    P.land (dip .head (c.ship P.N p)) =
      P.softSat z ((z.wx u).ink.push (c.leverOn p)) := by
  rw [P.land_dip]
  have H : P.land (c.ship P.N p) = (P.paint z).push (c.lever p) := P.land_run _
  rw [H]
  exact ((P.paint z).push_descend ..).symm.trans ((P.soft_further z).push _).symm

lemma land_signal (hp : Beacon c.q p) :
    P.land (c.signal P.N p) = c.tilt P p := by
  rw [signal,P.land_comp,c.land_lever P,c.land_wake P hp]
  exact (Dab.sat_comp ..).symm

variable {c}

def Gauge.ferry {a} (g : c.Gauge P.N a) : c.Ferry P a where
  there := P.land g.there
  back := P.land g.back
  inverted := P.land_inverted g.inverted
  right hp := by
    rw [← P.land_dip .more,← c.land_signal P hp]
    exact P.land_inverted (g.prescription hp)

end P4.Divide.Coast
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
