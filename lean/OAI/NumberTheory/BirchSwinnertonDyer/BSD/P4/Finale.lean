module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tax

/-! # Arithmetic output assembly -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

noncomputable section

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec.Loom
open Shore Rect
variable {R : P2.Realization} {X : ℤ → Shore R}
  {r : Radii} (L : Loom r X)

lemma see_same (a t p i) : L.see a a t p i = 0 := by
  rw [see, ← (waves ..).dia_zero (strips ..)]
  apply Slots.dia_congr
  intro n
  exact ((sheet (L.pilot n)).empty (I:=⟨a,a⟩) le_rfl).eq_of_tgt ..

end BSD.P4.Rec.Loom

namespace BSD.P4.Basin.Tab
open Rec Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore

variable {B : Basin} {Y : Primary} (t : B.Tab Y)

local notation "L" => (B.refrain Y)

def F (u p s i) : (waves (B.lane Y) u p).term i ⟶ (B.stand Y s).term i :=
  t.chord.line u p i ≫ (L).stack.slide r₀.ell s i +
    (L).see r₀.ell s u p i ≫ (L).add r₀.ell s i

lemma charge (u) {p} (hp : Profile.Tidy p) (s) : ChargedLo 0 (t.F u p s) :=
  ((t.chord.price (B.chorus Y) u hp).then0 ((L).charge_slide ..)).add
    (((L).charge_see (B.chorus Y).tempo.weather r₀.ell s u hp).then0 ((L).charge_add ..))

lemma low (u p i) : t.F u p r₀.ell i = t.chord.line u p i := by
  rw [F,Stack.slide_id,comp_id,Loom.see_same,zero_comp,add_zero]

end BSD.P4.Basin.Tab


namespace BSD.P4.Rec.Venue
open SharedCat Rect Shore Rope P3.Paired
attribute [local instance_reducible] IP.const PIP.const Pro.const

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

namespace PaneGlass.Tune
variable {E} {v : E.PaneGlass} {t : E.PanelTab} (h : v.Tune t)
include h

variable {s u b : ℝ} {p q : Profile} {i : ℤ}

omit h in
lemma split_map (x : Inland E.S p i) (a : r₀.a ≤ s)
    {g : (E.breakers u p).term i ⟶ (E.L.stack.slot s).term i}
    (w : E.crest u p i ≫ v.cast.map.f i ≫ E.emit s i = E.visor.map g) (b) :
    E.visor.map (g ≫ E.L.stack.slide s b i + E.L.see s b u p i ≫ E.L.add s b i) =
      E.crest u p i ≫ v.cast.map.f i ≫ E.emit b i := by
  rw [Functor.map_add,Functor.map_comp,Stack.map_slide,emit,v.cast.out _ a,comp_add,
    assoc,reassoc_of% w,E.crest_tail (by radii₀) x]

lemma match_F (x : Inland E.S p i) (u s) :
    E.visor.map (t.F u p s i) =
      E.crest u p i ≫ v.cast.map.f i ≫ E.emit s i := by
  exact split_map x (show r₀.a ≤ r₀.ell by radii₀) (h.low_crest u p i x) s

lemma one_vis (x : Inland E.S p 1) (u s) :
    E.visor.map (((E.breakers u p).sum 1).inr ≫ t.F u p s 1) =
      E.visor.map (E.B.peep E.Y u (p 1) s) := by
  change E.visor.map ((E.breakers u p).feed .new _ ≫ _) = _
  rw [Functor.map_comp,h.match_F x,E.feed_crest_assoc]
  change E.flood (E.X 1) u (p 1) ≫ (E.blue.x 1).inr ≫ _ = _
  rw [v.map_one]
  exact E.flood_one u s (x .new)

variable [E.visor.Faithful]

lemma high (x : Inland E.S p i) (a : r₀.a ≤ s) (l : s ≤ b) :
    t.F u p b i ≫ E.L.take s b i = E.L.see s b u p i := by
  have e := E.visor.map_injective ((h.match_F x u b).trans
    (split_map x a (h.match_F x u s).symm b).symm)
  have d : r₀.ν ≤ s := by radii₀
  rw [e,add_comp,assoc,Loom.slide_take _ d l,comp_zero,zero_add,
    assoc,Loom.add_take _ d l,comp_id]

lemma one (x : Inland E.S p 1) (u s) :
    ((E.breakers u p).sum 1).inr ≫ t.F u p s 1 =
      E.B.peep E.Y u (p 1) s :=
  E.visor.map_injective (h.one_vis x u s)

lemma accrue_vis (x : Inland E.S p i) (y : Inland E.S q i)
    (l : u ≤ b) (m : Profile.Below p q) (s) :
    accrue E.X l m i ≫ t.F b q s i = t.F u p s i := by
  apply E.visor.map_injective
  rw [E.visor.map_comp,h.match_F x,h.match_F y,E.accrue_crest_assoc l m x y]

lemma trunc (x : Inland E.S p i) (l : s ≤ b) :
    t.F u p b i ≫ E.L.stack.slide b s i = t.F u p s i := by
  apply E.visor.map_injective
  rw [E.visor.map_comp,h.match_F x,h.match_F x,Stack.map_slide,assoc,assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (E.repair.out_slide E.knife l i))

lemma chain (x : Inland E.S p i) (y : Inland E.S q (i+1))
    (a : Admits E.delta u p b q) (s) :
    a.dΓ i ≫ t.F b q s (i+1) = t.F u p s i ≫ E.fuel.d s i := by
  apply E.visor.map_injective
  rw [Functor.map_comp,Functor.map_comp,h.match_F y,h.match_F x,E.dΓ_crest_assoc a x y,
    E.match_d,assoc,assoc,emit,E.repair.out_cut, ← E.repair.cx_d, v.cast.map.comm_assoc]

end PaneGlass.Tune
end BSD.P4.Rec.Venue

namespace BSD.P4.Rec

/-- Remaining Spot data uniformly across venues. -/
structure Ensemble where
  tab (B : Basin) (Y) : B.Tab Y
  ok {C : Type 1} [Category.{1} C] [Abelian C]
    (E : Venue C) : ∃ v : E.PaneGlass, v.Tune (tab E.B E.Y)

namespace Ensemble
variable (g : Ensemble) (B : Basin) (Y : Primary)
local notation "tab" => g.tab B Y
variable {s u b : ℝ} {p q : Profile} {i : ℤ}

lemma one :
    ((waves (B.lane Y) u p).sum 1).inr ≫ (tab).F u p s 1 =
      B.peep Y u (p 1) s := by
  refine audition B Y (eventually_inland p 1) (fun _ _ _ E _ x => ?_)
  obtain ⟨_,h⟩ := g.ok E
  exact h.one x u s

lemma accrue_F (l : u ≤ b) (m : Profile.Below p q) :
    accrue (B.lane Y) l m i ≫ (tab).F b q s i = (tab).F u p s i := by
  refine audition B Y ((eventually_inland p i).and (eventually_inland q i))
    (fun _ _ _ E _ x => ?_)
  obtain ⟨_,h⟩ := g.ok E
  exact h.accrue_vis x.1 x.2 l m s

lemma trunc (l : s ≤ b) :
    (tab).F u p b i ≫ (B.refrain Y).stack.slide b s i = (tab).F u p s i := by
  refine audition B Y (eventually_inland p i) (fun _ _ _ E _ x => ?_)
  obtain ⟨_,h⟩ := g.ok E
  exact h.trunc x l

lemma chain (a : Admits (B.pair Y).blocks u p b q) :
    a.dΓ i ≫ (tab).F b q s (i+1) =
      (tab).F u p s i ≫ (B.reactor Y).d s i := by
  revert a
  refine audition B Y ((eventually_inland p i).and (eventually_inland q (i+1)))
    (fun _ _ _ E _ x a => ?_)
  obtain ⟨_,h⟩ := g.ok E
  exact h.chain x.1 x.2 a s

@[instance_reducible] def motif : Motif (B.refrain Y) (B.pair Y).blocks where
  diff := (B.pair Y).isDiff
  neg := B.neg_lane Y
  tempo := (B.chorus Y).tempo
  clear h l := (B.chorus Y).fee (by rw [max_eq_left (le_trans (by radii₀) h)]; radii₀)
  reactor := B.reactor Y
  d_cost := B.charge_d Y
  zeta_potent := B.potent_spark Y
  F := (tab).F
  charge_F := (tab).charge
  high u p _ _ a l i := by
    refine audition B Y (eventually_inland p i) (fun _ _ _ E _ x => ?_)
    obtain ⟨_,h⟩ := g.ok E
    exact h.high x a l
  chain a _ _ := g.chain B Y a
  trunc _ _ _ _ l _ := g.trunc B Y l
  accrue_F l m _ _ := g.accrue_F B Y l m

@[instance_reducible] def song : B.Song Y where
  motif := g.motif B Y
  fullChord := (tab).chord
  low := (tab).low
  one _ _ _ := g.one B Y
  zeta _ := rfl

end Ensemble
end BSD.P4.Rec

namespace BSD.P4.Rec.Scroll
variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] {R : Stack C} {r : Reactor R}

@[instance_reducible]
def twist (w : Scroll (r.image G)) (e : F ≅ G) : Scroll (r.image F) where
  z := w.z
  inc s i := e.hom.app _ ≫ w.inc s i
  inc_slide h i := by
    rw [← Stack.map_slide,e.hom.naturality_assoc,Stack.map_slide,w.inc_slide h]
  inc_d l h i := by
    rw [← Reactor.map_jump,e.hom.naturality_assoc,Reactor.map_jump,assoc,w.inc_d l h]
  ext k := w.ext fun s => (cancel_epi (e.hom.app _)).mp (by rw [← assoc,k,assoc])
  cocone {i} _ f h := by
    obtain ⟨g,u⟩ := w.cocone (i:=i) (fun s => e.inv.app _ ≫ f s)
      (fun s t l => by
        rw [← Stack.map_slide,e.inv.naturality_assoc,Stack.map_slide,h _ _ l])
    exact ⟨g,fun s => by rw [assoc,u]; exact Iso.hom_inv_id_assoc (e.app _) _⟩

end BSD.P4.Rec.Scroll


namespace BSD.P4.Rec.Venue
open SharedCat Rect Shore Rope P3.Paired
attribute [local instance_reducible] IP.const PIP.const Pro.const

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

lemma drained (i) : Exhaust (E.D.s i).Below :=
  Scan.duo_exhaust (E.blue.x i) (E.gears.a i) (E.silver.x i)
    ((E.L.deckPanel E.weak (i-1)).trim_exhaust 0) ((E.L.deckPanel E.weak i).trim_exhaust 0)

@[instance_reducible] def slate : Scroll ((E.B.reactor E.Y).image E.visor) :=
  E.repair.scroll E.knife _ E.drained E.match_d

abbrev wax : Scroll ((E.B.reactor E.Y).image E.ice) := E.slate.twist E.rotate

namespace PaneGlass.Tune
variable {E} {v : E.PaneGlass} {t : E.PanelTab} (h : v.Tune t)
include h

lemma stage {s} (l : r₀.a ≤ s) {p : Profile} (x : p.On E.S) (i) :
    slotPush E.weak E.x s x i ≫ v.cast.map.f i =
      E.ice.map (t.F s p s i) ≫ E.wax.inc s i := by
  rw [E.push_crest]
  change _ = _ ≫ E.rotate.hom.app _ ≫ E.repair.into E.knife s i
  rw [assoc,E.rotate.hom.naturality_assoc,h.match_F (fun b => x _),assoc,assoc]
  exact congrArg (_ ≫ ·) (v.cast.at_stage E.knife l _ (E.crest_below s x i)).symm

end PaneGlass.Tune

end BSD.P4.Rec.Venue

end
end

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Rec

@[expose] public noncomputable def concert : Ensemble where
  tab B Y := ⟨B.passageBeat Y,B.passage_cost Y⟩
  ok E := ⟨_,E.tuned _ E.passage⟩

private noncomputable opaque score (B : Basin) (Y : Primary) :
    {s : B.Song Y // s = concert.song B Y} :=
  ⟨_, rfl⟩

public noncomputable def aria (B : Basin) (Y : Primary) : B.Song Y :=
  (score B Y).val

public theorem aria_eq (B : Basin) (Y : Primary) : aria B Y = concert.song B Y :=
  (score B Y).property

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
