module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Driven

/-! # The echo leg -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec
open P3.Paired
variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]

variable {Z : ℤ → C} (d : Blocks Z) (k : ℕ) (b : Rest) (i : ℤ)

def tumble : Z (b.idx i) ⟶ Z i :=
  tipped d i b ≫ geo (d.p i) k

def whirl : Z (b.idx i) ⟶ Z (i-1) :=
  match b with
  | .echo => geo (d.p _) k
  | .new => 0

variable (F : C ⥤ D) [F.Additive]

lemma map_tumble :
    F.map (tumble d k b i) = tumble (d.map F) k b i := by
  rw [tumble,tumble,F.map_comp,map_geo]
  cases b
  · erw [tipped,F.map_comp,eqToHom_map]
    rfl
  rfl

lemma map_whirl :
    F.map (whirl d k b i) = whirl (d.map F) k b i := by
  cases b
  · exact map_geo ..
  · exact F.map_zero _ _

end BSD.P4.Rec
namespace BSD.P4.Rec
open P3.Paired
variable {C : Type*} [Category C] [Preadditive C]
namespace Deck.Optic.Repair.Casting

variable {X : Pair C ℤ} {x : Sums X.R} {r : Radii} {K Cp L : CochainComplex C ℤ}
  {A : Deck r (X.complex' x) K} {P : A.Optic Cp}
  {R : Stack C} {S : P.Repair L R.head}
  {k} (U : S.Casting k) (T : A.Knife R)

abbrev raylet (n) := U.read n ≫ S.out T r.ell n

lemma low_old' (n i : ℤ) (e : n+1=i) :
    eqToHom (congrArg X.R (show n=i-1 by omega)) ≫ (x i).inl ≫ U.low T i =
      eqToHom (congrArg X.R (show n=i-1 by omega)) ≫ (x i).inl ≫ U.slow.f i ≫ S.out T r.ell i +
      X.blocks.a n ≫ eqToHom (congrArg X.R e) ≫ geo (X.blocks.p i) k ≫ U.raylet T i +
      geo (X.blocks.p n) k ≫ U.raylet T n ≫ S.cut T r.ell n ≫
        eqToHom (congrArg (R.slot r.ell).term e) := by
  subst i
  simpa only [eqToHom_refl,id_comp,comp_id,echo,assoc] using U.low_old T n

lemma low_feed (b : Rest) (i) :
    (slots x).feed b i ≫ U.low T i =
      (slots x).feed b i ≫ U.slow.f i ≫ S.out T r.ell i +
      tumble X.blocks k b i ≫ U.raylet T i +
      whirl X.blocks k b i ≫ U.raylet T (i-1) ≫ S.cut T r.ell (i-1) ≫
        eqToHom (congrArg (R.slot r.ell).term (sub_add_cancel i 1)) := by
  cases b
  · simpa only [tumble,tipped,whirl,Slots.feed,assoc,eqToHom_refl,id_comp] using!
      U.low_old' T (i-1) i (sub_add_cancel i 1)
  · rw [whirl,zero_comp,add_zero,tumble,assoc]
    exact U.low_new T i

end Deck.Optic.Repair.Casting
end BSD.P4.Rec

namespace BSD.P4.Basin
open Rec Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Shore

variable (B : Basin) (Y : Primary)

abbrev Pluck (j) :=
  ∀ i, (sheet (B.destPilot Y j i)).K sounder ⟶ (B.stand Y r₀.ell).term i

def recoil {R : P2.Realization} {X Z : ℤ → Fog R}
    (f : ∀ n, X n ⟶ Z n) (d : ∀ n, Z n ⟶ Z (n+1)) (i : ℤ) : X (i-1) ⟶ Z i :=
  f (i-1) ≫ d (i-1) ≫ eqToHom (congrArg Z (sub_add_cancel i 1))

lemma recoil_charge {R : P2.Realization} {X Z : ℤ → Fog R}
    (f : ∀ n, X n ⟶ Z n) (d : ∀ n, Z n ⟶ Z (n+1))
    (p : ChargedLo 0 f) (q : ChargedLo 0 d) : ChargedLo 0 (recoil f d) :=
  let h := q.minus 1
  (p.minus 1).then0 (h.then0 (.cast h.target _))

abbrev thenPluck :=
  recoil (Z := (B.stand Y r₀.ell).term) (B.now Y) ((B.fuel Y).d r₀.ell)

lemma charge_then : ChargedLo 0 (B.thenPluck Y) :=
  recoil_charge _ _ (B.charge_now Y) (B.charge_d Y r₀.ell)

structure Tab where
  spot : B.Pluck Y .spot
  cost : ChargedLo 0 spot

variable {B Y}

@[instance_reducible] def Tab.chord (t : B.Tab Y) :
    B.Chord Y (B.stand Y r₀.ell).term where
  post j := match j with
  | .spot => t.spot
  | .fresh => B.now Y
  | .echo => B.thenPluck Y
  cost j := by
    cases j
    · exact t.cost
    · exact B.charge_now Y
    · exact B.charge_then Y

variable (B Y)

lemma aim_fresh (b i) :
    B.aim Y .fresh b i = tumble (B.pair Y).blocks ((tier Y)+1) b i := rfl

lemma aim_echo (b i) :
    B.aim Y .echo b i = whirl (B.pair Y).blocks ((tier Y)+1) b i := by cases b <;> rfl
end BSD.P4.Basin

namespace BSD.P4.Rec.Venue
open SharedCat Rect Shore Rope P3.Paired
attribute [local instance_reducible] IP.const PIP.const Pro.const

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

abbrev dst (j i) := E.B.dest E.Y j i
abbrev rider (j i) := E.B.destPilot E.Y j i
def aim (j b i) : E.x.R (Rest.idx b i) ⟶ (E.dst j i).restrict E.S :=
  (E.B.aim_in E.p.guard E.y.good j b i).restrict

/-- Meromorphic route used by the low-frequency chord. -/
def swash (j b i) : E.drum.lane (Rest.idx b i) ⟶ E.tide (E.dst j i) :=
  E.spring.map (E.aim j b i)

lemma swash_eq (j b i)
    (f : E.x.R (Rest.idx b i) ⟶ (E.dst j i).restrict E.S)
    (h : f.under = E.B.aim E.Y j b i) :
    E.swash j b i = E.spring.map f :=
  congrArg E.spring.map (Restrict.ext (f := E.aim j b i) (g:=f) h.symm)

lemma swash_fresh (b i) :
    E.swash .fresh b i = tumble E.blue.X.blocks ((tier E.Y)+1) b i :=
  (E.swash_eq .fresh b i (tumble E.x.blocks ((tier E.Y)+1) b i)
    ((map_tumble E.x.blocks ((tier E.Y)+1) b i (Restrict.forget ..)).trans
    (E.B.aim_fresh E.Y b i).symm)).trans (map_tumble E.x.blocks ((tier E.Y)+1) b i E.spring)

lemma swash_echo (b i) :
    E.swash .echo b i = whirl E.blue.X.blocks ((tier E.Y)+1) b i :=
  (E.swash_eq .echo b i (whirl E.x.blocks ((tier E.Y)+1) b i)
    ((map_whirl E.x.blocks ((tier E.Y)+1) b i (Restrict.forget ..)).trans
    (E.B.aim_echo E.Y b i).symm)).trans (map_whirl E.x.blocks ((tier E.Y)+1) b i E.spring)

abbrev PanelTab := E.B.Tab E.Y

def pluck (t : E.PanelTab) (j i) :
    E.tide (E.dst j i) ⟶ (E.rig.slot r₀.ell).term i :=
  E.sip (E.rider j i) sounder ≫ E.visor.map (t.chord.post j i)

lemma pluck_fresh (t i) : E.pluck t .fresh i = E.sprig r₀.ell i :=
  (E.sprig_now i).symm

lemma pluck_echo (t i) :
    E.pluck t .echo i =
      E.sprig r₀.ell (i-1) ≫ E.repair.cut E.knife r₀.ell (i-1) ≫
        eqToHom (congrArg (E.rig.slot r₀.ell).term (sub_add_cancel i 1)) := by
  change E.portSip (i-1) sounder ≫ E.visor.map (E.B.thenPluck E.Y i) = _
  rw [Basin.thenPluck,Basin.recoil,E.visor.map_comp,E.visor.map_comp,E.sprig_now,assoc]
  rw [← E.match_d,eqToHom_map]

lemma pluck_flood (t j b i s) {a} (x : Support E.S a) :
    E.flood (E.X (Rest.idx b i)) s a ≫ E.swash j b i ≫ E.pluck t j i =
      E.visor.map (shot (E.B.aim E.Y j b i) (E.rider j i) sounder s a ≫ t.chord.post j i) := by
  rw [pluck,E.visor.map_comp]
  exact E.flood_shot_assoc x (E.B.aim_in E.p.guard E.y.good j b i) _ _ _

/-- Remaining Spot witness. -/
structure PaneGlass where
  layer (i) : Rope.Stencil E.blue.sys (tier E.Y) i (E.repair.cx.X i)
  loc i : (E.merIn ≫ E.repair.patch).f i = (layer i).face E.blue.F

variable {E}
namespace PaneGlass
variable (v : E.PaneGlass)

@[instance_reducible] def mirror : E.repair.Mirror E.merIn (tier E.Y) where
  u := v.layer
  loc := v.loc
  w := E.voltage
  first := E.at_first
  reads := E.oar.reads
  empty := E.drum_empty

abbrev cast := v.mirror.cast

lemma raylet (i) : v.cast.raylet E.knife i = E.sprig r₀.ell i := assoc ..

structure Tune (t : E.PanelTab) : Prop where
  slow (b i) :
    E.drum.feed b i ≫ v.cast.slow.f i ≫ E.emit r₀.ell i =
      E.swash .spot b i ≫ E.pluck t .spot i

namespace Tune
variable {v} {t : E.PanelTab} (h : v.Tune t)
include h

lemma low (b i) :
    E.drum.feed b i ≫ v.cast.low E.knife i =
      ∑ j, E.swash j b i ≫ E.pluck t j i := by
  rw [v.cast.low_feed]
  rw [Ray.sum,E.pluck_fresh,E.pluck_echo,E.swash_echo,E.swash_fresh,
    v.raylet,v.raylet,h.slow]

lemma low_crest (s p i) (x : Inland E.S p i) :
    E.crest s p i ≫ v.cast.low E.knife i = E.visor.map (t.chord.line s p i) := by
  refine (E.spraySlots s p).feed_ext i (fun b => ?_)
  rw [← Slots.map_feed,E.feed_crest_assoc,h.low,comp_sum,
    ← Functor.map_comp,t.chord.feed_line,E.visor.map_sum]
  exact Finset.sum_congr rfl fun j _ => E.pluck_flood _ _ _ _ _ (x b)

end Tune

lemma map_one (s) :
    (E.blue.x 1).inr ≫ v.cast.map.f 1 ≫ E.emit s 1 = E.sprig s 1 := by
  rw [v.cast.exact_one]; rfl

end PaneGlass
end BSD.P4.Rec.Venue

end OAI.NumberTheory.BirchSwinnertonDyer
