module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Flag

/-! # Simultaneous comparisons -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Rec.Venue
open SharedCat Rect Shore Rope P3.Paired

variable {C : Type*} [Category.{1} C] [Abelian C] (E : Venue C)

lemma wake : (program P₀).Wake E.blue.F E.blue.F.sweep :=
  program_wake _ (E.B.pipe_epic E.weak _ _)

lemma accord : E.glass.Tune (concert.tab E.B E.Y) :=
  E.tuned _ E.passage

@[instance_reducible]
def enamel :
    Screen (Air.lee E.J) (E.B.enter E.p.guard E.y.good) (concert.song E.B E.Y).motif
      (E.B.qPipe (Air.lee E.J) E.p.guard E.y.good) (E.B.bundle E.J E.y).k where
  Z := E.repair.cx
  u := E.wax.inc
  k := E.glass.cast.map
  slide l i := by rw [Stack.map_slide]; exact E.wax.inc_slide l i
  ext := E.wax.ext
  universal i A f p := E.wax.cocone f (fun s t l => by rw [← Stack.map_slide]; exact p s t l)
  differential l i := by rw [Reactor.map_jump]; exact E.wax.inc_d l le_rfl i
  stage l _ x i := E.accord.stage l x i
  push := E.repair.patch
  quasi := E.repairs
  square := (E.glass.mirror.flare_works E.wake).choose
  trim := (E.glass.mirror.flare_works E.wake).choose_spec.2

lemma enamel_flare (i) :
    E.enamel.square.hom (i+1) i = E.glass.mirror.flare i :=
  (E.glass.mirror.flare_works E.wake).choose_spec.1 i

end BSD.P4.Rec.Venue

namespace BSD.P4.Rec
open SharedCat Rect Shore

variable {C : Type*} [Category.{1} C] [Abelian C]

lemma Yardarm.square (a : Yardarm C) (h : a.B.Aligned a.Y a.Z) (i j) :
    a.E.enamel.square.hom i j ≫ a.link.map.f j =
      a.bundle.X.f i ≫ a.F.enamel.square.hom i j := by
  by_cases r : j+1 = i
  · subst i
    rw [Venue.enamel_flare, Venue.enamel_flare]
    exact a.flare h _ _ _
  · rw [a.E.enamel.square.zero _ _ r, a.F.enamel.square.zero _ _ r, zero_comp]
    exact comp_zero.symm

variable (B : Basin) (J : Air B.R ⥤ C) [J.Additive] (p : Site)

namespace Enamel

variable {Y Z} (y : p.Admits Y) (z : p.Admits Z) (f : Y ⟶ Z)

abbrev pane :
    Screen (Air.lee J) (B.enter p.guard y.good) (concert.song B Y).motif
      (B.qPipe (Air.lee J) p.guard y.good) (B.bundle J y).k :=
  Venue.enamel ⟨B,Y,p,y,J,inferInstance⟩

local notation "P" => pane B J p y
local notation "Q" => pane B J p z
local notation "a" => Yardarm.mk B Y Z f p y z J inferInstance

def map : (P).Z ⟶ (Q).Z := (a).link.map

local notation "m" => map B J p y z f

lemma u (s i) :
    (P).u s i ≫ (m).f i =
      (glaze (Air.lee J)).map (B.bearingDia f s i) ≫ (Q).u s i :=
  (a).u ..

lemma push : (P).push ≫ m = (B.bundleMap J y z f).R ≫ (Q).push :=
  (a).link.patch

lemma k (h : B.Aligned Y Z) :
    (P).k ≫ m = B.mistCoeff J y z f ≫ (Q).k := by
  ext1 i
  exact (a).k h (a).E.glass (a).F.glass i

lemma square (h : B.Aligned Y Z) (i j) :
    (P).square.hom i j ≫ (m).f j =
      (B.bundleMap J y z f).X.f i ≫ (Q).square.hom i j :=
  (a).square h i j

end Enamel

lemma enamelled : Nonempty (B.Patina J p (concert.song B)) :=
  ⟨{
    screen y := Enamel.pane B J p y
    map y z f := Enamel.map B J p y z f
    u_map y z f := Enamel.u B J p y z f
    push_map y z f := Enamel.push B J p y z f
    k_map y z f := Enamel.k B J p y z f
    square_map y z f := Enamel.square B J p y z f
  }⟩

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
