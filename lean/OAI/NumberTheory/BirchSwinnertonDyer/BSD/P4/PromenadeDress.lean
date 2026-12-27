module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Regalia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Auditorium
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Opens
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Riders

/-!
# Dressing an orchestra

Physical calibration packages (`Print`, `Flash`) on the scenery;
soundness, restoration and strictness of the concert.

The use of local irreducibility is for elaboration performance when
comparing expressions against projections of the scenery, etc.;
there are no data abstractions here.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat BSD.P2 BSD.P4.Maneuver BSD.P4.Dawn

set_option maxHeartbeats 20000
namespace BSD.P4.Dawn

universe u k l
variable {I J K : Type*} [LinearOrder I] [Finite I] [LinearOrder J] [Finite J]
    [LinearOrder K] [Finite K]
    {T U V Λ : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    [AddCommGroup Λ] [Preorder Λ] [IsOrderedAddMonoid Λ]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {r : RayData I W T} {s : RayData J W U} {t : RayData K W V}
    {P Q R : Type u} [Category.{0} P] [Preadditive P]
    [Category.{0} Q] [Preadditive Q] [Category.{0} R] [Preadditive R]
    {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
namespace Lens.StackLit

variable {μ : BiAdd P Q R} {τ : TMap₂ T U V} {f : Frame r s t τ}
    (l : StackLit f μ X Y Z) {x : T} {y : U} {z : V}
    (A : Salon.{k,l} P) (B : Salon.{k,l} Q) (D : Salon.{k,l} R)
    (q : Forker Λ) {i j k}

lemma wax_eq (h : τ x y = z)
    (a : Seal X x i) (b : Seal Y y j) (c : Seal Z z k)
    {e} (eq : e = l.S.repIsoTo h a.rep b.rep c.rep) :
    Stamp.Product (Salon.merge A B D μ q).forward (a.stamp A) (b.stamp B)
      ((c.stamp D).along e) (l.wall h) := by
  cases eq
  exact l.wax A B D q h a b c

lemma wax_eq' (h : τ x y = z)
    (a : Seal X x i) (b : Seal Y y j) (c : Seal Z z k)
    {e} (eq : e = l.S.repIsoTo h a.rep b.rep c.rep) :
    Stamp.Product (Salon.merge A B D μ q).rev (b.stamp B) (a.stamp A)
      ((c.stamp D).along e) (l.wall h).flip :=
  (l.wax_eq A B D q h a b c eq).rev₀

end Lens.StackLit
end BSD.P4.Dawn

namespace BSD.P4.Snake.Perf

universe k

variable {C : Context} {T : Theme} {I J : Type} {v : I → ℝ} {u : J → ℝ}
    {X : Perf C T v u}

namespace Orchestra
variable (M : X.Orchestra)

lemma sound : M.concert.{k}.Sound where
  co := (M.recd .ba).quiet_coeval
  ev := (M.recd .al).quiet_eval
  triple := (M.recd .joint).quiet

lemma restores : M.concert.{k}.Restores where
  u := (M.recd .ba).opensVac T.A_BA
  w := (M.recd .al).opensVac T.A_AL
  y := (M.recd .joint).opensJoint
  neg := (M.recd .a).opensNeg
  ba := (M.recd .ba).opensBA
  al := (M.recd .al).opensAL

lemma strict (paid : Shade.Reserve T X.song.bonus) : M.concert.{k}.Strict :=
  ⟨_,paid,(M.recd .ba).riderUp,(M.recd .al).riderDown⟩

end Orchestra

namespace Player
variable {o : Voice} {D : X.Player o} {K : Finset ℝ}
    {a : K ⊆ T.posLists} {b : K ⊆ o.axes T} {d : Form} {Y : Faces K ⥤ D.P}

def Listing.arc (r : D.Listing (.single a b) d Y) :
    D.scenery.{k}.Arc a b d Y 0 where
  cell i := (r.item i).stamp D.salon.{k}
  natural f := (Seal.stamp_comm (r.map f) D.salon.{k} : _)

def Neon.arc (r : D.Neon (.single a b) d Y) :
    D.scenery.{k}.Arc a b d Y 1 where
  cell i := (r.lit i).stamp D.salon.{k}
  natural {i j} f :=
    (((r.lit i).aligned_stamp D.salon.{k}).comm ((r.lit j).aligned_stamp D.salon.{k}) (r.map f) : _)

end Player

namespace Orchestra
variable (M : X.Orchestra)

/-- Stack with frame data, at the left end. -/
@[reducible] def pane_left (i : Faces T.L) :=
  M.paneR (.l (apex_in i)) (.rays i)

/-- Stack with frame data, at the right end. -/
@[reducible] def pane_right (i : Faces T.B) :=
  M.paneL (.b (apex_in i)) (.rays i)

variable {M}

namespace Print
variable {x : Lyrics T M.key 0} (g : M.Print x)

section
attribute [local irreducible] film Lens.StackLit.wall Seal.stamp Glint.Lit.stamp
set_option maxHeartbeats 70000 in
def vest : M.stage.{k}.Vest x where
  L := g.L.arc
  B := g.B.arc
  Y := g.Y.arc
  U := g.U.stamp _
  W := g.W.stamp _
  left i := by
    have h := (M.pane_left i).wax_eq' (M.salon.{k} .ba) (M.salon .l) (M.salon .joint)
      (Dawn.Fork T .bal) (X.link_l i) g.U (g.L.item i) (g.Y.item (subfan T.L_pos i)) (g.left i)
    exact h
  right i := by
    have h := (M.pane_right i).wax_eq (M.salon.{k} .b) (M.salon .al) (M.salon .joint)
      (Dawn.Fork T .bal') (X.link_b i) (g.B.item i) g.W (g.Y.item (subfan T.B_pos i)) (g.right i)
    exact h

end

include g
lemma stem {n} (a : Notehead T 0 n) : Nonempty (M.stage.{k}.Stem x a) := by
  obtain ⟨a,ha,rfl⟩ := a
  obtain ⟨h,⟨p⟩⟩ := g.negative ha
  exact ⟨p.iso.symm,h⟩

theorem perform : x.Finale :=
  g.vest.finale M.render.{0} M.clear M.sound M.restores g.stem

end Print

namespace Flash
variable {x : Lyrics T M.key 1} (g : M.Flash x)
attribute [local irreducible] film Lens.StackLit.wall Seal.stamp Glint.Lit.stamp

set_option maxHeartbeats 70000 in
def vest : M.stage.{k}.Vest x where
  L := g.L.arc
  B := g.B.arc
  Y := g.Y.arc
  U := g.U.stamp _
  W := g.W.stamp _
  left i := by
    have w := (M.pane_left i).frost' (M.salon.{k} .ba) (M.salon .l) (M.salon .joint)
      (Dawn.Fork T .bal) (X.link_l i) (g.left i) ((g.L.lit i).aligned_stamp (M.salon .l))
    have h := w.cross ((g.Y.lit (subfan T.L_pos i)).aligned_stamp (M.salon .joint))
    exact h
  right i := by
    have w := (M.pane_right i).frost (M.salon.{k} .b) (M.salon .al) (M.salon .joint)
      (Dawn.Fork T .bal') (X.link_b i) (g.right i) ((g.B.lit i).aligned_stamp (M.salon .b))
    have h := w.cross ((g.Y.lit (subfan T.B_pos i)).aligned_stamp (M.salon .joint))
    exact h

variable {n} (a : Notehead T 1 n)

abbrev rim := g.A a.mem a.note_eq
abbrev stripe (i) := g.ba a.mem a.note_eq i
abbrev band (i) := g.al a.mem a.note_eq i

lemma stripe_over (i) :
    Glint.OverRight (M.baStack a.mem i) (g.B.star i) (g.rim a) (g.stripe a i) (𝟙 _) :=
  Glint.over_right ..

lemma band_over (i) :
    Glint.OverLeft (M.alStack a.mem i) (g.rim a) (g.L.star i) (g.band a i) (𝟙 _) :=
  Glint.over_left ..

def tie : M.stage.{k}.Stem x a :=
  (g.rim a).stamp (M.salon .a)

structure Marked (m : Scenic.Trim g.vest.{k} a) : Prop where
  neg : m.neg = g.tie a
  ba (i) : (g.stripe a i).Aligned (m.ba i)
  al (i) : (g.band a i).Aligned (m.al i)

set_option maxHeartbeats 60000 in
lemma trimmed : ∃ m, g.Marked.{k} a m := by
  have l := fun i =>
    ((M.paneR (.al a.mem (apex_in i)) (.rays i)).frost'
      (M.salon.{k} .a) (M.salon .l) (M.salon .al) (Dawn.Fork T .al)
      (X.link_al a.mem i) (e := Iso.refl _) (g.band_over a i)
      ((g.L.lit i).aligned_stamp (M.salon .l))).direct
  have r := fun i =>
    ((M.paneL (.ba (apex_in i) a.mem) (.rays i)).frost
      (M.salon.{k} .b) (M.salon .a) (M.salon .ba) (Dawn.Fork T .ba)
      (X.link_ba a.mem i) (e := Iso.refl _) (g.stripe_over a i)
      ((g.B.lit i).aligned_stamp (M.salon .b))).direct
  choose al abl pl using l
  choose ba abr pr using r
  exact ⟨⟨g.tie a,ba,al,pl,pr⟩,rfl,abr,abl⟩

def trim : Scenic.Trim g.vest.{k} a := (g.trimmed a).choose

lemma marked : g.Marked a (g.trim.{k} a) :=
  (g.trimmed a).choose_spec

def regalia : M.stage.{k}.Regalia x :=
  ⟨g.vest,g.trim⟩

end Flash
end Orchestra

namespace Player.Reader
variable {o : Voice} {D : X.Player o} {w : Viewer.{k} D.P} (R : D.Reader w)

abbrev Display {y} := D.salon.Displays (x := y) ⟨w,R⟩

variable {σ : State T (o.axes T)} {d : Form} {y : D.P} {t : w.Label y}

lemma display_base
    {a : Stamp D.salon.room y (D.scenery.{k}.base σ d) 0}
    {b : Seal (D.model σ) (X.height σ d) y}
    (eq : a = b.stamp D.salon) (h : w.Sees b (R.act σ [] d) t) :
    R.Display (a.credit (D.render.see σ d)) t := by
  rw [eq]
  exact Viewer.Honors.displays (s := D.salon) (i := ⟨w,R⟩)
    (e := D.record.see σ d) (h.honors D.salon) (D.captures σ ⟨w,R⟩ d)

lemma display_face {K : Finset ℝ} (p : Line T o K) (i)
    {a : Stamp D.salon.room y (D.scenery.{k}.slot (p.tip i) (rays i) d) 1}
    {b : Glint (D.cell p i) (X.tipPitch p d i) y}
    (k : b.Aligned a) (h : w.Reads b (R.face p d i) t) :
    R.Display (a.credit (D.render.view _ _ _)) t :=
  Viewer.Honors.displays (s := D.salon) (i := ⟨w,R⟩)
    (e := D.record.view _ _ _) (k.honors h)
    (D.captures.view (p.tip i) ⟨w,R⟩ (p.lit i) (forest_rays i) d)

end Player.Reader

namespace Orchestra.Flash
variable {M : X.Orchestra} {x : Lyrics T M.key 1} (g : M.Flash x)

attribute [local irreducible] film Lens.StackLit.wall Seal.stamp Stamp.credit

def credits := g.regalia.{k}.credits M.render

lemma display_u {w : Viewer.{k} (M.P .ba)} (R : (M.player .ba).Reader w)
    {t} (h : R.Hears g.U t) :
    R.Display g.credits.vac.u t := R.display_base rfl h

lemma display_w {w : Viewer.{k} (M.P .al)} (R : (M.player .al).Reader w)
    {t} (h : R.Hears g.W t) :
    R.Display g.credits.vac.w t := R.display_base rfl h

variable {n} (a : Notehead T 1 n)

lemma display_neg {w : Viewer.{k} (M.P .a)} (R : (M.player .a).Reader w)
    {t} (h : g.Heard R a.mem a.note_eq t) :
    R.Display (g.credits.back a).neg t :=
  R.display_base (g.marked a).neg h

lemma display_ba {w : Viewer.{k} (M.P .ba)} (R : (M.player .ba).Reader w)
    (i) {t} (h : w.Reads (g.stripe a i) (R.face (.ba a.mem) (T.eve a.a) i) t) :
    R.Display ((g.credits.back a).ba i) t :=
  (without_expected_type R.display_face (.ba a.mem) i ((g.marked a).ba i) h)

lemma display_al {w : Viewer.{k} (M.P .al)} (R : (M.player .al).Reader w)
    (i) {t} (h : w.Reads (g.band a i) (R.face (.al a.mem) (T.eve a.a) i) t) :
    R.Display ((g.credits.back a).al i) t :=
  (without_expected_type R.display_face (.al a.mem) i ((g.marked a).al i) h)

attribute [local irreducible] credits

lemma audible (f : x.factors) (s : g.credits.{k}.Strict f) :
    Audible.{k} g f where
  delta R _ _ _ ha eq ha' eq' _ _ h h' :=
    (g.display_neg ⟨_,ha,eq⟩ R h).respects
      (g.display_neg ⟨_,ha',eq'⟩ R h') (s.neg _ _)
  co R _ _ ha eq i _ _ h h' :=
    (g.display_u R h).respects
      (g.display_ba ⟨_,ha,eq⟩ R i h') (s.co _ i)
  ev R _ _ ha eq i _ _ h h' :=
    (g.display_al ⟨_,ha,eq⟩ R i h).respects
      (g.display_w R h') (s.ev _ i)

end Orchestra.Flash
namespace Orchestra.Flash
variable {M : X.Orchestra} {x : Lyrics T M.key 1} (g : M.Flash x)

theorem perform (paid : Shade.Reserve T X.song.bonus) : Encore.{k} g := by
  have h : g.credits.{k}.Encore :=
    g.regalia.encore M.render M.clear M.sound M.restores (M.strict paid)
  obtain ⟨f,t,s⟩ := h
  exact ⟨f,t,g.audible f s⟩

end Orchestra.Flash

end BSD.P4.Snake.Perf

end OAI.NumberTheory.BirchSwinnertonDyer
