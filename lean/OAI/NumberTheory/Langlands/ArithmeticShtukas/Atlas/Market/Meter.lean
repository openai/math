module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Play
public import OAI.NumberTheory.Langlands.Price.Complete
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Listening

/-!
# Stage optics and load
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Supply PIT Galley Podium Pelican Glyph Sweep UpperHalfPlane

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {g : SSP.Gate a.br.W o.br.W}
    {Λ : Type} [Db.Law]
    {u : Arc e g} {p : SSP.Prize Λ g e.b.base (core r)}
    [Probe.PricingAPI] {s : ℕ → ℕ} {d : ℕ} {x y : Podium.Panel}
open Laureate Resolve

section

open Camera Replay

namespace Market

abbrev source (X : Market u p s d x) : X.run.a.D.Obj ⥤ X.cast.H.Act :=
  X.book.m.h

namespace Equipped

variable {X : Market u p s d x} (t : X.Equipped) {G : Grid}
include t

lemma gap :
    (gapPrice G X.run.a).Display (X.cast.H.P (G.gap 1)) X.source := by
  unfold gapPrice
  rewrite [← hue_safe (show 1 ≤ (G.gap 1).im from le_refl _)]
  exact t.glists.glows.hub X.book.m
    ⟨eqToIso (X.book.p.comp_h X.book.m).symm ≪≫ (underlying _ _).mapIso t.fits.left.iso⟩ _

lemma stage_bound :
    (gapPrice G X.run.a).MapBounded (X.cast.H.P I) X.source := by
  have display := t.glists.glows.luminous.left
  obtain ⟨_,c⟩ := t.clear.closeC (hue _ (G.gap 1)) (hue _ I)
  exact (t.gap (G := G)).mapBounded.trans ((display _).close (display _) c).mapBounded

lemma elevate (V : X.cast.H.Act) (h : X.cast.plain V) (dry : Dry G X.cast.H V) :
    Elevated (X := X.cast.H) G (p := a.port) (m := a.recd) (A := x.F) (L := big r)
      X.source V := by
  obtain ⟨v,⟨i⟩⟩ := h
  refine ⟨v,t.gap.high_iff.mp ?_,⟨i⟩⟩
  exact (X.cast.H.P (G.gap 1)).high_iso (dry.2.1 (by norm_num)) i.symm

lemma load (d : (∑ i : x.F, s i.val.1) ≤ G.d) {B : Shuttle.Crate x.F}
    (core : B.Core (center G x.F)) :
    Loaded (X := X.cast.H) (p := a.port) (m := a.recd) (L := big r) G B
      X.source X.cast.portable := by
  obtain ⟨_,age⟩ := Podium.Link.Air.left t.paso.seat.air
  refine ⟨core,⟨_,_,_,age,d⟩, DGCat.Obj.exact _, t.stage_bound, ?_⟩
  intro v p dry ε ep
  obtain ⟨w,sub,fin,net⟩ := p.2 ε ep
  refine ⟨fin.toFinset, ?_, ?_⟩
  · intro V h
    have hv := sub (fin.mem_toFinset.mp h)
    exact t.elevate _ (p.1 V hv) (dry V hv)
  · intro U h
    obtain ⟨V,hV,i⟩ := net U h
    exact ⟨V,fin.mem_toFinset.mpr hV,i⟩

lemma exact_lens : TriCat.Exact (lens G X.cast.H 0) :=
  (DGCat.Obj.exact X.book.p).comp (t.glists.glows.color.eval _)

lemma bounded_lens : (X.cast.H.P I).MapBounded X.cast.H.Q (lens G X.cast.H 0) :=
  (t.glists.glows.luminous.left (hue _ I)).mapBounded.trans
    (t.glists.glows.color.bound _ (show 1 ≤ I.im from le_rfl))

lemma staged {Y : Market u p s d y} (v : Y.Equipped)
    {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
    {D : Bill.Duplex M X.cast Y.cast (G.label 0)} {f : ℝ}
    {P : Partner Y.cast.C f} {F : Film D.last P Y.cast.colors}
    (m : D.Matched Ω) (floor : Stitch.Floor f) (loc : F.Local)
    (bound : (X.cast.H.P I).MapBounded (Y.cast.C.P I) D.last.S)
    (dg : d ≤ G.d) (move : S.Move) :
    Staged (screen Y.crown Y.leg move) F := by
  refine ⟨?_,?_,t.exact_lens,t.bounded_lens,m.stageS.comp (DGCat.Obj.exact Y.book.p),bound,
    inferInstanceAs (Nonempty Bill.Index),?_,loc,?_⟩
  · rcases floor with rfl | rfl <;> norm_num
  · rcases floor with rfl | rfl <;> norm_num
  · exact (v.glists.glows.luminous.bright Y.lot.plain).shift
  · exact v.glists.glows.driven _ dg move

lemma pierce (v : X.run.a.D.Obj) (W : a.br.Spool) (u : ℚ)
    (i : (X.read u).a.ob v ≅ Brine.wearing W) :
    (gold p).Icc 0 0 ((X.read u).c.ob (X.cup.j.ob v)) := by
  let α := ((t.read_fits u).blue.vertex v).iso.symm
  let β := ((Vat.addMark p).fits (a.br.t W)).iso
  let e := (α ≪≫ (guild p).j.h.mapIso i ≪≫ β.symm).symm
  have c := p.Z.wearing_pure ((Vat.add p).obj (a.br.t W))
  exact ⟨fun _ h => (gold p).high_iso (c.1 h) e, (gold p).low_iso c.2 e⟩

lemma cooled (v : X.run.a.D.Obj) (W : a.br.Spool)
    (i : (X.read (G.label 0)).a.ob v ≅ Brine.wearing W) :
    Cooled G X.cast.H (X.source.obj v) := by
  have c := t.pierce v W _ i
  let e := (X.read (G.label 0)).c.h.mapIso (t.fits.left.vertex v).iso.symm
  exact ⟨fun _ h => (gold p).high_iso (c.1 h) e, (gold p).low_iso c.2 e⟩

end Equipped
end Market

end

/-!
# The shot at the visible moon

Cut the shot to the left-unit pixel ray, where the bought fees cover
every pixel. The visibility from Booking points the stencil pill
through the coupon and Eco squeeze, so Driven slides the meter.
-/

section

open Camera Replay
open scoped Ac

namespace Market

variable (Y : Market u p s d y)

abbrev Borrows (G : Grid) (v : a.bow.Y y.F (big r)) :=
  ∀ t : Pixel G, Y.arch.leftA.Sees v (pixel _ t)

structure Shot (G : Grid) (v : a.bow.Y y.F (big r)) : Prop where
  clock : d ≤ G.d
  seen : Y.Borrows G v
  unit (t : Pixel G) (V) : IsIso (Y.arch.leftA.ink Y.run.a 1 v V (pixel _ t))
  down (t : Pixel G) (V) : IsIso (Y.arch.leftA.ink Y.run.a (squeeze r) v V (pixel _ t))

variable {Y} {G : Grid} {v : a.bow.Y y.F (big r)}

abbrev Shot.pose (g : Y.Shot G v) : Snapshot G Y.run.a Y.arch.leftA :=
  ⟨pixel _,v,g.unit⟩

lemma Equipped.shoot [InkLaw] [S.Pulls] [a.U.CI]
    (ty : Y.Equipped) (d : d ≤ G.d) (y : Y.Borrows G v) : Y.Shot G v := by
  have ink {m} (b : Bay (big r) m) :=
    ty.left.top.inked Y.crew.top.left.ready b
  refine ⟨d,y,?_,?_⟩
  · intro t V
    exact (ink (bay_one _)).iso _ _ _ (y t)
  · intro t V
    exact (ink (bay_big r)).iso _ _ _ (y t)

namespace Shot

open Probe

variable (rdy : Y.Shot G v) (ty : Y.Equipped)
include rdy ty

lemma color (t : Pixel G) :
    (gold p).Icc 0 0 ((Y.read t).c.ob (Y.cup.j.ob rdy.pose.meter)) := by
  have := rdy.down t (tUnit _)
  let i := asIso (Y.arch.leftA.ink Y.run.a (squeeze r) v (tUnit _) (pixel _ t))
  exact ty.pierce _ _ _ i.symm

lemma fee [ApertureAPI] [FundingAPI] {f : ℝ} (floor : Stitch.Floor f) :
    (Y.cast.C.P I).Ioc f (f+1) (Y.cup.j.ob rdy.pose.meter) := by
  have h := ty.glists.glows.driven G rdy.clock 1
  refine h.listening.heart ?_ f ?_ ?_
  · intro t
    have c := rdy.color ty t
    have e := expandDisplay p 1
    exact ⟨e.ge_iff.mpr c.1,e.low_iff.mpr c.2⟩
  · rcases floor with rfl | rfl <;> norm_num
  · rcases floor with rfl | rfl <;> norm_num
end Shot
end Market

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
