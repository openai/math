module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Octave
import OAI.NumberTheory.Langlands.DG.TwHull

/-!
# The bill at the reference label

We are given the square between the joint-year sensor and meter readings,
and further specify at the reference label a square of receipts.
This pays for the whole keel action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG DG.Brand Carousel LatticeModifications Cache Probe

set_option backward.isDefEq.lazyProjDelta false

variable {J X U Y : DGCat.{0}} [Stable X] [Stable U] [Stable Y]
    {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]

lemma spans_single : Spans (cpx.ι r).obj :=
  fun _ h c z => tw.stable_of_terms h z (fun i => c (z.term i))

lemma Repertoire.board {M : Type} {K : DGCat.{0}} [Stable K] [RoofLaw]
    {S : Diag seq (cpx r) → Prop} {j : Enh (cpx r) K}
    {k : Row M K.Obj} {q : (cpx r).Obj} {P : Price X.triCat} {Q : Price Y.triCat}
    {s : Type} [SmallCategory s] [Preadditive s] [Linear ℚ s]
    {seeds : s ⥤ X.Obj} {l : Nick M X Y}
    {A : Act (cpx r) X Y} {w}
    (rep : Repertoire P seeds) (c : Q.DirectComplete)
    (route : Route S j) (src : k.src = j.ob q) (gen : Board j k.tgt)
    (bound : ∀ x, P.MapBounded Q ((cells A).obj x).h)
    (lb : Row.Both (fun F => P.MapBounded Q F.h) l)
    (vl : Fits w (A.ob q) l.src)
    (crisp : Crisp l seeds.obj)
    (axis : ∀ x, Axis Q S j k q (col A (seeds.obj x))
      (l.eval (seeds.obj x)) (vertex (seeds.obj x) w)) :
    ∃ G u, Runner S j Q G ∧ Fits u (G.comp j) A ∧
      PaySrc (charge G k) l (vertex q u * w) := by
  obtain ⟨T,i,h,rfl⟩ := rep
  have d : (cpx r).triCat.Stable (fun x => Fill Q T i (A.ob x)) := by
    rw [show A.ob = A.h.obj from rfl]
    exact (stable_fill Q T i).comap A.exact
  have f : FullInc Q T i A := spans_single _ d (fun x => h.fill (bound x))
  obtain ⟨G,u,z,_,e,v⟩ := board_axis (seeds := cpx.ι s) route src gen h.route (arrive h.pres) c f
    (l := l) ⟨h.fill lb.1,h.fill lb.2⟩ vl spans_single (cpx.control _) crisp axis
  exact ⟨G,u,z.runner route.admits c,e,v⟩

namespace Octave

variable {M : Type} [GeneralizedBooleanAlgebra M]
    (o : Octave X U Y)

abbrev voice (A : Act (cpx r) X Y) (i : o.choir.Index) : Enh (cpx r) Y :=
  col A (o.vv i)

open DGCat.Obj (comp_h_map)

lemma voice_cells (A : Act (cpx r) X U) (i) (pos : o.stops.Pos) :
    cells (o.voice (send (o.stops.test pos) A) i) =
      cells A ⋙ o.rail.see (i,pos) := by
  rw [voice,col,Carousel.vert_send, cells_post, cells_post, Strict.enh_h, o.stops.test_h]
  rfl

section Fare

/-- Requirements at the reference label. `w` tracks source alignment
from the design upon playing a chosen stop. -/
structure Fare {R : Type} (Ω : M) (d : o.Score J R)
    (k : Row M J.Obj) (q : R) (F : Enh X U) (e : Enh U Y) (l : Nick M X Y)
    (w : Brand (Enh X Y)) : Prop where
  checkpoint : ∃ pos, e = o.stops.test pos ∧
    ∀ i t, PaySrc (k.map (d.scan (i,pos) t).h)
      ((l.eval (o.vv i)).map (o.tuner.read t).h)
      ((d.word (i,pos) t q)⁻¹ * push (o.tuner.read t) (vertex (o.vv i) w))
  fits : Fits w (e.comp F) l.src
  fat : ∀ i, o.tuner.scan.Fat Ω (l.eval (o.vv i))
  bounded : o.u.view e
  nick : Row.Both (fun g => o.x.MapBounded o.y g.h) l

lemma Fare.redirect {R : Type} {Ω : M} {o : Octave X U Y} {d : o.Score J R}
    {k : Row M J.Obj} {F : Enh X U} {e l w}
    {J' : DGCat.{0}} {R' : Type} {G : Enh J' J} {χ : R' → R} {s : R' → Brand J.Obj} {q} {k' : Row M J'.Obj}
    (fare : o.Fare Ω d k (χ q) F e l w) (h : PaySrc (k'.map G.h) k (s q)) :
    o.Fare Ω (d.redirect G χ s) k' q F e l w where
  checkpoint := by
    obtain ⟨pos,rfl,t⟩ := fare.checkpoint

    refine ⟨_, rfl,fun i j => ?_⟩
    rw [Dial.redirect_h,row_comp]
    simp only [Dial.redirect,map_inv,mul_inv_rev,inv_inv,mul_assoc]
    exact (h.map _).trans (t i j)
  fits := fare.fits
  fat := fare.fat
  bounded := fare.bounded
  nick := fare.nick

end Fare

variable {o} [Stable J]
    [RoofLaw] [Price.RelationAPI] [Price.Brody] [ForecastAPI] [BoxedAPI] [PricingAPI]

open seq

theorem encore {p : Price J.triCat} {a : Enh (cpx r) J}
    {A : Act (cpx r) X U} {d : o.Score J r}
    (t : o.Tuned) (c : p.DirectComplete)
    (v : ∀ x, o.Clear ((cells A).obj x))
    (m : d.Matches o.rail o.tuner.read (cells a) (cells A))
    (b : d.Bounded p o.tuner.price)
    {Ω : M} {q : r} {k : Row M J.Obj} {e l w}
    (fare : o.Fare Ω d k q ((cells A).obj q) e l w)
    {s : Keel (cpx r) J M} (sail : s.Sails a (cpx.single r q) k p) :
    ∃ G u, Lap s.S s.j o.y e A G u ∧
      PaySrc (charge G s.κ) l (vertex (cpx.single r q) u * w) := by
  obtain ⟨pos,rfl,check⟩ := fare.checkpoint
  have fits : Fits w ((send (o.stops.test pos) A).ob (cpx.single r q)) l.src := fare.fits
  have ub x : o.x.MapBounded o.y ((cells (send (o.stops.test pos) A)).obj x).h := by
    rw [send_cell]
    exact (v x).bounded _ fare.bounded
  obtain ⟨G,u,runner,g,pay⟩ := t.rep.board t.yp sail.route sail.src sail.gen ub fare.nick fits
    (crisp_scan t.live.good fare.fat) (fun i =>
      t.live.beacon.axis t.yp t.live.good.metal.complete.direct c sail (fits.vertex _)
        (t.live.dash.clear t.live.zone (fare.fat i)) (fun j => by
          have spot : Sighting p o.tuner.price (cells a)
              (cells (col (send (o.stops.test pos) A) (o.choir.seed.obj i)))
              (o.tuner.read j) (d.scan (i,pos) j) (d.word (i,pos) j) := by
            change Sighting _ _ _ (cells (o.voice (send (o.stops.test pos) A) i)) _ _ _
            rw [voice_cells]
            exact m.sighting b (separated t v) (i,pos) j
          obtain ⟨r,h,s⟩ := spot.lift
          exact ⟨_, r, b _ _,h,by rw [s]; exact check i j⟩))
  exact ⟨G,u,⟨runner,g⟩,pay⟩

theorem Plays.perform {p : Price J.triCat} {a : Enh (cpx r) J}
    {F : r → Enh X U} {d : o.Score J r}
    (pl : o.Plays p (cells a) F d)
    (t : o.Tuned) (c : p.DirectComplete)
    {Ω : M} {q : r} {k : Row M J.Obj} {e l w}
    (fare : o.Fare Ω d k q (F q) e l w)
    {s : Keel (cpx r) J M} (sail : s.Sails a (cpx.single r q) k p) :
    ∃ A : Act (cpx r) X U, (cells A).obj = F ∧
      d.Matches o.rail o.tuner.read (cells a) (cells A) ∧
      ∃ G u, Lap s.S s.j o.y e A G u ∧
        PaySrc (charge G s.κ) l (vertex (cpx.single r q) u * w) := by
  obtain ⟨g,add,rfl,m⟩ := pl.responds.action (separated t pl.clear)
  obtain ⟨A,rfl⟩ : ∃ A, cells A = g :=
    cpx.enhance g fun x y => (focus t (pl.clear x) (pl.clear y)).noNeg
  exact ⟨A,rfl,m,encore t c pl.clear m pl.bounded fare sail⟩

end Octave
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
