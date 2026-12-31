module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Windup
public import OAI.NumberTheory.Langlands.Return
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Rate card for the jumping reel

As the jumping reel traverses the cube, prices move in the horizontal
direction and all fee marks are maintained. Here are the packet
calculations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

namespace Vessel

open Edict

variable {n : ℕ} {w : Col → ℚ} {a : d.Q.Yaw}
    (v : d.Vessel p q n w a) (k : Spar (d.ed q)) {u : ℚ}
    (h : k.fee u = a) (s : Vtx n)

lemma rank_tack (u) (X : d.Pack q) :
    (d.tester p).rank ((v.tack k u s).obj X) = (d.tester q).rank X := by
  have r := (v.twin.fork.fst.inc.obj (v.sail.obj s)).ok.1.rank_mul
    (v.twin.fork.snd.inc.obj X).ok.1
  exact r.trans ((congrArg (· * _) (v.rank s)).trans (one_mul _))

include h

lemma labels_tack (X : d.Pack q) :
    labels ((v.tack k u s).obj X) =
      labels X + d.Q.ledger.label (level s • w) 0 := by
  change d.Q.ledger.label ((v.tack k u s).obj X).val.tag.width ((v.tack k u s).obj X).val.tag.yaw = _
  rw [v.tag k h,add_comm (labels _), ← v.width]
  exact d.Q.ledger.label_add _ _ _ _

omit h [Serre.Available] in
private lemma ext {X Y : d.Pack p} (e : X.val = Y.val) : X = Y := by
  rcases X with ⟨_,_⟩
  rcases Y with ⟨_,_⟩
  cases e
  rfl

lemma tilt_tack (b) (X : d.Pack q) :
    (v.tack k u s).obj ((d.ed q).lean X b) =
      (d.ed p).lean ((v.tack k u s).obj X) b := by
  refine ext (Sheet.ext rfl ?_)
  rw [v.tag k h]
  change _ + (X.val.tag + .pure b) = ((v.tack k u s).obj X).val.tag + .pure b
  rw [v.tag k h,add_assoc]


variable (lp : (d.ed p).Leans) (lq : (d.ed q).Leans)

private def slant (h : k.fee u = a) (b) :
    lq.wind b ⋙ v.tack k u s ≅ v.tack k u s ⋙ lp.wind b :=
  NatIso.ofComponents (fun X => eqToIso (v.tilt_tack k h s b X)) (by
    intro X Y f
    rw [← Iso.inv_comp_eq]
    exact ((v.line_tack k ((Line.rep f).wind lq b) u s).cast
      (v.tilt_tack k h s b X).symm (v.tilt_tack k h s b Y) (.refl _)).uniq
        ((v.line_tack k (Line.rep f) u s).wind lp b))

private lemma beats {b} (hb : d.Q.ledger.eff b) (X : d.Pack q) :
    (v.tack k u s).map ((lq.fly hb).app X) ≫
      (v.slant k s lp lq h (-b)).hom.app X =
        (lp.fly hb).app ((v.tack k u s).obj X) := by
  refine Track.uniq (.comp ?_ (Track.cast (v.tilt_tack k h s _ X))) (.fly ..)
  have g : Line ((lq.fly hb).app X) (MX.id _ _) := ⟨lq.slide hb,rfl⟩
  have r := v.line_tack k g u s
  exact ⟨_,r,rfl,heq_of_eq (MX.wl_id ..)⟩

variable [Test.PushLaw] [MoritaLaw] [ReliefAPI]

private lemma backs {F : Enh (d.tester q).T (d.tester p).T}
    (z : Clew F (v.tack k u s)) (quiet : Still (d.tester p)) (E : DGCat.{0}) (e : d.Q.E) :
    ((d.Relief p e).mark E).Backs ((d.Relief q e).mark E) (F.pre E).enh.h := by
  have x := ReliefAPI.bends v.twin.lhs.basic
  have y := ReliefAPI.bends v.twin.rhs.basic
  rw [Relief, Relief,x.relief e.property,y.relief e.property]
  exact z.backs E _ quiet _ _ (v.beats k h s x.toLeans y.toLeans e.property)

end Vessel

abbrev mintmark (d : Day S x) (p : Pass x) (e : d.Q.E) :=
  (d.Relief p e).mark d.mint.metal.C

abbrev stepLabel (d : Day S x) (w) := d.Q.ledger.label w 0

/-- Run a horizontal shift indicated by labels. -/
def Wing (w) (F : Enh (d.paid p) (d.paid q)) :=
  ∃ f : Enh (d.tester q).T (d.tester p).T,
    F = (f.pre d.mint.metal.C).enh ∧
    ∀ X, ∃ Y, (d.tester p).rank Y = (d.tester q).rank X ∧
      labels (d := d) (p := p) Y = labels X + d.stepLabel w ∧
      Nonempty (f.ob (cell X) ≅ cell Y)

/-- Passage with fee protection. -/
structure Flight (w) (F : Enh (d.paid p) (d.paid q)) : Prop where
  wing : Wing w F
  backs e : (d.mintmark p e).Backs (d.mintmark q e) F.h

lemma Vessel.flight {n : ℕ} {w : Col → ℚ} {a : d.Q.Yaw}
    [MoritaLaw] [Test.PushLaw] [ReliefAPI]
    (v : d.Vessel p q n w a) (k : Spar (d.ed q)) {u : ℚ}
    (h : k.fee u = a) (s : Vtx n) {F : Enh (d.tester q).T (d.tester p).T}
    (z : Clew F (v.tack k u s)) (quiet : Still (d.tester p)) :
    Flight (level s • w) (F.pre d.mint.metal.C).enh :=
  ⟨⟨F,rfl,fun X => ⟨_,v.rank_tack k s u X, v.labels_tack k h s X, ⟨z.app X⟩⟩⟩,
    v.backs k h s z quiet _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory DG LatticeModifications Cube Cache PIT Wall Emission Supply Rees Peak Lab

variable {I : Type} {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {r : Roster} {S : Wall.Shape r} [Serre.Available.{0}]
  {d : Day S x} {p q : Pass x}

open Collapse

def Freed (m : Hole d q) (Y : (d.paid q).Obj) :=
  ∀ i, Y.h.map (m.arrow i) = 0

/-- An enhanced cube-jump on the paid stage. The weight is
a loan against the reduced fee and itself hears nothing after
a deep enough relief. -/
structure Tour {n : ℕ} (w : Col → ℚ) (e : d.Q.E) (u : ℚ≥0)
    (reel : Footage (Vtx n) (d.paid p) (d.paid q)) : Prop where
  flight s : Flight (level s • w) ((frames reel).obj s)
  advance X : (d.mintmark q (u • e)).Loan ((reel.ob (Die.weight n)).ob X)
    (((frames reel).obj ⊥).ob X)
  release X : Freed (d.punch q e (n*u)) ((reel.ob (Die.weight n)).ob X)


variable {n : ℕ} {w : Col → ℚ} [ReliefAPI]

variable [Test.PushLaw] [RoofLaw]

omit [Serre.Available] [ReliefAPI] [Test.PushLaw] [RoofLaw] in
private lemma frame {C D : DGCat.{0}} (R : Footage (Vtx n) C D) (s) :
    (frames R).obj s = R.ob (Die.vertex s) := rfl

omit [Serre.Available] [ReliefAPI] [Test.PushLaw] [RoofLaw] in
private lemma at_dock {ι κ : Type} {V : Test ι} {U : Test κ}
    {G : Gradient V.T} {u} (j : Jump U.T G u n) (E : DGCat.{0}) :
    (frames (j.reel E)).obj ⊥ = j.dock E := by
  rw [frame,j.reel_ob]

set_option backward.isDefEq.lazyProjDelta false in
theorem Vessel.tour (e : d.Q.E) (u : ℚ≥0)
    (v : d.Vessel p q n w (u • e.val))
    (a : Still (d.tester p)) (b : Still (d.tester q)) :
    ∃ R, Tour w e u R ∧
      Nonempty (v.Screen (v.twin.rhs.incline e) (stills (frames R)) u.property) := by
  let k := v.twin.rhs.incline e
  obtain ⟨G,⟨l⟩⟩ := k.warp.loft b
  obtain ⟨j,⟨s⟩⟩ := v.mast.jump l a u.property
  have m (t : ℚ≥0) : G.Before (d.Relief q (t • e)).core t :=
    l.before b (k.before t.property)
  refine ⟨j.reel _,⟨?_,?_,?_⟩,s.project _⟩
  · intro x
    rw [j.reel_frames]
    exact v.flight k (u := u) rfl x (s.eye x) a
  · intro X
    rw [at_dock j]
    exact j.advance d.mint.metal.C _ (m u) X
  · intro X
    refine j.release _ (d.Relief q ((n*u) • e)) ?_ X
    have mm := m (n*u)
    rw [NNRat.coe_mul,NNRat.coe_natCast] at mm
    exact mm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

