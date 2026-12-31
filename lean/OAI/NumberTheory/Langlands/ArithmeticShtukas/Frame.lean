module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Echo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Lease
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Frame

/-!
# BP: single and double stitching of CineCuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open EN LatticeModifications Display Showroom Gauss Filter Low

namespace Showroom.Frame

variable [Wires.ExtensionKit.{0,0}] {N M : Cloud} [N.Central] [M.Central]
variable {S : Stage M} {R : Stage N} {I : Type} {U : UFrame I} {f : I → TFun M.N N.N}
variable (F : Frame S R U f) {X Y Z : M.N} {e : ℝ}

lemma bow (g : Mor (X ⊗ₒ Y) Z) (he : 0 < e) (x : Raw R f e X) (y : Raw R f e Y)
    (z : Raw R f e Z)
    (h : ∀ i, z i =
      ((eval R.F e).map (((f i).mul X Y).hom ≫ₐ (f i).map g)).push
        ((gadget R.F he).rectangle (x i) (y i))) :
    F.stitch z = ((eval S.F e).map g).push
      ((gadget S.F he).rectangle (F.stitch x) (F.stitch y)) := by
  rw [← F.rectangle, ← F.push]
  exact congrArg _ (funext fun i => by rw [h, AF.map_seq, Mor.seq_push])

lemma size_stitch (x : Raw R f e X) :
    limUnder U.f (fun i => rk (x i)) = rk (F.stitch x) :=
  (F.length x).limUnder_eq

lemma loss_stitch (x y : Raw R f e X) :
    limUnder U.f (fun i => gap (x i) (y i)) = gap (F.stitch x) (F.stitch y) :=
  (F.gap_lim x y).limUnder_eq

end Showroom.Frame

namespace Timbral

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)

abbrev rope (d : Place.Actual B p) (A D : Lab B.K) :
    IsoA (d.emb (B.rep.wire A) ⊗ₒ d.emb (B.rep.wire D)) (d.emb (B.rep.wire (A.prod D))) :=
  (d.emb.mul _ _).trans (d.emb.toAF.iso (B.rep.tensIso A D))

abbrev knot (A D : Lab B.K) :
    IsoA (t.baton a m A ⊗ₒ t.baton a m D) (t.baton a m (A.prod D)) :=
  (m.V.bconst d.A).toAF.iso (rope d A D)

variable {A D : Lab B.K}

abbrev turn (g : Lab.Gate A D) : IsoA (t.baton a m A) (t.baton a m D) :=
  (t.Demb a m).toAF.iso (B.rep.gate g)

omit [Serre.Available] [Brew] [Blend] in
private lemma unwind :
    (d.outpost.rep.tensIso A D).hom =
      (d.R.F.mul _ _).hom ≫ₐ d.R.F.map (rope d A D).hom := by
  rw [rope, IsoA.trans_hom, AF.map_seq, ← Mor.seq_assoc]
  rfl

variable {e : ℝ}

omit [Serre.Available] [Brew] [Blend] in
private lemma bow_i {I : Type} (x : CineCut d.outpost.rep I A e)
    (y : CineCut d.outpost.rep I D e) (he : 0 < e) (i : I) :
    x.box y i =
      ((eval d.R.F e).map (aid _ ≫ₐ (rope d A D).hom)).push
        ((gadget d.R.F he).rectangle (x i) (y i)) := by
  rw [Mor.aid_seq, CineCut.box, unwind, AF.map_seq, Mor.seq_push]
  rfl

abbrev Cellar (d : Place.Actual B p) (_a : Band (chart p)) (m : Cabin)
    (A : Lab B.K) (e : ℝ) :=
  CineCut d.outpost.rep (m.J × (chart p).Pt) A e

abbrev CabinCut (d : Place.Actual B p) (m : Cabin) (A : Lab B.K) (e : ℝ) :=
  CineCut d.outpost.rep m.J A e

abbrev splice (x : Cellar d a m A e) : t.Act a m A e := (t.scene a m).double.stitch x

abbrev flick (x : CabinCut d m A e) : t.EndWin a m A e := (t.scene a m).single.stitch x

lemma splice_box (x : Cellar d a m A e) (y : Cellar d a m D e) (he : 0 < e) :
    t.splice a m (x.box y) =
      ((eval (t.scene a m).act.F e).map (t.knot a m A D).hom).push
        ((gadget _ he).rectangle (t.splice a m x) (t.splice a m y)) :=
  (t.scene a m).double.bow (t.knot a m A D).hom he x y (x.box y) (bow_i x y he)

lemma splice_move (x : Cellar d a m A e) (g : Lab.Gate A D) :
    t.splice a m (x.move g) =
      ((eval (t.scene a m).act.F e).map (t.turn a m g).hom).push (t.splice a m x) :=
  (t.scene a m).double.push (t.turn a m g).hom x

lemma size_double (x : Cellar d a m A e) :
    x.size (m.V.prod a.g).ultra = rk (t.splice a m x) :=
  (t.scene a m).double.size_stitch (X := t.baton a m A) x

lemma loss_double (x y : Cellar d a m A e) :
    CineCut.loss (m.V.prod a.g).ultra x y = gap (t.splice a m x) (t.splice a m y) :=
  (t.scene a m).double.loss_stitch (X := t.baton a m A) x y

lemma splice_lower (x : Cellar d a m A e) {c : ℝ} (le : e ≤ c) :
    t.splice a m (x.lower le) = (up _ le).push (t.splice a m x) :=
  (t.scene a m).double.up_push (X := t.baton a m A) le x

lemma splice_raise (x : Cellar d a m A e) {c : ℝ} (le : e ≤ c) :
    t.splice a m (x.raise le) = (down _ le).pull (t.splice a m x) :=
  (t.scene a m).double.down_pull (X := t.baton a m A) le x

lemma flick_box (x : CabinCut d m A e) (y : CabinCut d m D e) (he : 0 < e) :
    t.flick a m (x.box y) =
      ((eval (t.scene a m).ends.F e).map (t.knot a m A D).hom).push
        ((gadget _ he).rectangle (t.flick a m x) (t.flick a m y)) :=
  (t.scene a m).single.bow (t.knot a m A D).hom he x y (x.box y) (bow_i x y he)

lemma flick_move (x : CabinCut d m A e) (g : Lab.Gate A D) :
    t.flick a m (x.move g) =
      ((eval (t.scene a m).ends.F e).map (t.turn a m g).hom).push (t.flick a m x) :=
  (t.scene a m).single.push (t.turn a m g).hom x

lemma size_single (x : CabinCut d m A e) :
    x.size m.V.ultra = rk (t.flick a m x) :=
  (t.scene a m).single.size_stitch (X := t.baton a m A) x

lemma loss_single (x y : CabinCut d m A e) :
    CineCut.loss m.V.ultra x y = gap (t.flick a m x) (t.flick a m y) :=
  (t.scene a m).single.loss_stitch (X := t.baton a m A) x y

lemma flick_lower (x : CabinCut d m A e) {c : ℝ} (le : e ≤ c) :
    t.flick a m (x.lower le) = (up _ le).push (t.flick a m x) :=
  (t.scene a m).single.up_push (X := t.baton a m A) le x

lemma flick_raise (x : CabinCut d m A e) {c : ℝ} (le : e ≤ c) :
    t.flick a m (x.raise le) = (down _ le).pull (t.flick a m x) :=
  (t.scene a m).single.down_pull (X := t.baton a m A) le x

lemma cost_double (x y : Cellar d a m A e) :
    CineCut.cost (m.V.prod a.g).ultra x y = dist (t.splice a m x) (t.splice a m y) :=
  congrArg₂ (· + ·) (t.loss_double a m x y) (t.loss_double a m y x)

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
