module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz.WPPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Invoice.BillRow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardPolar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize

/-!

# Finite law of polarization

Both directions; movement is needed with backdrop.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Spool Bead

variable {C : Context} {W : WX C}

namespace Spool
variable {g : Glass C.R} {d : W.T} {x y z : W.Tray} {A B D : W.vpG g}
variable (a : Spool g x d A) (b : Spool g y d B) (c : Spool g z d D) (i : W.α)

def mark (f : x.slotG g ⟶ y.slotG g) := page i (a.ink b f)

lemma mark_comp (f : x.slotG g ⟶ y.slotG g) (h : y.slotG g ⟶ z.slotG g) :
    a.mark c i (f ≫ h) = b.mark c i h * a.mark b i f := by
  unfold mark
  rw [ink_comp a b c,page_comp]

lemma mark_cast (k : g.Over) (f : x.slotG g ⟶ y.slotG g) :
    (a.more k).mark (b.more k) i (x.castHom y g k f) = (a.mark b i f).map k.f := by
  rw [mark,ink_cast]; rfl

lemma mark_sum {ι : Type*} (s : Finset ι) (f : ι → (x.slotG g ⟶ y.slotG g)) :
    a.mark b i (∑ j ∈ s, f j) = ∑ j ∈ s, a.mark b i (f j) := by
  let F := sectionsFunctor W.I _ (Obj (W.vpG g)) ⋙ (evaluation W.T _).obj d
  change ((VP.eval i).map (a.rep.send b.rep (F.map (∑ j ∈ s, f j)))).matrix = _
  erw [F.map_sum, RepBy.send_sum, Functor.map_sum, Raw.matrix_sum]; rfl

lemma mark_after (k : g.Over)
    (f : x.slotG (g.trans k) ⟶ y.slotG (g.trans k)) (h : y.slotG g ⟶ z.slotG g) :
    ((b.mark c i h).map k.f) * (a.more k).mark (b.more k) i f =
      (a.more k).mark (c.more k) i (f ≫ y.castHom z g k h) := by
  rw [mark_comp _ (b.more k), mark_cast]

end Spool

lemma eval_cast {ps : List (Cut W.T)} {x y : W.α → Wrd W.I}
    (g : Glass C.R) (k : g.Over) (f : ∀ i, WOp (x i) (y i)) :
    (W.shelf ps x).castHom (W.shelf ps y) g k (W.evalG0 g ps f) =
      W.evalG0 (g.trans k) ps f := by
  rw [evalG0, Tray.castSat_nat]
  exact congrArg (fun z => z.nat) (cast_evalG g k)

namespace Waltz
open scoped ObjLinear
variable (w : W.Waltz) (t : W.b.Bounded)
variable (X Y Z : Primary) (j : w.Ticket X)
variable (f : X.obj.tensor Y.obj ⟶ Z.obj) (r : Z.obj ⟶ X.obj.tensor Y.obj)
variable (i : W.α) (p : Nat.Primes)
local notation "k" => Glass.ratTowerPlus _ p
local notation "AQ" => Glass.rat C.R
local notation "fg" => Glass.towerPlus C.R p

lemma wpWorks : W.station.Has [] 0 (w.wOp X Y Z f) := by
  let h := W.works_polar X Y Z w.b.y (fun _ => w.b.c) f w.l (Bound.Lin.const ..)
  have e := h.has
  rw [Gate.cuts_glob] at e
  exact e

include t in
lemma wpEval_eq (g : Glass C.R) : w.wpEval X Y Z f g = W.evalG0 g w.ps (w.wOp X Y Z f) :=
  congrArg (fun z => z.nat) <|
    runG_eq g (w.wpWorks X Y Z f)
      ((w.tagR.ward t).orderly (w.ledge_blank X Y).valid)
      ((w.tagR.ward t).orderly (w.dst_blank Z).valid)

lemma pairCol_move (x y) :
    w.pairCol t p X Y x y ≫ j.movePlus (w.backdrop Y) p =
      (w.tagR.ward t).product X Y p x y := by
  rw [pairCol,leftCol]
  erw [Category.assoc, j.move_col (w.backdrop Y) (w.tagL.ward t) (w.tagR.ward t) p]

lemma wp_col (x y z) (h : Polar.Combines X Y Z p f x y z) :
    w.pairCol t p X Y x y ≫
      (w.joint X Y).castHom (w.dst Z) AQ k (w.wp X Y Z j f) =
      w.rightCol t p Z z := by
  erw [wp,w.wpEval_eq t,Tray.castHom_comp _ (w.ledge X Y)]
  conv_lhs => rhs; rhs; erw [eval_cast AQ k (w.wOp X Y Z f)]
  erw [← Category.assoc]
  conv_lhs => lhs; erw [w.pairCol_move t X Y j]
  exact (w.tagR.ward t).polar X Y Z f p x y z h

local notation "A" => Functor.obj (rho C p) (Bead.S (w.a.bead i) w.a.n)
local notation "ax" => Bead.jetD (w.a.bead i) X p w.a.n
local notation "by'" => Bead.jetD (w.b.bead i) Y p w.b.n
local notation "bz" => Bead.jetD (w.b.bead i) Z p w.b.n

include t in
lemma wp_finite (x y z) (h : Polar.Combines X Y Z p f x y z) :
    ((w.wpMatrix X Y Z j f i).map (C.R.af p)) *
      mkron ((ax).col x).matrix ((by').col y).matrix =
      mkron (A).proj ((bz).col z).matrix := by
  rw [← w.page_pair t, ← w.page_right t]
  refine (mark_after w.floorGauge (w.both X Y) (w.right Z) i k
    (w.pairCol t p X Y x y) (w.wp X Y Z j f)).trans ?_
  rw [w.wp_col t X Y Z j f p x y z h]
  rfl

/-! Reverse, at bounded budget. -/

abbrev coOp : ∀ i, WOp ((w.dst Z).w i) ((w.ledge X Y).w i) :=
  fun _ => WOp.copolar X Y Z w.b.y w.b.c r

abbrev coEval (g : Glass C.R) :=
  W.evalG0 g w.ps (w.coOp X Y Z r)

def moveBack : (w.ledge X Y).slotG AQ ⟶ (w.joint X Y).slotG AQ :=
  letI := j.isIso_move (w.backdrop Y) t
  inv (j.move (w.backdrop Y))

lemma moveBack_pair (x y) :
    (w.tagR.ward t).product X Y p x y ≫
      (w.ledge X Y).castHom (w.joint X Y) AQ k (w.moveBack t X Y j) =
      w.pairCol t p X Y x y := by
  rw [← w.pairCol_move t X Y j, Category.assoc, Invoice.movePlus]
  have := j.isIso_move (w.backdrop Y) t
  conv_lhs =>
    rhs
    erw [← (w.joint X Y).castHom_comp (w.ledge X Y) (w.joint X Y), moveBack,
      IsIso.hom_inv_id, Tray.castHom_id]
  exact Category.comp_id _

def coWP : (w.dst Z).slotG AQ ⟶ (w.joint X Y).slotG AQ :=
  w.coEval X Y Z r AQ ≫ w.moveBack t X Y j

abbrev coMatrix (i : W.α) :
    Matrix
      (((w.a.bead i).D X w.a.n).shape * ((w.b.bead i).D Y w.b.n).shape : Log.Shape)
      (((w.a.bead i).S w.a.n).shape * ((w.b.bead i).D Z w.b.n).shape : Log.Shape)
      C.R.W.AQ :=
  (w.right Z).mark (w.both X Y) i (w.coWP t X Y Z j r)

variable (z : Z.dR p) {ι : Type*} [Fintype ι] (x : ι → X.dR p) (y : ι → Y.dR p)
variable (h : Polar.Disperses X Y Z p r z x y)

include h

lemma coWP_col :
    w.rightCol t p Z z ≫
      (w.dst Z).castHom (w.joint X Y) AQ k (w.coWP t X Y Z j r) =
      ∑ s, w.pairCol t p X Y (x s) (y s) := by
  rw [coWP,Tray.castHom_comp _ (w.ledge X Y)]
  conv_lhs => rhs; lhs; erw [coEval,eval_cast AQ k (w.coOp X Y Z r)]
  rw [← Category.assoc]
  conv_lhs =>
    lhs
    erw [rightCol, (w.tagR.ward t).copolar X Y Z r p z x y h]
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun s _ => w.moveBack_pair t X Y j p (x s) (y s)

lemma coWP_finite :
    ((w.coMatrix t X Y Z j r i).map (C.R.af p)) * mkron (A).proj ((bz).col z).matrix =
      ∑ s, mkron ((ax).col (x s)).matrix ((by').col (y s)).matrix := by
  rw [← w.page_right t]
  refine (mark_after w.floorGauge (w.right Z) (w.both X Y) i k
    (w.rightCol t p Z z) (w.coWP t X Y Z j r)).trans ?_
  rw [w.coWP_col t X Y Z j r p z x y h, mark_sum]
  exact Finset.sum_congr rfl fun s _ => w.page_pair t i p X Y (x s) (y s)

end Waltz
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
