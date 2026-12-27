module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Renew
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Grate.Grate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.FixedBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.OnePlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LaunchInk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.FleetInk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Valid.Compass

/-!
# Fixed centre

A button from an expression at an atoll. For expressions at a
fixed centre, on templates:

* Back to raw bands at the giant with scalar regular entry.
* At every place in view, diagonal in template coordinates.

Use the global static lift of a generator and faithfulness at
the giant. No arity bounds needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer

open P4 OpenPort Invariant _root_.CategoryTheory CategoryTheory BSD.Bound Depth P3.Vol Log

variable {I : Type} {P : Probe} [P.Saturated] {W : Lat P} {B : Basin}

section
variable {X Y Z : Ocean W} (d : Port) {v : Place ℚ}

abbrev finHuge (m : X ⟶ Y) :=
  m.finiteMap (huge d) (by intro e; cases e)

abbrev Sheet (X Y : Ocean W) :=
  ∀ k l : ℝ, (X.band (huge d)).B k l ⟶ (Y.band (huge d)).B k l

/-- A static Atlantic lift, strict at the giant. -/
def BayStamp (f : wetL X v ⟶ wetL Y v) (s : Sheet d X Y) : Prop :=
  ∃ (m : X ⟶ Y) (h : (finHuge d m).Fits 1),
    f = (spill W).map (m.localMap v) ∧
    ∀ k l, s k l = (finHuge d m).app (h.refl k) (h.refl l)

namespace BayStamp

open Wide.Band.Hom

variable {d} {f f' : wetL X v ⟶ wetL Y v} {s s' : Sheet d X Y}
  {g : wetL Y v ⟶ wetL Z v} {t : Sheet d Y Z}

lemma unique (h : BayStamp d f s) (k : BayStamp d f' s')
    (e : ∀ i j, s i j = s' i j) : f = f' := by
  obtain ⟨m, a, rfl, u⟩ := h
  obtain ⟨n, b, rfl, w⟩ := k
  replace e : m = n := Atlantic.finite_ext _ _ (ext_strict a b (by
    intro i j
    rw [← u, ← w, e]))
  rw [e]

lemma reads {f : Surf d X Y} (h : BayStamp d f s) (k l : ℤ) :
    Reads (k:=k) (l:=l) (k':=k) (l':=l) f ((frost _).map (s k l)) := by
  obtain ⟨m, a, rfl, u⟩ := h
  rw [u]
  exact Fused.reads ⟨_, m.match_local _ _, rfl⟩ _ _

lemma id : BayStamp d (𝟙 (wetL X v)) (fun _ _ => 𝟙 _) :=
  ⟨𝟙 _, Fits.id _, ((spill W).map_id _).symm, fun _ _ => (app_id_self ..).symm⟩

lemma zero : BayStamp d (0 : wetL X v ⟶ wetL Y v) (fun _ _ => 0) :=
  ⟨0, Fits.zero _ _ _, ((spill W).map_zero ..).symm, fun _ _ => (app_zero ..).symm⟩

lemma comp (h : BayStamp d f s) (k : BayStamp d g t) :
    BayStamp d (f ≫ g) (fun i j => s i j ≫ t i j) := by
  obtain ⟨m, a, rfl, u⟩ := h
  obtain ⟨n, b, rfl, w⟩ := k
  refine ⟨m ≫ n, a.trans b, ((spill W).map_comp ..).symm, fun i j => ?_⟩
  beta_reduce
  rw [u, w]
  exact app_app ..

lemma add (h : BayStamp d f s) (k : BayStamp d f' s') :
    BayStamp d (f + f') (fun i j => s i j + s' i j) := by
  obtain ⟨m, a, rfl, u⟩ := h
  obtain ⟨n, b, rfl, w⟩ := k
  refine ⟨m + n, a.add b, ((spill W).map_add ..).symm, fun i j => ?_⟩
  beta_reduce
  rw [u, w]
  exact (app_add ..).symm

lemma neg (h : BayStamp d f s) : BayStamp d (-f) (fun i j => -s i j) := by
  obtain ⟨m, a, rfl, u⟩ := h
  refine ⟨-m, a.neg, ((spill W).map_neg ..).symm, fun i j => ?_⟩
  beta_reduce
  rw [u]
  exact (app_neg ..).symm

lemma congr (h : BayStamp d f s) (e : ∀ i j, s i j = s' i j) : BayStamp d f s' :=
  (show s = s' from funext fun i => funext (e i)) ▸ h

end BayStamp
end

section
open P3.Stars
variable {p : Aster ℝ Unit → Prop} {M : Type} {w : M → Window}
  {C : Type*} [Category* C] [Preadditive C] {X Y : Pond p w C}
  {a b : Slice.Test p}

lemma eval_naturality (f : X ⟶ Y)
    (q : Expr (Pond.Step p w) a b) :
    q.eval X.val ≫ f.app b = f.app a ≫ q.eval Y.val := by
  apply Expr.naturality_of_all X.val q Y.val f.app
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · suffices ∀ (r : Word (Pond.Step p w) a b), r.All _ from fun _ _ => this _
    clear q
    intro r
    induction r with
    | nil => trivial
    | snoc r e ih => exact ⟨ih, f.naturality e⟩
end

namespace Atoll
variable (D : Atoll B)

abbrev stone := Grate.stone D

@[reducible] def holm (Y : Primary) (a : D.Test) : Ocean B.R.W :=
  ((D.stone a).prim Y).pool

section
variable {Y : Primary} {a b : D.Test}

@[reducible] def link (y : D.Lit Y) (q : Expr D.Step a b) :
    Linker D.d (D.holm Y a) (D.holm Y b) where
  port := q.eval (D.c.pmY ⟨Y, y⟩).val
  spot v := q.eval (D.c.pmL Y v).val
  nat v := eval_naturality (D.c.pmProj ⟨Y, y⟩ v) q

section
variable {c : Cove B} {a b : c.Test}
private lemma tintL (Y : Primary) (v) (q : Expr c.Step a b) :
    PMInk B.toContext (deckL c Y v a) (deckL c Y v b) (q.eval (c.pmL Y v).val) :=
  pmInk_expr _ (deckL_over c Y v) (pmL_ink c Y v) q

private lemma tintY (Y : Entries c.S) (q : Expr c.Step a b) :
    PMInk B.toContext (seatTag c Y a) (seatTag c Y b) (q.eval (c.pmY Y).val) :=
  pmInk_expr _ (seat_over c Y) (pmY_ink c Y) q
end

lemma tint_link (q : Expr D.Step a b) (y : D.Lit Y) : Tinge (D.link y q) :=
  ⟨fun v => tintL (c:=D.c) Y v q, tintY (c:=D.c) ⟨Y, y⟩ q⟩

@[reducible] def button (q : Expr D.Step a b) :
    Button D.d (D.stone a) (D.stone b) where
  coeff y := D.link y q
  tint y := D.tint_link q y
  square {Y} _ := eval_naturality (D.c.pmBeta Y) q

lemma via (h : a ≤ b) : (D.stone a).X.Via (D.stone b).X :=
  B.rock_via (a:=D.c.bay a) (b:=D.c.bay b) h

end
variable (x : ℝ)

@[reducible] def rack : Rack := ⟨B.model.axes, D.h, x⟩

lemma dock : Rack.Dock B.toContext (D.rack x) D.d.giant D.c.paddle where
  axes := .rfl
  short := D.le.trans D.d.giant_large.le
  away _ h := giant_ne_two D.d (congrArg Place.size h.symm)

lemma rack_le : (D.rack x).domain ≤ D.c.domain := fun _ h => h.1

abbrev Cell := (D.rack x).Test
abbrev CellStep := Pond.Step (D.rack x).domain D.c.W

variable {x}

@[reducible] def afloat (a : D.Cell x) : D.Test :=
  a.incl (D.rack_le _)

@[reducible] def moor (a : D.Test) (h : a.center = x) : D.Cell x :=
  ⟨a.val, a.property, h⟩

@[reducible] def ride {a b : D.Cell x} (e : D.CellStep x a b) :
    D.Step (D.afloat a) (D.afloat b) :=
  e.restrict (D.rack_le _)

lemma same (a b : D.Cell x) : (D.afloat a).center = (D.afloat b).center :=
  (Rack.Test.root a).trans (Rack.Test.root b).symm

lemma inner : (D.rack x).domain ≤ B.stars.Valid :=
  (D.rack_le _).trans D.c.domain_le

variable (x) (A : Coeff) (v : places D.d)

@[reducible] def shade (k l) := (D.dock x).fixed 1 k l
@[reducible] def hue (k l) := (D.dock x).fixed (Rack.Dock.glass A) k l

variable {x} {a b : D.Cell x}

abbrev boat (a : D.Cell x) := D.stone (D.afloat a)
abbrev boatPool (a : D.Cell x) := D.holm (.template A) (D.afloat a)

abbrev Signs (e : D.CellStep x a b) :=
  BayStamp D.d ((D.c.pmL (.template A) v).step (D.ride e))
    (X:=D.boatPool A a) (Y:=D.boatPool A b)
    (fun k l => (D.hue x A k l).step e)

lemma sign_rep (e : D.CellStep x a b)
    {m : D.boatPool A a ⟶ D.boatPool A b}
    (r : ((D.c.bare (.template A)).step (D.ride e)).Rep m)
    (h : (finHuge D.d m).Fits 1)
    (hue : ∀ k l, (D.hue x A k l).step e = (finHuge D.d m).app (h.refl k) (h.refl l)) :
    D.Signs A v e := by
  refine ⟨m, h, ?_, hue⟩
  refine ((D.c.keepL _ _).twist_step_same (D.ride e) (D.same a b)).trans ?_
  rw [D.c.pondL_step, archL_eq _ (D.c.good _ _) r]
  rfl

lemma sign_arr (h : a ≤ b) : D.Signs A v (.arr h) :=
  D.sign_rep A v (.arr h)
    ((D.boat a).valid.rep_ferry (D.boat b).valid
      (D.via (a:=D.afloat a) (b:=D.afloat b) h)
      (A:=.template A) (.inr A.kTrivial_template))
    ((D.dock x).clear (Rack.Dock.glass A) h)
    (fun _ _ => rfl)

lemma sign_cut (a : D.Cell x) (s) (hs : IsSector a.face s) :
    D.Signs A v (a:=a) (b:=a) (.cut s hs) :=
  D.sign_rep A v (.cut s hs)
    ((D.boat a).valid.rep_prism (.template A) s 0)
    (((D.dock x).valid (Rack.Dock.glass A) a).prism_strict
      ((D.dock x).shortAt _ a) s)
    (fun _ _ => rfl)

lemma sign_inv (s) (h : a.Clip b s) : D.Signs A v (.inv s h) :=
  D.sign_rep A v (.inv s h)
    ((D.boat a).valid.rep_unclipShip (D.boat b).valid
      (.template A) (B.rock_clip (h.incl D.inner)) 0)
    (((D.dock x).valid (Rack.Dock.glass A) a).unclip_strict ((D.dock x).valid _ b)
      (Rack.pier_clip _ _ h) ((D.dock x).shortAt _ a))
    (fun _ _ => rfl)

lemma sign_remove (m : D.c.M) (i j) (h : a.Cover b i j (D.c.W m)) :
    D.Signs A v (.remove m i j h) :=
  D.sign_rep A v (.remove m i j h)
    ((B.cRemove (.template A) (D.c.paddle m) (h.incl D.inner)).rep 0)
    ((D.dock x).clear_remove (Rack.Dock.glass A) m h)
    (fun _ _ => rfl)

lemma sign (e : D.CellStep x a b) : D.Signs A v e := by
  cases e with
  | arr h => exact D.sign_arr A v h
  | cut s hs => exact D.sign_cut A v _ s hs
  | inv s h => exact D.sign_inv A v s h
  | remove m i j h => exact D.sign_remove A v m i j h

abbrev raft (q : Expr (D.CellStep x) a b) : Expr D.Step (D.afloat a) (D.afloat b) :=
  q.reindex D.afloat D.ride

abbrev mark (q : Expr (D.CellStep x) a b) := D.button (D.raft q)

lemma raft_single (e : D.CellStep x a b) :
    D.raft (.single e) = .single (D.ride e) := rfl

abbrev floatVal (x) (A : Coeff) (v : places D.d) :=
  Word.Val.pre (D.afloat (x:=x)) D.ride (D.c.pmL (.template A) v).val

lemma stamp_word (p : Word (D.CellStep x) a b) :
    BayStamp D.d (X:=D.boatPool A a) (Y:=D.boatPool A b)
      (p.eval (D.floatVal x A v)) (fun k l => p.eval (D.hue x A k l).val) := by
  induction p with
  | nil => exact BayStamp.id
  | snoc _ e ih => exact ih.comp (D.sign A v e)

lemma stamp_eval (q : Expr (D.CellStep x) a b) :
    BayStamp D.d (X:=D.boatPool A a) (Y:=D.boatPool A b)
      (q.eval (D.floatVal x A v)) (fun k l => q.eval (D.hue x A k l).val) := by
  induction q using Multiset.induction with
  | empty => simp only [Expr.eval_zero]; exact BayStamp.zero
  | cons b q ih =>
    simp only [Expr.eval_cons]
    rcases b with ⟨_ | _, p⟩
    · exact (D.stamp_word A v p).neg.add ih
    · exact (D.stamp_word A v p).add ih

lemma stamp (q : Expr (D.CellStep x) a b) :
    BayStamp D.d ((D.mark q).tread v A) (fun k l => q.eval (D.hue x A k l).val) := by
  change BayStamp D.d (X:=D.boatPool A a) (Y:=D.boatPool A b)
    ((D.raft q).eval (D.c.pmL (.template A) v).val) _
  rw [raft, Expr.eval_reindex]
  exact D.stamp_eval A v q

lemma stamp_col (a : D.Cell x) (i : A.ι) :
    BayStamp D.d ((D.boat a).col v A i) (fun k l => ((D.dock x).bettiCol A i k l).app a) :=
  let m := (D.boat a).copy D.d A
  ⟨(m.cs i).sail, m.cf i _, rfl, fun _ _ => rfl⟩

lemma stamp_row (a : D.Cell x) (i : A.ι) :
    BayStamp D.d ((D.boat a).row v A i) (fun k l => ((D.dock x).bettiRow A i k l).app a) :=
  let m := (D.boat a).copy D.d A
  ⟨(m.rs i).sail, m.rf i _, rfl, fun _ _ => rfl⟩

lemma cancel (a : D.Cell x) (i : A.ι) (k l) :
    ((D.dock x).bettiCol A i k l).app a ≫ ((D.dock x).bettiRow A i k l).app a = 𝟙 _ := by
  let m := (D.boat a).copy D.d A
  have e := m.orth i i
  rw [ite_eq_left rfl] at e
  exact Wide.Band.Hom.app_cancel
    (m:=(m.col i).localMap (huge D.d)) (r:=(m.row i).localMap (huge D.d))
    (congrArg (fun t => t.localMap (huge D.d)) e)
    ((m.cf i _).refl k) ((m.cf i _).refl l) ((m.rf i _).refl k) ((m.rf i _).refl l)

lemma run_col (q : Expr (D.CellStep x) a b) (i : A.ι) :
    BayStamp D.d ((D.boat a).col v A i ≫ (D.mark q).tread v A)
      (fun k l => q.eval (D.shade x k l).val ≫ ((D.dock x).bettiCol A i k l).app b) :=
  ((D.stamp_col A v a i).comp (D.stamp A v q)).congr
    (fun _ _ => (eval_naturality ((D.dock x).bettiCol A i _ _) q).symm)

lemma stamp_scalar (q : Expr (D.CellStep x) a b) :
    BayStamp D.d (((D.mark q).scalar 1).spot v) (fun k l => q.eval (D.shade x k l).val) := by
  change BayStamp D.d ((D.boat a).col v regular (eye 1) ≫
    (D.mark q).tread v regular ≫ (D.boat b).row v regular (eye 1)) _
  rw [← Category.assoc]
  refine ((D.run_col regular v q (eye 1)).comp (D.stamp_row regular v b (eye 1))).congr ?_
  intro k l
  rw [Category.assoc, D.cancel]
  exact Category.comp_id _

lemma diagonal (q : Expr (D.CellStep x) a b) : (D.mark q).Diagonal :=
  ⟨fun v A i =>
    (D.run_col A v q i).unique ((D.stamp_scalar v q).comp (D.stamp_col A v b i))
      (fun _ _ => rfl)⟩

lemma reads (q : Expr (D.CellStep x) a b) (k l : ℤ) :
    Reads (k:=k) (l:=l) (k':=k) (l':=l) (((D.mark q).scalar 1).spot (base D.d))
      ((frost _).map (q.eval (D.shade x k l).val)) :=
  (D.stamp_scalar (base D.d) q).reads k l

end Atoll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
