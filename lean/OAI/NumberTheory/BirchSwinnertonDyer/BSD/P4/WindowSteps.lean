module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PtZone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Flex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.XAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NilSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ProbeOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Coherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Mirror.MirrorTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SamePush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound

/-!
# The raw leg scan and step comparisons

This implements leg frames and the step transactions.

* `rawLayer`, `rawFrame`: raw model (before passing to Glass) and
  the sliced frames via canonical coats.
* `Leg.Cover`: stripping respects probe comparisons. Including
  stacking (for later use).
* `Step.Sees` through `exists_trace`: build step transaction. Use
  a point relation requiring the correct sensor behavior;
  realize on each slice via the ordinary transaction.
* `probeTxn_refl`, `probeTxn_trans`: probe coherence.
* `Step.rawTxn`: choose the transaction. Prove coherence by
  probe tests.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

/-! ## Raw model -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {C : Context} {W V U : WX C}

abbrev rawX (W : WX C) (x : W.α → Wrd W.I) : Room C.R W.B W.dial :=
  C.Xleg W.b W.B x

variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I}

noncomputable opaque rawPack (hx : W.Valid x) :
    {F : Model.LegScan (W.rawX x) x // C.model.Layered F} :=
  let h : ∃ F : Model.LegScan (W.rawX x) x, C.model.Layered F := by
    unfold rawX
    rw [C.Xleg_eq]
    exact (C.model.legPack ..).property hx
  ⟨_, h.choose_spec⟩

/-- Leg model tests before passing to Glass. -/
def rawScan (hx : W.Valid x) : Model.LegScan (W.rawX x) x :=
  (rawPack hx).val

lemma rawLayer (hx : W.Valid x) : C.model.Layered (rawScan hx) :=
  (rawPack hx).property

def Step.Traces (s : W.Step V) (hx : W.Valid x) (e : s.word x = y)
    (T : Txn (Obj.change s.pull) s.tm (W.rawX x) (V.rawX y)) : Prop :=
  ∀ (hy : V.Valid y) (q : V.Probe) (v : Pt (W.rawX x)),
    ((rawScan hy).test q).pt (T.pt v) =
    (s.probeTxn q e).pt (((rawScan hx).test (s.probe q)).pt v)

end BSD.P4.WX

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {C : Context} (W : WX C) {w : W.α → Wrd W.I}

theorem rawFrame (hw : W.Valid w) :
    let f := Leg.sliceMargin hw.ctrl C.model.cost (b := W.b)
    LegTwist.SliceFrame (RΓ (W.rawX w)) f f FrameRule := by
  intro f l
  let := Fintype.ofFinite W.I
  let s := Coat.ofLegs l
  have h := s.valid hw
  rw [show f l = h.margin from funext fun j =>
      Ctrl.ext (funext fun i => (Coat.margin_ofLegs ..).symm)]
  exact (C.model.frame h).rel
    (.iso (RΓiso ((rawLayer hw).sheet (.basic s _) h).iso))

end BSD.P4.WX

/-! ## Cover changes and probe comparisons -/

namespace BSD.P4.Leg.Cover

open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat
open scoped Kronecker

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {α β I J K : Type} {b : Budget α} {c : Budget β}
variable {x y : α → Wrd I} {z : α → Wrd J}
variable (s : Cover b x y)

def feeAt (p : Nat.Primes) (i : α) : STw p I :=
  STw.ofTT p (s.fee.eval i)

lemma feeAt_pull (r : β → α) (h : (b.comp r).LinLe c) (i) :
    (s.pull r h).feeAt p i = s.feeAt p (r i) := rfl

lemma feeAt_reaxis (σ : I ↪ K) (i) :
    LegTwist.extendHom σ (s.feeAt p i) = (s.reaxis σ).feeAt p i := by
  unfold feeAt
  simp
  rw [Satin.legs_reaxis _ _ σ.injective]
  apply LegTwist.ext
  · simp
  · rfl

lemma testMat_strip (i) (p : Nat.Primes) (n) (g) :
    (s.strip i).testMat p n g = Satin.perm _ (s.e i) := by
  ext a k
  by_cases h : a = s.e i k <;> simp [WOp.testMat, mat_strip, Satin.perm_apply, h]

variable [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable (S : Sense R p I) {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

lemma pt_red {m} (h : m ≤ S.n) (i) (v : Pt (S.X (y i))) :
    (S.red h (x i)).pt ((s.change i S).pt v) =
      (s.change i (S.withN m)).pt ((S.red h (y i)).pt v) := by
  refine Pt.eq_of_le ?_ (by simp)
  have f := s.keyed_strip i p
  have t := S.pt_eval_red_le h (by simp) (Txn.nil_descends _) (Txn.nil_descends _)
    (r := .glob) (by simp) (by simp) (by simp)
    (f.avail.ready _) (f.avail.ready _)
    (f.single.fits (by simp)) (f.single.fits (by simp))
    (fun _ _ => rfl) f.cost f.cost le_rfl v
  rw [Txn.nil_qslot, Txn.nil_qslot] at t
  exact t

lemma pt_grow (r : β → α) (hr : (b.comp r).LinLe c)
    (e : I ↪ K) (h : S.B.Sub e C) (i) (v : Pt (S.X (y (r i)))) :
    (S.grow e h (x (r i))).pt ((s.change _ S).pt v) =
      (((s.pull r hr).reaxis e).change i (S.withB C)).pt
        ((S.grow e h (y (r i))).pt v) := by
  have f := s.keyed_strip (r i) p
  have g := ((s.pull r hr).reaxis e).keyed_strip i p
  have deg := (s.pull r hr).feeAt_reaxis (p := p) e i
  rw [feeAt_pull] at deg
  unfold feeAt at deg
  apply Pt.eq_of_le
  · have t := S.pt_eval_grow_le e h (by simp) (Txn.nil_descends _) (Txn.nil_descends _)
      (r := .glob) (by simp) (by simp) (by simp)
      (f.avail.ready _) (g.avail.ready _)
      (f.single.fits (by simp)) (g.single.fits (by simp))
      (by intro _ _; erw [testMat_strip, testMat_strip, e_reaxis, e_pull])
      f.cost g.cost deg.le v
    rw [Txn.nil_qslot, Txn.nil_qslot] at t
    exact t
  · simp only [Txn.deg_pt, Sat.deg_pt, TMap.add]
    rw [← deg]; rfl

lemma pt_trans {u : α → Wrd I} (t : Cover b y u) (i) (v : Pt (S.X (u i))) :
    (s.change i S).pt ((t.change i S).pt v) = ((s.trans t).change i S).pt v := by
  have f := s.keyed_strip i p
  have g := t.keyed_strip i p
  change (f.act S []).pt ((g.act S []).pt v) = _
  rw [← Sat.pt_comp, ← WOp.Keyed.act_comp S [] g f]
  refine (g.comp f).pt_eq (S := S) ((s.trans t).keyed_strip i p) (by simp) rfl
    ?_ (by simp [mat_strip]) v
  rw [← map_add]
  congr 1
  simp [add_comm]

variable (e : I ↪ K) (l : J ↪ K) (h : S.B.Sub e C) (k : B.Sub l C) (hd : Disjoint S.B.s B.s)

lemma pt_left (z : α → Wrd J) (i) (v : Pt (S.X (y i))) (w : Pt ((S.withB B).X (z i))) :
    (S.stack e l h k hd (x i) (z i)).pt ((s.change i S).pt v) w =
      (((s.reaxis e).right (fun j => (z j).reaxis l)).change i (S.withB C)).pt
        ((S.stack e l h k hd (y i) (z i)).pt v w) := by
  have f := s.keyed_strip i p
  have g := ((s.reaxis e).right (fun j => (z j).reaxis l)).keyed_strip i p
  have deg := s.feeAt_reaxis (p := p) e i
  apply Pt.eq_of_le
  · have a := S.pt_eval_stack_left_le e l h k hd (z := z i)
      (by simp) (by simp) (Stack.nil_descends _) (Stack.nil_descends _)
      (r := .glob) (by simp) (by simp) (by simp)
      (f.avail.ready _) (g.avail.ready _)
      (f.single.fits (by simp)) (g.single.fits (by simp))
      (by
        intro _ _
        erw [testMat_strip, testMat_strip, e_right, e_reaxis,
          ← Satin.perm_kronecker_perm, Satin.perm_refl]) f.cost g.cost deg.le v w
    rw [Stack.nil_qslot, Stack.nil_qslot] at a
    exact a
  · simp only [Stack.deg_pt, Sat.deg_pt, TMap₂.add₁]
    exact congrArg (_ + ·) deg

lemma pt_right {x y : α → Wrd J} (s : Cover b x y) (z : α → Wrd I) (i)
    (v : Pt ((S.withB B).X (y i))) (w : Pt (S.X (z i))) :
    (S.stack e l h k hd (z i) (x i)).pt w ((s.change i (S.withB B)).pt v) =
      (((s.reaxis l).left (fun j => (z j).reaxis e)).change i (S.withB C)).pt
        ((S.stack e l h k hd (z i) (y i)).pt w v) := by
  have f := s.keyed_strip i p
  have g := ((s.reaxis l).left (fun j => (z j).reaxis e)).keyed_strip i p
  have deg := s.feeAt_reaxis (p := p) l i
  apply Pt.eq_of_le
  · have a := S.pt_eval_stack_right_le e l h k hd (z := z i)
      (by simp) (by simp) (Stack.nil_descends _) (Stack.nil_descends _)
      (r := .glob) (by simp) (by simp) (by simp)
      (f.avail.ready _) (g.avail.ready _)
      (f.single.fits (by simp)) (g.single.fits (by simp))
      (by
        intro _ _
        erw [testMat_strip, testMat_strip, e_left, e_reaxis,
          ← Satin.perm_kronecker_perm, Satin.perm_refl]) f.cost g.cost deg.le v w
    rw [Stack.nil_qslot, Stack.nil_qslot] at a
    exact a
  · simp only [Stack.deg_pt, Sat.deg_pt, TMap₂.add₂]
    exact congrArg (_ + ·) deg

variable {u : α → Wrd J}

def pair (t : Cover b z u) :
    Cover b (fun i => (x i).reaxis e * (z i).reaxis l)
      (fun i => (y i).reaxis e * (u i).reaxis l) :=
  ((s.reaxis e).right _).trans ((t.reaxis l).left _)

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K] in
@[simp] lemma pair_coat (t : Cover b z u) :
    (s.pair e l t).toCoat = (s.toCoat.reaxis e).mul (t.toCoat.reaxis l) := rfl

lemma pt_stack (t : Cover b z u) (i) (v : Pt (S.X (y i))) (w : Pt ((S.withB B).X (u i))) :
    (S.stack e l h k hd (x i) (z i)).pt ((s.change i S).pt v) ((t.change i (S.withB B)).pt w) =
      ((s.pair e l t).change i (S.withB C)).pt
        ((S.stack e l h k hd (y i) (u i)).pt v w) := by
  rw [pt_left, pt_right, pt_trans]
  rfl

end BSD.P4.Leg.Cover

/-! ## Step transaction construction -/

namespace BSD.P4.WX.Step

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {C : Context} {W V U : WX C}

variable (s : W.Step V)
variable {x y : W.α → Wrd W.I} (hx : W.Valid x)

/-- Desired point behavior for stepping. -/
def Sees (a : Pt (W.rawX x)) (b : Pt (V.rawX (s.word x))) : Prop :=
  ∀ q,
    ((rawScan (s.valid hx)).test q).pt b =
    (s.probeTxn q (x := x) rfl).pt (((rawScan hx).test (s.probe q)).pt a)

lemma sees_consistent : Pt.Consistent (s.Sees hx) := by
  intro a b a' b' r r' ha hb
  apply (rawScan (s.valid hx)).le_pt hb
  intro q
  rw [r q, r' q]
  exact Txn.pt_mono _ (Txn.pt_mono _ ha)

/-- Carry the cover along the step. -/
def sendCover (c : Cover W.b x y) : Cover V.b (s.word x) (s.word y) :=
  (c.pull s.r s.linLe).reaxis s.e

variable (c : Cover W.b x y) (hy : W.Valid y)

lemma sees_sheet (a : Pt (C.model.X W.b W.B y)) :
    s.Sees hx (((rawLayer hx).sheet c hy).pt a)
      (((rawLayer (s.valid hx)).sheet (s.sendCover c) (s.valid hy)).pt
        ((C.model.grow hy s.r s.linLe s.e s.sub V.allows).pt a)) := by
  intro q
  rw [(rawLayer (s.valid hx)).shows _ _ q, (rawLayer hx).shows _ _ (s.probe q)]
  erw [C.model.grow_test hy s.r s.linLe s.e s.sub V.allows q a]
  exact (c.pt_grow (s.probe q).sense s.r s.linLe s.e (s.probe_sub q) q.i _).symm

include hy in
lemma realizes_sheet (d) :
    Txn.Realizes (Obj.change s.pull) (s.Sees hx) (LegTwist.slice c.legs d)
      (s.tm (LegTwist.slice c.legs d)) :=
  ((rawLayer hx).sheet c hy).realizes_txn _ _ (s.sees_sheet hx c hy) d

lemma exists_trace {u} (e : s.word x = u) :
    ∃ T, s.Traces hx e T := by
  subst u
  have rays : s.tm.Rays W.dial.rays V.dial.rays :=
    (LegTwist.reindexMap_rays s.r s.linLe).trans (LegTwist.inflateTMap_rays _ _ _)
  have pm := (rawScan hx).pm
  obtain ⟨T, h⟩ := Txn.lift_pt (Obj.change s.pull) s.tm rays
    pm.toIsWeak (rawScan (s.valid hx)).pm.toIsWeak pm.conc_high pm.spannedHigh
    _ (s.sees_consistent hx)
    (fun d => s.realizes_sheet hx (.basic (Coat.ofLegs d.leg) _) ((Coat.ofLegs _).valid hx) d.twist)
  exact ⟨T, fun _ q v => h v q⟩

end BSD.P4.WX.Step

/-! ## Step coherence on probes -/

namespace BSD.P4

namespace Sense

open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}
variable {x : Wrd I} {y : Wrd J} {z : Wrd K}

lemma pt_growTo (e : I ↪ J) (h : S.B.Sub e B) (a : x.reaxis e = y) (v : Pt (S.X x)) :
    (S.growTo e h a).pt v =
      (a ▸ (S.grow e h x).pt v : Pt ((S.withB B).X y)) := by
  subst y; rfl

lemma growTo_self (e : I ↪ I) (h : S.B.Sub e S.B) (a : x.reaxis e = x)
    (v : Pt (S.X x)) : (S.growTo e h a).pt v = v := by
  rw [pt_growTo]
  exact Mirror.eq_cast a (S.grow_self h v)

lemma growTo_trans {e f g} (h : S.B.Sub e B) (k : B.Sub f C) (l : S.B.Sub g C)
    (a : x.reaxis e = y) (b : y.reaxis f = z) (c : x.reaxis g = z) (v : Pt (S.X x)) :
    (S.growTo g l c).pt v =
      ((S.withB B).growTo f k b).pt ((S.growTo e h a).pt v) := by
  subst y; cases b -- check orientation
  rw [pt_growTo]
  exact Mirror.eq_cast c (S.grow_trans h k l v).symm

end Sense

namespace WX.Step

open P2

variable {C : Context} {W V U : WX C}
variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I} {z : U.α → Wrd U.I}

abbrev probePT (s : W.Step V) (q : V.Probe) (a : s.word x = y) :=
  (s.probeTxn q a).pt

lemma probeTxn_refl (q : W.Probe) (a : (refl W).word x = x)
    (v : Pt (q.sense.X (x q.i))) :
    (refl W).probePT q a v = v :=
  q.sense.growTo_self _ _ _ v

lemma probeTxn_trans (s : W.Step V) (t : V.Step U) (q : U.Probe)
    (a : s.word x = y) (b : t.word y = z) (c : (s.trans t).word x = z)
    (v : Pt ((s.probe (t.probe q)).sense.X (x (s.r (t.r q.i))))) :
    (s.trans t).probePT q c v =
      (t.probeTxn q b).pt ((s.probeTxn (t.probe q) a).pt v) :=
  Sense.growTo_trans _ _ _ _ _ _ _ _

end WX.Step
end BSD.P4

end
end

public section
noncomputable section

/-! ## Choice and laws -/

namespace BSD.P4.WX.Step

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {C : Context} {W V U : WX C}

variable (s : W.Step V) (t : V.Step U)
variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I} {z : U.α → Wrd U.I}

noncomputable opaque rawTxnPack (hx : W.Valid x) (e : s.word x = y) :
    {T // s.Traces hx e T} := ⟨_, (s.exists_trace hx e).choose_spec⟩

def rawTxn (hx : W.Valid x) (e : s.word x = y) :
    Txn (Obj.change s.pull) s.tm (W.rawX x) (V.rawX y) :=
  (s.rawTxnPack hx e).val

theorem rawTxn_trace (hx : W.Valid x) (e : s.word x = y) :
    s.Traces hx e (s.rawTxn hx e) :=
  (s.rawTxnPack hx e).property

end BSD.P4.WX.Step

end
end

@[expose] public section
noncomputable section

namespace BSD.P4.WX.Step

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {C : Context} {W V U : WX C}

variable (s : W.Step V) (t : V.Step U)
variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I} {z : U.α → Wrd U.I}

attribute [local instance] Vec.pushId Vec.pushComp

private lemma raw_same (hx : W.Valid x) (hy : V.Valid y)
    {F G : Obj W.vp ⥤ Obj V.vp} [Vec.Push F] [Vec.Push G] [Vec.SpanPush F]
    {σ : TMap W.T V.T}
    (a : Txn F s.tm (W.rawX x) (V.rawX y))
    (b : Txn G σ (W.rawX x) (V.rawX y))
    (e : Vec.SamePush F G) (d : s.tm = σ)
    (h : ∀ v (q : V.Probe),
      ((rawScan hy).test q).pt (a.pt v) = ((rawScan hy).test q).pt (b.pt v)) :
    a.Same b := by
  cases d; cases e
  have rays : s.tm.Rays W.dial.rays V.dial.rays :=
    (LegTwist.reindexMap_rays s.r s.linLe).trans (LegTwist.inflateTMap_rays _ _ _)
  exact .of_eq (Txn.ext_pt rays (rawScan hy).pm.toIsWeak (rawScan hx).pm.spannedHigh
    (fun v => (rawScan hy).ext_pt rfl (h v)))

private lemma pull_id : Vec.SamePush (refl W).pull (𝟭 _) :=
  .of_unit rfl .rfl

private lemma unit : Vec.push s.pull .one = (Vec.one : Vec (vunit V.vp)) := rfl

private lemma pull_comp : Vec.SamePush (s.trans t).pull (s.pull ⋙ t.pull) :=
  .of_unit (s.trans_pullIn t _) (by rw [Vec.push_comp, unit, unit, unit])

section
universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
private lemma cid : (Obj.changeId P).hom = eqToHom rfl := rfl
private lemma ccomp (F : P ⥤ Q) (G : Q ⥤ R) [F.Additive] [G.Additive] :
    (Obj.changeComp F G).hom = eqToHom rfl := rfl
end

lemma rawTxn_refl (hx : W.Valid x) :
    ((refl W).rawTxn hx (refl_word x)).Agrees (.id _)
      (Obj.changeId _).hom (fun _ => by rw [refl_tm]) := by
  have p := (refl W).raw_same hx hx
    ((refl W).rawTxn hx (refl_word x)) (.id _)
    (pull_id.change.trans (.change_id _)) refl_tm (by
      intro v q
      rw [rawTxn_trace _ _ _ hx q v, Txn.pt_id]
      exact probeTxn_refl q (refl_word x) _)
  rw [cid]
  exact p.agrees

lemma rawTxn_trans (hx : W.Valid x) (hy : V.Valid y)
    (e : s.word x = y) (f : t.word y = z) (g : (s.trans t).word x = z) :
    ((s.trans t).rawTxn hx g).Agrees
      ((s.rawTxn hx e).trans (t.rawTxn hy f)) (Obj.changeComp s.pull t.pull).hom
      (fun _ => by rw [trans_tm]) := by
  have hz : U.Valid z := f ▸ t.valid hy
  have p := (s.trans t).raw_same hx hz ((s.trans t).rawTxn hx g)
    ((s.rawTxn hx e).trans (t.rawTxn hy f))
    ((s.pull_comp t).change.trans (.change_comp ..)) (s.trans_tm t) (by
      intro v q
      rw [rawTxn_trace _ _ _ hz q v, Txn.pt_trans, rawTxn_trace _ _ _ hz q,
        rawTxn_trace _ _ _ hy (t.probe q)]
      exact probeTxn_trans s t q e f g _)
  rw [ccomp]
  exact p.agrees

end BSD.P4.WX.Step

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
