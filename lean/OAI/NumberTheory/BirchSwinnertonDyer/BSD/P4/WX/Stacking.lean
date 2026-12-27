module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.GrowAccessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot

/-!
# Stack comparisons; reduction of probes

At Glass clear:

* `scan_red`: probes respect reduction.
* `Limb.Apart.exists_chart`: as for stepping, make
  stacking comparison with prescribed sensor behavior by realizing
  slicewise.
* `Step.push_rawTxn`: stepping respected by probes.
* `chartPack`: choose the stack comparison.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

/-! ## Reduction and external products -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {C : Context} {W V U : WX C}

private lemma red_sheet {x y} (hx : W.Valid x) (c : Cover W.b x y) (hy : W.Valid y)
    (s : W.Probe) {m} (h : m ≤ s.n) (v : Pt (C.model.X W.b W.B y)) :
    let w := ((layered hx).sheet c hy).pt v
    ((W.scan hx).test (s.power m)).pt w =
      (s.sense.red h (x s.i)).pt (((W.scan hx).test s).pt w) := by
  dsimp only
  rw [(layered hx).shows c hy s, (layered hx).shows c hy (s.power m), c.pt_red s.sense h]
  erw [C.model.red_test hy s h v]
  rfl

lemma scan_red {x} (hx : W.Valid x) (s : W.Probe) {m} (h : m ≤ s.n) :
    (W.scan hx).Red s h (s.sense.red h (x s.i)) := by
  constructor
  rintro ⟨d, v⟩
  let c := Coat.ofLegs d.leg
  obtain ⟨w, e, _⟩ := ((layered hx).sheet (.basic c x) (c.valid hx)).surj d.twist ⟨d, v⟩ rfl
  rw [← e]
  exact red_sheet ..

namespace Limb.Apart

variable {L M : W.Limb} (h : L.Apart M)
variable {x y} (hx : L.wx.Valid x) (hy : M.wx.Valid y)

/-- Desired point behavior for stacking. -/
def Sees (a : Pt (L.wx.XG (.clear _) x)) (b : Pt (M.wx.XG (.clear _) y))
    (c : Pt (W.XG (.clear _) (L.joinWord M x y))) : Prop :=
  ∀ s,
    ((W.scan (L.valid M hx hy)).test s).pt c =
    (h.probeChart (x := x) (y := y) s rfl).pt
      (((L.wx.scan hx).test (L.probe s)).pt a)
      (((M.wx.scan hy).test (M.probe s)).pt b)

lemma sees_consistent : Pt.Consistent₂ (h.Sees hx hy) := by
  intro a b c a' b' c' r r' ha hb hc
  apply (W.scan (L.valid M hx hy)).le_pt hc
  intro s
  rw [r s, r' s]
  exact Stack.pt_mono _ (Txn.pt_mono _ ha) (Txn.pt_mono _ hb)

variable {u v} (a : Cover W.b x u) (b : Cover W.b y v)
variable (hu : L.wx.Valid u) (hv : M.wx.Valid v)

lemma sees_pair (p : Pt (C.model.X W.b L.B u)) (q : Pt (C.model.X W.b M.B v)) :
    h.Sees hx hy (((layered hx).sheet a hu).pt p) (((layered hy).sheet b hv).pt q)
      (((layered (L.valid M hx hy)).sheet (a.pair L.e M.e b) (L.valid M hu hv)).pt
        ((C.model.stack hu hv _ _ L.sub M.sub h W.allows).pt p q)) := by
  intro s
  rw [(layered _).shows _ _ s, (layered _).shows _ _ (L.probe s), (layered _).shows _ _ (M.probe s)]
  erw [C.model.stack_test hu hv _ _ L.sub M.sub h W.allows s p q]
  exact (a.pt_stack (L.probe s).sense _ _ (L.step.probe_sub s)
    (M.step.probe_sub s) (h.probe_disjoint s) b s.i _ _).symm

include hu hv in
lemma realizes_pair (d e) :
    let d' := LegTwist.slice a.legs d
    let e' := LegTwist.slice b.legs e
    Stack.Realizes h.tensor.day (h.Sees hx hy) d' e' (L.joinMap M d' e') :=
  ((layered hx).sheet a hu).realizes_stack
    _ _ _ (h.sees_pair hx hy a b hu hv) d e

lemma exists_chart {z} (e : L.joinWord M x y = z) :
    ∃ T : Stack h.tensor.day (L.joinMap M) (L.wx.XG (.clear _) x)
      (M.wx.XG (.clear _) y) (W.XG (.clear _) z),
      ∀ hz s, (L.wx.scan hx).Stacks (M.wx.scan hy) (W.scan hz)
        T (L.probe s) (M.probe s) s (h.probeChart s e) := by
  subst z
  have lp := (L.wx.scan hx).pm
  have mp := (M.wx.scan hy).pm
  obtain ⟨T, ht⟩ := Stack.lift_pt h.tensor.day (L.joinMap M)
    (fun _ => LegTwist.joinMap_left_rays _ _ _ _ _)
    (fun _ => LegTwist.joinMap_right_rays _ _ _ _ _)
    lp.toIsWeak mp.toIsWeak (W.scan (L.valid M hx hy)).pm.toIsWeak
    lp.conc_high mp.conc_high lp.spannedHigh mp.spannedHigh
    (lp.repr_high.mono fun _ => day_left_exact _)
    (by intro; exact ⟨inferInstance, inferInstance⟩)
    _ (h.sees_consistent hx hy) (fun d e =>
      h.realizes_pair hx hy (.basic (Coat.ofLegs d.leg) _)
        (.basic (Coat.ofLegs e.leg) _)
        ((Coat.ofLegs _).valid hx) ((Coat.ofLegs _).valid hy) d.twist e.twist)
  refine ⟨T, fun hz s => ⟨?_, ?_, ?_, ?_, fun v w => ht v w s⟩⟩
  all_goals intro
  · exact LegTwist.joinMap_left_rays _ _ _ _ _
  · exact LegTwist.joinMap_right_rays _ _ _ _ _
  · exact LegTwist.joinMap_left_rays _ _ _ _ _
  · exact LegTwist.joinMap_right_rays _ _ _ _ _

end Limb.Apart
end BSD.P4.WX

/-! ## Step comparison -/

namespace BSD.P4.WX.Step

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

section

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {X : Sh I T C} {Y : Sh J U D}

variable {F : C ⥤ C} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {G : D ⥤ D} [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private lemma cid (e : F = 𝟭 _) (p : (Sh.push F).obj X = X) :
    (Txn.id X).Same (Txn.canon F p) := by
  rw [Txn.canon_id e.symm]
  exact Txn.Same.change ..

private lemma cancel_canon {L : C ⥤ D} {τ : TMap T U} (a b : Txn L τ X Y)
    (e : F = 𝟭 _) (f : G = 𝟭 _)
    (p : (Sh.push F).obj X = X) (q : (Sh.push G).obj Y = Y)
    (h : ((Txn.canon F p).trans a).Same (b.trans (Txn.canon G q))) :
    a = b := by
  apply Txn.Same.eq
  refine (Txn.Same.id_seq a).symm.trans (((cid e p).post a).trans ?_)
  exact h.trans (((cid f q).symm.pre b).trans (.seq_id b))

end

variable {C : Context} {W V : WX C} (s : W.Step V)
variable {x y} (hx : W.Valid x) (hy : V.Valid y) (e : s.word x = y) (t : V.Probe)

private lemma moved_push
    {F : Obj W.vp ⥤ Obj W.vp} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {G : Obj V.vp ⥤ Obj V.vp} [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i : F = 𝟭 _) (j : G = 𝟭 _)
    {X : Room C.R W.B W.dial} {Y : Room C.R V.B V.dial}
    (u : W.rawX x = X) (v : V.rawX y = Y)
    (p : (Sh.push F).obj (W.rawX x) = X) (q : (Sh.push G).obj (V.rawX y) = Y)
    (a : Txn (Obj.change s.pull) s.tm X Y)
    (h : ((Txn.canon F p).trans a).Same ((s.txnTo hx e).trans (Txn.canon G q))) :
    (movedScan hx u).Push (movedScan hy v) a (s.probe t) t (s.probeTxn t e) := by
  subst X Y
  rw [cancel_canon a (s.txnTo hx e) i j p q h, s.txnTo_eq]
  exact ⟨s.rays, LegTwist.inflateTMap_rays (atlas _) _ _, s.rawTxn_trace hx e hy t⟩

lemma push_rawTxn :
    (W.scan hx).Push (V.scan hy) (s.txnToG (.clear _) hx e) (s.probe t) t (s.probeTxn t e) := by
  rw [scan_eq, scan_eq, (scanPack hx).property, (scanPack hy).property]
  exact s.moved_push hx hy e t
    ((Obj.change_congr (Glaze.Chg.id_pushVP W)).trans Obj.change_id)
    ((Obj.change_congr (Glaze.Chg.id_pushVP V)).trans Obj.change_id)
    raw_eq raw_eq (W.XG_def _ _).symm (V.XG_def _ _).symm _
    (s.same_txnTo_push (.clear _) hx e)

end BSD.P4.WX.Step

end
end

public section
noncomputable section

/-! ## Choosing the chart -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {C : Context} {W V U : WX C}

namespace Limb.Apart

variable {L M : W.Limb} (h : L.Apart M)
variable {x y} (hx : L.wx.Valid x) (hy : M.wx.Valid y)

variable {z} (e : L.joinWord M x y = z)

noncomputable opaque chartPack :
    {T : Stack h.tensor.day (L.joinMap M) (L.wx.XG (.clear _) x)
      (M.wx.XG (.clear _) y) (W.XG (.clear _) z) //
      ∀ hz s, (L.wx.scan hx).Stacks (M.wx.scan hy) (W.scan hz)
        T (L.probe s) (M.probe s) s (h.probeChart s e)} :=
  ⟨_, (h.exists_chart hx hy e).choose_spec⟩

end Limb.Apart
end BSD.P4.WX

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
