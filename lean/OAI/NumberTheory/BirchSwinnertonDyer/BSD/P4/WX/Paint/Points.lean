module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pointed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TransRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.TensorChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SamePush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TxnPt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SquarePt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtDetect

/-!
# Points on Paint
-/

public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2

variable {C : Context} {W V : WX C}
variable {P Q R P' Q' R' : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
  [Category.{0} P'] [Category.{0} Q'] [Category.{0} R']
  [Preadditive P'] [Preadditive Q'] [Preadditive R']
  [HasVectors P] [HasVectors Q] [HasVectors R] [HasVectors P'] [HasVectors Q'] [HasVectors R']

instance (p : W.Paint P) (i : P ⥤ P') [i.Additive] [Vec.Push i] [Vec.Push p.f] :
    Vec.Push (A := no_index W.vp) (p.extend i).f :=
  Vec.pushComp p.f i

lemma vec_extend (p : W.Paint P) (i : P ⥤ P') [i.Additive] [Vec.Push i] [Vec.Push p.f]
    {a : W.vp} (v : Vec a) :
    Vec.push (p.extend i).f v = Vec.push i (Vec.push p.f v) := by rfl

instance (p : W.Paint P) (i : P ⥤ P') [i.Additive] [Vec.Push i] [Vec.Push p.f]
    [VectorSpan P] [VectorSpan P'] [Vec.SpanPush i] [Vec.SpanPush p.f] :
    Vec.SpanPush (A := no_index W.vp) (p.extend i).f :=
  Vec.spanPush_comp p.f i

set_option backward.isDefEq.respectTransparency false

variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'} [i.Additive] [j.Additive] [k.Additive]
  [Vec.Push i] [Vec.Push j] [Vec.Push k]

namespace Along
variable {p : W.Paint P} {q : V.Paint Q} {s : W.Step V} {F : P ⥤ Q}
  [Vec.Push p.f] [Vec.Push q.f] [Vec.Push F]
  (h : p.Along q s F)

abbrev Pointed : Prop := Vec.PointedSq h.iso

lemma pointed_extend {G : P' ⥤ Q'} [Vec.Push G] {sq : i ⋙ G ≅ F ⋙ j}
    (e : h.Pointed) (hsq : Vec.PointedSq sq) : (h.extend sq).Pointed := by
  unfold Pointed Vec.PointedSq
  erw [vec_extend p i, vec_extend q j, ← Iso.app_hom, extend_app, Iso.trans_hom,
    Vec.ap_comp, hsq.push, Functor.mapIso_hom, Vec.push_ap, e]

variable [F.Additive]

lemma txn_pt {x : W.Tray} {y : V.Tray}
    (hx : x.Blank) (hy : y.Blank) (e : s.MatchTray x y)
    (hh : h.Pointed) (a : Pt x.slot) :
    (h.txn hx hy e).pt ((p.txn x.w x.ps).pt a) =
    (q.txn y.w y.ps).pt ((s.slotTxnG hx hy e).pt a) :=
  (h.square hx hy e).pt hh.changeSq a

end Along


namespace Pair
variable {L M : W.Limb} {p : L.wx.Paint P} {q : M.wx.Paint Q} {r : W.Paint R}
  {K : BiAdd P Q R} [Vec.Push p.f] [Vec.Push q.f] [Vec.Push r.f] [Vec.Prod K]
  (h : Pair L M p q r K)

abbrev Pointed : Prop := h.cmp.Pointed

lemma pointed_extend {G : BiAdd P' Q' R'} [Vec.Prod G] {sq : K.Compare G i j k}
    (e : h.Pointed) (hsq : sq.Pointed) : (h.extend sq).Pointed := by
  unfold Pointed BiAdd.Compare.Pointed
  erw [vec_extend p i, vec_extend q j, vec_extend r k, extend_app, Iso.trans_hom,
    Vec.ap_comp, hsq.prod, Functor.mapIso_hom, Vec.push_ap, e]

lemma stack_pt {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray}
    (w : Limb.QWeft L M (.clear _) x y z)
    (hh : h.Pointed) (a : Pt x.slot) (b : Pt y.slot) :
    (h.stack w).pt ((p.txn x.w x.ps).pt a) ((q.txn y.w y.ps).pt b) =
    (r.txn z.w z.ps).pt (w.stack.pt a b) :=
  (h.square w).pt hh.day a b

end Pair


lemma pt_extend (p : W.Paint P) (i : P ⥤ P') [i.Additive] [Vec.Push i] [Vec.Push p.f]
    {w ps} (x : Pt (origin W w ps)) :
    ((p.extend i).txn w ps).pt x = (p.nextTxn i w ps).pt ((p.txn w ps).pt x) := by
  rw [txn_extend]
  apply congrArg (Pt.mk x.deg)
  change (Vec.push (Obj.change (p.extend i).f) x.val).ap
    (𝟙 _ ≫ (Obj.change i).map ((p.txn w ps).app x.deg).hom ≫
      ((p.nextTxn i w ps).app x.deg).hom) = _
  erw [Obj.vec_change_comp p.f i x.val, Category.id_comp, Vec.ap_comp]
  exact congrArg (Vec.ap _) (Vec.push_ap (Obj.change i)
    (Vec.push (Obj.change p.f) x.val) ((p.txn w ps).app x.deg).hom)


/-! ### Glass as a Paint -/

section

variable (g : Glass C.R)

abbrev gloss (g : Glass C.R) (W : WX C) : W.Paint (W.vpG g) :=
  ⟨g.pushVP W⟩

@[expose] def glossAlong (s : W.Step V) :
    (gloss g W).Along (gloss g V) s (s.pullG g) where
  iso := Iso.refl _

lemma glossAlong_pointed (s : W.Step V) : (glossAlong g s).Pointed :=
  Vec.ap_id _

variable {L M : W.Limb}

@[expose] def glossPair (h : L.Apart M) :
    Pair L M (gloss g L.wx) (gloss g M.wx) (gloss g W) (h.tensorG g) where
  apart := h
  cmp := g.map.compareTensor (h.cross (.clear _)) (h.cross g)
    (fun _ => g.mem_live _) (fun _ => g.mem_live _) (fun _ => g.mem_live _)

lemma glossPair_pointed (h : L.Apart M) : (glossPair g h).Pointed :=
  g.map.compareTensor_vec _ _ _ _ _ _ _

end


section StepCoherence
variable [VectorSpan P] [VectorSpan Q] [VectorSpan R]
  [VectorSpanned P] [VectorSpanned Q] [VectorSpanned R]
  {p : W.Paint P} {q : V.Paint Q} [Vec.Push p.f] [Vec.SpanPush p.f]

lemma same_of_pt {x : W.Tray} {y : V.Tray}
    {F G : Obj P ⥤ Obj Q} [Vec.Push F] [Vec.Push G] [Vec.SpanPush F]
    {τ σ : TMap W.T V.T}
    (A : Txn F τ (p.tray x) (q.tray y))
    (B : Txn G σ (p.tray x) (q.tray y)) (e : Vec.SamePush F G) (d : τ = σ)
    (hx : x.Blank) (hy : y.Blank) (hr : τ.Rays W.rays V.rays)
    (h : ∀ z, A.pt ((p.txn x.w x.ps).pt z) = B.pt ((p.txn x.w x.ps).pt z)) :
    A.Same B := by
  cases e; cases d
  exact .of_eq (Txn.ext_pt hr (q.trayPM hy).toIsWeak (p.trayPM hx).spannedHigh
    (Pt.eq_rebase (p.txn x.w x.ps) hx.pm.spannedHigh
      (q.trayPM hy).toIsWeak (q.trayPM hy).spannedHigh
      (A.flow hr) A.linear (B.flow hr) B.linear h))


namespace Along
attribute [local instance] Vec.pushId Vec.pushComp

lemma same_refl {F : P ⥤ P} [F.Additive] [Vec.Push F] [Vec.SpanPush F]
    (h : p.Along p (.refl _) F) (e : Vec.SamePush F (𝟭 _)) (a : h.Pointed)
    {x : W.Tray} (hx : x.Blank) :
    (h.txn hx hx (.refl x)).Same (Txn.id _) := by
  apply same_of_pt _ _ (e.change.trans (.change_id _)) Step.refl_tm hx hx (Step.rays _)
  intro z
  erw [h.txn_pt _ _ _ a, Step.pt_slot_refl,Txn.pt_id]


omit [VectorSpan Q] [VectorSpanned Q] in
lemma same_trans {U : WX C} {r : U.Paint R} {s : W.Step V} {t : V.Step U}
    {F : P ⥤ Q} {G : Q ⥤ R} {H : P ⥤ R}
    [F.Additive] [G.Additive] [H.Additive]
    [Vec.Push F] [Vec.Push G] [Vec.Push H] [Vec.Push q.f] [Vec.Push r.f] [Vec.SpanPush H]
    (A : p.Along q s F) (B : q.Along r t G) (D : p.Along r (s.trans t) H)
    (e : Vec.SamePush H (F ⋙ G))
    (a : A.Pointed) (b : B.Pointed) (d : D.Pointed)
    {x : W.Tray} {y : V.Tray} {z : U.Tray}
    (hx : x.Blank) (hy : y.Blank) (hz : z.Blank)
    (hs : s.MatchTray x y) (ht : t.MatchTray y z) :
    (D.txn hx hz (hs.trans ht)).Same ((A.txn hx hy hs).trans (B.txn hy hz ht)) := by
  apply same_of_pt _ _ (e.change.trans (.change_comp ..)) (s.trans_tm t) hx hz (Step.rays _)
  intro w
  refine ((D.txn_pt _ _ _ d w).trans
    (congrArg _ (Step.pt_slot_trans s t hx hy hz hs ht w))).trans ?_
  symm
  exact (Txn.pt_trans ..).trans ((congrArg _ (A.txn_pt hx hy hs a w)).trans
    (B.txn_pt hy hz ht b _))

end Along
end StepCoherence
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint
