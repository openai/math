module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.StrongMoves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SmallHullPoint
import OAI.NumberTheory.Langlands.BundleSize
import OAI.NumberTheory.Langlands.TFun.StrictLift
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceSeq
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.ConeContraction
import Mathlib.Analysis.Real.Cardinality

/-!
# Small realizations

Descend a solution to a small hull containing the labelled rows, isomorphism over old
and witnesses for each specified request and site. The local relation downstairs is
the pullback of that upstairs; we needn't lift the entire relation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.QProblem

open Langlands

open Arith Cardinal
open scoped Langlands.Ac

variable {R S : Arith} [BsClosed R] {G : SG.{0,0}} {L : LabelCat R.Bs G} [L.Law] {κ : Cardinal.{0}}

private def Caught (h : S.SmallHull κ) {A B : S.B} (i : IsoA A B) : Prop :=
  Token.arr .c (S.obj.map i.hom) ∈ Set.range h.m.token ∧
  Token.arr .c (S.obj.map i.inv) ∈ Set.range h.m.token

section

private abbrev Over {U : Arith} (F : RowFun L.cat U.B) (m : Map R U) :=
  TI (L.inclR.seq F).toTFun (R.bs.inclR.seq m.bundleR).toTFun

private abbrev bridge {U : Arith} {F : RowFun L.cat U.B} {m : Map R U}
    (o : Over F m) (A : Row R.Bs) :
    (F.row (L.inclR.row A)).Iso (m.bundleR.row A.asB) :=
  (L.inclR.seq F).bridge _ o (RowFun.grade_unique_bdl ..) A

variable (h : S.SmallHull κ) {m : Map R h.S} {K : RowFun L.cat h.S.B}

private lemma lift_over (o : Over (K.seq h.m.bundleR) (m.seq h.m))
    (ho : ∀ A, Caught h (o.app A)) :
    ∃ t : Over K m, ∀ A, h.m.bundleR.rowIso (bridge t A) =
      (bridge o A).trans (m.seqBundleRow h.m A.asB) := by
  let i : TI ((L.inclR.seq K).toTFun.seq h.m.bundleT)
      ((R.bs.inclR.seq m.bundleR).toTFun.seq h.m.bundleT) :=
    (o.trans ((m.seqBundleTI h.m.toTMap).pre R.bs.inclR.toTFun)).copyEnds
      (TFun.seq_assoc ..).symm (TFun.seq_assoc ..).symm
  have hc (A) : Caught h (i.app A) := by
    have hf : S.obj.map (i.app A).hom = S.obj.map (o.app A).hom := Mor.seq_aid _
    have hg : S.obj.map (i.app A).inv = S.obj.map (o.app A).inv := Mor.aid_seq _
    rw [Caught, hf, hg]
    exact ho A
  obtain ⟨t, ht⟩ := TFun.lift_ti h.faithful i (fun A =>
    h.lift_iso _ (hc A).1 (hc A).2)
  exact ⟨t, fun A => Row.Iso.ext_iso (ht A.obj)⟩

variable [LMS.CompletionTheory.{0}]

private lemma old_align (o : Over (K.seq h.m.bundleR) (m.seq h.m)) (t : Over K m)
    (ht : ∀ A, h.m.bundleR.rowIso (bridge t A) =
      (bridge o A).trans (m.seqBundleRow h.m A.asB))
    (v : R.Place) {A : Row R.Bs} (x : v.system A.asB) :
    h.m.loc (m.seq_place h.m v).symm ((m.place v).system.act (bridge t A).symm (m.loc rfl x)) =
    ((m.seq h.m).place v).system.act (bridge o A).symm ((m.seq h.m).loc rfl x) := by
  let w := (m.seq h.m).place v
  let e := h.m.bundleR.rowIso (bridge t A)
  apply w.system.act_injective e
  rw [(h.m.loc _).map_act, LMS.pull_act, RowFun.rowIso_symm, w.system.act_act_symm]
  dsimp only [e]
  rw [ht, w.system.act_trans, w.system.act_act_symm]
  exact (m.seq_loc _ _ _ _ x).symm

end

private def pre {C : Ac} [Tensor C] [Rows C] {T U V : LMS C}
    (r : T.Rel U) (f : V.Embedding U) : T.Rel V where
  has x y := r.has x (f y)
  zero _ := by rw [f.map_zero]; exact r.zero _
  act h _ := by rw [f.map_act]; exact r.act h _
  shift h _ := by rw [f.map_shift]; exact r.shift h _
  sum h k _ := by rw [f.map_sum]; exact r.sum h k _
  mul h k := by rw [f.map_mul]; exact r.mul h k

variable [LMS.CompletionTheory.{0}] [HaveCanSpec] [Full R] [Full S]
  {I : Type} {v : I → R.Place} {P : QProblem L v}
  (sites : ∀ i A, Set (P.T i A))
  (req : ∀ s : G, Set (∀ i, P.M i (L.sensorRow s)))

private structure Catches {m : Map R S} (σ : P.Solution m) (h : S.SmallHull κ) : Prop where
  liftF : ∃ K, RowFun.seq K h.m.bundleR = σ.F
  over A : Caught h (σ.over.app A)
  site (i A) (x : sites i A) : ∃ y, (σ.loc i).has x y ∧
    h.HitsLocal _ (A := σ.F.row A) y
  request (s) (X : req s) (c) : P.q.cap s X c →
    ∃ y : S.generic (σ.F.row (L.sensorRow s)), S.rowCost y ≤ c ∧ h.HitsGeneric y ∧
      ∀ i t, 0 ≤ t → (σ.loc i).has (P.sun i (dilate t (X.val i)))
        ((m.place (v i)).canSun (dilate t y))

private lemma descend [StrongMoves] [Trimmed S] (h : S.SmallHull κ)
    (m : Map R h.S) (σ : P.Solution (m.seq h.m)) (hc : Catches sites req σ h) :
    ∃ τ : P.Solution m,
      (∀ i A x, x ∈ sites i A → τ.Covers i x) ∧
      ∀ s X c, X ∈ req s → P.q.cap s X c → τ.Realizes X c := by
  rcases σ with ⟨F, neutral, o, loc, iso, old⟩
  obtain ⟨K, he⟩ := hc.liftF
  change _ = F at he
  subst F
  obtain ⟨t, ht⟩ := lift_over h o hc.over
  have hn (s) : (K.row (L.sensorRow s)).bdl.Neutral :=
    (h.strong.neutral_bundle_iff _).mp (neutral s)
  have k (i) := (m.seq_place h.m (v i)).symm
  let f (i) := ((h.m.loc (k i)).pull K).trans (LMS.pullSeq ..)
  refine ⟨⟨K, hn, t, fun i => pre (loc i) (f i), ?_, ?_⟩, ?_, ?_⟩
  · intro i _ _ _ _ _ h₁ h₂
    exact (iso i h₁ h₂).trans ((f i).dist_map ..)
  · intro i A x
    change (loc i).has _ (h.m.loc (k i) ((m.place (v i)).system.act (bridge t A).symm (m.loc rfl x)))
    rw [old_align h o t ht]
    exact old i x
  · intro i A x hx
    obtain ⟨y, hy, hhit⟩ := hc.site i A ⟨x, hx⟩
    obtain ⟨z, hz⟩ := hhit _ (k i) (K.row A) rfl
    refine ⟨z, ?_⟩
    change (loc i).has _ (h.m.loc (k i) z)
    rw [hz]
    exact hy
  · intro s X c hr hx
    obtain ⟨y, hy, hhit, hw⟩ := hc.request s ⟨X, hr⟩ c hx
    obtain ⟨z, hz⟩ := hhit (K.row _) rfl
    change h.m.generic z = y at hz
    subst y
    rw [StrongMoves.cost h.strong (hn s)] at hy
    refine ⟨z, hy, fun i a ha => ?_⟩
    change (loc i).has _ (h.m.loc (k i) ((m.place (v i)).canSun (dilate a z)))
    rw [← StrongMoves.spec h.strong]
    rw [(h.m.generic.isometry _).dilate (h.m.generic.map_zero _)]
    exact hw i a ha

open SmallHull _root_.Filter

public theorem exists_small [StrongMoves] [HullAPI] [Trimmed S] [Finite I]
    (hk : LargeCard κ) (hR : R.SizeLE κ) (hG : G.SizeLE κ)
    (hs : ∀ i A, #(sites i A) ≤ κ) (hq : ∀ s, #(req s) ≤ κ)
    {m : Map R S} (hm : m.Strong) (σ : P.Solution m)
    (hc : ∀ i A x, σ.Covers i (x : P.T i A))
    (hr : ∀ s X c, P.q.cap s X c → σ.Realizes X c) :
    ∃ U : Arith, ∃ _ : Full U, Trimmed U ∧ U.SizeLE κ ∧
      ∃ g : Map R U, g.Strong ∧ ∃ τ : P.Solution g,
        (∀ i A x, x ∈ sites i A → τ.Covers i x) ∧
        ∀ s X c, X ∈ req s → P.q.cap s X c → τ.Realizes X c := by
  have hi := aleph0_lt_continuum.le.trans hk.continuum_lt.le
  have hb := R.bs.sizeLE (hR.bdl hi)
  have hl := L.sizeLE hi hb hG
  have hd : #(Row L.cat) ≤ κ := by
    refine le_trans (mk_le_of_injective (f := Row.obj) ?_) hl.obj
    intro A B e
    refine Row.ext e (Row.label_same_iff.mpr ⟨?_, ?_⟩)
    · exact Subsingleton.elim _ _
    · rw [Row.lLab, Row.lLab, e]
  suffices he : ∀ᶠ h in S.hullFilter κ, Catches sites req σ h by
    have := neBot S hk
    obtain ⟨h, hh, g, hg, he⟩ := (he.and (eventually_map hR m hm)).exists
    subst m
    exact ⟨_, h.full, h.trimmed, h.size, g, hg, descend sites req h g σ hh⟩
  have ho : ∀ᶠ h in S.hullFilter κ, ∀ A, Caught h (σ.over.app A) :=
    SmallHull.eventually_forall hb.obj fun _ => (eventually_token ..).and (eventually_token ..)
  have hv : ∀ᶠ h in S.hullFilter κ, ∀ i A (x : sites i A),
      h.HitsLocal (m.place (v i)) (A := σ.F.row A) (σ.point i x) :=
    SmallHull.eventually_forall (mk_le_aleph0.trans hi) fun _ =>
      SmallHull.eventually_forall hd fun _ => SmallHull.eventually_forall (hs ..)
        fun _ => eventually_local ..
  refine Eventually.mp ?_ ((ho.and (hv.and (eventually_rowFun hl σ.F))).mono fun h j k =>
    ⟨j.2.2, j.1, fun i A x => ⟨_, σ.has (hc ..), j.2.1 i A x⟩, k⟩)
  refine SmallHull.eventually_forall hG.obj fun s =>
    SmallHull.eventually_forall (hq s) fun X =>
    SmallHull.eventually_forall (by rw [mk_real]; exact hk.continuum_lt.le) fun c => ?_
  by_cases hx : P.q.cap s X c
  · obtain ⟨y, hy, yw⟩ := hr _ _ _ hx
    filter_upwards [eventually_generic hk.continuum_lt.le y] with h hh
    exact fun _ => ⟨y, hy, hh, yw⟩
  · exact .of_forall fun _ a => (hx a).elim

end OAI.NumberTheory.Langlands.ArithmeticIntersections.QProblem
