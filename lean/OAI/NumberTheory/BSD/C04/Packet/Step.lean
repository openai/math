module
public import OAI.NumberTheory.BSD.C04.Packet.Grade
public import OAI.NumberTheory.BSD.C04.RF.RSubquot
public import OAI.NumberTheory.BSD.C04.Panel.DPart
public import OAI.NumberTheory.BSD.C04.Packet.Point
public import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
import OAI.NumberTheory.BSD.C04.Packet.WallPull
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Grading fixed-width packets

Pass packet laws through panel-stable subquotients. Besides the generic
lemma, panels pass also at good points. Specialization of an individual
packet commutes with projection to the subquotient. Thus reduction spans
and the crossing criterion both pass too.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.AC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] [A.RFExact] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {X Y : (rfStage V).Obj} {q : X.Subquot Y}
    {P : A.Point}

private theorem spec_dpull (q : X.Subquot Y) (P : A.Point) (i : RV)
    (u : (Y.rf.obj i).DCut) :
    P.dspec (X.rf.obj i) ((q.rfFiber i).dpull u) =
      (q.rfAt P i).dpull (P.dspec (Y.rf.obj i) u) :=
  congrArg toDual (q.spec_pull P i _)

private theorem spec_dpull_bot (q : X.Subquot Y) (P : A.Point) (i : RV) :
    P.dspec (X.rf.obj i) ((q.rfFiber i).dpull ⊥) = (q.rfAt P i).dpull ⊥ := by
  rw [spec_dpull]
  exact congrArg _ (congrArg toDual (P.spec_top _))

private theorem spec_dpull_top (q : X.Subquot Y) (P : A.Point) (i : RV) :
    P.dspec (X.rf.obj i) ((q.rfFiber i).dpull ⊤) = (q.rfAt P i).dpull ⊤ := by
  rw [spec_dpull]
  exact congrArg _ (congrArg toDual (P.spec_bot _))

namespace LocalPanel

variable {i : RV} {a : ℝ} {y : Dyad → ℝ → (X.rf.obj i).DCut}

theorem stableOn_point {h : LocalPanel V (X.rf.obj i) a y}
    (hs : h.panel.StableOn (q.rfFiber i)) (hp : P.Good V.place) :
    (h.point hp).StableOn (q.rfAt P i) where
  bot := spec_dpull_bot q P i ▸ h.point_stable hp hs.bot
  top := spec_dpull_top q P i ▸ h.point_stable hp hs.top

theorem spec_dpart {h : LocalPanel V (X.rf.obj i) a y}
    (hs : h.panel.StableOn (q.rfFiber i)) (hp : P.Good V.place) (g d) :
    P.dspec (Y.rf.obj i) ((q.rfFiber i).dpart (y g d)) =
      (q.rfAt P i).dpart (P.dspec (X.rf.obj i) (y g d)) := by
  symm
  apply eq_of_len_eq
  · rw [Subquot.dpart_le, ← spec_dpull_top, ← h.point_inf hp hs.top, ← spec_dpull]
    exact P.spec_mono _ ((q.rfFiber i).dpart_le.mp le_rfl)
  · rw [P.len_dspec, Subquot.len_dpart, Subquot.len_dpart, ← spec_dpull_top, ← spec_dpull_bot,
      ← h.point_inf hp hs.top, ← h.point_inf hp hs.bot, P.len_dspec, P.len_dspec]

variable [BarePlace.EvalGap] [A.TorsionComplete]

theorem dpart {h : LocalPanel V (X.rf.obj i) a y}
    (hs : h.panel.StableOn (q.rfFiber i)) :
    LocalPanel V (Y.rf.obj i) a (fun g d => (q.rfFiber i).dpart (y g d)) where
  pos := h.pos
  mono g := hs.panel.mono g
  good g d := q.good_part i (h.good g d)
  law s d := (hs.panel.law s d).trans (congrArg (· * _) DCut.len_top)
  spread p t ht s d hd := by
    let P := (V.place p).point t ht
    have hp : P.Good V.place := Place.point_good V.place p t ht
    apply ((V.place p).wrapRK t (Y.rf.obj i)).dual.injective
    rw [map_finset_sup, map_top]
    change (s.sup fun g => P.dspec (Y.rf.obj i) ((q.rfFiber i).dpart (y g (d g)))) = ⊤
    simp_rw [spec_dpart hs hp]
    exact (stableOn_point hs hp).panel.span hd.ge

end LocalPanel

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot.sq_rfEdge (q : X.Subquot Y)
    {i j} (e : REdge pr i j) :
    (q.rfFiber i).Sq (q.rfFiber j) (X.rf.map e).fiber (Y.rf.map e).fiber := by
  refine (q.rfFiber_span i).sq (q.rfFiber_span j) (q.span.rf.map e).fiber
    ⟨?_⟩ ⟨?_⟩
  · exact congrArg Bundle.Hom.fiber (q.incl.rf.natural e)
  · exact congrArg Bundle.Hom.fiber (q.proj.rf.natural e)

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot.Sq.map_part_le_part {D : Stage}
    {X Y X' Y' : D.Obj} {q : X.Subquot Y} {q' : X'.Subquot Y'}
    {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (h : q.Sq q' f g) {U V} (hle : f.map U ≤ V) :
    g.map (q.part U) ≤ q'.part V :=
  (h.map_part_le U).trans (q'.part_mono hle)

variable [BarePlace.EvalGap] [A.TorsionComplete] [SlotAPI]

section Cross
variable {p : pr} {x : A.BarePlace} (hx : (V.place p).Branch x)
    {B C : Box} {t : ℝ} (ht : 0 < t) (e : CrossSpec p t B C) (w : ℝ)

private abbrev edge (X : (rfStage V).Obj) (p : pr) (x : A.BarePlace) (t : ℝ) (B C) (w : ℝ) :=
  (V.place p).wrapRKHom t _ _ (x.sel _ ∘ₒ X.rf.cross (V.place p) t B C w)

include hx e

private theorem natural_edge (f : X ⟶ₒ Y) :
    let P := (V.place p).point t ht
    Stage.Sq (P.map (f.rf.slot B w)) (P.map (f.rf.slot C w))
      (edge X p x t B C w) (edge Y p x t B C w) :=
  ⟨congrArg ((V.place p).wrapRKHom t _ _) (X.rfPre.natural_sel_cross Y.rfPre f.rf hx e w)⟩

private theorem sq_edge (q : X.Subquot Y) :
    let P := (V.place p).point t ht
    (q.rfAt P (.slot B w)).Sq (q.rfAt P (.slot C w))
      (edge X p x t B C w) (edge Y p x t B C w) :=
  (q.rfAt_span _ _).sq (q.rfAt_span _ _) _
    (natural_edge hx ht e w q.incl) (natural_edge hx ht e w q.proj)

end Cross

theorem PacketLaw.dpart {ι : Type*} {a : ι → ℝ} {y : PacketData ι X.rf}
    {rel : Relabel V} (h : PacketLaw V rel ι X.rf a y)
    (hr : ∀ p j x g f, rel p j x g f → (V.place p).Branch x)
    (hs : ∀ B w i, (h.panel B w i).StableOn (q.rfFiber (.slot B w))) :
    PacketLaw V rel ι Y.rf a
      (fun B w i g d => (q.rfFiber (.slot B w)).dpart (y B w i g d)) where
  one i := {
    law B w := (h.law B w i).dpart (hs B w i)
    res e w g d :=
      (q.sq_rfEdge (.res e w)).map_part_le_part ((h.one i).res e w g d)
    rad B p _ _ e g d :=
      (q.sq_rfEdge (.rad B ⟨p,e⟩)).map_part_le_part ((h.one i).rad B p e g d)
    cross p j t ht B C e w x g f hgf d := by
      let P := (V.place p).point t ht
      have hp : P.Good V.place := Place.point_good V.place p t ht
      change (edge Y p x t B C w).map
        (ofDual (P.dspec _ ((q.rfFiber _).dpart (y B w i f d)))) ≤
          ofDual (P.dspec _ ((q.rfFiber _).dpart (y C w i g d)))
      rw [(h.law B w i).spec_dpart (hs B w i) hp,
        (h.law C w i).spec_dpart (hs C w i) hp]
      exact (sq_edge (hr _ _ _ _ _ hgf) ht e.spec w q).map_part_le_part
        ((h.one i).cross p ht e w hgf d)
  }
  pair B w i j hne g f d e := by
    have hc := (hs B w j).comm (hs B w i) (h.comm B w hne.symm)
    have hl := (hc g d).len_inf_pkt f e
    rw [Panel.len_pkt, DCut.len_top] at hl
    exact hl.ge

end OAI.NumberTheory.BSD

/-! ## Grading complements

A useful general complement criterion.
The subobject and the image of the complementary wall, restricted to
each filtration term, are disjoint and have total length equal to the
length of that term. Thus they span the term, hence span on grades too.
By the length equation on the grade this gives directness again.
-/

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot.Exhaust

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {D : Stage}
    {X Y : D.Obj} {X' Y' : ι → D.Obj}
    {q : ∀ i, X.Subquot (X' i)} {p : ∀ i, Y.Subquot (Y' i)}

theorem sum_le_len_part (hq : Exhaust q) (U : X.Cut) (i) :
    ∑ j with j ≤ i, len ((q j).part U) = len ((q i).pull ⊤ ⊓ U) := by
  simpa only [len_part_sub, bot_inf_eq, Cut.len_bot, sub_zero]
    using hq.consecutive.tele_hi i (fun V => len (V ⊓ U))

theorem sum_le_vol (hq : Exhaust q) (i) :
    ∑ j with j ≤ i, (X' j).vol = len ((q i).pull ⊤) := by
  simpa only [part_top, Obj.len_top, inf_top_eq] using hq.sum_le_len_part ⊤ i

theorem inf_range [D.Strict] (hq : Exhaust q) (hp : Exhaust p)
    {f : X ⟶ₒ Y} {g : ∀ i, X' i ⟶ₒ Y' i} (hf : Function.Injective f)
    (hg : ∀ i, (q i).Sq (p i) f (g i)) {V : Y.Cut} (hd : V ⊓ f.range = ⊥)
    (hl : ∀ i, (Y' i).vol - len ((p i).part V) = (X' i).vol) (i) :
    (p i).part V ⊓ (g i).range = ⊥ := by
  have span : (p i).pull ⊤ ⊓ V ⊔ f.map ((q i).pull ⊤) = (p i).pull ⊤ := by
    apply eq_of_len_eq (sup_le inf_le_left (hg i).map_top)
    have hdis : (p i).pull ⊤ ⊓ V ⊓ f.map ((q i).pull ⊤) = ⊥ :=
      bot_unique ((inf_le_inf inf_le_right (f.map_le_range _)).trans hd.le)
    have hm := len_val ((p i).pull ⊤ ⊓ V) (f.map ((q i).pull ⊤))
    rw [hdis, Cut.len_bot, Hom.len_map_of_injective hf] at hm
    have he : len ((p i).pull ⊤) - len ((p i).pull ⊤ ⊓ V) = len ((q i).pull ⊤) := by
      rw [← hp.sum_le_vol, ← hp.sum_le_len_part, ← hq.sum_le_vol, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => hl j)
    cash only [hm, he]
  have hspan : (p i).part V ⊔ (g i).range = ⊤ := by
    refine top_unique ?_
    rw [← (p i).pull_le_pull, pull_sup, pull_part, (hg i).pull_range]
    exact span.ge.trans (sup_le_sup le_sup_right le_sup_right)
  have hm := len_val ((p i).part V) (g i).range
  rw [hspan, Obj.len_top] at hm
  symm
  apply eq_of_len bot_le
  rw [Cut.len_bot]
  cash only [hm, hl i, show len (g i).range ≤ (X' i).vol from (g i).len_map_le ⊤]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot.Exhaust

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.PacketSys.Flag

variable [RFClosed] {S : ArithSys} {E : Geo} {ι α : Type} [Finite ι]
    {X : PacketSys S E ι} {c : ℝ} {hx : X.Base .full c}
    {A C : Herm ι ℚ} {v : Col ι}
    {P : S.A.Point}

theorem step_vol (s : Flag X α) (i A) :
    ((s.step i).W A).vol = s.factor i * (A.delta : ℝ) :=
  (s.W i).vol A

theorem step_point_vol (s : Flag X α) (P : S.A.Point) (i A B w) :
    (P.obj ((s.step i).slot A B w)).vol = s.factor i * (A.delta : ℝ) * B.m := by
  rw [P.vol_obj, ← s.step_vol]
  exact ((s.step i).W A).rf_rank _

namespace Ok
variable [Fintype α] [LinearOrder α] {s : Flag X α} (h : s.Ok hx)

include h

theorem stableOn (i : α) (hA : PktMode.full.PD A) (hv : PktMode.full.Column v) (B w) :
    (hx.law hA hv B w).panel.StableOn ((s.q i A).rfFiber (.slot B w)) := by
  obtain ⟨hb,ht⟩ := h.stable i hA.pd hv B w
  constructor <;> unfold Subquot.dpull
  · rw [ofDual_bot, Subquot.rfFiber_top]; exact ht
  · rw [ofDual_top, Subquot.rfFiber_bot]; exact hb

theorem point_Y (hp : P.Good (S.goodEnv E).place) (i : α)
    (hA : PktMode.full.PD A) (hv : PktMode.full.Column v) (B w g d) :
    P.dspec ((s.step i).slot A B w) ((s.step i).Y A B w v g d) =
      ((s.q i A).rfAt P (.slot B w)).dpart (P.dspec (X.slot A B w) (X.Y A B w v g d)) :=
  LocalPanel.spec_dpart (h.stableOn i hA hv B w) hp g d

section Complement

variable (hp : P.Good (S.goodEnv E).place) (hA : PktMode.full.PD A) (hv : PktMode.full.Column v)
    (B : Box) (w : ℝ) (t : Thick ℚ) (ht : t.val ≤ A.span (v.vec ℚ)) (g : Dyad)
    (he : C + t.val • v.sq ℚ = A)
include hp hA hv ht he

private theorem point_length (i : α) :
    len (((s.q i A).rfAt P (.slot B w)).dpart (P.dspec (X.slot A B w)
      (X.Y A B w v g ((A.span (v.vec ℚ) : ℝ) - t.val)))) =
      (P.obj ((s.step i).slot C B w)).vol := by
  have hy := LocalPanel.stableOn_point (h.stableOn i hA hv B w) hp
  have ha := (hx.law hA hv B w).pos
  have ht₀ : 0 ≤ (t.val : ℝ) := Rat.cast_nonneg.mpr t.property
  have ht₁ : (t.val : ℝ) ≤ A.span (v.vec ℚ) := Rat.cast_le.mpr ht
  have hδ := PktMode.delta_shorten hv.ray t.property he
  rw [PktMode.delta_full, PktMode.delta_full,
    min_eq_right ((div_le_one ha).mpr ht₁)] at hδ
  refine (hy.panel.len_pkt_of_mem g
    ⟨sub_nonneg.mpr ht₁, sub_le_self _ ht₀⟩).trans ?_
  rw [Panel.StableOn.width, LocalPanel.point_width, DCut.len_top]
  change (P.obj ((s.step i).slot A B w)).vol * _ = _
  rw [s.step_point_vol, s.step_point_vol, hδ, sub_div, div_self ha.ne']
  ring

private theorem point_complement [Shortening] (i) (p : WallPos ι ℚ)
    (e : C + WallPos.weight p = A)
    (hd : ofDual (P.dspec (X.slot A B w) (X.Y A B w v g ((A.span (v.vec ℚ) : ℝ) - t.val))) ⊓
      (P.map (((X.D p).run C A).rf.slot B w)).range = ⊥) :
    ofDual (P.dspec ((s.step i).slot A B w)
      ((s.step i).Y A B w v g ((A.span (v.vec ℚ) : ℝ) - t.val))) ⊓
      (P.map ((((s.step i).D p).run C A).rf.slot B w)).range = ⊥ := by
  rw [h.point_Y hp i hA hv]
  exact ((h.exhaust C).rfAt P (.slot B w)).inf_range
    ((h.exhaust A).rfAt P (.slot B w))
    ((rfPoint _ P _).map_injective
      (hx.wall.short.mono _ (PktMode.active_full p) ((X.D.deg p).symm ▸ e)))
    (fun k => (h.wall k p C A).rfAt P (.slot B w)) hd
    (fun k => (DCut.len_def _).symm.trans (h.point_length hp hA hv B w t ht g he k)) i

end Complement

theorem respects (i p A C) : (s.step i).Respects ((((s.step i).D p).run A C)) :=
  fun B w v g d => ((h.wall i p A C).rfFiber (.slot B w)).map_part_le_part
    (hx.respects p A C B w v g d)

theorem base [Shortening] [SlotAPI] [BarePlace.EvalGap] (i) :
    (s.step i).Base .full (s.factor i) where
  wall := PktMode.WallOK.of_sys (s.W i)
  triangle _ := h.triangle i
  respects := h.respects i
  off hv A B w g d := (congrArg (s.slot i A B w).dpart (hx.off hv A B w g d)).trans
    (s.slot i A B w).dpart_bot
  neg A B w v g d := congrArg (s.slot i A B w).dpart (hx.neg A B w v g d)
  packets hv := (hx.packets hv).dpart (fun _ _ _ _ _ => ArithSys.FrobTest.branch)
    (fun B w j => h.stableOn i hv.pd (hv.column j) B w)
  complement {A} hA {v} hv B w t ht j g C e := by
    let p := WallPos.single (v.wall j) t
    have hp : C + WallPos.weight p = A := by dsimp [p]; simpa using e
    obtain ⟨h₁,h₂⟩ := hx.complement hA hv B w t ht j g C e
    constructor
    · exact h.point_complement (S.A.genPoint_good _) hA hv B w t ht g e i p hp h₁
    · intro k d hd
      let r := (S.goodEnv E).place k
      apply (r.wrapRK d _).injective
      rw [map_inf, map_bot]
      apply h.point_complement (Place.point_good _ k d hd) hA hv B w t ht g e i p hp
      have he := congrArg (r.wrapRK d _) (h₂ k hd)
      rw [map_inf, map_bot] at he
      exact he
  mix _ {A} ha hd B w {j k} hne g f {d e} h₁ h₂ := by
    have hv := PktMode.Frame.signed .full hd ha
      (fun b : Bool => if b then j else k)
      (by rintro (_|_) (_|_) h; exact rfl; exact (hne h.symm).elim; exact (hne h).elim; rfl)
    have hc := (hx.packets hv).comm B w (show false ≠ true by decide)
    have hi := (h.stableOn i hv.pd (hv.column false) B w).inf_pkt (hc g d) f e
    exact hi.ge.trans ((s.slot i A B w).dpart_mono (hx.mix rfl ha hd B w hne g f h₁ h₂))

end Ok
end OAI.NumberTheory.BSD.PacketSys.Flag
