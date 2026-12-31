module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.UL.SpaceDiag
public import OAI.NumberTheory.Langlands.RankUL.WindowULExists
public import OAI.NumberTheory.Langlands.RankUL.WindowUL.WindowULRect
public import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.PaysUL

/-!
# Ultrapowers of Forums
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable {ι I : Type} [LinearOrder ι] {S R : Space} {U : UFrame I}

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem UnitIndisc.map_nom
    {slot : Pack → MP G ι → S.pred Mat.one} (hi : UnitIndisc S slot)
    (m : S.NomEmb R) : UnitIndisc R (fun p f => m (slot p f)) := by
  intro κ _ _ e e' he he' a t
  have lift (e : κ → ι) :
      t.eval (slotEval R (fun p f => m (slot p f)) e) =
        m (t.eval (slotEval S slot e)) := by
    induction t with
    | var v => cases v; rfl
    | _ => simp [PPTerm.eval, *]
  rw [lift, lift, m.len_app, m.len_app]
  exact hi _ _ he he' _

variable [RankQuotients.{0}]

namespace Forum

variable (T : Forum G ι S) (Q : Space.UL U (fun _ => S) R)

lemma sp_diag (w : S.Window) {a : Mat} {X Y : S.pred a}
    (h : w.sp X ≤ w.sp Y) :
    (Q.window (fun _ => w)).sp (Q.diag X) ≤ (Q.window (fun _ => w)).sp (Q.diag Y) := by
  let b := Q.windowUL (fun _ => w) tendsto_const_nhds
  let v := Q.window (fun _ => w)
  change v.sp (Q.cls (fun _ => X)) ≤ v.sp (Q.cls (fun _ => Y))
  rw [← b.cls_sp, ← b.cls_sp]
  exact b.cls_le (Eventually.of_forall fun _ => h)

def ul : Forum G ι R where
  slot p f := Q.diag (T.slot p f)
  slot_sup := by simp [T.slot_sup]
  slot_smul g p f := by rw [T.slot_smul]; exact Q.diagEmb.app_smul ..
  len := by simp [T.len]
  gauge j := Q.gauge fun _ => T.gauge j
  fresh p f _ _ h := by rw [Q.gauge_diag, T.fresh _ _ h]
  good := T.good
  fine := T.fine
  horizon j i c d := Q.window fun _ => T.horizon j i c d
  scale h c _ hd := by rw [Q.window_scale _ tendsto_const_nhds, T.scale h _ hd]
  rect {i j} h c {d} hd := (Q.windowUL (fun _ => T.horizon j i c d) tendsto_const_nhds).rect
    (Eventually.of_forall fun _ => T.rect h c hd)
  depth h c _ _ ha hb :=
    (Q.windowUL _ tendsto_const_nhds).depth
      (Q.windowUL _ tendsto_const_nhds) (Q.windowUL _ tendsto_const_nhds)
      (Eventually.of_forall fun _ => T.depth h c ha hb)
  pays j _ _ i c d hi hd hc := (Q.gauge_ul _).pays
    (w := fun _ _ => 1) (W := fun _ k => T.horizon j (i k) (c k) (d k))
    (fun _ => Q.windowUL _ tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    (Eventually.of_forall fun _ => T.pays _ _ _ _ hi hd hc)
  early h p s t _ hs ht gs gt c _ hd hm :=
    sp_diag Q _ (T.early h p s t hs ht gs gt c hd hm)
  late h p s t _ hs ht gs gt c _ hd hm :=
    sp_diag Q _ (T.late h p s t hs ht gs gt c hd hm)

theorem ul_slot (p : Pack) (f : MP G ι) : (T.ul Q).slot p f = Q.diag (T.slot p f) := rfl

theorem ul_gauge (j : ι) : (T.ul Q).gauge j = Q.gauge fun _ => T.gauge j := rfl

theorem ul_good : (T.ul Q).good = T.good := rfl

theorem ul_indisc (hi : T.Indisc) : (T.ul Q).Indisc :=
  UnitIndisc.map_nom hi Q.diagEmb

theorem ul_weak (h : T.Weak) : (T.ul Q).Weak := by
  intro p c hc ε hε
  filter_upwards [h p c hc ε hε] with a ha
  intro j
  obtain ⟨X, hX, hf⟩ := ha j
  rw [ul_slot, ul_gauge]
  refine ⟨Q.diag X, ?_, by rwa [Q.gauge_diag]⟩
  have d (x y : S.pred Mat.one) : dist (Q.diag x) (Q.diag y) = dist x y := by
    rw [R.dist_eq, S.dist_eq]
    exact tendsto_nhds_unique (Q.tendsto_dist (fun _ => x) (fun _ => y)) tendsto_const_nhds
  rwa [d]

theorem ul_strong (h : T.Strong) : (T.ul Q).Strong := by
  intro p c hc ε hε
  filter_upwards [h p c hc ε hε] with a ha
  intro j
  obtain ⟨X, hX, hr, hf⟩ := ha j
  rw [ul_slot, ul_gauge]
  exact ⟨Q.diag X, Q.diagEmb.app_le_app.mpr hX, by rwa [Q.len_diag], by rwa [Q.gauge_diag]⟩

end Forum

namespace Stage
variable (T : Stage G ι S) (Q : Space.UL U (fun _ => S) R)

def ul : Stage G ι R :=
  (T.forum.ul Q).stage (T.forum.ul_strong _ T.strong)

theorem ul_slot (p : Pack) (f : MP G ι) : (T.ul Q).slot p f = Q.diag (T.slot p f) := rfl

theorem ul_gauge (j : ι) : (T.ul Q).gauge j = Q.gauge fun _ => T.gauge j := rfl

theorem ul_good : (T.ul Q).good = T.good := rfl

theorem ul_indisc (hi : T.Indisc) : (T.ul Q).Indisc :=
  UnitIndisc.map_nom hi Q.diagEmb

end Stage

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
