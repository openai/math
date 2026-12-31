module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ForumUL
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.HeightULBasic

/-!
# Ultrapowers of forums with moving epochs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}
variable {κ I : Type} [LinearOrder κ] {R : Space} {U : UFrame I}

namespace Forum

variable (ι κ) in
structure Graft (U : UFrame I) where
  send : I → κ → ι
  lt {i j : κ} : i < j → ∀ᶠ n in U.f, send n i < send n j

namespace Graft

variable (P : Graft ι κ U)

private theorem test {α : Type} [Finite α] (e : α → κ) :
    ∀ᶠ n in U.f, ∀ i j, P.send n (e i) ≤ P.send n (e j) → e i ≤ e j := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases h : e j < e i
  · filter_upwards [P.lt h] with n hn hn'
    exact (hn.not_ge hn').elim
  · exact Eventually.of_forall fun _ _ => not_lt.mp h

-- As in Station.Plan.mapDomain_sup.
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private theorem sup (f g : MP G κ) :
    ∀ᶠ n in U.f, (f ⊔ g).mapDomain (P.send n) =
      f.mapDomain (P.send n) ⊔ g.mapDomain (P.send n) := by
  let s : Set κ := (f ⊔ g).support
  let : Finite s := (Finset.finite_toSet _).to_subtype
  have hf : ↑f.support ⊆ s := Finsupp.support_mono le_sup_left
  have hg : ↑g.support ⊆ s := Finsupp.support_mono le_sup_right
  filter_upwards [P.test ((↑) : s → κ)] with n hn
  have inj : InjOn (P.send n) s := fun i hi j hj e =>
    le_antisymm (hn ⟨i, hi⟩ ⟨j, hj⟩ e.le) (hn ⟨j, hj⟩ ⟨i, hi⟩ e.ge)
  ext1 j
  rw [Finsupp.sup_apply]
  by_cases h : j ∈ P.send n '' s
  · obtain ⟨i, hi, rfl⟩ := h
    rw [Finsupp.mapDomain_apply' s _ (Subset.refl _) inj hi,
      Finsupp.mapDomain_apply' s _ hf inj hi, Finsupp.mapDomain_apply' s _ hg inj hi]
    rfl
  · rw [Finsupp.mapDomain_of_not_mem_image_support h,
      Finsupp.mapDomain_of_not_mem_image_support (fun t => h (Set.image_mono hf t)),
      Finsupp.mapDomain_of_not_mem_image_support (fun t => h (Set.image_mono hg t)), sup_idem]

variable (T : Forum G ι S) (Q : Space.UL U (fun _ => S) R)

theorem scale {i j} (e : i < j) (c : Cell G) {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun n => (T.horizon (P.send n j) (P.send n i) c d).scale) U.f
      (𝓝 (c.area * d)) :=
  tendsto_const_nhds.congr' ((P.lt e).mono fun _ h => (T.scale h _ hd).symm)

variable [RankQuotients.{0}]

def forum : Forum G κ R where
  slot p f := Q.cls fun n => T.slot p (f.mapDomain (P.send n))
  slot_sup p f g := by
    rw [← Q.cls_sup]
    apply Q.cls_congr
    filter_upwards [P.sup f g] with n hn
    rw [hn, T.slot_sup]
  slot_smul g p f := by simp_rw [T.slot_smul, Q.cls_smul]
  len p f := by
    apply tendsto_nhds_unique ((Q.tendsto_len _).const_mul _)
    simp_rw [T.len, MP.mass_mapDomain]
    exact tendsto_const_nhds
  gauge i := Q.gauge fun n => T.gauge (P.send n i)
  good := T.good
  fine := T.fine
  fresh p f _ _ e := by
    apply nonpos_iff_eq_zero.mp
    apply (Q.gauge_ul _).le_of_le _ tendsto_const_nhds
    filter_upwards [P.lt e] with n h
    rw [Finsupp.mapDomain_single, T.fresh p f h]
  horizon j i c d := Q.window fun n => T.horizon (P.send n j) (P.send n i) c d
  scale e c _ hd := Q.window_scale _ (P.scale T e c hd)
  rect e c _ hd := (Q.windowUL _ (P.scale T e c hd)).rect
    ((P.lt e).mono fun _ h => T.rect h c hd)
  depth e c _ _ ha hb :=
    (Q.windowUL _ (P.scale T e c ha)).depth
      (Q.windowUL _ (P.scale T e c hb)) (Q.windowUL _ (P.scale T e c (add_nonneg ha hb)))
      ((P.lt e).mono fun _ h => T.depth h c ha hb)
  pays j _ _ i c d hi hd hc := by
    refine (Q.gauge_ul _).pays (w := fun _ _ => 1)
      (W := fun n k => T.horizon (P.send n j) (P.send n (i k)) (c k) (d k))
      (fun k => Q.windowUL _ (P.scale T (hi k) _ (hd k))) (fun _ => tendsto_const_nhds) ?_
    filter_upwards [eventually_all.mpr (fun k => P.lt (hi k)), P.test i] with n e h
    exact T.pays _ _ _ _ e hd fun _ _ ne eq =>
      hc ne (le_antisymm (h _ _ eq.le) (h _ _ eq.ge))
  early e p s t _ hs ht gs gt c _ hd hm := by
    let b := Q.windowUL _ (P.scale T e c hd.le)
    rw [← b.cls_sp, ← b.cls_sp]
    apply b.cls_le
    filter_upwards [P.lt e] with n h
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    exact T.early h p s t hs ht gs gt c hd hm
  late e p s t _ hs ht gs gt c _ hd hm := by
    let b := Q.windowUL _ (P.scale T e c hd.le)
    rw [← b.cls_sp, ← b.cls_sp]
    apply b.cls_le
    filter_upwards [P.lt e] with n h
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    exact T.late h p s t hs ht gs gt c hd hm

theorem weak (hw : T.Weak) : (P.forum T Q).Weak := by
  intro p c hc ε hε
  filter_upwards [hw p c hc ε hε] with a ha i
  choose x hx hx' using fun n => ha (P.send n i)
  refine ⟨Q.cls x, ?_, (Q.gauge_ul _).le_of_le _ tendsto_const_nhds
    (Eventually.of_forall hx')⟩
  rw [R.dist_eq]
  refine le_of_tendsto ((Q.tendsto_dist _ _).const_mul _) ?_
  filter_upwards with n
  rw [Finsupp.mapDomain_single, ← S.dist_eq]
  exact hx n

theorem indisc (hi : T.Indisc) : (P.forum T Q).Indisc := by
  intro α _ _ e e' he he' a t
  have lift (f : α → κ) :
      t.eval (slotEval R (P.forum T Q).slot f) =
      Q.cls (fun n => t.eval (slotEval S T.slot (P.send n ∘ f))) := by
    induction t with
    | var v =>
      cases v
      simp only [PPTerm.eval, slotEval, Finsupp.mapDomain_comp]
      rfl
    | _ =>
      simp [PPTerm.eval, *, Q.cls_top, Q.cls_bot, Q.cls_sup, Q.cls_inf, Q.cls_map, Q.cls_pre]
  rw [lift, lift]
  apply tendsto_nhds_unique (Q.tendsto_len _)
  refine (Q.tendsto_len _).congr' ?_
  filter_upwards [P.test e, P.test e'] with n h h'
  exact hi _ _
    (fun _ _ e => not_le.mp (fun g => (he' e).not_ge (h' _ _ g)))
    (fun _ _ e => not_le.mp (fun g => (he e).not_ge (h _ _ g))) _

end Graft

end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
