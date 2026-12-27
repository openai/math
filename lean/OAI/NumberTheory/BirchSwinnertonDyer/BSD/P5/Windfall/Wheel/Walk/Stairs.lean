module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Walk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Coin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Steady
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Cover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths

/-! # Sharp price of comparable trips -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul Log BSD.Bound
open scoped SharedCat.Cut

variable {α β I : Type} {b : Budget α} {C : Context}
variable {B : α → AxBlock ℝ I} {t : Trip b.loose I} {s : I → α → ℝ}

namespace Walk
variable [Finite I] [LinearOrder I]
variable (w : Walk C b B t s) {D : OTb b.loose I}

private abbrev srcWard := (w.src.dress.slot t.cuts).ward
private abbrev tgtWard := (w.tgt.dress.slot t.cuts).ward

private def At (D) :=
  (w.srcWard D).Paid (w.tgtWard (D+t.fee)) (w.eval.Γ.app D _ le_rfl)

omit [Finite I] [LinearOrder I] in
private lemma dst (h : t.Stable w.room D) : t.Stable w.tgt.margin (D+t.fee) :=
  (h.mono le_sup_right).add_unary _ (fun i => (t.pays i).nonneg)

-- Abbreviate the predicate while aligning QSlot instances.
open QSlot in
private def Glare {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    {P : Type*} [Category* P] [Preadditive P]
    (Y : Sh I T (Obj P)) (ps) (q) (d) :=
  IsSplitMono ((Γmap (π (QSlot Y ps) [q])).app d)

private lemma glare {b : Budget α}
    {P : Type*} [Category* P] [Preadditive P] [IsIdempotentComplete P] [HasFiniteBiproducts P]
    {Y : Sh I (OTb b I) (Obj P)} {t : Track b I} {m d}
    (h : t.Stable m d) (pair : Paired m Y) (q)
    (s : t.Detect t.x d (mass q.val)) :
    Glare Y t.cuts (unaryCut t.x q) d :=
  h.detector_q pair q s

open QSlot in
private lemma test {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    {W : Store} {X Y : Sh I T (Obj W.O)}
    {u : Dress W X} {v : Dress W Y}
    {ps qs} {e} {f : Sat (QSlot X ps) (QSlot Y ps) e}
    {a : Restr X ps qs} {k : Restr Y ps qs} {d : T}
    (p : (u.slot qs).Paid (v.slot qs) (f.descend a k))
    (q) (l : qs = q :: ps)
    (sm : Glare v.Y ps q (d+e)) :
    ((u.slot ps).ward d).Paid ((v.slot ps).ward (d+e)) (f.Γ.app d _ le_rfl) := by
  subst qs
  have l := List.subset_cons_of_subset q (List.Subset.refl ps)
  have post := (v.matchHom_res _ _ k (killed_of_subset _ l)).app (d+e)
  have h := (p.down (killed_of_subset _ l)).app d _ le_rfl
  rw [Sat.Γ_append,Sat.append_app] at h
  exact (post.psm (by rw [res_cons_pi]; exact sm)).paid_of_comp h

private lemma narrow (g : t.Hue) (h : t.Stable w.room D) (n : t.On s D.width) :
    w.At D := by
  obtain ⟨d,sl,m⟩ := detect_x w.stunt (D := D+t.fee)
    (by rw [Twist.width_add]; exact n.add w.cheap)
  obtain ⟨a,k,p⟩ := w.pay_mark d g sl
  exact test p (unaryCut t.x ((atlas _).cut false d)) rfl
    (glare (w.dst h) w.tgt_pair _ (by simpa))

private lemma contact (h : t.Stable w.room D) {q} (hcontact : Contact t.cut q)
    (l : w.At (D+q.val)) : w.At D := by
  have r : D ≤ D + q.val := le_add_of_nonneg_right q.property
  refine (((w.tgt.dress.slot t.cuts).match_rise (homOfLE (add_le_add_left r t.fee))).psm
    ((w.dst h).contact w.tgt_pair hcontact (add_right_comm ..))).paid_of_comp ?_
  exact (((w.src.dress.slot t.cuts).match_rise (homOfLE r)).paid.comp l).congr
    (by rw [Sat.pre, Sat.post])


section
variable (r : β → α)

omit [Finite I] [LinearOrder I] in
private lemma cuts_pull (t : Trip b.loose I) :
    (t.pull r).cuts = t.cuts.map (Twist.reindexMap r (.refl _)).cut :=
  congrArg ([·]) (Track.cut_pull ..)

private abbrev source :=
  (w.src.pullTxn r).qslot (C.model.reindex_descends r .rfl w.has.src
    (w.pull r).has.src (cuts_pull r t))

private abbrev target :=
  (w.tgt.pullTxn r).qslot (C.model.reindex_descends r .rfl w.has.tgt
    (w.pull r).has.tgt (cuts_pull r t))

private lemma square :
    (w.source r).Rel (w.target r) w.eval (w.pull r).eval :=
  C.model.reindex_eval r .rfl w.has (w.pull r).has (cuts_pull r t) (t.pull_fee r)

private lemma target_paid (d) :
    ((w.tgtWard d).pull r).PIso ((w.pull r).tgtWard _) ((w.target r).app d) := by
  have c := (w.tgt.coat r).slot (Twist.reindexMap_rays r _) w.tgt.pmat (w.pull r).tgt.pmat
    (w.tgt_pair.single t.cut) ((w.pull r).tgt_pair.single (t.pull r).cut)
    (by intro; rw [show [(t.pull r).cut] = _ from cuts_pull r t]; rfl)
    (σq := w.target r) (Txn.natRel_π _ _)
  exact c.app d

private abbrev journey :=
  w.eval.prepend (QSlot.π w.src.X t.cuts)

private lemma journey_sq :
    (w.src.pullTxn r).Rel (w.target r) w.journey (w.pull r).journey :=
  (w.square r).prepend (Txn.natRel_π _ _)

end

private lemma wire {N E} (l : w.At N) (h : N+t.fee ≤ E) :
    (w.src.ward N).Paid (w.tgtWard E) (w.journey.Γ.app N E h) := by
  unfold journey
  rw [Sat.Γ_prepend, Sat.prepend_app]
  refine (w.src.dress.match_pi _ _).paid.comp ?_
  exact ((show Ward.Paid .. from l).comp
    ((w.tgt.dress.slot t.cuts).match_rise (homOfLE h)).paid).congr (by rw [Sat.post])

private lemma of_wire (st : t.Stable w.room D)
    (h : (w.src.ward D).Paid (w.tgtWard _) (w.journey.Γ.app D _ le_rfl)) : w.At D := by
  unfold journey at h
  rw [Sat.Γ_prepend, Sat.prepend_app] at h
  exact ((w.src.dress.match_pi _ _).pse
    ((st.mono le_sup_left).split_π w.src_pair)).paid_of_comp h

private lemma fan {g : Fringe b.loose} {i A N} (F : g.Fan i A N D)
    (h : t.Stable w.room D) (h' : t.Stable w.room A) (l : (w.pull g.drop).At N) : w.At D := by
  refine w.of_wire h ((w.src.fan F (h'.mono le_sup_left).wide).test ?_)
  refine (w.target_paid g.drop _).psm.paid_of_comp ?_
  have sq := w.journey_sq g.drop
  erw [Category.assoc, sq.comm D _ le_rfl]
  unfold Bill.row
  erw [Category.assoc, Iso.inv_hom_id_assoc]
  erw [Sat.pre]
  exact (w.pull g.drop).wire l _


variable {a : I → Ctrl b.loose.u ℝ}

private lemma x (g : t.Hue) (u : t.Funded w.room s a D)
    (sl : Slate (s t.x) (D.width t.x)) : w.At D := by
  obtain ⟨f,_,_,F,z,u',y⟩ := u.thin t.y_mem (w.stunt.lin _)
  apply w.fan F u.stable z.stable
  apply (w.pull f.drop).narrow (g.pull _) u'.stable
  rintro v (rfl|rfl)
  · apply Slate.of_le _ (Twist.width_mono F.ND t.x)
    rw [show f.up D = D.reindex f.drop f.lin from rfl, Twist.width_reindex]
    exact sl.reindex f.drop f.lin
  · exact y

private lemma funded (g : t.Hue) (u : t.Funded w.room s a D) : w.At D :=
  let ⟨f,_,_,F,z,u',sl⟩ := u.thin t.x_mem (w.stunt.lin _)
  w.fan F u.stable z.stable ((w.pull f.drop).x (g.pull _) u' sl)

private lemma hue (g : t.Hue) : w.Paid := by
  apply Dress.paid_high (w.src_pm t.cut) (w.tgt_pm t.cut)
  filter_upwards [t.stable_high w.room, w.stunt.funded w.small]
  rintro D u ⟨_,h,_,f⟩
  exact w.contact u h (w.funded g f)

theorem paid : w.Paid :=
  w.paid_of_hue fun F k => (w.paint F k).hue

end Walk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
