module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.RatGuard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RatRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Sticker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Port
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.OpsPorts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat BSD.Bound Log Filter

variable {α β I : Type} {b : Budget α}


namespace Trip

structure Range (t : Trip b I) where
  top : α → ℝ
  lin : Lin b.u top
  le : ∀ i, t.c i ≤ top i

variable {t : Trip b I}

def Range.high (r : Range t) : Trip b I := { t with
  c := r.top, lc := r.lin, forward := fun i => (t.forward i).mono le_rfl (r.le i) le_rfl }

lemma horizon (t : Trip b I) (w : Ctrl b.u ℝ) : ∃ r : Range t, Slate r.top w := by
  let d i := ell (w i)
  have h : Lin b.u d := w.expLin
  refine ⟨⟨_,t.lc.max h,fun i => le_max_left ..⟩,1,fun i => ?_⟩
  rw [one_mul]
  refine le_trans ?_ (Real.exp_le_exp.mpr (le_max_right ..))
  rw [show d i = _ from rfl, exp_ell]
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)



variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}

variable {w : α → Wrd I}

private lemma width (t : Trip b I) (D) (p : Span b) (v) :
    (D + (arch t.x p).val).width v = D.width v + (if t.x = v then p.val else 0) := by
  by_cases h : t.x = v
  · subst v; simp [arch]
  · simp [arch,h,Ne.symm h]


omit [Finite I] in
private lemma margin (t : Trip b I) (h : Load M b B w) (v) :
    (h.tgtW t).margin v =
      (if t.x = v then t.lc.mult (M.cost (.plus t.A)) else 0) + h.valid.margin v :=
  ModelPlan.Valid.margin_ins_mul _ _ _ _ _ _

lemma enough (t : Trip b I) (h : Load M b B w) {D} (hs : t.Stable (h.tgtW t).margin D) :
    ∃ (r : Range t) (p s : Span b),
      let E := D + (arch t.x p).val
      t.Stable (h.tgtW r.high).margin E ∧
      t.Detect t.x E s.val ∧
      Slate r.top s.val := by
  obtain ⟨s,hi⟩ := t.invoice_x D
  obtain ⟨r,hr⟩ := t.horizon s.val
  let a := M.cost (.plus t.A)
  have ha : 0 ≤ a := M.cost_nonneg _
  let p : Span b := ⟨r.lin.mult a, by simpa using r.lin.mult.monotone' ha⟩
  have hp : Slate r.top p.val := .mult _ _
  refine ⟨r,p,⟨s.val+p.val+p.val,add_nonneg (add_nonneg s.property p.property) p.property⟩,
    hs.stretch (by simp [arch]) ?_, .inl ⟨rfl,?_⟩, (hr.add hp).add hp⟩
  · intro v
    rw [Pi.sub_apply,Pi.sub_apply,width,margin t h,margin r.high h]
    change _ ≤ _ - ((if t.x = v then p.val else 0) + h.valid.margin v)
    rw [← sub_sub (_+_),add_sub_cancel_right]
    gcongr
    apply le_add_of_nonneg_left
    split
    · simpa using t.lc.mult.monotone' ha
    · exact le_rfl
  · have e (s d c : Ctrl b.u ℝ) : s+c+c - (d+c+(d+c)) = s - (d+d) := by abel
    simpa [Track.Invoice,width,t.ne,e] using hi


section
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T} {S : Station R B D} {k : Gate b I}
variable {u v w : α → Wrd I}
variable {f : ∀ i, WOp (u i) (v i)} {g : ∀ i, WOp (v i) (w i)} {j : ∀ i, WOp (u i) (w i)}

/-- Identity criterion at one twist in sensors. -/
private lemma arrow_comp (hk : k.WF) {d a c}
    (p : S.Pledge (k.cuts D) d f)
    (q : S.Pledge (k.cuts D) 0 g)
    (r : S.Pledge (k.cuts D) d j)
    (sf : ∀ i, (f i).Single (k.key i)) (sg : ∀ i, (g i).Single (k.key i))
    (sj : ∀ i, (j i).Single (k.key i))
    (he : ∀ i z l, (g i).mat z l * (f i).mat z l = (j i).mat z l)
    (h : a + d ≤ c) :
    p.arrow.app a c h ≫ q.arrow.app c c (add_zero _).le = r.arrow.app a c h := by
  funext s
  have fee : ((f s.i).comp (g s.i)).cost ≤ D.eval s.i d := by
    simpa using add_le_add (p.cost s.i) (q.cost s.i)
  have e := ((sf _).comp (sg _)).eval_eq (sj _) (hk.key_wfAt ..)
    ((p.admits s).comp (q.admits s)).ready (r.admits s).ready
    ((STw.ofTT _).monotone' fee) ((STw.ofTT _).monotone' (r.cost _))
    (fun l _ => by rw [WOp.testMat,WOp.testMat,WOp.mat_comp,he])
  rw [← s.cuts_gate _ D,WOp.eval_comp] at e

  have l := congrArg (fun z => (sections I _).map
    (z.app _ _ (s.fee (show D.eval s.i d ≤ D.eval s.i d from le_rfl) h))) e
  erw [Sat.relax_app,Sat.relax_app,Sat.relax_app,
    Sat.comp_app _ _ (p.arrow.fee s h) (q.arrow.fee s (add_zero c).le),Functor.map_comp] at l
  exact l

private lemma undo [S.Standard] (hk : k.WF) {d a c}
    (p : S.Pledge (k.cuts D) d f)
    (q : S.Works .glob 0 g)
    (r : S.Pledge (k.cuts D) d j)
    (sf : ∀ i, (f i).Single (k.key i)) (sj : ∀ i, (j i).Single (k.key i))
    (he : ∀ i z l, (g i).mat z l * (f i).mat z l = (j i).mat z l)
    (h : a + d ≤ c)
    (hx : (p.src.rig a).Represented) (hy : (p.tgt.rig c).Represented)
    (hz : (r.tgt.rig c).Represented)
    (hm : TwinLeft ((Γmap (QSlot.map (k.cuts D) (S.evalX0 g))).app c))
    (hr : r.Lifts a c h) :
    p.Lifts a c h := by
  have qq := q.has.qslot p.tgt r.tgt
  rw [q.has.evalX0_qslot p.tgt r.tgt] at hm
  refine Rig.Lift.rational_sandwich hx hy hz _ hm (a := p.arrow.app a c h) ?_

  have e : (p.tgt.rig c).ap (r.tgt.rig c) ((Γmap (S.eval0 (k.cuts D) g)).app c) =
      qq.pledge.arrow.app c c (add_zero c).le :=
    qq.ap_app c c (add_zero c).le
  rw [e, arrow_comp hk p qq.pledge r sf (q.of_glob hk).single sj he h]
  exact hr

end

namespace Range

variable (r : Range t)

private def step (w : α → Wrd I) (i : α) : WOp (t.tgtW w i) (r.high.tgtW w i) :=
  (WOp.cutoff (.plus t.A) t.x (t.c i) (r.top i)).right (w i)

omit [Finite I] [LinearOrder I] in
private lemma mat (w : α → Wrd I) (i p l) :
    (r.step w i).mat p l * (t.opW w i).mat p l = (r.high.opW w i).mat p l := by
  simp [step, mat_opW, high, tgtW, tgt]


lemma at_height (hue : t.Hue) (h : Load M b B w) {D E} (le : D + t.fee ≤ E)
    (hx : t.Stable (h.srcW t).margin D)
    (hy : t.Stable (h.tgtW t).margin E)
    (hz : t.Stable (h.tgtW r.high).margin E)
    (s : Span b) (hs : t.Detect t.x E s.val) (sc : Slate r.top s.val) :
    (h.pledge t).Lifts D E le := by
  have q : (M.station b B).Works .glob 0 (r.step w) :=
    (Station.Ports.cutoff _ _ _ _ r.le (h.tgt t) (h.tgt r.high)).right h.valid
  refine undo t.wf (h.pledge t) q (h.pledge r.high) (fun i => (t.single i).right _)
    (fun i => (r.high.single i).right _) (r.mat w) le ?_ ?_ ?_ ?_ ?_
  · exact (h.pledge t).src.scan.repr (hx.conc_slot (M.paired (h.srcW t)))
  · exact (h.pledge t).tgt.scan.repr (hy.conc_slot (M.paired (h.tgtW t)))
  · exact (h.pledge r.high).tgt.scan.repr (hz.conc_slot (M.paired (h.tgtW r.high)))
  · exact t.twin_x (.plus t.A) r.le (h.tgt t) (h.tgt r.high) h.valid hy
  · exact hz.at_mark (h.tgtW r.high) (h.pledge r.high) (s := s) hs
      (r.high.tagged_betti h hue s sc) le

end Range


lemma stretched (t : Trip b I) (hue : t.Hue) (h : Load M b B w) :
    t.Carries M B w := by
  apply (h.pledge t).high
  filter_upwards [t.stable_high (h.srcW t).margin,
    ((Dial.ord b I).rays.high_shift t.fee).eventually (t.stable_high (h.tgtW t).margin)]
    with D hx hy
  obtain ⟨r,p,s,hz,hs,sc⟩ := t.enough h hy
  have hp := (arch t.x p).property
  apply (h.pledge t).of_post (le_add_of_nonneg_right hp) le_rfl
  · exact hy.contact (M.paired (h.tgtW t)) (t.contact t.x_mem _) rfl
  · exact r.at_height hue h _ hx (hy.add_unary _ (by exact Subtype.property _)) hz s hs sc

end Trip
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
