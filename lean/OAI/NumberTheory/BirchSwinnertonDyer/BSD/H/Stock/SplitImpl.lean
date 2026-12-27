module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Solo

/-!
# Harvesting the second port

Complete the two desk splitting operations, with joint entropy and
height accounting. Use an extractor (by maximality) spending very
little beyond total rebate, with many copies of the first port. Align
the second ports of these copies, using the single-copy estimates and
echo comparisons to show:

* This alignment leaves final potential unchanged.
* The second ports combined give entropy amplified by the number
  of copies, despite everything the extractor does.
* Now we can quote a discount at least the sum including the *input*
  rebates (before the split). Thus the new output only has to pay
  the difference in rebates, plus tolerance.

The single first port already gave the complementary entropy; its
potential is succored by the original. Thus height splits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open Set Scales PState HeightGame


namespace Stock
variable {X : Stock F A} {e : Axis} {f : A → B} {v : Base}

namespace Fork
variable (p : Fork X e f v)

variable (q : Extractor p.Y)

/-! ## The harvest -/

def lane (i : q.I) : q.Λ → X.Label := q.rack.p (some i)

/-- Use the extractor, but align the Z ports. -/
def aligned (i : q.I) : PState F p.Y.Label :=
  p.align q.m (q.d i)

lemma substate (i : q.I) (s) :
    ((p.aligned q i).eval s).pull (p.lane q i) ≤ (q.load (p.aligned q)).eval s := by
  rw [Extractor.load,eval_add,Extractor.heap,Rack.eval_pile]
  refine le_trans ?_ (Multiset.le_add_right ..)
  exact q.rack.le_stack _ (some i)

def output : PState F q.Λ := (q.load (p.aligned q)).shift (-(p.delta.delay q.m))

@[instance_reducible]
def harvest : Stock F (q.I → B) where
  Label := q.Λ
  state := p.output q
  bound := max (q.m + X.bound) (p.output q).exists_supp.choose
  supp := (p.output q).exists_supp.choose_spec.mono (Iio_subset_Iio (le_max_right ..))
  sym l i := f (X.sym (p.lane q i l))
  holds s := by
    rw [output,eval_shift,Coeff.eval_neg]
    exact (Config.holds_tuple (fun i =>
      ((p.align_z q.m (q.d i) s).pull _).mono (p.substate q i s))).back

lemma fare_harvest (z : q.Λ → C) (x s) :
    ((p.harvest q).state.eval s).fare z x =
      ((q.load (p.aligned q)).eval s).fare z ((p.delta.delay q.m).eval s + x) := by
  simp only [harvest,output,eval_shift,Coeff.eval_neg,Config.fare_shift,sub_neg_eq_add,add_comm]

lemma reads_output : Reads q.key (p.harvest q).sym :=
  fun _ _ h => funext fun i => congrArg f (congrFun h (some i))

lemma harvest_swing :
    (q.heap (p.aligned q)).Swing (q.heap q.start) (q.m+p.bound) q.key := by
  apply q.rack.swing
  rintro (_|i)
  · exact q.cut_aux.swing
  · exact p.swing (q.shift i)

lemma harvest_rebate :
    q.aux.discount + Fintype.card q.I * X.rebate ≤ (p.harvest q).rebate :=
  rebate_bound _ (le_max_left ..)
    (((q.load_quote (S := p.aligned q) p.after.le (fun i => p.align_quote (q.shift i))).shift
      (p.low_delta.delay_low q.m).neg).read (p.reads_output q))

lemma height_split {ε : ℝ} (h : q.Extracts ε) :
    p.Y.height + (p.harvest q).height / Fintype.card q.I ≤ X.height + ε := by
  have pot : (p.harvest q).state.potential = (q.load q.start).potential :=
    (potential_shift ..).trans ((p.harvest_swing q).settle q.late)
  have step : (p.harvest q).height / Fintype.card q.I ≤ p.Y.rebate - X.rebate + ε := by
    rw [div_le_iff₀ (by positivity),height_def,pot]
    refine (sub_le_sub (show _ < _ from h).le (p.harvest_rebate q)).trans_eq ?_
    ring
  rw [height_def, X.height_def]
  linarith [p.potential_Y]

/-! ## Upper bound and continuation by clipping -/

lemma face_fare (i : q.I) (z : X.Label → C) (x s) :
    (((q.heap (p.aligned q)).face (q.m+p.bound)).eval s).fare (z ∘ p.lane q i) x =
      (p.Y.state.eval (drop q.m s)).fare z x := by
  rw [Extractor.heap,Rack.face_pile,Rack.eval_pile]
  refine (q.rack.fare _ (some i) z x).trans ?_
  change (((p.align q.m (q.d i)).face (q.m+p.bound)).eval s).fare z x = _
  rw [p.align_face (q.shift i),eval_delay]

lemma fare_lane (i : q.I) (z : X.Label → C) (x s) :
    ((p.harvest q).state.eval (clip (q.m+p.bound) s)).fare (z ∘ p.lane q i) x =
      (p.Z.state.eval (drop q.m s)).fare z x := by
  rw [p.fare_harvest, Extractor.load, (p.harvest_swing q).left.fare_clip q.late,
    p.face_fare, p.fare_Z, Coeff.eval_delay, clip, drop_splice,
    splice_left p.high_delta.dep]

lemma lane_le (i : q.I) (g : B → C) (x) :
    ((p.harvest q).map fun z => g (z i)).entropy x ≤ (p.Z.map g).entropy x :=
  Stock.entropy_clip_le _ (q.m+p.bound) x <|
    (((p.Z.state.short.map (fun W => W.fare (g ∘ p.Z.sym) x)).tendsto_drop q.m).mpr
      (p.Z.fare_map g x)).congr fun s => (p.fare_lane q i (g ∘ p.Z.sym) x s).symm

lemma continues_harvest (i : q.I) : (X.map f).Continues e ((p.harvest q).map fun z => z i) where
  le g x := (p.lane_le q i g x).trans (p.Z_le g x)
  steps := by
    refine .single ⟨q.m,p.lane q i,p.z.delay q.m,-(p.l.delay q.m),
      q.rack.surj (some i),rfl,p.low_z.delay_low q.m,(p.low_l.delay_low q.m).neg,
      fun s => ⟨?_,?_⟩⟩
    · change _ ≤ (p.output q).eval s
      rw [output,eval_shift,Coeff.eval_neg,← Config.pull_shift]
      have le : _ ≤ (Config.shift (-(p.delta.delay q.m).eval s)
          ((p.aligned q i).eval s)).pull (p.lane q i) :=
        Multiset.map_le_map (p.align_old q.m (q.d i) s)
      rw [Config.pull_shift] at le
      exact le.trans (Multiset.map_le_map (p.substate q i s))
    · simpa [p.eval_z,Base.place] using ((p.harvest q).map (fun z => z i)).holds s

lemma harvest_upper (x) :
    (p.harvest q).entropy x ≤ Fintype.card q.I * p.Z.entropy x := by
  refine ((p.harvest q).entropy_tuple id x).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => p.lane_le q i id x)

lemma harvest_free : (p.harvest q).entropy (-v) = 0 :=
  ((p.harvest_upper q (-v)).trans (by rw [p.Z_free,mul_zero])).antisymm ((p.harvest q).entropy_nonneg _)

/-! ## Matching lower bound -/

lemma harvest_earns :
    (q.heap (p.aligned q)).Earns (q.m+p.bound) q.key (p.harvest q).sym
      (fun s => (p.delta.delay q.m).eval s + e.val)
      (Fintype.card q.I * p.rate (0,1)) := by
  let r (i : Option q.I) := i.elim 0 (fun _ => p.rate (0,1))
  rw [show _ * p.rate (0,1) = ∑ i, r i by simp [r,Fintype.sum_option]]
  apply q.rack.earns (Sockets.funcs (fun _ => ()) (fun _ => f ∘ X.sym))
  · rintro (_|i)
    · exact q.cut_aux.earns_zero _ _
    · exact p.earns (q.shift i)
  · rintro (_|i)
    · exact fun _ _ _ => rfl
    · exact fun _ _ h => congrFun h i

lemma harvest_rate :
    (p.harvest q).entropy e.val = Fintype.card q.I * p.rate (0,1) :=
  le_antisymm ((p.harvest_upper q e.val).trans_eq (by rw [p.Z_rate]))
    ((p.harvest_earns q).le (p.harvest_swing q).left q.late
      (((p.harvest q).fare e.val).congr fun s => p.fare_harvest q _ _ s))

/-! ## Splitting -/

theorem split {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Stock F A) (I : Type) (_ : Fintype I) (_ : Nonempty I) (T : Stock F (I → B)),
      R.Ready e ∧ T.Ready e ∧
      X.Continues e R ∧ (∀ i, (X.map f).Continues e (T.map fun z => z i)) ∧
      (R.map f).Also v ∧ T.entropy (-v) = 0 ∧
      R.entropy e.val = p.rate (e.val,0) ∧
      T.entropy e.val = Fintype.card I * p.rate (0,1) ∧
      R.height + T.height / Fintype.card I ≤ X.height + ε := by
  obtain ⟨t,ht⟩ := extractor p.Y hε
  have y := p.Y.continues_promote e
  have z := (p.harvest t).continues_promote e
  obtain ⟨R,costock,eq,le,ready,also⟩ := (p.Y.promote e).enforce
    (fun _ : Unit => f) (fun _ => v) (fun _ => (y.map f).free p.Y_free)
  refine ⟨R,t.I,inferInstance,inferInstance, (p.harvest t).promote e,
    ready e (p.Y.ready_promote e), ready_promote .., (p.continues_Y.trans y).trans (costock e),
    fun i => (p.continues_harvest t i).trans (z.map _), also (),
    z.free (p.harvest_free t), ?_, (entropy_promote ..).trans (p.harvest_rate t),
    le_trans (add_le_add (le.trans (height_promote ..))
      (div_le_div_of_nonneg_right (height_promote ..) (by positivity))) (p.height_split t ht)⟩
  rw [← p.Y_rate, ← p.Y.entropy_promote e, entropy, eq]
  rfl

end Fork
end Stock

namespace Stock.SplitImpl
variable (X : Stock F A)

theorem reveal {e : Axis} (he : X.Ready e) (f : A → B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Stock F A) (I : Type) (_ : Fintype I) (_ : Nonempty I) (Z : Stock F (I → B)),
      Y.Ready e ∧ Z.Ready e ∧
      X.Continues e Y ∧ (∀ i, (X.map f).Continues e (Z.map fun z => z i)) ∧
      (Y.map f).Also e.val ∧
      Y.entropy e.val = X.entropy e.val - (X.map f).entropy e.val ∧
      Z.entropy e.val = Fintype.card I * (X.map f).entropy e.val ∧
      Y.height + Z.height / Fintype.card I ≤ X.height + ε := by
  obtain ⟨p⟩ : Nonempty (Fork X e f e.val) := inferInstance
  obtain ⟨Y,I,i,j,Z,a,b,c,d,v,-,y,z,w⟩ := p.split hε
  refine ⟨Y,I,i,j,Z,a,b,c,d,v,?_,by rw [z,p.rate_ready he rfl],w⟩
  rw [y, ← p.rate_sum,p.rate_ready he rfl,add_sub_cancel_right]

theorem cut (e : Axis) (v : Base) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Stock F A) (I : Type) (_ : Fintype I) (_ : Nonempty I) (Z : Stock F (I → A)),
      Y.Ready e ∧ Z.Ready e ∧
      X.Continues e Y ∧ (∀ i, X.Continues e (Z.map fun z => z i)) ∧
      Y.entropy v = 0 ∧ Z.entropy (-v) = 0 ∧
      Y.entropy e.val + Z.entropy e.val / Fintype.card I = X.entropy e.val ∧
      Y.height + Z.height / Fintype.card I ≤ X.height + ε := by
  obtain ⟨p⟩ : Nonempty (Fork X e id v) := inferInstance
  obtain ⟨Y,I,i,j,Z,a,b,c,d,v',z',y,z,w⟩ := p.split hε
  refine ⟨Y,I,i,j,Z,a,b,c,d, Y.entropy_zero_of_also v', z', ?_,w⟩
  rw [y,z,mul_div_cancel_left₀ _ (by positivity),p.rate_sum]

end Stock.SplitImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
