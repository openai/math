module
import OAI.NumberTheory.Langlands.Score.Bounds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Face
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Bid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epic
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstIndex

/-!
# Mixed first-machine arrows

A feed combines cropping and a width hop. The two projections commute.
-/

@[expose] public section
noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

open Mixed

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}
variable {b d : Vec g} {V Z : Width g} {i j : Ix}

namespace Crop

variable (J : Crop a b)

def feed (F : GField) (V W : Width g) (i : Ix) : Mor (Page V a F) (Page W b F) :=
  J.wire F V ≫ₐ rad F (axes b) V W i

abbrev sent (M : Press g τ) (F : GField) (V W : Width g) (i : Ix) :=
  M.gen.map (J.feed F V W i)

lemma feed_zero : J.feed F W W 0 = J.wire F W := by
  simp [feed,rad_id]

lemma level (J : Crop a a) : J.l = 0 :=
  le_antisymm (by simpa using J.le) J.nn

lemma feed_level (J : Crop a a) : J.feed F V W i = rad F (axes a) V W i := by
  simp [feed,J.wire_id J.level]


lemma square (h : Hop V.w W.w i) :
    rad F (axes a) V W i ≫ₐ J.wire F W =
      J.wire F V ≫ₐ rad F (axes b) V W i :=
  rad_row h J.tall

lemma feed_comp (K : Crop b d) (L : Crop a d) (eq : L.l = J.l + K.l)
    (hi : Hop Z.w V.w i) (hj : Hop V.w W.w j) :
    J.feed F Z V i ≫ₐ K.feed F V W j = L.feed F Z W (i+j) := by
  unfold feed
  rw [Mor.seq_assoc, ← Mor.seq_assoc (rad ..), K.square hi,
    Mor.seq_assoc, rad_comp _ _ _ _ _ hi.nn hj.nn (by linarith [hj.sub_degree]),
    ← Mor.seq_assoc, J.wire_comp K L eq]

lemma sent_epi (h : Hop V.w W.w i) : (J.sent M F V W i).Epic := by
  rw [sent,feed,M.gen.map_seq]
  exact J.wire_epi.seq (M.epic_rad h)

abbrev leg (F : GField) (W : Width g) :=
  First.row W W (padIn F a b J.l)

lemma leg_wire : J.leg F W ≫ₐ J.wire F W = aid _ := by
  rw [wire,leg,row_cmul _ _ J.tall, ← row_one]
  apply row_congr
  filter_upwards [fit J.nn J.pos J.le] with n hn
  exact ins_rows hn

lemma wire_cancel (x : Cut M W b F) :
    (M.gen.map (J.wire F W)).push ((M.gen.map (J.leg F W)).push x) = x := by
  rw [← Mor.seq_push, ← M.gen.map_seq,J.leg_wire,M.gen.map_aid,Mor.aid_push]

lemma index_le {A : Coeff F a b} (free : Bound A 0) (nn : 0 ≤ i) :
    (M.gen.map (First.row W W A)).push (M.index F (axes a) W i) ≤
      M.index F (axes b) W i := by
  rcases le_total W.w i.degree with h|h
  · rw [M.index_top (m := axes b) nn h]; exact le_top
  let U := (frame g).width (W.w - i.degree)
  have hop : Hop W.w U.w i :=
    ⟨nn,U.nonneg, (OrdFrame.width_w (sub_nonneg.mpr h)).symm⟩
  rw [← M.rad_ker hop, ← M.rad_ker hop, Mor.push_le_iff, ← Mor.ker_seq,
    ← M.gen.map_seq, ← rad_row (Z := U) hop (tall_same free),
    M.gen.map_seq, Mor.ker_seq, ← Mor.push_le_iff, Mor.push_ker]
  exact bot_le

lemma wire_index (nn : 0 ≤ i) :
    (M.gen.map (J.wire F W)).push (M.index F (axes a) W i) =
      M.index F (axes b) W i := by
  apply le_antisymm (index_le (bound_tr (bound_pad _)) nn)
  exact (J.wire_cancel _).ge.trans (Mor.push_mono _ (index_le (bound_pad _) nn))

lemma kernel_sent (hop : Hop V.w W.w i) :
    (J.sent M F V W i).ker = M.index F (axes a) V i ⊔ (M.gen.map (J.wire F V)).ker := by
  rw [sent,feed,M.gen.map_seq,Mor.ker_seq,M.rad_ker hop,← J.wire_index hop.nn,Mor.pull_push]


lemma wire_slot [Powered M] {f : Profile F.G} (hf : f.Step) :
    (M.gen.map (J.wire F W)).push (M.slot F (axes a) W f) = M.slot F (axes b) W f :=
  le_antisymm ((power M).row_slot J.tall.2 hf) ((J.wire_cancel _).ge.trans
    (Mor.push_mono _ ((power M).row_slot (tall_same (bound_pad _)).2 hf)))

lemma steps [Powered M] (hop : Hop V.w W.w i) :
    (M.reed F (axes a) V).Steps (M.reed F (axes b) W) i (J.sent M F V W i).push := by
  rw [sent, feed, M.gen.map_seq]
  refine ⟨?_,?_⟩
  · intro f hf
    change Mor.push _ (M.slot _ _ _ _) = _
    rw [Mor.seq_push,J.wire_slot hf,(power M).rad_slot hop hf]
  · intro j hj
    change Mor.push _ (M.index _ _ _ _) = _
    rw [Mor.seq_push,J.wire_index (add_nonneg hop.nn hj),M.push_index hop hj]

end Crop


lemma width_zero (z : W.w = 0) (x y : Cut M W a F) : x = y :=
  let h (x : Cut M W a F) : x = ⊤ := eq_rank le_top (by
    rw [total_rank,z,mul_zero]
    exact rk_nonneg _)
  (h x).trans (h y).symm

variable {v : Vec g}

lemma rad_pit [Powered M] (hp : Over F P) (hv : 0 ≤ v) (hop : Hop V.w W.w i) :
    (M.gen.map (rad F (axes a) V W i)).push (pit M V a c I P v h) =
      pit M W a c I P v h := by
  rcases W.nonneg.eq_or_lt with z|pos
  · exact width_zero z.symm ..
  induction I using fit_induct (F := F) (h := h) pos with
  | base I f => exact (carry_rad hp f hop).low (drop_cone hv)
  | step I J K s j k => rw [pit_split s,Mor.push_sup,j,k,pit_split s]

lemma Crop.sent_pit [Powered M] [BoxBranchAPI] (J : Crop a b)
    (hp : Over F P) (hv : 0 ≤ v) (hop : Hop V.w W.w i) :
    (J.sent M F V W i).push (pit M V a c I P v h) =
      pit M W b c I P v (h - v ⬝ᵥ J.loss P) := by
  rcases W.nonneg.eq_or_lt with z|pos
  · exact width_zero z.symm ..
  rw [sent,feed,M.gen.map_seq,Mor.seq_push,
    J.project_pit' hp (pos.trans_le (hop_le hop)) hv, rad_pit hp hv hop]

lemma full_band (W : Width g) (F : GField) : ∃ (I : Band) (h : ℝ), 0 ≤ h ∧ h * I.len = W.w * F.d := by
  let I : Band := ⟨0,0.54,by norm_num,by norm_num⟩
  exact ⟨I,_,div_nonneg (mul_nonneg W.nonneg (d_pos F).le) I.len_pos.le,
    div_mul_cancel₀ _ I.len_pos.ne'⟩

/-- If J loses enough that a piece in its kernel maps onto K's target. -/
lemma Crop.separate [Powered M] [BoxBranchAPI] (J : Crop a b) (K : Crop a d)
    (hi : Hop V.w W.w i) (hj : Hop V.w Z.w j)
    (s : Face g) (left : J.edge s = d s.1) (right : K.edge s = 0) :
    (J.sent M F V W i).ker ⊔ (K.sent M F V Z j).ker = ⊤ := by
  rw [J.kernel_sent hi, K.kernel_sent hj]
  suffices (M.gen.map (J.wire F V)).ker ⊔ (M.gen.map (K.wire F V)).ker = ⊤ from
    top_unique (this.ge.trans (sup_le_sup le_sup_right le_sup_right))
  obtain ⟨I,h,hh,mass⟩ := full_band V F
  have e : Fits V F I h := mass.le
  have low := J.strip_ker (c := 1) (M := M) s e
  rw [left] at low
  have le := (M.gen.map (K.wire F V)).push_mono low
  rw [K.strip_project s right le_rfl e] at le
  have all : strip M V d (1:F.G) I h s.1 s.tip (d s.1) = ⊤ := by
    refine eq_rank le_top ?_
    rw [strip_rank K.pos s.over e (K.pos _).le le_rfl, div_self (K.pos _).ne',
      mul_one, rect_rank e, max_eq_left hh,mass,total_rank]
    exact le_of_eq (by ring)
  rw [all] at le
  rw [← Mor.pull_push, top_unique le, Mor.pull_top]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First Mixed
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable [Issued M] [BoxBranchAPI]
variable {D : ScorePair (Cut M W a F) L} {s : Face g} {d : ℝ}

lemma pane_paid (ha : Pos a) (hh : 0 ≤ h) (e : Fits W F I h)
    (le : d ≤ a s.1) (t) :
    Paid M ((pane M W a c I h s d).gt t) := by
  rcases lt_or_ge t 0 with l|l
  · rw [gt_full pane_nn l]
    rw [Paid, show M.d _ ⊤ = 0 from (M.flat 0).d_top _]
    exact EReal.zero_ne_bot
  rw [pane_gt ha e le l]
  rcases le_or_gt (d-t) 0 with hl|hl
  · rw [strip_zero hl]; exact paid_bot
  exact (tile_quote (flag_over s.over)
    ⟨notch_pos ha hl, notch_le (by linarith)⟩ e hh).1



open Filter _root_.Topology in
lemma HasCones.pane_cut (cover : HasCones D) (dense : D.Dense (M.d _))
    (ha : Pos a) (hh : 0 ≤ h) (mass : h * I.len = W.w * F.d) (hw : 0 < W.w)
    (hd : 0 ≤ d) (lt : d < a s.1) :
    ∃ y, D.cut (strip M W a c I h s.1 s.tip d) y := by
  have e : Fits W F I h := mass.le
  let x := pane M W a c I h s d
  have b : x.Bounded := ⟨_,_,pane_range hd⟩
  suffices ∃ y, D.rel x y by
    obtain ⟨_,rel⟩ := this
    exact ⟨_,_,_,rel,(pane_gt ha e lt.le le_rfl).trans (by rw [sub_zero]),rfl⟩
  apply dense _ b (pane_paid ha hh e lt.le)
  intro u hu
  have small : Tendsto (fun q : ℝ => rk (⊤ : Cut M W a F) * (h/q)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := h)).div_atTop tendsto_id
      |>.const_mul (rk (⊤ : Cut M W a F))
  obtain ⟨q,pos,cost⟩ := ((eventually_gt_atTop 0).and
    (small.eventually (gt_mem_nhds (sub_pos.mpr hu)))).exists
  obtain ⟨_,y⟩ := cover c I _ (flag_over (i := s.1) s.over)
    (Pi.single s.1 q) (Pi.single_nonneg.mpr pos.le) (q*d)
  have r := y.scale (1/q)
  obtain ⟨below,above⟩ := pane_cone (M := M) (c := c) ha hh mass hw lt pos
  refine ⟨_,⟨_,r⟩,below,?_⟩
  have l := r.bounded.1.l2.l1
  have z := Score.mean_monotone b.l2.l1 (l.addConst _) above
  rw [Score.addConst_eq_add, Score.mean_add l (Score.bounded_constant _).l2.l1,
    Score.mean_constant] at z
  linarith only [z,cost]

omit [Issued M] [BoxBranchAPI] in
lemma mate_sup {α : Type} {s : Finset α} {x : α → Cut M W a F}
    (ok : ∀ i ∈ s, ∃ y, D.cut (x i) y) : ∃ y, D.cut (s.sup x) y := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact ⟨_,D.bot⟩
  | @insert i s _ ih =>
    obtain ⟨_,left⟩ := ok i (Finset.mem_insert_self ..)
    obtain ⟨_,right⟩ := ih (fun _ m => ok _ (Finset.mem_insert_of_mem m))
    rw [Finset.sup_insert]
    exact ⟨_, left.sup right⟩

variable {b : Vec g} {V : Width g} {i : Ix}

lemma HasCones.kernel_cut (cover : HasCones D) (dense : D.Dense (M.d _))
    (hw : 0 < W.w) (J : Crop a b) (hop : Hop W.w V.w i)
    {z} (idx : D.cut (M.index F (axes a) W i) z) :
    ∃ y, D.cut (J.sent M F W V i).ker y := by
  obtain ⟨I,h,hh,mass⟩ := full_band W F
  rw [J.kernel_sent hop, ← J.kernel_eq (c := 1) hh mass,
    ← Finset.sup_univ_eq_iSup]
  obtain ⟨_,mate⟩ := mate_sup (s := Finset.univ)
    (x := fun s => strip M W a 1 I h s.1 s.tip (J.edge s)) fun s _ =>
      cover.pane_cut dense J.bigger hh mass hw (J.edge_nn s) (J.edge_lt s)
  exact ⟨_,idx.sup mate⟩

open RankProjection

lemma HasCones.project (cover : HasCones D)
    (J : Crop a b) (hop : Hop W.w V.w i)
    {L' : Type} [CompleteLattice L'] [Ranked L'] [CutOK L']
    (q : RankProjection L L')
    (ker : D.cut ((ofEpic (J.sent_epi hop)).comap ⊥) (q.comap ⊥)) :
    HasCones (D.project (ofEpic (J.sent_epi hop)) q ker) := by
  intro c I P hp v hv h
  obtain ⟨_,mate⟩ := cover c I P hp v hv (h + v ⬝ᵥ J.loss P)
  refine ⟨_,_,_,mate,?_,rfl⟩
  apply Score.ext_gt
  intro t
  rw [score_gt,ofEpic_map]
  rcases lt_or_ge t 0 with ht|ht
  · rw [gt_full cone_nonneg ht, gt_full cone_nonneg ht,Mor.push_top,(J.sent_epi hop).range]
  · rw [cone_gt hv ht, cone_gt hv ht,J.sent_pit hp hv hop, add_sub_right_comm, add_sub_cancel_right]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
