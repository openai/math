module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Table
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Bid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Grove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PadApi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh

/-!
# Width tests after paying the insertion bill

New leaves are fresh (away from the cuts) and have strictly
negative width after paying their inserted seam. Test
the kernel slot on them together with the axes already assigned
to cuts. We can also count the root for sufficiently negative
pole sum or on bands.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

namespace P4.WX.Table
open LegTwist Ribbon _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {W : WX C} [Nonempty W.α]
variable {ι : Type} {J : Finset ι} {X : Corners J → Ribbon} {f : ι → ℝ}
variable (d : W.Table X f) {i : ι}

abbrev seat := d.pose (start J)
abbrev layout := d.lays (start J)
abbrev desk := d.wire (start J)

private def D := d.desk.base.d - d.bill

private lemma form :
    d.D = rectangle d.layout.base -
      ∑ i ∈ J, pair (d.loc i) d.root ((d.lays (finish J)).seam (d.loc i)) := by
  unfold root
  rw [d.pose_root (start J) (finish J)]
  rfl

private lemma leg_zero : d.D.leg = 0 := by
  simp [d.form]

private lemma seam_zero (hi : i ∈ J) {j} (n : j ≠ d.root) :
    d.D.twist.seam (d.loc i) j = 0 := by
  simp [d.form, SeamTuple.pair_apply, d.loc_ne hi, n]

private lemma width_calc (hi : i ∈ J) :
    d.D.twist.width (d.loc i) =
      mass (d.layout.base (d.loc i)) - mass ((d.lays (finish J)).seam (d.loc i)) := by
  simp [d.form, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [Twist.width_pair_left (d.loc_ne hi)]
  · intro j hj h
    exact Twist.width_pair_outside (fun e => h (d.inj hj hi e.symm)) (d.loc_ne hi) _

private lemma width (hi : i ∈ J) (u) :
    d.D.twist.width (d.loc i) u =
      (X (finish J)).width (f i) - ((X (finish J)).star.spoke (f i)).mass := by
  rw [d.width_calc hi]
  change mass (d.layout.base (d.loc i) u) - mass ((d.lays (finish J)).seam (d.loc i) u) = _
  rw [Sample.base_apply, (d.lays (finish J)).seam_apply (d.loc_finish hi), d.loc_name hi]
  change (X (start J)).width (f i) - _ = _
  rw [d.neg.width (start J) (finish J)]
  rfl

private lemma margin_zero (hi : i ∈ J) (l : W.I → W.L)
    (hl : l (d.loc i) = d.D.leg (d.loc i)) :
    W.margins d.layout.valid_word l (d.loc i) = 0 := by
  ext u
  rw [margins, Leg.sliceMargin_apply, hl, d.leg_zero]
  simp [Pose.margin_ne (d.loc_ne hi)]

private lemma bid (hi : i ∈ J) (l : W.I → W.L)
    (hl : l (d.loc i) = d.D.leg (d.loc i)) :
    Bid d.D.twist.seam d.root (d.loc i)
      (-d.D.twist.width (d.loc i) - W.margins d.layout.valid_word l (d.loc i)) := by
  rw [d.margin_zero hi l hl, sub_zero]
  refine ⟨d.loc_ne hi, fun _ => d.seam_zero hi, ?_⟩
  let w := -((X (finish J)).width (f i) - ((X (finish J)).star.spoke (f i)).mass)
  have hw : 0 < w := neg_pos.mpr (sub_neg.mpr (d.neg.gap i hi))
  have e : -d.D.twist.width (d.loc i) = Ctrl.const _ w := by
    ext u
    change -d.D.twist.width (d.loc i) u = w
    rw [d.width hi]
  rw [e]
  obtain ⟨a,b,p,h,_⟩ := Ctrl.credit_allowance (d.D.twist.seam (d.loc i) d.root)
    (Ctrl.const _ w) (fun _ => hw) (ExpLin.const _ w⁻¹)
  exact ⟨a,b,p,h⟩

private lemma away (hi : i ∈ J) : Away d.desk.base.ps (d.loc i) := by
  intro p hp n
  obtain ⟨a,ha,rfl⟩ := d.layout.mem_ps.mp hp
  rw [Pose.Lays.coe_cut] at n
  rcases live_pair _ _ _ n with h | h
  · subst a
    exact d.loc_fresh hi ha
  exact d.loc_ne hi h

private abbrev newSeats : Finset W.I := J.image d.loc
private abbrev count : Finset W.I := d.seat.leaves ∪ d.newSeats
private abbrev countRoot : Finset W.I := insert d.root d.count

private lemma size : d.count.card = d.desk.base.ps.length + J.card := by
  have disj : Disjoint d.seat.leaves d.newSeats := by
    rw [Finset.disjoint_left]
    intro a ha h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact d.loc_fresh hi ha
  change (_ ∪ d.newSeats).card = (d.seat.nodes.map _).length + _
  rw [Finset.card_union_of_disjoint disj, List.length_map, newSeats, Finset.card_image_iff.mpr d.inj]
  rw [Finset.card_def, NodePose.val_leaves, Multiset.coe_card]

private lemma not_counted : d.root ∉ d.count := by
  rintro h
  rcases Finset.mem_union.mp h with h | h
  · exact d.seat.root_notMem_leaves h
  · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
    exact d.loc_ne hi e

private lemma size_root : d.countRoot.card = d.desk.base.ps.length + J.card + 1 := by
  rw [countRoot, Finset.card_insert_of_notMem d.not_counted, d.size]

/-- Lower slot at a cut list `ps`, insertion bill, root cap `a`. -/
private abbrev owedCap (ps : List (Cut W.T)) (a : W.Cap) : Folio W.T :=
  ⟨ps, d.desk.base.d + d.desk.pole a - d.bill⟩

abbrev kernelComplex (k : Folio W.T) :=
  (cech W.I).cochain (k.page (W.XG (.clear _) d.desk.base.w))

private lemma lower {ps : List (Cut W.T)} {vs : List W.I}
    (reg : QSlot.Regular (W.XG (.clear _) d.desk.base.w) ps)
    (rooted : W.Rooted false ps vs)
    (away : ∀ i ∈ J, Away ps (d.loc i))
    (assigned : ∀ j ∈ d.seat.nodes, j ∈ vs) (z : W.Depth) :
    ∃ t : W.Depth, (d.root ∈ vs → z ≤ t) ∧
      ∀ (V : Finset W.I), V ⊆ d.countRoot →
        ∀ (a : W.Cap), (d.root ∈ V → a.deg ≤ t) →
        (d.kernelComplex (d.owedCap ps a)).IsGE (V.card - (ps.length : ℤ)) := by
  let F := W.XG (.clear _) d.desk.base.w
  obtain ⟨t,hz,test⟩ := (W.flex_ord (.clear _) d.layout.valid_word).lower_bid
    (U := d.newSeats) (r := d.root) (d := d.D) rooted
    (fun _ h => by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h; exact away i hi)
    (fun _ h => by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h; exact d.bid hi) z
  refine ⟨t, hz, fun V hv a ha => ?_⟩
  let g := d.D + unary d.root a.uniform
  have key : ((KSlot (RΓ F) ps).obj g).IsGE (V.card - (ps.length : ℤ)) := by
    rw [← Set.ncard_coe_finset]
    refine test _ (fun j hj => ?_) _ (by rw [Ctrl.mass_uniform]; exact ha)
    rcases Finset.mem_insert.mp (hv hj) with e | h
    · exact .inr (.inr e)
    rcases Finset.mem_union.mp h with h | h
    · exact .inl (assigned j ((d.seat.mem_leaves j).mp h))
    · exact .inr (.inl h)
  have e : d.owedCap ps a = ⟨ps,g⟩ := by
    rw [owedCap, ← sub_add_eq_add_sub]
    rfl
  rw [e]
  exact ((reg.slot_rel.app g).isGE _).mp key

/-- Negative-width kernel bound, and better by one for sufficiently low poles. -/
lemma sections :
    (∀ a, (d.kernelComplex (d.owed (d.desk.boxE a))).IsGE J.card) ∧
      ∃ t : W.Depth, ∀ a : W.Cap, a.deg ≤ t →
        (d.kernelComplex (d.owed (d.desk.boxE a))).IsGE (J.card + (1 : ℤ)) := by
  obtain ⟨t,_,test⟩ := d.lower (ps := d.desk.base.ps)
    (d.deal.records (start J)).valid.blank.regular
    (d.layout.rooted false) (fun _ => d.away) (fun _ => id) 0
  constructor
  · intro a
    have h := test d.count (Finset.subset_insert _ _) a
      (fun h => (d.not_counted h).elim)
    rw [d.size, Nat.cast_add, add_sub_cancel_left] at h
    exact h
  · refine ⟨t, fun a ha => ?_⟩
    have h := test d.countRoot (fun _ => id) a (fun _ => ha)
    rw [d.size_root, add_assoc, Nat.cast_add, add_sub_cancel_left,
      Nat.cast_add, Nat.cast_one] at h
    exact h

/-- With band mark, count root too, but there is an additional cut as well. -/
lemma bands (v k l) :
    (d.kernelComplex (d.owed (d.desk.boxB v k l))).IsGE J.card := by
  let p : Cut W.P := ⟨(v.single (max (l-k) 0)).uniform, by
    rw [← Ctrl.uniform_zero, Ctrl.uniform_le_uniform]
    simp⟩
  let a := v.single (-k)
  obtain ⟨t,hz,test⟩ := d.lower (ps := pinCut d.root p :: d.desk.base.ps)
    (vs := d.root :: d.seat.nodes)
    ((d.deal.records (start J)).valid.band v k l).blank.regular
    (d.layout.root_mark_rooted (.pin p))
    (fun _ hi => (d.away hi).pin (d.loc_ne hi) p)
    (fun _ => List.mem_cons_of_mem _) a.deg
  have h := test d.countRoot (fun _ => id) a (fun _ => hz List.mem_cons_self)
  rw [d.size_root, List.length_cons, Nat.cast_add, Nat.cast_add, Nat.cast_add,
    add_sub_add_right_eq_sub, add_sub_cancel_left] at h
  exact h

variable [LinearOrder ι]

lemma absoluteE {a} (ha : d.deal.High a) (n : ℤ) (hn : n < J.card) :
    AbsoluteExactAt ((cubeFr J).cochain (d.deal.E ha).vp) n := by
  refine PitDeck.absolute _ (s₀ := start J) (fun _ => Finset.empty_subset _)
    (d.reductionE ha) ?_
  have := d.sections.1 a
  exact (d.kernelComplex _).exactAt_of_isGE J.card n hn

lemma absoluteB (v k l) (n : ℤ) (hn : n < J.card) :
    AbsoluteExactAt ((cubeFr J).cochain (d.deal.B v k l).vp) n := by
  refine PitDeck.absolute _ (s₀ := start J) (fun _ => Finset.empty_subset _)
    (d.reductionB v k l) ?_
  have := d.bands v k l
  exact (d.kernelComplex _).exactAt_of_isGE J.card n hn

/-- Reading into sufficiently long bands, as one more insertion.
Here the fiber exactness extends through top cube degree. -/
lemma absolutePrism {a} (ha : d.deal.High a) (v : W.Plc) :
    ∃ L : W.Depth, ∀ {k} (e : v.get a = -k) {l}, L ≤ l →
      ∀ n : ℤ, n ≤ J.card →
        AbsoluteExactAt ((Cell.arrow.prod (cubeFr J)).cochain (d.deal.prism ha v l e).vp) n := by
  obtain ⟨t,h⟩ := d.sections.2
  refine ⟨a.deg - v.get a - t, fun {k} e {l} hl n hn => ?_⟩
  refine PitDeck.absolute (d.deal.prism ha v l e) (s₀ := ⟨false, start J⟩)
    (fun _ => ⟨bot_le, Finset.empty_subset _⟩) (d.reductionPrism ha v l e) ?_
  let b := v.set a (-(max l k))
  have hb : b.deg ≤ t := by
    have eq : b.deg = a.deg - v.get a - max l k := by
      dsimp only [b]
      rw [Places.deg_set]
      abel
    rw [eq, sub_le_comm]
    exact hl.trans le_sup_left
  have := h b hb
  exact (d.kernelComplex _).exactAt_of_isGE (J.card + 1 : ℤ) n (by omega)

end P4.WX.Table
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
