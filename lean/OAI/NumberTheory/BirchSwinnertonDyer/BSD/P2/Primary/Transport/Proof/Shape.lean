module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Proof.Rec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Grade

/-!
# Concatenated scores with ramp-shaped padding

The low part (up to threshold `a`) has levels like a scaled and
translated copy of R. The high part holds a payload over the prior
`P = [R ≥ 0]`. The padding parameters are arranged to agree at
the two children of an inf or add node, simplifying the concatenation
calculus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Proof

open SharedCat Score Filter Topology Set

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]

structure Shape (R : Score L) (a b m : ℝ) (f : Score (Iic (R.level 0))) (x : Score L) :
    Prop where
  sep : a ≤ b
  pos : 0 < m
  low : ∀ {t}, t ≤ a → x.level t = R.level ((t-b)/m)
  high : ∀ {t}, a < t → x.level t ≤ R.level 0
  top : x.restrict (R.level 0) = f

variable {R x y : Score L} {a b m : ℝ} {f g : Score (Iic (R.level 0))}

namespace Shape

variable (hx : Shape R a b m f x)
include hx

lemma low_le {t} (ht : t ≤ a) : R.level 0 ≤ x.level t := by
  rw [hx.low ht]
  exact R.antitone (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (ht.trans hx.sep)) hx.pos.le)

lemma lower : const a ≤ f := by
  rw [const_le_iff, ← hx.top]
  exact Subtype.ext (inf_eq_right.mpr (hx.low_le le_rfl))

lemma aligned : x.AlignedAt (R.level 0) :=
  fun t => (le_or_gt t a).imp hx.low_le hx.high


lemma high_eq {t} (ht : a < t) : (f.level t : L) = x.level t := by
  rw [← hx.top]
  exact inf_eq_left.mpr (hx.high ht)

lemma split (hR : R.Split) (hf : f.Split) : x.Split := by
  intro t
  rcases le_or_gt t a with ht|ht
  · rw [hx.low ht]; exact hR _
  rw [← hx.high_eq ht]
  obtain ⟨C, hC⟩ := hf t
  obtain ⟨D, hD⟩ := hR 0
  have hdis : Disjoint (f.level t : L) (C : L) :=
    disjoint_iff.mpr (congrArg Subtype.val hC.inf_eq_bot)
  have e : (f.level t : L) ⊔ (C : L) = R.level 0 :=
    congrArg Subtype.val hC.sup_eq_top
  exact ⟨(C : L) ⊔ D, hdis.isCompl_sup_right_of_isCompl_sup_left (by rw [e]; exact hD)⟩

lemma inf (hy : Shape R a b m g y) : Shape R a b m (f ⊓ g) (x ⊓ y) where
  sep := hx.sep
  pos := hx.pos
  low h := by rw [level_inf, hx.low h, hy.low h, inf_idem]
  high h := by rw [level_inf]; exact inf_le_of_left_le (hx.high h)
  top := by rw [restrict_inf, hx.top, hy.top]

omit hx

lemma shift {c : ℝ} (h : Shape R (a-c) (b-c) m f x) :
    Shape R a b m (f.shift c) (x.shift c) where
  sep := by linarith [h.sep]
  pos := h.pos
  low ht := by rw [level_shift, h.low (sub_le_sub_right ht c), sub_sub_sub_cancel_right]
  high ht := h.high (sub_lt_sub_right ht c)
  top := by rw [← h.top]; rfl


lemma scale {c : ℝ} (h : Shape R (a/c) (b/c) (m/c) f x) (hc : 0 < c) :
    Shape R a b m (f.scale c) (x.scale c) where
  sep := (div_le_div_iff_of_pos_right hc).mp h.sep
  pos := (div_pos_iff_of_pos_right hc).mp h.pos
  low ht := by
    rw [level_scale _ hc, h.low ((div_le_div_iff_of_pos_right hc).mpr ht), ← sub_div,
      div_div_div_cancel_right₀ hc.ne']
  high ht := by
    rw [level_scale _ hc]
    exact h.high ((div_lt_div_iff_of_pos_right hc).mpr ht)
  top := by rw [← h.top]; exact map_scale ..

lemma add (h : Shape R (a/2) (b/2) (m/2) f x) (i : Shape R (a/2) (b/2) (m/2) g y) :
    Shape R a b m (f + g) (x + y) where
  sep := by linarith [h.sep]
  pos := by linarith [h.pos]
  low {t} ht := by
    have ht' : t/2 ≤ a/2 := by linarith
    refine le_antisymm ((level_add_le_sup (add_halves t).le).trans ?_)
      (le_trans ?_ (inf_le_level_add (add_halves t).ge))
    all_goals
      rw [h.low ht', i.low ht', ← sub_div, div_div_div_cancel_right₀ (by norm_num)]
      simp
  high {t} ht :=
    (level_add_le_sup (add_halves t).le).trans (sup_le (h.high (by linarith)) (i.high (by linarith)))
  top := by rw [h.aligned.restrict_add, h.top, i.top]

include hx


lemma trace (hb : x.Bounded) :
    x.trace = ((R.scale m).shift b ⊓ const a).trace + f.trace - a * size (R.level 0) := by
  have e : x ⊓ const a = (R.scale m).shift b ⊓ const a := by
    ext t
    rw [level_inf, level_inf, level_shift, level_scale _ hx.pos, level_const]
    split
    · rw [hx.low (by assumption)]
    · simp
  have hf : f.Bounded := hx.top ▸ hb.map (isMap_restrict _)
  have x1 := hb.l1
  have f1 := hf.l1
  have h : x.call a = f.call a := by
    obtain ⟨-,c,-,hc⟩ := hb
    obtain ⟨-,d,-,hd⟩ := hf
    have xc := hc.trans (const_mono (le_max_left c d))
    have fd := hd.trans (const_mono (le_max_right c d))
    have e' (t) (ht : a < t) : size (f.level t) = size (x.level t) := by
      rw [← hx.high_eq ht]; rfl
    rw [← one_mul (x.call a), ← one_mul (f.call a)]
    exact le_antisymm (call_compare_box x1 f1 xc fd (fun t ht _ => by rw [e' t ht]))
      (call_compare_box f1 x1 fd xc (fun t ht _ => by rw [e' t ht]))
  rw [call_via_inf x1, e, call_low hx.lower] at h
  change _ = f.trace - a * size (R.level 0) at h
  linarith

end Shape


section
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L]

-- Variant of `Score.ind` (Indicator file) with a range parameter.
def jump (P : L) (a b : ℝ) : Score L where
  level t := if t ≤ a then ⊤ else if t ≤ b then P else ⊥
  left t := by
    apply le_antisymm
    · refine le_iInf₂ fun s hs => ?_
      split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | linarith
    split
    · exact le_top
    rename_i h
    split
    · obtain ⟨s,hs,hst⟩ := exists_between (lt_of_not_ge h)
      apply iInf₂_le_of_le s hst
      rw [_root_.ite_eq_right hs.not_ge, _root_.ite_eq_left (by linarith)]
    · rename_i h'
      obtain ⟨s,hs,hst⟩ := exists_between (max_lt (lt_of_not_ge h) (lt_of_not_ge h'))
      apply iInf₂_le_of_le s hst
      rw [_root_.ite_eq_right (max_lt_iff.mp hs).1.not_ge, _root_.ite_eq_right (max_lt_iff.mp hs).2.not_ge]
  exhaustive := top_unique (le_iSup_of_le a (by simp))
  separates := by
    obtain ⟨s,hs⟩ := exists_gt (max a b)
    apply bot_unique (iInf_le_of_le s _)
    rw [_root_.ite_eq_right (max_lt_iff.mp hs).1.not_ge, _root_.ite_eq_right (max_lt_iff.mp hs).2.not_ge]

lemma level_jump (P : L) (a b t) :
    (jump P a b).level t = if t ≤ a then ⊤ else if t ≤ b then P else ⊥ := rfl


lemma jump_bounds (P : L) (hab : a ≤ b) : const a ≤ jump P a b ∧ jump P a b ≤ const b := by
  refine ⟨(const_le_iff _).mpr (_root_.ite_eq_left le_rfl), fun t => ?_⟩
  rw [level_jump, level_const]
  split_ifs <;> first | exact le_top | exact le_rfl | linarith

end

def cap (R : Score L) (a b m : ℝ) :=
  (R.scale m).shift b ⊓ jump (R.level 0) a b

lemma cap_bounded (hR : R.Bounded) (hab : a ≤ b) (m) : (cap R a b m).Bounded :=
  ((hR.scale m).shift b).inf ⟨a,b,jump_bounds _ hab⟩

lemma cap_shape (R : Score L) (hab : a ≤ b) (hm : 0 < m) :
    Shape R a b m (const b) (cap R a b m) where
  sep := hab
  pos := hm
  low ht := by rw [cap, level_inf, level_jump, _root_.ite_eq_left ht, inf_top_eq, level_shift, level_scale _ hm]
  high ht := by
    rw [cap, level_inf, level_jump, _root_.ite_eq_right ht.not_ge]
    apply inf_le_of_right_le
    split
    · exact le_rfl
    · exact bot_le
  top := by
    apply le_antisymm
    · unfold Score.restrict
      rw [← map_const _ (isMap_restrict (R.level 0))]
      exact map_mono _ _ (inf_le_of_right_le (jump_bounds _ hab).2)
    · rw [const_le_iff, cap, level_restrict, level_inf, level_shift, level_scale _ hm, level_jump,
        sub_self, zero_div, _root_.ite_eq_left (le_refl b)]
      refine Subtype.ext (inf_eq_right.mpr ?_)
      split <;> simp


lemma leaf_shape (R : Score L) (hab : a ≤ b) (hm : 0 < m)
    (hx : const a ≤ x ∧ x ≤ const b) :
    Shape R a b m (x.restrict (R.level 0)) (cap R a b m ⊓ x) where
  sep := hab
  pos := hm
  low ht := by rw [level_inf, level_top_of_le hx.1 ht, inf_top_eq, (cap_shape R hab hm).low ht]
  high ht := by rw [level_inf]; exact inf_le_of_left_le ((cap_shape R hab hm).high ht)
  top := by
    rw [restrict_inf, (cap_shape R hab hm).top]
    apply inf_eq_right.mpr
    unfold Score.restrict
    rw [← map_const _ (isMap_restrict (R.level 0))]
    exact map_mono _ _ hx.2


lemma cheapCap (hR : R.Bounded) (hR0 : R ≤ 0) (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ((R.scale m).shift b).trace - (cap R a b m).trace ≤ ε := by
  have ht : Tendsto (fun m => (a-b)/m) atTop (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop _, (eventually_gt_atTop 0).mono fun _ hm =>
      div_neg_of_neg_of_pos (sub_neg.mpr hab) hm⟩
  have hl : Tendsto (fun m => size (R.level ((a-b)/m)) * (b-a))
      atTop (𝓝 (size (R.level 0) * (b-a))) :=
    ((continuous_size.tendsto _).comp ((R.tendsto_level_left 0).comp ht)).mul_const _
  filter_upwards [hl.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)), eventually_gt_atTop 0]
    with m he hm
  change size (R.level ((a-b)/m)) * (b-a) < _ at he
  let y := (R.scale m).shift b
  have hy : y.L1 := ((hR.scale m).shift b).l1
  have hyb : y ≤ const b := by
    rw [← zero_shift]
    exact (shift_le_shift _ _ b).mpr ((scale_mono m hR0).trans (zero_scale _).le)
  have h := (call_slope_bounds hy hab).2.trans (size_mono (y.strict_le_level _))
  rw [div_le_iff₀ (sub_pos.mpr hab), call_high hyb, sub_zero, call_via_inf hy] at h
  unfold y at h
  rw [level_shift, level_scale _ hm] at h

  rw [(cap_shape R hab.le hm).trace (cap_bounded hR hab.le _), trace_const]
  change _ - (_ + b * size (R.level 0) - a * size (R.level 0)) ≤ _
  linarith

lemma traceGapInf {z w : Score L} (hx : x.Bounded) (hy : y.Bounded) (hz : z.Bounded)
    (hw : w.Bounded) (hx' : x ≤ z) (hy' : y ≤ w) :
    (z ⊓ w).trace - (x ⊓ y).trace ≤ z.trace - x.trace + (w.trace - y.trace) := by
  have h := trace_mono (hx.l1.sup hy.l1) (hz.l1.sup hw.l1) (sup_le_sup hx' hy')
  linarith [trace_sup_add_inf hx.l1 hy.l1, trace_sup_add_inf hz.l1 hw.l1]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Proof
