module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Apply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Mean


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Vol.Ban Probe
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S}

open Jensen Jensen.JImpl

def incline (b : Series X Y) (a : ℝ) : Series X Y :=
  fun k => (a : ℂ)^k • b k

/-- Jet arrow at radius a, for a series at our center and a source change e. -/
def slopeJet (b : Series X X) (a : ℝ) (e : Y ≅ X) : Jets Y X :=
  fun n => mapPi (fun _ => e.hom) ≫ (jet n).map (incline b a)

def dial (X : Ban ℂ S) (n : ℕ) (a : ℝ) : JetObj n X ⟶ JetObj n X :=
  mapPi (fun i => (a : ℂ)^(i : ℕ) • 𝟙 X)

section

variable (b : Series X X) (e : Y ≅ X) (n : ℕ) {a s : ℝ}

omit [S.Saturated] in
lemma dial_comp (ha : 0 < a) (hs : 0 < s) :
    dial X n (s/a) ≫ dial X n (a/s) = 𝟙 _ := by
  simp [dial,← mapPi_comp,smul_smul,← mul_pow, hs.ne', ha.ne']

omit [S.Saturated] in
lemma dial_natural (ha : 0 < a) :
    slopeJet b a e n ≫ dial X n (s/a) = dial Y n (s/a) ≫ slopeJet b s e n := by
  refine pi_ext fun j => pi_ext' fun i => ?_
  simp only [slopeJet,dial,Category.assoc,mapPi_π,ι_mapPi_assoc,
    Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id,ι_jet_π]
  rw [toe,toe]
  split
  · rw [incline,incline,Linear.comp_smul,Linear.comp_smul,smul_smul,smul_smul]
    congr 1
    calc
      _ = (↑(s/a) : ℂ)^i.val * ((↑(s/a) : ℂ) * ↑a)^(j.val-i.val) := by
        rw [mul_pow, ← mul_assoc, ← pow_add,Nat.add_sub_of_le (by omega)]
      _ = _ := by simp [ha.ne']
  · simp

lemma dial_cost (ha : 0 < a) : ocost (dial X n a) (n * max 0 (log a)) = 0 := by
  rw [dial,ocost_mapPi]
  refine Finset.sum_eq_zero fun i _ =>
    le_zero_iff.mp ((ocost_smul _ _ ?_).trans (ocost_id X le_rfl).le)
  rw [exp_zero,mul_one,norm_pow,Complex.norm_real,norm_of_nonneg ha.le,
    ← exp_log ha,log_exp,← exp_nat_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le)
    (le_max_left ..) |>.trans' (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)))

lemma slopeJet_price (ha : 0 < a) (hs : 0 < s)
    (ia : IsIso (slopeJet b a e n)) (is : IsIso (slopeJet b s e n))
    {t u : ℝ} (ht : t + n * |log a - log s| ≤ u) :
    price (slopeJet b a e) n u ≤ price (slopeJet b s e) n t := by
  rw [price,price,Det.liftCost_iso,Det.liftCost_iso]
  refine ENNReal.div_le_div_right ?_ _
  have hz : inv (slopeJet b a e n) =
      dial X n (s/a) ≫ inv (slopeJet b s e n) ≫ dial Y n (a/s) := by
    rw [← cancel_epi (slopeJet b a e n), IsIso.hom_inv_id,← Category.assoc,
      dial_natural _ _ _ ha, Category.assoc,IsIso.hom_inv_id_assoc,dial_comp _ ha hs]
  rw [hz]
  refine (ocost_mono _ ?_).trans ((ocost_comp _ _ _ _).trans
    ((add_le_add (dial_cost n (by positivity)).le ((ocost_comp _ _ t _).trans
      (add_le_add le_rfl (dial_cost n (by positivity)).le))).trans ?_))
  · rw [log_div hs.ne' ha.ne',log_div ha.ne' hs.ne']
    have hz : |log a - log s| = max 0 (log s-log a) + max 0 (log a-log s) := by
      rw [abs_eq_max_neg]; grind
    rw [hz,mul_add] at ht
    linarith
  · simp

lemma slopeJet_source {Z : Ban ℂ S} (g : Z ≅ X) (hn : 0 < n)
    (ia : IsIso (slopeJet b a e n)) (t u : ℝ) :
    price (slopeJet b a g) n (t+u) ≤ price (slopeJet b a e) n t + ocost (e.hom ≫ g.inv) u := by
  rw [price,price,
    show slopeJet b a g n = mapPi (fun _ => g.hom ≫ e.inv) ≫ slopeJet b a e n from by
      rw [slopeJet,slopeJet,← Category.assoc, ← mapPi_comp]; simp]
  rw [Det.liftCost_iso,Det.liftCost_iso,IsIso.inv_comp,inv_mapPi]
  refine (ENNReal.div_le_div_right (ocost_comp ..) _).trans ?_
  simp [ENNReal.add_div, ocost_mapPi, IsIso.inv_comp,
    mul_div_assoc, ENNReal.mul_div_cancel (by positivity : (n:ℝ≥0∞) ≠ 0) (by finiteness)]

end

/-- Predicted radius drifts with length and tolerance. -/
def predicted (a : ℝ) (n : ℕ) (t : ℝ) := a * exp (-t/n)

structure Drift (a L : ℝ) (n : ℕ → ℕ) (t : ℕ → ℝ) : Prop where
  length : Tendsto n atTop atTop
  tolerance : Tendsto t atTop atTop
  tends : Tendsto (fun k => predicted a (n k) (t k)) atTop (𝓝 L)

variable {a L : ℝ} {n : ℕ → ℕ} {t : ℕ → ℝ} (p : Drift a L n t)

lemma predicted_range (ha : 0 < a) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    predicted a m u ∈ Set.Icc 0 a :=
  ⟨by unfold predicted; positivity, mul_le_of_le_one_right ha.le
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))⟩

namespace Drift
include p

lemma range (ha : 0 < a) : L ∈ Set.Icc 0 a :=
  isClosed_Icc.mem_of_tendsto p.tends (by
    filter_upwards [p.tolerance.eventually (eventually_ge_atTop 0)] with k hk
    exact predicted_range ha _ hk)

lemma add (C : ℝ) : Drift a L n (fun k => t k + C) where
  length := p.length
  tolerance := tendsto_atTop_add_const_right _ _ p.tolerance
  tends := by
    have ht := p.tends.mul (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp p.length) (a := -C)).rexp
    simpa only [predicted, Function.comp_apply, neg_add,add_div, exp_add, ← mul_assoc, exp_zero, mul_one] using ht

lemma eventually_high (ha : 0 < a) {b : ℝ} (hb : L < b) (C : ℝ) :
    ∀ᶠ k in atTop, C + n k * (log a - log b) ≤ t k := by
  filter_upwards [(p.add (-C)).tends.eventually (ge_mem_nhds hb),
    p.length.eventually (eventually_gt_atTop 0)] with k hk hn
  have h := log_le_log (by unfold predicted; positivity) hk
  rw [predicted,log_mul ha.ne' (by positivity), log_exp,
    ← le_sub_iff_add_le',div_le_iff₀ (by positivity)] at h
  linarith

lemma eventually_low (ha : 0 < a) {b : ℝ} (hb : 0 < b) (h : b < L) :
    ∀ᶠ k in atTop, t k ≤ n k * (log a - log b) := by
  filter_upwards [p.tends.eventually (le_mem_nhds h),
    p.length.eventually (eventually_gt_atTop 0)] with k hk hn
  have hh := log_le_log hb hk
  rw [predicted,log_mul ha.ne' (by positivity), log_exp,
    ← sub_le_iff_le_add',le_div_iff₀ (by positivity)] at hh
  linarith

end Drift

open TopologicalSpace Metric Potential MeasureTheory ArcCat

/-- Data for drifting to smaller radii. Potential d needn't be proper
across the boundary if this is just one given expansion. -/
structure Frame (d : ℂ → EReal) (c : ℂ) (s : Series X X) (a : ℝ) where
  pos : 0 < a
  center : d c ≠ ⊥
  mark : ∃ r, Formula r (incline s a) d c a
  U : Opens ℂ
  contains : ball c a ⊆ U
  w : Measure ℂ
  f : of (U := U) X ⟶ of X
  square : Square f d w
  raw : f.raw ⟨c,contains (mem_ball_self pos)⟩ = s

namespace Frame

variable {d : ℂ → EReal} {c : ℂ} {s : Series X X}
  (h : Frame d c s a) (e : Y ≅ X)

lemma mem : c ∈ h.U := h.contains (mem_ball_self h.pos)

lemma smaller {b : ℝ} (hb : b < a) : closedBall c b ⊆ h.U :=
  (closedBall_subset_ball hb).trans h.contains

lemma expands_eq {b : ℝ} (hb : 0 ≤ b)
    (hi : closedBall c b ⊆ h.U) :
    (expands ⟨c,b,hb⟩ hi).map h.f = incline s b := by
  refine Formal.ext fun k => ?_
  rw [expands_apply]
  simp [incline,h.raw]

include h

lemma formula {b : ℝ} (hb : 0 < b) (le : b ≤ a) :
    ∃ r, Formula r (incline s b) d c b := by
  rcases le.eq_or_lt with rfl|h'
  · exact h.mark
  rw [← expands_eq h hb.le (h.smaller h')]
  exact Local.exists_formula h.square.nuclear h.square.logs
    ⟨c,b,hb.le⟩ _ hb h.center

lemma nonneg {b : ℝ} (hb : 0 ≤ b) (le : b ≤ a) :
    0 ≤ increment d c b := by
  rcases hb.eq_or_lt with rfl|hb
  · rw [Potential.Local.increment_zero]
  obtain ⟨r,f⟩ := h.formula hb le
  exact sub_nonneg.mpr f.leMean.le

lemma law {b : ℝ} (hb : 0 < b) (le : b ≤ a) :
    ∃ r, Law r (slopeJet s b e) (ENNReal.ofReal (increment d c b)) := by
  obtain ⟨r,f⟩ := h.formula hb le
  exact ⟨r,f.law _⟩

lemma iso {b : ℝ} (hb : 0 < b) (le : b ≤ a) (m : ℕ) :
    IsIso (slopeJet s b e m) :=
  (h.law e hb le).choose_spec.iso _

lemma continuous {b : ℝ} (hb : 0 ≤ b) (i : closedBall c b ⊆ h.U) :
    ContinuousWithinAt (increment d c) (Set.Ici 0) b := by
  rcases hb.eq_or_lt with rfl|hb
  · rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,Potential.Local.increment_zero]
    exact h.square.mass.tendsto_increment_zero h.mem h.center
  exact (h.square.mass.continuousAt_increment hb i).continuousWithinAt

include p

lemma upper : limsup (fun k => price (slopeJet s a e) (n k) (t k)) atTop ≤
    ENNReal.ofReal (increment d c L) := by
  have hh (b : ℝ) (hb : 0 < b) (le : b ≤ a) (hl : L < b ∨ b = a) :
      limsup (fun k => price (slopeJet s a e) (n k) (t k)) atTop ≤
        ENNReal.ofReal (increment d c b) := by
    obtain ⟨_,law⟩ := h.law e hb le
    refine ge_of_tendsto law.iterated (.of_forall fun u => ?_)
    refine limsup_le_of_le (h := ?_)
    have ht : ∀ᶠ k in atTop, u + n k * (log a - log b) ≤ t k := by
      rcases hl with hl|rfl
      · exact p.eventually_high h.pos hl u
      · simpa using p.tolerance.eventually (eventually_ge_atTop u)
    filter_upwards [ht,p.length.eventually (eventually_gt_atTop 0)] with k hk hn
    exact (slopeJet_price _ _ _ h.pos hb (h.iso e h.pos le_rfl _) (law.iso _)
      (by rwa [abs_of_nonneg (sub_nonneg_of_le (log_le_log hb le))])).trans
        (price_le_curveQ _ hn u)
  obtain ⟨hL,hL'⟩ := p.range h.pos
  rcases hL'.eq_or_lt with rfl|hlt
  · exact hh _ h.pos le_rfl (.inr rfl)
  refine ge_of_tendsto (ENNReal.tendsto_ofReal ((h.continuous hL (h.smaller hlt)).mono
    (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hL)))) ?_
  filter_upwards [Ioo_mem_nhdsGT hlt] with b hb
  exact hh b (hL.trans_lt hb.1) hb.2.le (.inl hb.1)

/-- Lower bound in the interior on an adapted ball. -/
lemma lower_ready (hi : closedBall c a ⊆ h.U) (hr : Ready (pre e.hom h.f))
    {b : ℝ} (hb : 0 < b) (hl : b < L) :
    ENNReal.ofReal (increment d c b) ≤
      liminf (fun k => price (slopeJet s a e) (n k) (t k)) atTop := by
  let P : Idx := ⟨⟨c,a,h.pos.le⟩,h.pos,1,by decide⟩
  have r : Reg (pre e.hom h.f) P := (h.square.reg_iff e (P := P) hi).mpr h.center
  let m := h.square.toFine e hr
  obtain ⟨u⟩ := hr.exists_mult r.guard
  obtain ⟨C,fee⟩ := r.back_fee r (Con.self _) u
  have asym := r.asym_G (m.fin r) (div_pos hb P.pos) C
  rw [m.rate_inner r hb (hl.le.trans (p.range h.pos).2)] at asym
  refine (asym.comp p.length).liminf_eq.ge.trans (liminf_le_liminf ?_)
  filter_upwards [p.eventually_low h.pos hb hl, p.tolerance.eventually
    (eventually_ge_atTop 0)] with k hk hn
  refine ENNReal.div_le_div_right ?_ _
  rw [slopeJet,← h.expands_eq h.pos.le hi,Square.fee_liftCost e r]
  refine (ocost_mono _ ?_).trans (fee _ _ hn)
  simp
  rw [log_div hb.ne' P.pos.ne']
  dsimp [P]
  linarith

lemma lower (hi : closedBall c a ⊆ h.U) {b : ℝ} (hb : 0 < b) (hl : b < L) :
    ENNReal.ofReal (increment d c b) ≤
      liminf (fun k => price (slopeJet s a e) (n k) (t k)) atTop := by
  obtain ⟨_,g,-,hr⟩ := smaller_source h.square.column
  rw [← add_zero (liminf ..)]
  refine ge_of_tendsto (tendsto_const_nhds.add (ocost_tendsto (e.hom ≫ g.inv))) ?_
  refine .of_forall fun u => (h.lower_ready (p.add u) g hi hr hb hl).trans ?_
  rw [Monotone.map_liminf_of_continuousAt
    (f := (· + ocost (e.hom ≫ g.inv) u)) (by intro x y hxy; exact add_le_add hxy le_rfl) _ (by fun_prop)]
  exact liminf_le_liminf ((p.length.eventually (eventually_gt_atTop 0)).mono fun k hk =>
    slopeJet_source s e _ g hk (h.iso e h.pos le_rfl _) _ _)
end Frame

lemma Drift.return (ha : 0 < a) {b : ℝ} (hb : 0 < b) (le : b ≤ a) (q : Drift a L n t) :
    Drift b (L * (b/a)^2) n (fun k => t k + n k * (log a - log b)) where
  length := q.length
  tolerance := tendsto_atTop_mono (fun _ =>
    le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sub_nonneg_of_le (log_le_log hb le)))) q.tolerance
  tends := by
    refine (q.tends.mul_const _).congr' ?_
    filter_upwards [q.length.eventually (eventually_gt_atTop 0)] with k hk
    rw [predicted,predicted,neg_add,add_div,exp_add,neg_div, neg_div,mul_div_cancel_left₀ _ (by positivity),
      neg_sub,exp_sub,exp_log ha,exp_log hb]
    field_simp

namespace Frame
variable {d : ℂ → EReal} {c : ℂ} {s : Series X X}
  (h : Frame d c s a) (e : Y ≅ X)

include h p

lemma boundary_lower {b : ℝ} (hb : 0 < b) (hl : b < L) :
    ENNReal.ofReal (increment d c b) ≤
      liminf (fun k => price (slopeJet s a e) (n k) (t k)) atTop := by
  have near : ∀ᶠ r in 𝓝[<] a, b < L * (r/a)^2 := by
    have hco : ContinuousWithinAt (fun r => L * (r/a)^2) (Set.Iio a) a := by fun_prop
    exact hco.eventually (lt_mem_nhds (by simpa [h.pos.ne']))
  obtain ⟨r, hr, hr', hr''⟩ := (near.and (Ioo_mem_nhdsLT h.pos)).exists

  let h' : Frame d c s r := { h with
    pos := hr'
    mark := h.formula hr' hr''.le
    contains := ball_subset_closedBall.trans (h.smaller hr'') }
  refine (h'.lower (p.return h.pos hr' hr''.le) e (h.smaller hr'') hb hr).trans
    (liminf_le_liminf (.of_forall fun k => slopeJet_price _ _ _ hr' h.pos
      (h.iso e hr' hr''.le _) (h.iso e h.pos le_rfl _) ?_))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg_of_le (log_le_log hr' hr''.le))]

/-- Precise limit as long as the drifted disk is interior. -/
lemma limit (i : closedBall c L ⊆ h.U) :
    Tendsto (fun k => price (slopeJet s a e) (n k) (t k)) atTop
      (𝓝 (ENNReal.ofReal (increment d c L))) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ (h.upper p e)
  rcases (p.range h.pos).1.eq_or_lt with rfl|hL
  · rw [Potential.Local.increment_zero, ENNReal.ofReal_zero]
    exact zero_le
  refine le_of_tendsto (ENNReal.tendsto_ofReal
    ((h.square.mass.continuousAt_increment hL i).continuousWithinAt (s := Set.Iio L))) ?_
  filter_upwards [Ioo_mem_nhdsLT hL] with b hb
  by_cases hi : closedBall c a ⊆ h.U
  · exact h.lower p e hi hb.1 hb.2
  · exact h.boundary_lower p e hb.1 hb.2

lemma error (i : closedBall c L ⊆ h.U) :
    Tendsto (fun k => (price (slopeJet s a e) (n k) (t k)).toReal -
      increment d c (predicted a (n k) (t k))) atTop (𝓝 0) := by
  obtain ⟨lo,hi⟩ := p.range h.pos
  have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (h.limit p e i)
  rw [ENNReal.toReal_ofReal (h.nonneg lo hi)] at ht
  have hp := tendsto_nhdsWithin_iff.mpr ⟨p.tends,.of_forall fun k =>
    show predicted a (n k) (t k) ∈ Set.Ici 0 from mul_nonneg h.pos.le (by positivity)⟩
  simpa using ht.sub ((h.continuous lo i).tendsto.comp hp)

omit p

lemma interior (i : closedBall c a ⊆ h.U) (ht : Tendsto t atTop atTop) :
    Tendsto (fun k => (price (slopeJet s a e) k (t k)).toReal -
      increment d c (predicted a k (t k))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨M,hM,ψ,hψ,hp⟩ := isCompact_Icc.tendsto_subseq'
    (x := fun k => predicted a (φ k) (t (φ k)))
    (((ht.comp hφ).eventually (eventually_ge_atTop 0)).mono
      (fun _ => predicted_range h.pos _)).frequently
  have hn := hφ.comp hψ.tendsto_atTop
  exact ⟨ψ,h.error ⟨hn,ht.comp hn,hp⟩ e ((closedBall_subset_closedBall hM.2).trans i)⟩

lemma finite : ∀ᶠ u in atTop, ∀ k, Det.liftCost (slopeJet s a e k) u ≠ ⊤ := by
  obtain ⟨_,law⟩ := h.law e h.pos le_rfl
  obtain ⟨B,hB,hf⟩ := exists_between (ENNReal.ofReal_lt_top (r := increment d c a))
  obtain ⟨u,hu⟩ := law.bounds.1 B hB
  exact (eventually_ge_atTop u).mono fun v hv k =>
    ((Det.liftCost_mono _ hv).trans_lt ((hu k).trans_lt
      (ENNReal.mul_lt_top (by simp) hf))).ne

end Frame

namespace Square

variable {U : Opens ℂ} {A : ArcCat U S} {f : A ⟶ A} {d : ℂ → EReal}
  {w : Measure ℂ} (g : Square f d w)

def frame (g : Square f d w) {D : Disk} (hD : D.set ⊆ U)
    (ha : 0 < D.r) (hc : d D.c ≠ ⊥) :
    Frame d D.c (f.raw ⟨D.c,hD D.center_mem⟩) D.r where
  pos := ha
  center := hc
  mark := Local.exists_formula g.nuclear g.logs D hD ha hc
  U := U
  contains := ball_subset_closedBall.trans hD
  w := w
  f := f
  square := g
  raw := rfl

end Square

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
