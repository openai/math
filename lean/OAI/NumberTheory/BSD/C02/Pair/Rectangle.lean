module

public import OAI.NumberTheory.BSD.C02.Pair.Safe

import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Bilateral

open Filter Topology

universe u

variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}
variable {L : Panel a C} {R : Panel a D} (B : Bilateral L R)
variable {A A' : Row I} {w w' : Rack C} {r r' : Rack D}
variable {x : L.T w A} {y : R.T r A} {j : ℝ}

open MeasureTheory Set

/-! ## A finite-difference argument -/

/-- Integrate the finite differences over the positive axis. -/
lemma edge_step {f g : ℝ → ℝ} {c h : ℝ} (hh : 0 < h)
    (fm : Antitone f) (fp : ∀ t, 0 ≤ f t)
    (fi : IntegrableOn f (Ioi 0)) (gi : IntegrableOn g (Ioi 0))
    (hd : ∀ t, 0 ≤ t → f t - f (t+h) ≤ c * g t) :
    h * f h ≤ c * ∫ t in Ioi 0, g t := by
  have fs : IntegrableOn (fun t => f (t+h)) (Ioi 0) :=
    fi.integrable.mono_nonneg (fm.measurable.comp (measurable_id'.add_const h)).aestronglyMeasurable
      (Eventually.of_forall fun _ => fp _) (Eventually.of_forall fun t => fm (by cash))
  have eq : (∫ t in Ioi 0, f (t+h)) = ∫ t in Ioi h, f t := by
    have s : (fun t => t + h) ⁻¹' Ioi h = Ioi (0 : ℝ) := by ext; simp
    rw [← s]
    exact (measurePreserving_add_right volume h).setIntegral_preimage_emb
      (Homeomorph.addRight h).measurableEmbedding f (Ioi h)
  have i := fi.mono_set (show Ioc 0 h ⊆ Ioi 0 from fun _ ht => ht.1)
  calc
    _ = ∫ _ in Ioc 0 h, f h := by simp [hh.le]
    _ ≤ ∫ t in Ioc 0 h, f t := setIntegral_mono_on (integrableOn_const (by simp)) i
      measurableSet_Ioc (fun t ht => fm ht.2)
    _ = ∫ t in Ioi 0, (f t - f (t+h)) := by
      have dis : Disjoint (Ioc 0 h) (Ioi h) :=
        disjoint_left.mpr (fun _ ht => not_lt.mpr ht.2)
      rw [integral_sub fi fs, eq, eq_sub_iff_add_eq,
        ← setIntegral_union dis measurableSet_Ioi i (fi.mono_set (Ioi_subset_Ioi hh.le)),
        Ioc_union_Ioi_eq_Ioi hh.le]
    _ ≤ ∫ t in Ioi 0, c * g t :=
      setIntegral_mono_on (fi.integrable.sub fs) (gi.integrable.const_mul c)
        measurableSet_Ioi (fun t ht => hd t (le_of_lt ht))
    _ = _ := integral_const_mul ..

lemma edge {f g : ℝ → ℝ} (hj : 0 < j)
    (fm : Antitone f) (fp : ∀ t, 0 ≤ f t)
    (le : ∀ t, 0 ≤ t → f t ≤ g t)
    (gi : IntegrableOn g (Ioi 0))
    (hd : ∀ h, 0 < h → ∀ t, 0 ≤ t →
      f t - f (t+h) ≤ (Real.exp (h / j) - 1) * g t) :
    j * f 0 ≤ ∫ t in Ioi 0, g t := by
  have fi : IntegrableOn f (Ioi 0) :=
    gi.integrable.mono_nonneg fm.measurable.aestronglyMeasurable
      (Eventually.of_forall fp)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => le t (le_of_lt ht))
  have ht : Tendsto (fun n : ℝ => n * (Real.exp (1 / n) - 1) *
        ((∫ t in Ioi 0, g t) + (j * g 0) / n)) atTop (𝓝 (∫ t in Ioi 0, g t)) := by
    simpa using (tendsto_exp_first 1).mul
      ((tendsto_const_nhds (x := ∫ t in Ioi 0, g t)).add
        ((tendsto_const_nhds (x := j * g 0)).div_atTop tendsto_id))
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have d := hd (j / n) (div_pos hj hn)
  rw [show j / n / j = 1 / n by cash] at d
  have s := edge_step (div_pos hj hn) fm fp fi gi d
  have s₀ := d 0 le_rfl
  rw [zero_add] at s₀
  cash only [hn, mul_le_mul_of_nonneg_left s hn.le, mul_le_mul_of_nonneg_left s₀ hj.le]

lemma integrable_tail_model (c : ℝ) :
    IntegrableOn (fun t => c * Real.exp (-t / 2)) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (show (-1 / 2 : ℝ) < 0 by cash) 0
  rw [show (fun t => c * Real.exp (-t / 2)) = (fun t => c * Real.exp (-1 / 2 * t)) from
    funext fun t => by rw [show -t / 2 = -1 / 2 * t by cash]]
  exact h.integrable.const_mul c

/-! ## Definitions -/

variable [CharZero K] [a.Air]

def swing (j : ℝ) (x : L.T w A) (y y' : R.T r A) (t : ℝ) :
    ℝ := B.exposure j x (trail y y' t) - B.exposure j x y

def swingD (x : L.T w A) (y y' : R.T r A) (t : ℝ) :
    ℝ := B.d x (trail y y' t) - B.d x y

def arc (j : ℝ) (x : L.T w A) (y y' : R.T r A) : ℝ :=
  ∫ t in Ioi 0, B.swing j x y y' t

def arcD (x : L.T w A) (y y' : R.T r A) : ℝ :=
  ∫ t in Ioi 0, B.swingD x y y' t

def box (j : ℝ) (x x' : L.T w A) (y y' : R.T r A) : ℝ :=
  B.exposure j x y + B.exposure j x' y' - B.exposure j x y' - B.exposure j x' y

def wedgeCost (j : ℝ) (x x' : L.T w A) (y y' : R.T r A) : ℝ :=
  B.arc j (x ⊔ x') y y' + B.op.arc j (y ⊔ y') x x'

def wedgeCostD (x x' : L.T w A) (y y' : R.T r A) : ℝ :=
  B.arcD (x ⊔ x') y y' + B.op.arcD (y ⊔ y') x x'

def wedge (j : ℝ) (x x' : L.T w A) (y y' : R.T r A) (t : ℝ) : ℝ :=
  B.box j x (trail x x' t) y (trail y y' t)

/-! ## Arc convergence -/

variable [B.Sound] {x' : L.T w A} {y' : R.T r A}

section

variable (hx : B.op.Safe x) (hy : B.Safe y) (hy' : B.Safe y')

include hx hy hy'

lemma swing_nonneg (hj : 0 < j) (t : ℝ) : 0 ≤ B.swing j x y y' t :=
  sub_nonneg.mpr (B.D_mono hj le_rfl (le_trail ..) hx (hy.trail hy' t))

lemma swing_anti (hj : 0 < j) : Antitone (B.swing j x y y') :=
  fun _ _ h => sub_le_sub_right
    (B.D_mono hj le_rfl (trail_anti y y' h) hx (hy.trail hy' _)) _

lemma swing_integrable (hj : 2 ≤ j) : IntegrableOn (B.swing j x y y') (Ioi 0) := by
  have p : 0 < j := by cash
  obtain ⟨k, _, h⟩ := B.decay hx hy hy'
  exact (integrable_tail_model k).integrable.mono_nonneg
    (B.swing_anti hx hy hy' p).measurable.aestronglyMeasurable
    (Eventually.of_forall (B.swing_nonneg hx hy hy' p))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => h hj (le_of_lt ht))

lemma swing_tendsto (t : ℝ) :
    Tendsto (fun j => B.swing j x y y' t) atTop (𝓝 (B.swingD x y y' t)) :=
  (B.adm hx (hy.trail hy' t)).tendsto.sub (B.adm hx hy).tendsto

lemma arc_tendsto :
    Tendsto (fun j => B.arc j x y y') atTop (𝓝 (B.arcD x y y')) := by
  obtain ⟨k, _, h⟩ := B.decay hx hy hy'
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrable_tail_model k) (Eventually.of_forall (B.swing_tendsto hx hy hy'))
  · exact (eventually_gt_atTop 0).mono fun _ hj =>
      (B.swing_anti hx hy hy' hj).measurable.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 2] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (B.swing_nonneg hx hy hy' (by cash) t)]
    exact h hj (le_of_lt ht)

end

lemma tail_exp (hy : B.Safe y) (hy' : B.Safe y') :
    ∃ k : ℝ, 0 < k ∧ ∀ t : ℝ, 0 ≤ t →
      B.v (trail y y' t) - B.v y ≤ k * Real.exp (-t / 2) := by
  have ho := B.op.safe_o 1 A
  obtain ⟨k, hk, h⟩ := B.decay ho hy hy'
  exact ⟨k, hk, fun t ht => le_of_tendsto (B.swing_tendsto ho hy hy' t)
    ((eventually_ge_atTop 2).mono fun _ hj => h hj ht)⟩

lemma tail_integrable (hy : B.Safe y) (hy' : B.Safe y') :
    IntegrableOn (fun t => B.v (trail y y' t) - B.v y) (Ioi 0) := by
  have g t := B.safe_good (hy.trail hy' t)
  have hm : Antitone (fun t => B.v (trail y y' t) - B.v y) :=
    fun _ _ ht => sub_le_sub_right (v_mono (g _) (g _) (trail_anti y y' ht)) _
  obtain ⟨k, _, h⟩ := B.tail_exp hy hy'
  exact (integrable_tail_model k).integrable.mono_nonneg
    hm.measurable.aestronglyMeasurable
    (Eventually.of_forall fun t =>
      sub_nonneg.mpr (v_mono (B.safe_good hy) (g t) (le_trail ..)))
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t (le_of_lt ht))

/-! ## Wedge bound -/

lemma box_nonneg (hj : 0 < j) (ex : x ≤ x') (ey : y ≤ y')
    (sx : B.op.Safe x') (sy : B.Safe y') :
    0 ≤ B.box j x x' y y' := by
  have h := B.mixed hj ex ey (B.aff sx sy)
  unfold box
  cash only [h]

lemma trail_join (a b : L.T w A) {t : ℝ} (ht : 0 ≤ t) :
    trail a b t ≤ a ⊔ b :=
  (trail_anti a b ht).trans (trail_zero ..).le

section

variable (hx : B.op.Safe x) (hx' : B.op.Safe x') (hy : B.Safe y) (hy' : B.Safe y')

include hx hx' hy hy'

lemma wedge_nonneg (hj : 0 < j) (t : ℝ) : 0 ≤ B.wedge j x x' y y' t :=
  B.box_nonneg hj (le_trail ..) (le_trail ..) (hx.trail hx' t) (hy.trail hy' t)

lemma wedge_anti (hj : 0 < j) : Antitone (B.wedge j x x' y y') := by
  intro s t ht
  have h := B.box_nonneg hj (trail_anti x x' ht) (le_trail y y' s)
    (hx.trail hx' s) (hy.trail hy' s)
  have h' := B.box_nonneg hj (le_trail x x' t) (trail_anti y y' ht)
    (hx.trail hx' t) (hy.trail hy' s)
  unfold wedge
  unfold box at *
  cash only [h, h']

lemma swing_trail_le (hj : 0 < j) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    B.swing j (trail x x' s) y y' t ≤ B.swing j (x ⊔ x') y y' t :=
  B.mixed hj (trail_join _ _ hs) (le_trail ..)
    (B.aff (hx.sup hx') (hy.trail hy' t))

lemma wedge_le (hj : 0 < j) {t : ℝ} (ht : 0 ≤ t) :
    B.wedge j x x' y y' t ≤ B.swing j (x ⊔ x') y y' t := by
  apply le_trans _ (B.swing_trail_le hx hx' hy hy' hj ht t)
  have h := B.swing_nonneg hx hy hy' hj t
  unfold wedge box
  unfold swing at *
  cash only [h]

lemma edge_piece (hj : 0 < j) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    B.box j (trail x x' (t+h)) (trail x x' t) y (trail y y' t) ≤
      (Real.exp (h / j) - 1) * B.swing j (x ⊔ x') y y' t := by
  have nn : 0 ≤ Real.exp (h / j) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by cash))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (B.swing_trail_le hx hx' hy hy' hj (add_nonneg ht hh.le) t) nn)
  have k := B.box_nonneg hj (trail_shift x x' t hh.le) (le_trail y y' t)
    ((hx.trail hx' _).shift h) (hy.trail hy' t)
  rw [box, B.exposure_shift_left hj, B.exposure_shift_left hj] at k
  unfold box swing
  cash only [k]

lemma edge_wedge (hj : 0 < j) {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    B.wedge j x x' y y' t - B.wedge j x x' y y' (t+h) ≤
      (Real.exp (h / j) - 1) *
        (B.swing j (x ⊔ x') y y' t + B.op.swing j (y ⊔ y') x x' t) := by
  rw [mul_add]
  apply le_trans _ (add_le_add (B.edge_piece hx hx' hy hy' hj ht hh)
    (B.op.edge_piece hy hy' hx hx' hj ht hh))
  have he : t ≤ t+h := by cash
  have k := B.box_nonneg hj (trail_anti x x' he) (trail_anti y y' he)
    (hx.trail hx' t) (hy.trail hy' t)
  unfold wedge
  unfold box at *
  simp only [op_exposure]
  cash only [k]

lemma wedge_bound (hj : 2 ≤ j) :
    j * B.wedge j x x' y y' 0 ≤ B.wedgeCost j x x' y y' := by
  have p : 0 < j := by cash
  have i := B.swing_integrable (hx.sup hx') hy hy' hj
  have i' := B.op.swing_integrable (hy.sup hy') hx hx' hj
  rw [wedgeCost, arc, arc, ← integral_add i i']
  refine edge p (B.wedge_anti hx hx' hy hy' p) (B.wedge_nonneg hx hx' hy hy' p)
    (fun t ht => ?_) (i.integrable.add i'.integrable)
    (fun h hh t ht => B.edge_wedge hx hx' hy hy' p ht hh)
  exact (B.wedge_le hx hx' hy hy' p ht).trans
    (le_add_of_nonneg_right (B.op.swing_nonneg (hy.sup hy') hx hx' p t))

/-! ## Rectangle bounds -/

lemma box_upper (hj : 2 ≤ j) :
    j * B.box j x x' y y' ≤ B.wedgeCost j x x' y y' + B.wedgeCost j x' x y' y := by
  apply le_trans _ (add_le_add (B.wedge_bound hx hx' hy hy' hj)
    (B.wedge_bound hx' hx hy' hy hj))
  have p : 0 < j := by cash
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ p.le
  have h := B.wedge_nonneg hx hx' hy' hy p 0
  have h' := B.wedge_nonneg hx' hx hy hy' p 0
  simp only [wedge, box, trail_zero, sup_comm x' x, sup_comm y' y] at h h' ⊢
  cash only [h, h']

lemma box_abs (hj : 2 ≤ j) :
    j * |B.box j x x' y y'| ≤ B.wedgeCost j x x' y y' + B.wedgeCost j x' x y' y := by
  have p : 0 < j := by cash
  conv_lhs => lhs; rw [← abs_of_pos p]
  rw [← abs_mul]
  apply abs_le.mpr
  refine ⟨?_, B.box_upper hx hx' hy hy' hj⟩
  have h := B.box_upper hx hx' hy' hy hj
  simp only [box, wedgeCost, sup_comm x' x, sup_comm y' y] at h ⊢
  cash only [h]

lemma wedgeCost_tendsto :
    Tendsto (fun j => B.wedgeCost j x x' y y') atTop (𝓝 (B.wedgeCostD x x' y y')) :=
  (B.arc_tendsto (hx.sup hx') hy hy').add (B.op.arc_tendsto (hy.sup hy') hx hx')

lemma box_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, j * |B.box j x x' y y'| ≤ B.wedgeCostD x x' y y' + B.wedgeCostD x' x y' y + ε :=
  have ht := (B.wedgeCost_tendsto hx hx' hy hy').add (B.wedgeCost_tendsto hx' hx hy' hy)
  ((eventually_ge_atTop 2).and (ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ he)))).mono
    fun _ h => (B.box_abs hx hx' hy hy' h.1).trans h.2

lemma box_bounded :
    ∃ k : ℝ, ∀ᶠ j in atTop, j * |B.box j x x' y y'| ≤ k :=
  ⟨_, B.box_eventually hx hx' hy hy' one_pos⟩

lemma d_box_zero :
    B.d x y + B.d x' y' - B.d x y' - B.d x' y = 0 := by
  obtain ⟨k, hk⟩ := B.box_bounded hx hx' hy hy'
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto
    ((((B.adm hx hy).tendsto.add (B.adm hx' hy').tendsto).sub
      (B.adm hx hy').tendsto).sub (B.adm hx' hy).tendsto).abs
    ((tendsto_const_nhds (x := k)).div_atTop tendsto_id) ?_
  filter_upwards [hk, eventually_gt_atTop 0] with j h p
  exact (le_div_iff₀' p).mpr h

end

/-! ## Splitting and sharp rectangle -/

lemma d_o_right (x : L.T w A) (r) : B.d x (R.o r A) = B.op.v x :=
  d_congr (fun hj => B.q_o hj ..)

lemma d_o_left (w) (y : R.T r A) : B.d (L.o w A) y = B.v y :=
  d_congr (fun hj => B.q_o_left hj ..)

lemma d_split (hx : B.op.Safe x) (hy : B.Safe y) :
    B.d x y = B.op.v x + B.v y := by
  have h := B.d_box_zero hx (B.op.safe_o ..) hy (B.safe_o ..)
  rw [d_o, d_o_right, d_o_left] at h
  cash only [h]

lemma arcD_eq (hx : B.op.Safe x) (hy : B.Safe y) (hy' : B.Safe y') :
    B.arcD x y y' = B.area y y' := by
  have he : B.swingD x y y' = (fun t => B.v (trail y y' t) - B.v y) := funext fun t => by
    rw [swingD, B.d_split hx (hy.trail hy' t), B.d_split hx hy, add_sub_add_left_eq_sub]
  rw [arcD, he]
  rfl

lemma wedgeCostD_eq (hx : B.op.Safe x) (hx' : B.op.Safe x')
    (hy : B.Safe y) (hy' : B.Safe y') :
    B.wedgeCostD x x' y y' = B.area y y' + B.op.area x x' := by
  rw [wedgeCostD, B.arcD_eq (hx.sup hx') hy hy', B.op.arcD_eq (hy.sup hy') hx hx']

lemma rectangle_safe (hx : B.op.Safe x) (hx' : B.op.Safe x')
    (hy : B.Safe y) (hy' : B.Safe y') (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop,
      j^2 * |B.Qr j x y + B.Qr j x' y' - B.Qr j x y' - B.Qr j x' y| ≤
        (B.op.area x x' + B.op.area x' x) + (B.area y y' + B.area y' y) + ε := by
  filter_upwards [B.box_eventually hx hx' hy hy' he, eventually_gt_atTop 0] with j h hj
  have e : B.box j x x' y y' =
      j * (B.Qr j x y + B.Qr j x' y' - B.Qr j x y' - B.Qr j x' y) := by
    unfold box exposure
    cash only
  rw [B.wedgeCostD_eq hx hx' hy hy', B.wedgeCostD_eq hx' hx hy' hy, e,
    abs_mul, abs_of_pos hj] at h
  rw [sq, mul_assoc]
  exact h.trans (le_of_eq (by ac_rfl))

end OAI.NumberTheory.BSD.C02.Bilateral
