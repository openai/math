module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet

-- internal

/-!
# Padding two-cylinder metrics

Results at the bottom of the file. First continue each metric past the rim by
pullback; measure a width through which it stays temporal; fold into this
safe zone. We show continuity for models converging on the two closed tubes
through some derivative level. We don't rely on the supplied metric extensions
outside the tubes.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel

set_option autoImplicit false

open Cyl Set Filter Topology

-- begin internal

/-- Common hypotheses with the period passed independently for the family bounds. -/
structure Padding (k : ℕ) (L : ℝ) (m : CoreModel) : Prop where
  good : Good k m.G
  pos : 0 < L
  per : ∀ s, Periodic (m.G s) L

namespace Padding

open scoped Accelerate

variable {k : ℕ} {L : ℝ} {m : CoreModel} {n : ℋ CoreModel}
variable (h : Padding k L m)
variable (hn : Ev (Padding k L n)) (hc : ∀ s, MetCmp k (n.G s) 0 (m.G s))

/-! ### Past the rim -/

include h

theorem past_eq (s : Side) {x : X 4} (hx : rad x ≤ 1) : m.past s x = m.G s x := by
  unfold past
  split
  · rfl
  · exact (h.good.agree_side s ⟨by linarith, hx⟩).symm

theorem past_pull (s : Side) {x : X 4} (hx : 0.5 ≤ rad x) :
    m.past s x = pullMetric (cross s) (m.G s.other) x := by
  unfold past
  split
  · exact h.good.agree_side s ⟨hx, le_of_lt ‹_›⟩
  · rfl

theorem past_lorentz (s : Side) {x : X 4} (hx : rad x ≤ 1.05) : IsLorentz (m.past s x) := by
  by_cases hr : rad x ≤ 1
  · rw [h.past_eq s hr]
    exact (h.good.good s x hr).temporal.lorentz
  rw [h.past_pull s (by linarith)]
  have hy : rad x ∈ Ioo 0 1.5 := ⟨by linarith, by linarith⟩
  exact (h.good.good _ _ (tube_mem.mpr (by rw [rad_cross hy]; linarith))).temporal.lorentz.pull
    (cross_det hy)

theorem self_met (s : Side) : MetCmp k (m.G s) 0 (m.G s) := by
  intro t t₀ x x₀ ht hx hm
  simp only [sub_zero] at ht
  exact .fixed (h.good.good _ _ (tube_mem_cons.mpr
    (hx.mem_closed (ball_compact _).isClosed hm))).smooth
    (Cv.post (Tendsto.prodMk_nhds ht hx) X.continuous_cons.continuousAt)

omit h in
include hc in
theorem inside_cv (s : Side) {x : ℋ (X 4)} {y : X 4} (hx : Cv x y) (hy : rad y < 1) :
    CvJet k (n.G s) x (m.G s) y := by
  have ht : Cv (x 0 - 0) (y 0) := by
    simp only [sub_zero]; exact hx.post (continuous_apply 0).continuousAt
  simpa only [X.cons_tail] using hc s ht (hx.post X.continuous_tail.continuousAt)
    ((hx.post continuous_rad.continuousAt).ev (ge_mem_nhds hy))

include hn hc in
theorem past_cv (s : Side) {x : ℋ (X 4)} {y : X 4} (hx : Cv x y) (hy : rad y ≤ 1.05) :
    CvJet k (n.past s) x (m.past s) y := by
  by_cases hi : rad y < 1
  · have ht : ∀ᶠ z in 𝓝 y, rad z ≤ 1 :=
      continuous_rad.continuousAt.eventually (ge_mem_nhds hi)
    refine (inside_cv hc _ hx hi).congr ?_ (ht.mono fun _ => h.past_eq s)
    evt [hx.ev ht.eventually_nhds, hn] with hz h'
    exact hz.mono fun _ => h'.past_eq s
  have hr : rad y ∈ Ioo 0 1.5 := ⟨by linarith, by linarith⟩
  have ht : ∀ᶠ z in 𝓝 y, 0.5 ≤ rad z :=
    continuous_rad.continuousAt.eventually (le_mem_nhds (by linarith))
  have hj := CvJet.fixed (cross_cAt (s := s) (k := k) hr.1) hx
  have hi' := inside_cv hc s.other hj.val (by rw [rad_cross hr]; linarith)
  have hp : CvJet k (pullMetric (cross s) (n.G s.other)) x
      (pullMetric (cross s) (m.G s.other)) y :=
    ((hi'.comp hj).prodMk (.fixed (jac_reg (cross_cAt hr.1)) hx)).smooth
      (Mat.smooth_pull.contDiffAt.of_le (by exact_mod_cast le_top))
  refine hp.congr ?_ (ht.mono fun _ => h.past_pull s)
  evt [hx.ev ht.eventually_nhds, hn] with hz h'
  exact hz.mono fun _ => h'.past_pull s

theorem past_cont (s : Side) {x : X 4} (hx : rad x ≤ 1.05) : ContinuousAt (m.past s) x :=
  (h.past_cv (Ev.all h) h.self_met s cv_const hx).reg.continuousAt

omit h in
theorem shift_rad (x : X 4) (a : ℝ) : rad (x + X.cons a 0) = rad x := rad_echo .inner a x

theorem past_periodic (s : Side) : Periodic (m.past s) L := by
  intro x
  unfold past
  rw [shift_rad]
  split
  · exact h.per s x
  · unfold pullMetric
    rw [cross_tick, (h.per _).neg, cross_jac_tick]

/-! ### Choosing a width -/

omit h

def box (L r R : ℝ) : Set (X 4) :=
  {x | x 0 ∈ Icc 0 L ∧ rad x ∈ Icc r R}

theorem compact_box (r R : ℝ) : IsCompact (box L r R) := by
  refine (((isCompact_Icc (a := 0) (b := L)).prod (ball_compact R)).image
    X.continuous_cons).of_isClosed_subset
      ((isClosed_Icc.preimage (continuous_apply _)).inter
       (isClosed_Icc.preimage continuous_rad)) fun x hx => ?_
  exact ⟨(x 0, X.tail x), ⟨hx.1, hx.2.2⟩, X.cons_tail x⟩

theorem slide (hL : 0 < L) {r R : ℝ} {x : X 4} (hx : rad x ∈ Icc r R) :
    ∃ i : ℤ, x + X.cons (i * L) 0 ∈ box L r R := by
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hL (x 0) 0).exists
  rw [zero_add, zsmul_eq_mul] at hi
  exact ⟨i, Ico_subset_Icc_self hi, by rw [shift_rad]; exact hx⟩

def clock (A : Mat 4) : ℝ := -A.inv.bil dtCov dtCov

def room (m : CoreModel) (s : Side) (x : X 4) : ℝ := max (rad x - 1) (clock (m.past s x))

include h

theorem cont_clock (s : Side) {x : X 4} (hx : rad x ≤ 1.05) :
    ContinuousAt clock (m.past s x) :=
  ((Mat.smooth_bil.continuous.continuousAt.comp
    ((Mat.continuousAt_inv (h.past_lorentz s hx).det).prodMk_nhds
      (tendsto_const_nhds (x := (dtCov, dtCov))))).neg)

theorem tight (s : Side) :
    ∃ x ∈ box L 1 1.05, m.width s = min 0.02 (room m s x) / 2 ∧
      ∀ y, rad y ∈ Icc 1 1.05 → room m s x ≤ room m s y := by
  have hne : (box L 1 1.05).Nonempty :=
    ⟨X.cons 0 (Pi.single 0 1), ⟨le_rfl, h.pos.le⟩, by
      rw [rad_cons, len_single, abs_one]
      exact ⟨le_rfl, by norm_num⟩⟩
  have hr : ContinuousOn (room m s) (box L 1 1.05) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact (continuous_rad.continuousAt.sub continuousAt_const).max
      ((h.cont_clock s hx.2.2).comp (h.past_cont s hx.2.2))
  obtain ⟨x, hx, hm⟩ := (compact_box ..).exists_isMinOn hne hr
  have hm' (y) (hy : rad y ∈ Icc 1 1.05) : room m s x ≤ room m s y := by
    obtain ⟨i, hi⟩ := slide h.pos hy
    calc
      _ ≤ _ := hm hi
      _ = room m s y := by rw [room, shift_rad, (h.past_periodic s).int_mul i]; rfl
  refine ⟨x, hx, ?_, hm'⟩
  have ht : IsLeast (room m s '' {y | rad y ∈ Icc 1 1.05}) (room m s x) :=
    ⟨⟨x, hx.2, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hm' y hy⟩
  rw [← ht.csInf_eq]; rfl

theorem width_pos (s : Side) : 0 < m.width s := by
  obtain ⟨x, _, e, _⟩ := h.tight s
  rw [e]
  refine half_pos (lt_min (by norm_num) ?_)
  by_cases hi : rad x ≤ 1
  · refine lt_of_lt_of_le ?_ (le_max_right _ (clock _))
    rw [h.past_eq s hi]
    exact neg_pos_of_neg (h.good.good _ _ hi).temporal.neg
  exact lt_of_lt_of_le (sub_pos.mpr (not_le.mp hi)) (le_max_left _ _)

theorem width_small (s : Side) : m.width s < 0.05 := by
  obtain ⟨x, _, e, _⟩ := h.tight s
  linarith [min_le_left (0.02 : ℝ) (room m s x)]

theorem past_temporal (s : Side) {x : X 4} (hx : rad x ≤ 1 + m.width s) :
    Temporal (m.past s x) := by
  by_cases hi : rad x ≤ 1
  · rw [h.past_eq s hi]
    exact (h.good.good s _ hi).temporal
  have hz : rad x ≤ 1.05 := by linarith [h.width_small s]
  obtain ⟨y, _, e, he⟩ := h.tight s
  refine ⟨h.past_lorentz s hz, neg_pos.mp ?_⟩
  change 0 < clock _
  rcases le_max_iff.mp ((min_le_right 0.02 _).trans
    (he x ⟨(not_le.mp hi).le, hz⟩)) with h' | h' <;> linarith [h.width_pos s]

include hn hc in
theorem width_cv (s : Side) : Cv (n.width s) (m.width s) := by
  have cv {w : ℋ (X 4)} {y : X 4} (hx : Cv w y) (hy : rad y ≤ 1.05) :
      Cv (room n s w) (room m s y) :=
    ((hx.post continuous_rad.continuousAt).sub_const 1).max
      ((h.past_cv hn hc s hx hy).val.post (h.cont_clock s hy))
  obtain ⟨x, hx, e, he⟩ := h.tight s
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp (hn.mono fun h' => h'.tight s)
  obtain ⟨y, hy, hwy⟩ := exists_cv_mem (compact_box ..) (hw.mono fun hh => hh.1)
  have hcv := cv hwy hy.2.2
  have hyx : room m s y ≤ room m s x :=
    le_of_tendsto_of_tendsto hcv (cv cv_const hx.2.2)
      (hw.mono fun hh => hh.2.2 x hx.2)
  rw [e, le_antisymm (he y hy.2) hyx]
  exact Cv.congr_ev ((tendsto_const_nhds.min hcv).div_const _) (hw.mono fun hh => hh.2.1.symm)

/-! ### Folding -/

omit h

theorem fold_id {d : ℝ} (hd : 0 < d) {x : X 4} (hx : rad x ≤ 1 + d / 2) : fold d x = x := by
  have hm : 2 * (rad x - 1) / d ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  rw [fold, Real.smoothTransition.one_of_one_le (by linarith), one_smul, X.cons_tail]

theorem fold_far {d : ℝ} (hd : 0 < d) {x : X 4} (hx : 1 + d ≤ rad x) :
    fold d x = X.cons (x 0) 0 := by
  have hm : 2 ≤ 2 * (rad x - 1) / d := (le_div_iff₀ hd).mpr (by linarith)
  rw [fold, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

theorem fold_rad {d : ℝ} (hd : 0 < d) (x : X 4) : rad (fold d x) ≤ 1 + d := by
  rcases le_total (1 + d) (rad x) with hx | hx
  · rw [fold_far hd hx, rad_cons, len_zero]
    positivity
  rw [fold, rad_cons, len_smul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (rad_nonneg x) (Real.smoothTransition.le_one _)).trans hx

theorem fold_smooth {d : ℝ} (hd : 0 < d) (x : X 4) :
    CAt k (Function.uncurry fold) (d, x) := by
  by_cases hx : rad x < 1
  · apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hd),
      (continuous_rad.comp continuous_snd).continuousAt.eventually (ge_mem_nhds hx)] with p hp hp'
    exact fold_id hp (hp'.trans (le_add_of_nonneg_right (half_pos hp).le))
  have hr : CAt k (fun p : ℝ × X 4 => rad p.2) (d, x) :=
    ContDiffAt.comp (f := Prod.snd) (g := rad) _
      (rad_cAt (by linarith : 0 < rad x)) contDiffAt_snd
  have hcut : CAt k (fun p : ℝ × X 4 =>
      Real.smoothTransition (2 - 2 * (rad p.2 - 1) / p.1)) (d, x) :=
    Real.smoothTransition.contDiff.contDiffAt.comp _
      (contDiffAt_const.sub ((contDiffAt_const.mul (hr.sub contDiffAt_const)).div
        contDiffAt_fst hd.ne'))
  exact X.contDiff_cons.contDiffAt.comp _
    (((contDiff_apply ℝ ℝ (0 : Fin 4)).comp contDiff_snd).contDiffAt.prodMk
      (hcut.smul (X.contDiff_tail.comp contDiff_snd).contDiffAt))

/-! ### Extension -/

include h
include hn hc in
theorem jet (s : Side) {x : ℋ (X 4)} {y : X 4} (hx : Cv x y) :
    CvJet k (n.wide s) x (m.wide s) y := by
  have hf : CvJet k (fold (n.width s)) x (fold (m.width s)) y :=
    ((CvJet.const (h.width_cv hn hc s)).prodMk (.id hx)).smooth
      (fold_smooth (h.width_pos s) y)
  exact (h.past_cv hn hc s hf.val ((fold_rad (h.width_pos s) _).trans
    (by linarith [h.width_small s]))).comp hf

theorem temporal (s : Side) (x : X 4) : TemporalAt k (m.wide s) x :=
  ⟨(h.jet (Ev.all h) h.self_met s cv_const).reg, Eventually.of_forall fun _ =>
    h.past_temporal s (fold_rad (h.width_pos s) _)⟩

theorem periodic (s : Side) : Periodic (m.wide s) L := by
  intro x
  have e : fold (m.width s) (x + X.cons L 0) = fold (m.width s) x + X.cons L 0 := by
    rw [fold, shift_rad, X.tail_add, X.tail_cons, add_zero, fold, ← X.cons_add, add_zero]
    rfl
  rw [wide, Function.comp_apply, e]
  exact h.past_periodic s _

theorem past_cross (s : Side) {x : X 4} (hx : rad x ∈ Ioo 0 1.5) :
    m.past s x = pullMetric (cross s) (m.past s.other) x := by
  by_cases hi : 0.5 ≤ rad x
  · rw [h.past_pull s hi, pullMetric, pullMetric,
      h.past_eq s.other (by rw [rad_cross hx]; linarith)]
  rw [h.past_eq s (by linarith), pullMetric,
    h.past_pull s.other (by rw [rad_cross hx]; linarith), Side.other_other]
  exact (cross_pull hx (m.G s)).symm

theorem near (s : Side) {x : X 4} (hx : rad x ≤ 1) :
    m.wide s =ᶠ[𝓝 x] m.past s := by
  have hz := hx.trans_lt (lt_add_of_pos_right _ (half_pos (h.width_pos s)))
  filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds hz)] with y hy
  rw [wide, Function.comp_apply, fold_id (h.width_pos _) hy]

/-! ### Global bounds -/

theorem compactify (s : Side) (x : X 4) :
    ∃ a : X 4, x + a ∈ box L 0 2 ∧ m.wide s =ᶠ[𝓝 x] fun y => m.wide s (y+a) := by
  have he : ∃ d : X 4, rad (x + d) ≤ 2 ∧ m.wide s =ᶠ[𝓝 x] fun y => m.wide s (y+d) := by
    by_cases hx : rad x ≤ 2
    · exact ⟨0, by rwa [add_zero], by simp only [add_zero]; exact .rfl⟩
    let d : X 4 := X.cons (x 0) (Pi.single 0 2) - x
    have hr : rad (x + d) = 2 := by
      unfold d
      rw [add_sub_cancel, rad_cons, len_single, abs_of_pos (by norm_num)]
    have hd : d 0 = 0 := sub_self _
    have hw : 1 + m.width s < 2 := by linarith [h.width_small s]
    refine ⟨d, hr.le, ?_⟩
    filter_upwards [continuous_rad.continuousAt.eventually
      (le_mem_nhds (hw.trans (not_le.mp hx))),
      (continuous_rad.comp (continuous_id.add continuous_const)).continuousAt.eventually
        (le_mem_nhds (hw.trans_eq hr.symm))] with y hy hy'
    change _ ≤ rad (y + d) at hy'
    rw [wide, Function.comp_apply, Function.comp_apply, fold_far (h.width_pos _) hy,
      fold_far (h.width_pos _) hy', Pi.add_apply, hd, add_zero]
  obtain ⟨d, hd, hd'⟩ := he
  obtain ⟨i, hi⟩ := slide h.pos ⟨rad_nonneg _, hd⟩
  refine ⟨d + X.cons (i * L) 0, by rwa [← add_assoc], hd'.trans ?_⟩
  filter_upwards with y
  rw [← add_assoc, (h.periodic s).int_mul]

include hn hc in
theorem compact_jet (s : Side) (x : ℋ (X 4)) :
    ∃ y, CvJet k (n.wide s) x (m.wide s) y := by
  obtain ⟨a, ha⟩ := Ev.exists_iff.mp (hn.mono fun h' => h'.compactify s x)
  obtain ⟨y, _, hy⟩ := exists_cv_mem (compact_box ..) (ha.mono fun g => g.1)
  exact ⟨y, ((h.jet hn hc s hy).translate (Ev.all rfl)).congr (ha.mono fun g => g.2) .rfl⟩

omit h in
private theorem stabilize (p : ℋ (ℝ → Prop))
    (hp : ∀ C : ℋ ℝ, Follows C atTop → Ev (p C)) : ∃ C : ℝ, Ev (p C) := by
  obtain ⟨_, hs, he⟩ := ev_follows_uniform hp
  obtain ⟨C, hC⟩ := Filter.nonempty_of_mem hs
  exact ⟨C, he.mono fun g => g _ hC⟩

include hn hc in
theorem bound (s : Side) :
    ∃ C : ℝ, Ev (∀ x, ‖tape k (n.wide s) x‖ + temporalSize (n.wide s x) ≤ C) ∧
      (2 ≤ k → Ev (Ray.Regular (n.wide s) C)) := by
  suffices ∃ C : ℝ, Ev (∀ x, ‖tape k (n.wide s) x‖ + temporalSize (n.wide s x) ≤ C ∧
      (2 ≤ k → TemporalAt 2 (n.wide s) x ∧ Ray.size (n.wide s) x ≤ C)) by
    obtain ⟨C, hC⟩ := this
    exact ⟨C, hC.mono (fun g x => (g x).1), fun hk => hC.mono fun g x => (g x).2 hk⟩
  refine stabilize _ fun C hC => Ev.forall_iff.mpr fun x => ?_
  have b {q : ℋ ℝ} {r : ℝ} (hq : Cv q r) : Ev (q ≤ C) := by
    evt [hq.ev (ge_mem_nhds (lt_add_one r)), hC.eventually (eventually_ge_atTop (r+1))]
      with hx hy
    exact hx.trans hy
  obtain ⟨y, hy⟩ := h.compact_jet hn hc s x
  have ht := hy.val.post (h.temporal s y).temporal.temporalSize_cont
  have hv : Cv (tape k (n.wide s) x) (tape k (m.wide s) y) :=
    tendsto_pi_nhds.mpr fun w => hy.cv _ (by exact_mod_cast w.property)
  refine (b (hv.norm.add ht)).and (Ev.imp_iff.mpr fun hk => ?_)
  have hk' : (2 : ℕ∞) ≤ k := by exact_mod_cast (Ev.const_iff.mp hk)
  have hd := hy.fderivJet (l := 1) hk'
  refine (hn.mono fun h' => (h'.temporal s x).of_le hk').and ?_
  exact b ((ht.add hd.val.norm).add (hd.fderiv_cv le_rfl).norm)

end Padding

-- end internal

/-! ### Results -/

public section

variable {m : CoreModel} {k : ℕ}
variable (hg : Good k m.G) (hl : 0 < m.L)
variable (hp : ∀ s, Periodic (m.G s) m.L)

include hg hl hp

theorem width_pos (s : Side) : 0 < m.width s := /-impl-/
  (Padding.mk hg hl hp).width_pos s

theorem wide_periodic (s : Side) :
    Periodic (m.wide s) m.L := /-impl-/
  (Padding.mk hg hl hp).periodic s

theorem wide_temporal (s : Side) (x : X 4) :
    TemporalAt k (m.wide s) x := /-impl-/
  (Padding.mk hg hl hp).temporal s x

theorem wide_eq (s : Side) :
    Set.EqOn (m.wide s) (m.G s) (tube 1) := /-impl-/ by
  have h := Padding.mk hg hl hp
  exact fun x hx => (h.near s hx).self_of_nhds.trans (h.past_eq s hx)

theorem wide_tape (s : Side) (x : X 4) (hx : x ∈ tube 1) :
    tape k (m.wide s) x = tape k (m.G s) x := /-impl-/ by
  funext w
  have le : (w.val.length : ℕ∞) ≤ k := by exact_mod_cast w.property
  exact pds_eq_boundary (tube_thick zero_lt_one hx)
    (wide_eq hg hl hp s).eventuallyEq_nhdsWithin _
    ((wide_temporal hg hl hp s x).smooth.lower le) ((hg.good s x hx).smooth.lower le)

theorem wide_pull_germ (s : Side) {x : X 4} (hx : x ∈ over) :
    m.wide s =ᶠ[𝓝 x] pullMetric (cross s) (m.wide s.other) := /-impl-/ by
  have h := Padding.mk hg hl hp
  have hr := over_rad hx
  filter_upwards [continuous_rad.continuousAt.eventually (Ioo_mem_nhds hr.1 hr.2), h.near s hx.2,
    (cross_cAt (s := s) (k := 0) hr.1).continuousAt.eventually
      (h.near s.other (cross_over hx).2)] with z hz hi ho
  rw [hi, h.past_cross s hz, pullMetric, pullMetric, ho]

theorem wide_good : Good k m.wide := /-impl-/
  { good := fun s x _ => wide_temporal hg hl hp s x
    agree := fun _ hx => (wide_pull_germ hg hl hp .inner hx).self_of_nhds
    both := fun x hx hr => by
      rw [SwitchTime, wide_eq hg hl hp .inner hx]
      exact hg.both x hx hr }

theorem wide_regular (hk : 2 ≤ k) (s : Side) :
    ∃ C, Ray.Regular (m.wide s) C := /-impl-/ by
  have h := Padding.mk hg hl hp
  obtain ⟨C, _, hC⟩ := h.bound (Ev.all h) h.self_met s
  exact ⟨C, Ev.const_iff.mp (hC hk)⟩

/-- Convergence and uniform bounds of the global extensions (including regularity
for ray-tracing when the metric regularity is at least two). -/
theorem wide_cv (m' : ℋ CoreModel)
    (hm : Ev (Good k m'.G ∧ m'.L = m.L ∧ ∀ s, Periodic (m'.G s) m.L))
    (hc : ∀ s, MetCmp k (m'.G s) 0 (m.G s))
    (s : Side) :
    (∀ (x : ℋ (X 4)) y, Cv x y → CvJet k (m'.wide s) x (m.wide s) y) ∧
      ∃ C : ℝ, Ev (∀ x, ‖tape k (m'.wide s) x‖ + temporalSize (m'.wide s x) ≤ C) ∧
        (2 ≤ k → Ev (Ray.Regular (m'.wide s) C)) := /-impl-/ by
  have h := Padding.mk hg hl hp
  have h' : Ev (Padding k m.L m') := hm.mono fun g => ⟨g.1, hl, g.2.2⟩
  exact ⟨fun _ _ => h.jet h' hc s, h.bound h' hc s⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel
