module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingPanel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Upper
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Decay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continuous


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Double.CoverM

open P2 P1 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real Filter MeasureTheory Set
open scoped Topology

variable {I : Type} {u : I → ℝ} {p q : I → Seam} {η : ℝ}

lemma CompactBV.rate (hp : CompactBV p) (hc : Controlled u p) : SingleRate u p :=
  ⟨hp.nocolor, (hp.short u).ctrlDecay hc _⟩

lemma SingleRate.level (hp : SingleRate u p) : ∃ F, ∀ i, (p i).AtLevel F := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  exact ⟨F, fun i => (hp.nocolor i).atLevel F⟩

lemma SingleRate.controlled (hp : SingleRate u p) : Controlled u p :=
  ⟨hp.level, 1, by norm_num, hp.decay⟩

lemma SingleRate.add (hp : SingleRate u p) (hq : SingleRate u q) :
    SingleRate u (fun i => p i + q i) :=
  ⟨fun i => (hp.nocolor i).add (hq.nocolor i), hp.decay.add hq.decay⟩

lemma SingleRate.sub (hp : SingleRate u p) (hq : SingleRate u q) :
    SingleRate u (fun i => p i - q i) :=
  ⟨fun i => (hp.nocolor i).sub (hq.nocolor i), hp.decay.sub hq.decay⟩

lemma SingleRate.of_uniform (hp : SingleRate (0 : I → ℝ) p) : SingleRate u p :=
  ⟨hp.nocolor, hp.decay.reindex id (Lin.const u 0)⟩

lemma NoColor.panel {c : Seam} (hc : NoColor c) (T : ℝ) (i : Fin 3) (s : Bool) :
    NoColor (c.panel T i s) :=
  fun g h => Seam.panelPadder.fiber _ _ _ _ (hc g h)

namespace Muntz

/-- Single effective packet representative on specified time set. -/
def Can (u : I → ℝ) (p : I → Seam) (η : ℝ) (S : Set ℝ) : Prop :=
  ∃ q : I → Seam, SingleRate u q ∧ Lin u (fun i => (q i).nu) ∧
    ∀ i, 0 ≤ q i ∧ q i - p i ∈ nulls Seam ∧ (q i).mu ≤ η ∧ ∀ z, q i z ≠ 0 → z.t ∈ S

variable {S : Set ℝ}

lemma Can.packet (hp : Can u p η S) (h : ∀ i, p i - q i ∈ nulls Seam) : Can u q η S := by
  obtain ⟨r, hr, hn, hr'⟩ := hp
  refine ⟨r, hr, hn, fun i => ⟨(hr' i).1, ?_, (hr' i).2.2⟩⟩
  simpa using (nulls Seam).add_mem (hr' i).2.1 (h i)

lemma Can.subset {T : Set ℝ} (hp : Can u p η S) (h : S ⊆ T) : Can u p η T := by
  obtain ⟨r, hr, hn, hr'⟩ := hp
  refine ⟨r, hr, hn, fun i => ?_⟩
  obtain ⟨a, b, c, d⟩ := hr' i
  exact ⟨a, b, c, fun z hz => h (d z hz)⟩

lemma Can.glue (hp : Can u (fun i => p i - q i) (η/2) S) (hq : Can u q (η/2) S) :
    Can u p η S := by
  obtain ⟨r, hr, hnr, hr'⟩ := hp
  obtain ⟨s, hs, hns, hs'⟩ := hq
  refine ⟨_, hr.add hs, ?_, fun i => ?_⟩
  · simpa using hnr.add hns
  obtain ⟨a, b, c, d⟩ := hr' i
  obtain ⟨e, f, g, h⟩ := hs' i
  refine ⟨add_nonneg a e, ?_, ?_, fun z hz => ?_⟩
  · rw [show r i + s i - p i = (r i - (p i - q i)) + (s i - q i) by abel]
    exact (nulls Seam).add_mem b f
  · simpa using add_le_add c g
  · by_cases H : r i z = 0
    · exact h _ (by simpa [H] using hz)
    · exact d _ H

private def ray (T : ℝ) : Bool → Set ℝ
  | true => Iic T
  | false => Ici T

private lemma eventually_panel (u : I → ℝ) (hp : SingleRate (0 : I → ℝ) p) (hη : 0 < η)
    (s : Bool) : ∀ᶠ T : ℝ in atTop, Can u p η (ray T s) := by
  have hd := hp.decay.mono (show 1/4 ≤ (1 : ℝ) by norm_num)
  obtain ⟨F, hF⟩ := hp.level
  obtain ⟨k, M, hM, hm⟩ := Seam.panel_mass F
  obtain ⟨C, -, hC⟩ := (hd.norm k).bound
  simp only [Pi.zero_apply, abs_zero, add_zero, mul_one] at hC
  have ht : Tendsto (fun T => M * exp (-(T/4)) * exp C) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4))).const_mul M).mul_const (exp C)
  filter_upwards [eventually_ge_atTop 0, ht.eventually (ge_mem_nhds hη)] with T hT ht
  have hr : SingleRate (0 : I → ℝ) (fun i => (p i).panel T 0 s) := by
    refine ⟨fun i => (hp.nocolor i).panel _ _ _, ?_⟩
    exact (Seam.panelPadder.ctrlDecay hd hp.level (Lin.const _ T)
      (fun _ => Room.bank T 0 s) _).mono (by norm_num)
  refine ⟨_, hr.of_uniform, ?_, fun i => ⟨Seam.panel_nonneg _ _ _ _, Seam.panel_nulls .., ?_, ?_⟩⟩
  · obtain ⟨K, -, hK⟩ := hr.controlled.seam_nu.bound
    exact (Lin.const u (exp K)).of_le' (fun i => by simpa using hK i)
  · apply (hm _ (hF i) T 0 s).1.trans
    rw [abs_of_nonneg hT, show T / 4 - T / 2 = -(T/4) by ring]
    exact (mul_le_mul_of_nonneg_left (le_of_abs_le (hC i)) (by positivity)).trans ht
  · cases s
    · exact fun z hz => le_trans (by simp) (Seam.panel_above hz)
    · exact fun z hz => (Seam.panel_below hz).trans (by simp)

lemma can_right_uniform (u : I → ℝ) (hp : SingleRate (0 : I → ℝ) p) (hη : 0 < η) (B : ℝ) :
    Can u p η (Ici B) := by
  obtain ⟨_, h, h'⟩ := ((eventually_ge_atTop B).and (eventually_panel u hp hη false)).exists
  exact h'.subset (Ici_subset_Ici.mpr h)

-- Adapted from VariationBound.integral_dist_add_add_le (P1).
private lemma integral_le {f w : ℝ → ℝ} {u v C : ℝ} (huv : v ≤ u)
    (hi : Integrable f) (hm : Monotone w) (hw : ∀ x, w x ∈ Icc 0 C)
    (hd : ∀ x, f x ≤ w (x + u) - w (x + v)) :
    ∫ x, f x ≤ (u - v) * C := by
  have hwt (d : ℝ) : Monotone fun x ↦ w (x + d) :=
    fun _ _ h ↦ hm (by gcongr)
  apply le_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  calc
    _ ≤ ∫ x in -b..b, (w (x + u) - w (x + v)) := by
      refine intervalIntegral.integral_mono_on (show -b ≤ b by linarith) hi.intervalIntegrable
        ((hwt u).intervalIntegrable.sub (hwt v).intervalIntegrable) ?_
      exact fun x _ ↦ hd x
    _ = (∫ x in (b+v)..(b+u), w x) - ∫ x in (-b+v)..(-b+u), w x := by
      rw [intervalIntegral.integral_sub (hwt u).intervalIntegrable (hwt v).intervalIntegrable,
        intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right,
        intervalIntegral.integral_interval_sub_interval_comm hm.intervalIntegrable
          hm.intervalIntegrable hm.intervalIntegrable,
        intervalIntegral.integral_symm (-b + u), intervalIntegral.integral_symm (b + u)]
      ring
    _ ≤ ∫ x in (b+v)..(b+u), C := by
      apply le_trans (sub_le_self _ (intervalIntegral.integral_nonneg
        (by gcongr) (fun x _ ↦ (hw x).1)))
      exact intervalIntegral.integral_mono_on (by gcongr) hm.intervalIntegrable
        intervalIntegrable_const (fun x _ ↦ (hw x).2)
    _ = (u - v) * C := by simp

lemma mu_eq_slice {p : Seam} (hp : NoColor p) (g : GQ) :
    p.mu = ∫ t : ℝ, p ⟨t, g⟩ := calc
  (∫ z, p z) = ∫ z : TimeAxis, p ⟨z.t, g⟩ :=
    integral_congr_ae (Eventually.of_forall (fun _ => hp.raw rfl))
  _ = ∫ t : ℝ, p ⟨t, g⟩ := Profile.integral_comp_of_mp TimeType.measurePreserving_t
    (p.integrable_slice g).aestronglyMeasurable

private def minor (p : Seam) (r : ℝ) : Seam := -((-p).hull r)

section
variable {p : Seam} {r : ℝ}

private lemma minor_le (hr : 0 < r) : minor p r ≤ p := by
  rw [minor, neg_le]
  exact Profile.le_hull _ hr

private lemma minor_nocolor (hp : NoColor p) (hr : 0 < r) : NoColor (minor p r) := by
  apply NoColor.neg
  intro g h
  rw [Profile.hull_signal _ hr]
  simp only [Seam.toProfile_neg, Profile.signal_neg, Pi.neg_apply, hp g h]

private lemma remainder_support (hr : 0 < r) {z : TimeAxis} (hz : (p - minor p r) z ≠ 0) :
    ∃ x, dist x z.t < r ∧ p ⟨x, z.g⟩ ≠ 0 := by
  by_cases h : p z = 0
  · simp [h, minor] at hz
    simpa using Profile.hull_support hz
  · exact ⟨z.t, by simpa, h⟩

private lemma remainder_radius (hr : 0 < r) (hr' : r ≤ 1) {R : ℝ}
    (hR : ∀ z, p z ≠ 0 → |z.t| ≤ R)
    (z : TimeAxis) (hz : (p - minor p r) z ≠ 0) : |z.t| ≤ R + 1 := by
  obtain ⟨x, hx, hx'⟩ := remainder_support hr hz
  rw [← sub_sub_cancel x z.t]
  exact (abs_sub _ _).trans (add_le_add (hR _ hx') (hx.le.trans hr'))

private lemma remainder_mu (hp : NoColor p) (hr : 0 < r) (hr' : r ≤ 1) {R C : ℝ}
    (hR : ∀ z, p z ≠ 0 → |z.t| ≤ R) (hC : p.HasVariation C) :
    (p - minor p r).mu ≤ exp ((R+1)/2) * ((r - -r) * C) := by
  obtain ⟨v, hv, hv', hd⟩ := (hC 1).exists_control
  let q := p - minor p r
  rw [mu_eq_slice (hp.sub (minor_nocolor hp hr)) 1,
    ← div_le_iff₀' (exp_pos _), ← integral_div]
  refine integral_le (by linarith) ((q.integrable_slice _).div_const _) hv hv' (fun x => ?_)
  apply le_trans (b := q.signal 1 x)
  · rw [div_eq_mul_inv, ← exp_neg, mul_comm]
    by_cases hx : q ⟨x, 1⟩ = 0
    · change _ * q _ ≤ _ * q _
      rw [hx, mul_zero, mul_zero]
    have hx' : |x| ≤ R + 1 := remainder_radius hr hr' hR _ hx
    have hq : 0 ≤ q := sub_nonneg.mpr (minor_le hr)
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [abs_le.mp hx'])) (hq _)
  unfold q minor
  rw [Seam.toProfile_sub, Profile.signal_sub, Pi.sub_apply, Pi.sub_apply,
    Seam.toProfile_neg, Profile.signal_neg, Pi.neg_apply, Pi.neg_apply,
    Profile.hull_signal _ hr, sub_neg_eq_add, ← le_sub_iff_add_le']
  apply smoothHull_le ((-p).signal_bounded _) hr
  intro y hy
  rw [Seam.toProfile_neg, Profile.signal_neg, Pi.neg_apply, Pi.neg_apply,
    le_sub_iff_add_le', ← sub_eq_add_neg]
  rw [Real.dist_eq, abs_lt] at hy
  apply (le_abs_self _).trans
  rw [← Real.dist_eq]
  rcases le_total y x with h|h
  · exact (hd _ trivial _ trivial h).trans (sub_le_sub (hv (by linarith)) (hv (by linarith)))
  · rw [dist_comm]
    exact (hd _ trivial _ trivial h).trans (sub_le_sub (hv (by linarith)) (hv (by linarith)))

end

private lemma minor_uniform (hp : CompactBV p) {r : ℝ} (hr : 0 < r) :
    SingleRate (0 : I → ℝ) (fun i => minor (p i) r) := by
  refine ⟨fun i => minor_nocolor (hp.nocolor i) hr, Seam.CtrlDecay.neg ?_⟩
  obtain ⟨C, hC⟩ := hp.neg.bound 1
  exact Profile.ctrlDecay_hull hC zero_le_one (.const ..) (fun _ => hr) (.const ..) (.const ..)

private lemma approximate (hp : CompactBV p) (hc : Controlled u p) (hη : 0 < η)
    (hS : ∀ i z, p i z ≠ 0 → ∀ y, dist z.t y < 1 → y ∈ S) :
    ∃ q : I → Seam, SingleRate (0 : I → ℝ) q ∧ Can u (fun i => p i - q i) η S := by
  obtain ⟨R, hR⟩ := hp.support
  obtain ⟨C, hC⟩ := hp.variation
  have h : ContinuousAt (fun r => exp ((R+1)/2) * ((r - -r) * C)) 0 := by fun_prop
  obtain ⟨r, hr, hr', hr''⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ exp ((R+1)/2) * ((r - -r) * C) ≤ η :=
    ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      (((eventually_le_nhds zero_lt_one).and (h.eventually (ge_mem_nhds (by simpa)))).filter_mono
        nhdsWithin_le_nhds)).exists
  let q (i) := minor (p i) r
  have hq : SingleRate (0 : I → ℝ) q := minor_uniform hp hr
  have nonneg (i) : 0 ≤ p i - q i := sub_nonneg.mpr (minor_le hr)
  have mu (i) : (p i - q i).mu ≤ η :=
    (remainder_mu (hp.nocolor i) hr hr' (hR i) (hC i)).trans hr''
  refine ⟨q, hq, _, (hp.rate hc).sub hq.of_uniform, ?_,
    fun i => ⟨nonneg i, by simp, mu i, fun z hz => ?_⟩⟩
  · refine (Lin.const u (exp (R+1) * η)).of_le' (fun i => ?_)
    rw [abs_of_nonneg (Profile.nu_nonneg (nonneg i))]
    exact (Profile.nu_le_of_support (nonneg i) (fun z hz =>
      le_of_abs_le (remainder_radius hr hr' (hR i) z hz))).trans
      (mul_le_mul_of_nonneg_left (mu i) (exp_pos _).le)
  · obtain ⟨_, hx, hx'⟩ := remainder_support hr hz
    exact hS i _ hx' _ (hx.trans_le hr')

lemma can_left (hp : CompactBV p) (hc : Controlled u p) (hη : 0 < η) :
    ∃ T, Can u p η (Iic T) := by
  obtain ⟨R, hR⟩ := hp.support
  obtain ⟨q, hq, hc⟩ := approximate (S := Iic (R+1)) hp hc (half_pos hη) (by
    intro i z hz y hy
    rw [Real.dist_eq, abs_lt] at hy
    exact mem_Iic.mpr (by linarith [le_of_abs_le (hR i z hz)]))
  obtain ⟨T, hT, h⟩ := ((eventually_ge_atTop (R+1)).and
    (eventually_panel u hq (half_pos hη) true)).exists
  exact ⟨T, (hc.subset (Iic_subset_Iic.mpr hT)).glue h⟩

lemma can_right_compact (hp : CompactBV p) (hc : Controlled u p) (hη : 0 < η)
    {B : ℝ} (hB : ∀ i z, p i z ≠ 0 → B+1 ≤ z.t) : Can u p η (Ici B) := by
  obtain ⟨q, hq, h⟩ := approximate (S := Ici B) hp hc (half_pos hη) (by
    intro i z hz y hy
    rw [Real.dist_eq, abs_lt] at hy
    exact mem_Ici.mpr (by linarith [hB i z hz]))
  exact h.glue (can_right_uniform u hq (half_pos hη) B)

end Muntz
end BSD.P4.Double.CoverM

/-!
# The far tail argument
-/

namespace BSD.P4.Double.CoverM

open P1 P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Real Filter Set

namespace Muntz

open scoped Topology

/-! Summing translates, with costs by continuity. -/

private lemma sum_null (p : ℕ → Seam) (hc : ∀ n, NoColor (p n))
    (hn : ∀ n, p n ∈ nulls Seam)
    (hd : DecaySeries 1 (fun n => (p n).signal))
    {a b : ℝ} (ha : ∀ N, ∑ n ∈ Finset.range N, (p n).mu ≤ a)
    (hb : ∀ N, ∑ n ∈ Finset.range N, (p n).nu ≤ b) :
    ∃ s : Seam, NoColor s ∧ s ∈ nulls Seam ∧ s.HasDecay 1 ∧
      (∀ k, s.decayNorm 1 k ≤ ∑' n, (p n).decayNorm 1 k) ∧
      (∀ z, HasSum (fun n => (p n).bal z) (s.bal z)) ∧ s.mu ≤ a ∧ s.nu ≤ b := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  let f := ∑' n, (p n).signal
  have h (g g') : f g = f g' := by
    ext t
    simp only [f, hd.eval]
    exact tsum_congr fun n => congrFun (hc n g g') t
  let s := Seam.ofSignal f ⟨F, fun _ _ _ => h _ _⟩ ⟨1, by norm_num, hd.decay⟩
  have he : s.signal = f := Seam.signal_ofSignal ..
  have hs : NoColor s := fun g g' => by rw [he]; exact h _ _
  let r (N) := ∑ n ∈ Finset.range N, p n
  have hl : DecayLimit 1 (fun N => (r N).signal) atTop s.signal := by
    simpa only [he, r, Seam.toProfile_sum, Profile.signal_sum] using hd.seq
  have dt (k) : Tendsto (fun N => (s - r N).decayNorm 1 k) atTop (𝓝 0) := by
    simpa [Profile.decayNorm] using hl.tends k
  have dd (N) : (s - r N).HasDecay 1 :=
    Profile.HasDecay.sub hl.decay (hl.term N)
  have dl (c) : Tendsto (fun N => (s - r N).decayNorm 1 0 * (2 / (1 - 1/2)) + c)
      atTop (𝓝 c) := by
    simpa only [zero_mul, zero_add] using ((dt 0).mul_const (2 / (1 - 1/2))).add_const c
  refine ⟨s, hs, ?_, hl.decay, ?_, ?_, ?_, ?_⟩
  · have ht := Profile.tendsto_energy_zero_of_decayNorm (F := F) one_pos
      (Eventually.of_forall (fun N => Profile.AtLevel.sub (hs.atLevel F) (by
        simp only [r, Seam.toProfile_sum]
        exact Profile.AtLevel.sum (fun n _ => (hc n).atLevel F))))
      (.of_forall dd) (dt 1)
    apply Seam.energy_eq_zero.mp
    apply tendsto_nhds_unique (tendsto_const_nhds (f := atTop)) (ht.congr fun N => ?_)
    apply Seam.energy_eq_of_sub_mem_nulls (p := s - r N)
    simpa using (nulls Seam).neg_mem ((nulls Seam).sum_mem (t := Finset.range N) (fun n _ => hn n))
  · intro k
    rw [Profile.decayNorm, he]
    exact hd.norm k
  · intro z
    change HasSum (fun n => (p n).signal z.g z.t) (s.signal z.g z.t)
    rw [he]
    exact (Pi.hasSum.mp (Pi.hasSum.mp hd.summable.hasSum z.g)) z.t
  · apply ge_of_tendsto' (dl a)
    intro N
    have h := add_le_add (le_of_abs_le ((dd N).abs_mu_le (by norm_num))) (ha N)
    simpa [r] using h
  · apply ge_of_tendsto' (dl b)
    intro N
    have h := add_le_add (le_of_abs_le ((dd N).abs_nu_le (by norm_num))) (hb N)
    simpa [r] using h

def fee (L t : ℝ) := exp (min (-t/2) (L - 3/2 * t))

lemma fee_pos (L t : ℝ) : 0 < fee L t := exp_pos _

lemma fee_anti (L : ℝ) : Antitone (fee L) := by
  intro t u h
  unfold fee
  gcongr

private def geom (n : ℕ) := exp (-(n : ℝ)/2)
private def total := ∑' n, geom n

private lemma geom_sum : HasSum geom total := by
  have h : exp (-(1:ℝ)/2) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have e : geom = fun n => exp (-(1:ℝ)/2) ^ n := by
    ext
    rw [geom, ← exp_nat_mul]
    congr 1
    ring
  exact (show Summable geom from e.symm ▸ summable_geometric_of_lt_one (exp_pos _).le h).hasSum

private lemma fee_second {L J : ℝ} (hL : 0 ≤ L) (hJ : 0 ≤ J) (N : ℕ) :
    ∑ n ∈ Finset.range N, fee L (J+n) * exp ((J+n)/2) ≤ L+1 + total := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_add_left N ⌈L⌉₊))
    (fun _ _ _ => mul_nonneg (fee_pos ..).le (exp_pos _).le)) ?_
  rw [Finset.sum_range_add]
  apply add_le_add
  · refine le_trans (Finset.sum_le_sum (g := fun _ => 1) (fun n _ => ?_)) ?_
    · rw [fee, ← exp_add, exp_le_one_iff]
      linarith [min_le_left ((-(J+n))/2) (L - 3/2 * (J+n))]
    · simpa using (Nat.ceil_lt_add_one hL).le
  · apply le_trans _ (sum_le_hasSum (Finset.range N) (fun _ _ => (exp_pos _).le) geom_sum)
    apply Finset.sum_le_sum
    intro n _
    rw [fee, ← exp_add, exp_le_exp, ← le_sub_iff_add_le]
    push_cast
    exact (min_le_right ..).trans (by linarith [Nat.le_ceil L])

private structure Tile (A : ℝ) (c : Seam) : Prop where
  pos : 0 ≤ c
  support : ∀ z, c z ≠ 0 → -1 ≤ z.t
  covers : ∀ z : TimeAxis, z.t ∈ Icc 0 1 → A ≤ c.bal z
  color : NoColor c
  null : c ∈ nulls Seam
  decay : c.HasDecay 2

private lemma tile_exists {A : ℝ} (hA : 0 ≤ A) : ∃ c, Tile A c := by
  let p := A • Seam.plateau (-1) 0 1 2
  let q := (-p).panel 0 0 false
  have hc : NoColor p := (NoColor.plateau _ _ _ _).smul _
  have hp : 0 ≤ p := smul_nonneg hA (Seam.plateau_nonneg _ _ _ _)
  have hq : 0 ≤ q := Seam.panel_nonneg _ _ _ _
  refine ⟨q+p, add_nonneg hq hp, ?_, ?_, (hc.neg.panel 0 0 false).add hc, ?_, ?_⟩
  · intro z hz
    by_cases e : q z = 0
    · have h : p z ≠ 0 := by simpa [e] using hz
      simp only [p, Seam.toProfile_smul, Profile.smul_apply, ne_eq, mul_eq_zero, not_or] at h
      exact (Seam.plateau_support h.2).1.le
    · exact le_trans (by norm_num) (Seam.panel_above e)
  · intro z hz
    have : p z = A := by
      rw [show p z = A * Seam.plateau _ _ _ _ z from rfl,
        Seam.plateau_one (by norm_num) (by norm_num) hz, mul_one]
    have ha : A ≤ (q+p) z := by simpa [this] using hq z
    exact ha.trans (le_mul_of_one_le_left (hA.trans ha) (one_le_exp (by linarith [hz.1])))
  · simpa [q] using Seam.panel_nulls (-p) 0 0 false
  · exact (Seam.panel_decay (-p) 0 0 false).add
      (p.smooth.hasDecay_of_compact ((Seam.plateau_compact ..).smul _) _)

private structure Cover (A L J : ℝ) (c s : Seam) : Prop where
  pos : 0 ≤ s
  support : ∀ z, s z ≠ 0 → J-1 ≤ z.t
  covers : ∀ z : TimeAxis, J ≤ z.t → fee L z.t * A ≤ s.bal z
  color : NoColor s
  null : s ∈ nulls Seam
  decay : s.HasDecay 1
  norm : ∀ k, s.decayNorm 1 k ≤ exp L * total * c.decayNorm 1 k
  mu : s.mu ≤ exp (-J) * total * c.mu
  nu : s.nu ≤ (L+1 + total) * c.nu

private lemma weighted_sum {f : ℕ → ℝ} {a b : ℝ}
    (h : ∀ n, f n ≤ a * geom n * b) (hn : ∀ n, 0 ≤ f n) :
    Summable f ∧ (∑' n, f n) ≤ a * total * b ∧
    ∀ N, ∑ n ∈ Finset.range N, f n ≤ a * total * b := by
  have hg := (geom_sum.mul_left a).mul_right b
  have hf := hg.summable.of_nonneg_of_le hn h
  have hl := hasSum_le h hf.hasSum hg
  exact ⟨hf, hl, fun _ => (hf.sum_le_tsum _ (fun n _ => hn n)).trans hl⟩

private lemma tile_cover {A L J : ℝ} {c : Seam} (hc : Tile A c)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hJ : 0 ≤ J) : ∃ s, Cover A L J c s := by
  let w (n : ℕ) := fee L (J+n)
  let y (n : ℕ) : TimeAxis := ⟨J+n, 1⟩
  let p (n : ℕ) := w n • c.U (y n)
  have hw (n) : 0 ≤ w n := (fee_pos ..).le
  have eb (n) (z) : (p n).bal z = w n * c.bal (z * (y n)⁻¹) := by simp [p]
  have hb (z) (n) : 0 ≤ (p n).bal z := by
    rw [eb]
    exact mul_nonneg (hw _) ((c.bal_nonneg _).mpr (hc.pos _))
  have hp (n) : 0 ≤ p n := fun z => ((p n).bal_nonneg z).mp (hb z n)
  have hd := hc.decay.mono (by norm_num : (1 : ℝ) ≤ 2)
  have hen (k n) : (p n).decayNorm 1 k ≤ exp L * geom n * c.decayNorm 1 k := by
    apply ((hd.U (y n)).norm_smul (w n) k).trans
    rw [abs_of_nonneg (hw n)]
    apply (mul_le_mul_of_nonneg_left (hd.norm_U (y n) k) (hw n)).trans
    change w n * (exp (|1| * |J+n|) * _) ≤ _
    rw [← mul_assoc, abs_one, one_mul, abs_of_nonneg (by positivity : 0 ≤ J+n)]
    refine mul_le_mul_of_nonneg_right ?_ (c.decayNorm_nonneg ..)
    unfold w
    rw [geom, fee, ← exp_add, ← exp_add, exp_le_exp, ← le_sub_iff_add_le]
    exact (min_le_right ..).trans (by linarith)
  have sn (k) := weighted_sum (hen k) (fun n => (p n).decayNorm_nonneg ..)
  have hs : DecaySeries 1 (fun n => (p n).signal) :=
    ⟨zero_le_one, fun n => ((hd.U (y n)).smul _), fun k => (sn k).1⟩
  have hm (n) : (p n).mu ≤ exp (-J) * geom n * c.mu := by
    dsimp only [p, w]
    rw [Seam.toProfile_smul, Profile.mu_smul, Seam.toProfile_U, Profile.mu_U,
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Profile.mu_nonneg hc.pos)
    dsimp only [y]
    rw [fee, geom, ← exp_add, ← exp_add, exp_le_exp, ← le_sub_iff_add_le]
    exact (min_le_left ..).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hn (N) : ∑ n ∈ Finset.range N, (p n).nu ≤ (L+1 + total) * c.nu := by
    apply le_of_eq_of_le _
      (mul_le_mul_of_nonneg_right (fee_second hL hJ N) (Profile.nu_nonneg hc.pos))
    simp [p, Profile.nu_U, w, y, Finset.sum_mul, mul_assoc]
  obtain ⟨s, cc, cz, cd, cn, ht, cm, cb⟩ := sum_null p
    (fun n => (hc.color.U _).smul _)
    (fun n => Seam.smul_mem_nulls _ (Profile.IsNull.U hc.null _)) hs
    (weighted_sum hm (fun n => Profile.mu_nonneg (hp n))).2.2 hn
  refine ⟨s, ?_, ?_, ?_, cc, cz, cd, fun k => (cn k).trans (sn k).2.1, cm, cb⟩
  · exact fun z => (s.bal_nonneg _).mp ((ht z).nonneg (hb z))
  · intro z hz
    obtain ⟨n, hn⟩ : ∃ n, (p n).bal z ≠ 0 := by
      by_contra! h
      exact hz ((s.bal_eq_zero _).mp (by rw [← (ht z).tsum_eq]; simp [h]))
    rw [eb, mul_ne_zero_iff] at hn
    have h := hc.support _ ((c.bal_eq_zero _).not.mp hn.2)
    simp [y] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro z hz
    let n := ⌊z.t - J⌋₊
    have hl : (n : ℝ) ≤ z.t - J := Nat.floor_le (by linarith)
    have hr : z.t - J < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have : (p n).bal z ≤ s.bal z := by
      simpa using sum_le_hasSum {n} (fun i _ => hb z i) (ht z)
    apply le_trans _ this
    rw [eb]
    exact mul_le_mul (fee_anti L (by linarith))
      (hc.covers _ (by simp [y]; constructor <;> linarith)) hA (hw n)

/-- Translating majorant for the far tail. -/
lemma majorant {I : Type} {u L : I → ℝ} {A η : ℝ} (hA : 0 ≤ A)
    (hL : Lin u L) (hp : ∀ i, 0 ≤ L i) (hη : 0 < η) (B : ℝ) :
    ∃ (J : ℕ) (s : I → Seam), B ≤ J ∧ SingleRate u s ∧ Lin u (fun i => (s i).nu) ∧
      ∀ i, 0 ≤ s i ∧ s i ∈ nulls Seam ∧ (s i).mu ≤ η ∧
        (∀ z, s i z ≠ 0 → (J : ℝ)-1 ≤ z.t) ∧
        (∀ z : TimeAxis, (J : ℝ) ≤ z.t → fee (L i) z.t * A ≤ (s i).bal z) := by
  obtain ⟨c, hc⟩ := tile_exists hA
  have h : Tendsto (fun J : ℕ => exp (-(J : ℝ)) * total * c.mu) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const
      total).mul_const c.mu
  obtain ⟨J, hJ, hm⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)).and
    (h.eventually (ge_mem_nhds hη))).exists
  choose s hs using fun i => tile_cover hc hA (hp i) (Nat.cast_nonneg J)
  refine ⟨J, s, hJ, ⟨fun i => (hs i).color, ⟨fun i => (hs i).decay, ?_⟩⟩, ?_,
    fun i => ⟨(hs i).pos, (hs i).null, (hs i).mu.trans hm, (hs i).support, (hs i).covers⟩⟩
  · exact fun k => Seam.expLin_norm_of_le ((hL.exp.mul (.const ..)).mul (.const ..))
      (fun i => (hs i).norm k)
  · exact (((hL.add (.const u 1)).add (.const u total)).mul_const c.nu).of_le' (fun i => by
      rw [abs_of_nonneg (Profile.nu_nonneg (hs i).pos)]
      exact (hs i).nu)

end Muntz

/-! Costs of representing soft tails. -/

variable {I : Type} {u : I → ℝ} {p q : I → Seam}

lemma NoColor.cut {p : Seam} (hp : NoColor p) (T : ℝ) : NoColor (p.cut T) := by
  refine iff_raw.mpr (fun t g h => ?_)
  simp only [Seam.cut_apply, hp.raw (show (TimeType.mk t g).t = (TimeType.mk t h).t from rfl)]

lemma CompactBV.cut (hp : CompactBV p) (T : ℝ) :
    CompactBV (fun i => (p i).cut T) where
  nocolor i := (hp.nocolor i).cut _
  support := ⟨_, fun _ _ hz => (Seam.cut_support hz).le⟩
  variation := by
    obtain ⟨C, hC⟩ := hp.variation
    refine ⟨C * 2 + 1 * C, fun i g => ?_⟩
    change VariationBound (((p i).cut T).signal g) _ _
    rw [Seam.signal_cut]
    have hv : VariationBound (cutoff T) univ 2 := CompactBV.plateau_variation ..
    refine hv.mul (hC i g) zero_le_one (hC i).nonneg (fun _ _ => ?_)
      (fun _ _ => (hC i).abs_bal_le _)
    rw [cutoff, Real.norm_eq_abs, abs_of_nonneg (trPlateau.nonneg ..)]
    exact trPlateau.le_one ..

namespace Muntz

/-- Uniform decay of rate 1/2, moderate decay of rate 3/2; cutoffs are compact BV. -/
structure SoftTail (u : I → ℝ) (p : I → Seam) : Prop where
  color : ∀ i, NoColor (p i)
  bound : ∃ C, ∀ i, Profile.Bound (1/2) C (p i)
  decay : Seam.CtrlDecay u p (3/2)
  cut (T : ℝ) : CompactBV (fun i => (p i).cut T)

lemma SoftTail.of_compact (hp : CompactBV p) (hc : Controlled u p) : SoftTail u p :=
  ⟨hp.nocolor, hp.bound _, (hp.short u).ctrlDecay hc _, hp.cut⟩

lemma SoftTail.rate (hp : SoftTail u p) : SingleRate u p :=
  ⟨hp.color, hp.decay.mono (by norm_num)⟩

lemma SoftTail.sub (hp : SoftTail u p) (hq : SoftTail u q) :
    SoftTail u (fun i => p i - q i) where
  color i := (hp.color i).sub (hq.color i)
  bound := by
    obtain ⟨C, hC⟩ := hp.bound
    obtain ⟨D, hD⟩ := hq.bound
    exact ⟨_, fun i => (hC i).add (show Profile.Bound (1/2) D (-(q i)) from
      (hD i).mono_fun (by simp))⟩
  decay := hp.decay.sub hq.decay
  cut T := by simpa using (hp.cut T).sub (hq.cut T)

private lemma SoftTail.envelope (hp : SoftTail u p) :
    ∃ (A : ℝ) (L : I → ℝ), 1 ≤ A ∧ Lin u L ∧ (∀ i, 0 ≤ L i) ∧
      ∀ i z, |(p i).bal z| ≤ fee (L i) z.t * A := by
  obtain ⟨C, hC⟩ := hp.bound
  obtain ⟨D, hD, hd⟩ := (hp.decay.norm 0).bound
  let A := max C 1
  have ha : 1 ≤ A := le_max_right ..
  let L (i) := D * (1 + |u i|)
  refine ⟨A, L, ha, ((Lin.const u 1).add (Lin.refl u).abs).const_mul _,
    fun _ => by dsimp [L]; positivity, fun i z => ?_⟩
  unfold fee
  rcases min_choice (-z.t/2) (L i - 3 / 2 * z.t) with h|h
  · rw [h, mul_comm]
    exact ((hC i).abs_bal_le z).trans (mul_le_mul (le_max_left ..)
      (exp_le_exp.mpr (by linarith [le_abs_self z.t])) (exp_pos _).le (by linarith))
  · rw [h]
    apply le_trans _ (le_mul_of_one_le_right (exp_pos _).le ha)
    rw [sub_eq_add_neg, exp_add]
    exact ((hp.decay.decay i).bound.abs_bal_le z).trans
      (mul_le_mul (le_of_abs_le (hd i)) (exp_le_exp.mpr (by linarith [le_abs_self z.t]))
        (exp_pos _).le (exp_pos _).le)

lemma SoftTail.can (hp : SoftTail u p) {η B : ℝ} (hη : 0 < η) (hB : 0 ≤ B)
    (hs : ∀ i z, p i z ≠ 0 → B+1 ≤ z.t) : Can u p η (Ici B) := by
  obtain ⟨A, L, hA, hL, hL', he⟩ := hp.envelope
  obtain ⟨J, s, hJ, hsr, hn, hm⟩ :=
    majorant (zero_le_one.trans hA) hL hL' (half_pos (half_pos hη)) (B+1)
  let q (i) := (p i).cut J
  have qs (i z) (h : q i z ≠ 0) : B+1 ≤ z.t :=
    hs i z (fun hz => h (by simp [q, hz]))
  have qb : CompactBV q := hp.cut J
  have qc : Controlled u q := hp.rate.controlled.cut _
  refine Can.glue ?_ (can_right_compact qb qc (half_pos hη) qs)
  let r (i) := p i - q i + s i
  have bd (i z) : |p i z - q i z| ≤ s i z := by
    have hpz : 0 ≤ s i z := (hm i).1 z
    by_cases h : p i z = 0
    · simpa [q, h] using hpz
    by_cases h' : z.t ≤ J
    · have ht : |z.t| ≤ J := by rw [abs_of_nonneg (by linarith [hs i z h])]; exact h'
      simpa only [q, (p i).cut_eq ht, sub_self, abs_zero] using hpz
    · have hm' := (he i z).trans ((hm i).2.2.2.2 _ (not_le.mp h').le)
      unfold Profile.bal at hm'
      rw [abs_mul, abs_of_pos (exp_pos _)] at hm'
      apply le_trans _ ((mul_le_mul_iff_right₀ (exp_pos _)).mp hm')
      rw [show q i = (p i).cut J from rfl, Seam.cut_apply, ← one_sub_mul, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (by
        have ha : 0 ≤ cutoff J z.t := trPlateau.nonneg ..
        have hb : cutoff J z.t ≤ 1 := trPlateau.le_one ..
        constructor <;> linarith))
  have rl (i) : 0 ≤ r i := fun z => neg_le_iff_add_nonneg.mp (abs_le.mp (bd i z)).1
  have ru (i) : r i ≤ s i + s i := fun z => add_le_add (le_of_abs_le (bd i z)) le_rfl
  refine ⟨r, (hp.rate.sub (qb.rate qc)).add hsr, (hn.add hn).of_le' (fun i => ?_),
    fun i => ⟨rl i, ?_, ?_, fun z hz => ?_⟩⟩
  · rw [abs_of_nonneg (Profile.nu_nonneg (rl i))]
    simpa using Profile.nu_mono (ru i)
  · simpa only [r, add_sub_cancel_left] using (hm i).2.1
  · apply (Profile.mu_mono (ru i)).trans
    simpa using add_le_add (hm i).2.2.1 (hm i).2.2.1
  · have hz' : s i z ≠ 0 := by
      intro h
      apply hz
      exact le_antisymm (by simpa [h] using ru i z) (rl i z)
    exact le_trans (by linarith) ((hm i).2.2.2.1 _ hz')

end Muntz
end BSD.P4.Double.CoverM

end OAI.NumberTheory.BirchSwinnertonDyer
