module

public import OAI.Analysis.Langlands.Age.Product
public import OAI.Analysis.Langlands.Age.Support
public import OAI.Analysis.Langlands.Age.Valid
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.NumberTheory.Langlands.PeterWeyl
import OAI.Analysis.Langlands.Age.Tuned.TunedTrig
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Age bumps, continuous minorants, and richness
-/

public section
noncomputable section

open MeasureTheory Filter Multiplicative Set
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
theorem exists_tuned_approx {f : G → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ l : G → ℝ, Tuned l ∧ ∀ x, |l x - f x| < ε := by
  let f' : C(G,ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩
  obtain ⟨l,hl,h⟩ := (dense_trig G).exists_dist_lt f' he
  refine ⟨_, (Tuned.of_trig _ hl).re, fun x => ?_⟩
  rw [dist_comm] at h
  exact lt_of_le_of_lt (Complex.abs_re_le_norm (l x - f' x))
    (by rw [← dist_eq_norm_sub]; exact (ContinuousMap.dist_apply_le_dist x).trans_lt h)

theorem exists_mul_tuned (f : Age G) {l : G → ℝ} (hl : Tuned l) :
    ∃ g : Age G, ∀ z, g z = f z * l z.2 := by
  refine ⟨ofSig _ (f.regular.mul_tuned hl), fun z => ?_⟩
  rw [apply_eq, sig_ofSig, ← mul_assoc, ← f.apply_eq]


private theorem exists_time_bump (x : Multiplicative ℝ) {s} (hs : s ∈ 𝓝 x) :
    ∃ f : Age G, f.Compact ∧ Continuous f ∧ (∀ z, f z ∈ Icc 0 1) ∧
      (∀ y, f (x, y) = 1) ∧ ∀ z, f z ≠ 0 → z.1 ∈ s := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (show ofAdd ⁻¹' s ∈ 𝓝 x.toAdd from hs)
  let R (t : ℝ) := max 0 (min 1 (1+t/r))
  have hR (t) : R t ∈ Icc 0 1 :=
    ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  have hm : Monotone R := fun _ _ le => by unfold R; gcongr
  have hp {t} (ht : R t ≠ 0) : -r < t := by
    rw [← neg_one_mul r, ← lt_div_iff₀ hr]
    have h' := lt_of_le_of_ne (hR t).1 ht.symm
    unfold R at h'; simp only [lt_max_iff, lt_self_iff_false, false_or, lt_min_iff] at h'
    linarith [h'.2]
  let q (t : ℝ) := R (t-x.toAdd) * R (x.toAdd-t)
  have v : VarLE q (1*1+1*1) :=
    (VarLE.of_monotone (fun a b hab => hm (sub_le_sub_right hab _)) (fun _ => hR _)).mul
      (VarLE.of_antitone (fun a b hab => hm (sub_le_sub_left hab _)) (fun _ => hR _))
      (fun _ => by rw [abs_of_nonneg (hR _).1]; exact (hR _).2)
      (fun _ => by rw [abs_of_nonneg (hR _).1]; exact (hR _).2)
  have hs' (t) (ht : q t ≠ 0) : t ∈ Ioo (x.toAdd-r) (x.toAdd+r) :=
    ⟨by linarith [hp (left_ne_zero_of_mul ht)], by linarith [hp (right_ne_zero_of_mul ht)]⟩
  let f : Age G := (box (1/2) (x.toAdd-r) (x.toAdd+r)).pitchMul q v
  have e (z) : f z = q z.1.toAdd := by
    by_cases hz : q z.1.toAdd = 0
    · simp [f,hz]
    · simp [f,box_apply,Ioo_subset_Ioc_self (hs' _ hz)]
  refine ⟨f, InPitch.compact (I := Ioo (x.toAdd-r) (x.toAdd+r)) (fun z hz => by
    rw [e]
    exact not_ne_iff.mp (mt (hs' _) hz)) (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self), ?_, ?_, ?_, ?_⟩
  · rw [funext e]
    unfold q R
    fun_prop
  · intro z
    rw [e]
    exact ⟨mul_nonneg (hR _).1 (hR _).1, (mul_le_of_le_one_left (hR _).1 (hR _).2).trans (hR _).2⟩
  · intro y
    simp [e,q,R]
  · intro z hz
    rw [e] at hz
    exact h (Real.ball_eq_Ioo .. ▸ hs' _ hz)


theorem exists_bump (z : TimeGroup G) {s} (hs : s ∈ 𝓝 z) :
    ∃ f : Age G, f.Compact ∧ Continuous f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      f z = 1 ∧ ∀ x, x ∉ s → f x = 0 := by
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨f,fc,cf,b,e,supp⟩ := exists_time_bump (G := G) z.1 hu
  obtain ⟨g,og,eg,-⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := v)).isClosed_compl (isClosed_singleton (x := z.2))
    (disjoint_singleton_right.mpr (not_not.mpr (mem_interior_iff_mem_nhds.mpr hv)))
  obtain ⟨l,hl,hb⟩ := exists_tuned_approx (f := fun x => 4*g x-2) (by fun_prop) zero_lt_one
  obtain ⟨a,ea⟩ := exists_mul_tuned f hl
  let w := (a ⊔ 0) ⊓ f
  have nw : 0 ≤ w := le_inf le_sup_right (fun x => (b x).1)
  have wf : w ≤ f := inf_le_right
  refine ⟨w, fc.of_le nw wf, ?_,fun x => ⟨nw x,(wf x).trans (b x).2⟩,?_,?_ ⟩
  · exact Continuous.min (Continuous.max
      (show Continuous a by rw [funext ea]; exact cf.mul (hl.continuous.comp continuous_snd))
      continuous_const) cf
  · have hlz : 1 ≤ l z.2 := by
      linarith [(abs_lt.mp (hb z.2)).1, show g z.2 = 1 from eg rfl]
    simp [w, ea, show f z = 1 from e z.2, hlz]
  · intro x hx
    apply le_antisymm _ (nw x)
    by_cases he : f x = 0
    · exact (wf x).trans_eq he
    have hg : g x.2 = 0 := og (fun hi => hx (h ⟨supp x he, interior_subset hi⟩))
    have hlx : l x.2 ≤ 0 := by linarith [(abs_lt.mp (hb x.2)).2]
    exact min_le_of_left_le (max_le (ea x ▸ mul_nonpos_of_nonneg_of_nonpos (b x).1 hlx) le_rfl)


theorem minorant_seq {l : TimeGroup G → ℝ} (hl : 0 ≤ l) :
    ∃ f : ℕ → Age G,
      (∀ n, (f n).Compact ∧ Continuous (⇑(f n)) ∧ 0 ≤ f n ∧ ⇑(f n) ≤ l) ∧
      ∀ z, ContinuousAt l z → Tendsto (fun n => f n z) atTop (𝓝 (l z)) := by
  let A := {f : Age G | f.Compact ∧ Continuous f ∧ 0 ≤ f ∧ ⇑f ≤ l}
  let zero : A := ⟨0, Compact.zero, continuous_const, le_rfl, hl⟩
  let maxA (a b : A) : A := ⟨a.val ⊔ b.val,a.prop.1.sup b.prop.1,a.prop.2.1.max b.prop.2.1,
    le_sup_of_le_left a.prop.2.2.1,sup_le a.prop.2.2.2 b.prop.2.2.2⟩
  let U (a : A) := {p : TimeGroup G × ℝ | p.2 < a.val p.1}
  obtain ⟨T,hT,hu⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun a =>
    isOpen_lt continuous_snd (a.prop.2.1.comp continuous_fst))
  obtain ⟨v,hv⟩ := (hT.insert zero).exists_eq_range (insert_nonempty ..)
  let f : ℕ → A := Nat.rec zero (fun n => maxA (v n))
  refine ⟨fun n => (f n).val, fun n => (f n).prop, fun z hz =>
    tendsto_order.mpr ⟨fun b hb => ?_,fun b hb =>
      Eventually.of_forall fun n => ((f n).prop.2.2.2 z).trans_lt hb⟩⟩
  have mem : (z,b) ∈ ⋃ a, U a := by
    by_cases bn : b < 0
    · exact mem_iUnion.mpr ⟨zero,bn⟩
    obtain ⟨c,hbc,hc⟩ := exists_between hb
    have nc := (le_of_not_gt bn).trans hbc.le
    obtain ⟨p,pc,cp,bp,e,s⟩ := exists_bump z (hz.eventually (lt_mem_nhds hc))
    have le : ⇑(c • p) ≤ l := by
      intro x
      rw [smul_apply]
      by_cases hx : c < l x
      · exact (mul_le_of_le_one_right nc (bp x).2).trans hx.le
      · rw [s x hx, mul_zero]
        exact hl x
    refine mem_iUnion.mpr ⟨⟨_,pc.smul c, continuous_const.mul cp,
      smul_nonneg nc (fun x => (bp x).1), le⟩, ?_⟩
    change b < c * p z
    simpa [e]
  rw [← hu] at mem
  obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp mem
  obtain ⟨n,rfl⟩ : a ∈ range v := hv ▸ mem_insert_of_mem _ ha
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact lt_max_of_lt_left h
  | succ _ _ ih => exact lt_max_of_lt_right ih


theorem rich : Rich G where
  bump z _ hs := by
    obtain ⟨f,hc,cf,b,e,s⟩ := exists_bump z hs
    exact ⟨f,hc,cf,fun x => (b x).1,e.symm ▸ zero_lt_one,s⟩
  approx f hf l hl hb ε hε := by
    let w (z : TimeGroup G) := 1 + u z
    have wp (z) : 0 < w z := add_pos zero_lt_one (u_pos z)
    have cw : Continuous w := continuous_const.add continuous_u
    have if_ : Integrable (fun z => w z * f z) (kappa G) := by
      simp only [w, add_mul, one_mul]
      exact f.integrable.add f.integrable_u
    have il : Integrable (fun z => w z * l z) (kappa G) := by
      refine if_.mono' (cw.aestronglyMeasurable.mul hl.aestronglyMeasurable)
        (hb.mono fun z hz => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (wp z).le hz.1)]
      exact mul_le_mul_of_nonneg_left hz.2 (wp z).le
    obtain ⟨g,hg,ig⟩ := il.exists_boundedContinuous_integral_sub_le (half_pos hε)
    let j z := min (max 0 (g z / w z)) (f z)
    obtain ⟨a,b,h⟩ := minorant_seq (l := j) (fun z => le_min (le_max_left ..) (hf z))
    have mem (n) : a n ∈ Icc 0 f :=
      ⟨(b n).2.2.1, fun z => ((b n).2.2.2 z).trans (min_le_right ..)⟩
    have t : Tendsto (fun n => ∫ z, w z * |l z - a n z| ∂kappa G) atTop
        (𝓝 (∫ z, w z * |l z - j z| ∂kappa G)) := by
      refine tendsto_integral_of_dominated_convergence _
        (fun n => cw.aestronglyMeasurable.mul
          ((hl.sub (a n).integrable).abs.aestronglyMeasurable)) if_
        (fun n => hb.mono fun z hz => ?_) (f.ae_cont.mono fun z hz => ?_)
      · rw [Real.norm_of_nonneg (mul_nonneg (wp z).le (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
          have lo : 0 ≤ a n z := (mem n).1 z
          have hi : a n z ≤ f z := (mem n).2 z
          constructor <;> linarith [hz.1,hz.2,(mem n).2 z])) (wp z).le
      · have cj : ContinuousAt j z := (continuousAt_const.max
          (g.continuous.continuousAt.div cw.continuousAt (wp z).ne')).min hz
        exact ((h z cj).const_sub _).abs.const_mul _
    have lt : (∫ z, w z * |l z - j z| ∂kappa G) < ε := by
      refine lt_of_le_of_lt ?_ (hg.trans_lt (half_lt_self hε))
      refine integral_mono_of_nonneg
        (ae_of_all _ fun z => mul_nonneg (wp z).le (abs_nonneg _))
        (il.sub ig).norm (hb.mono fun z hz => ?_)
      dsimp only
      rw [show w z * l z - g z = w z * (l z - g z / w z) by
        rw [mul_sub,mul_div_cancel₀ _ (wp z).ne'], Real.norm_eq_abs, abs_mul, abs_of_pos (wp z)]
      apply mul_le_mul_of_nonneg_left _ (wp z).le
      unfold j
      generalize g z / w z = c
      have lo := hz.1; have hi := hz.2
      grind
    obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds lt)).exists
    exact ⟨_,mem n,hn⟩


theorem exists_minorant {f : Age G} (hf : 0 ≤ f) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Age G, g.Compact ∧ Continuous g ∧ 0 ≤ g ∧ g ≤ f ∧ H f < H g + ε := by
  obtain ⟨a,b,h⟩ := minorant_seq (l := ⇑f) hf
  have t : Tendsto (fun n => H (a n)) atTop (𝓝 (H f)) := by
    refine tendsto_integral_of_dominated_convergence f
      (fun n => (a n).integrable.aestronglyMeasurable) f.integrable
      (fun n => ae_of_all _ fun z => ?_) (f.ae_cont.mono fun z hz => h z hz)
    rw [Real.norm_of_nonneg (show 0 ≤ a n z from (b n).2.2.1 z)]
    exact (b n).2.2.2 z
  obtain ⟨n,hn⟩ := (t.eventually (lt_mem_nhds (sub_lt_self _ he))).exists
  exact ⟨_,(b n).1,(b n).2.1,(b n).2.2.1,(b n).2.2.2,sub_lt_iff_lt_add.mp hn⟩

lemma continuous_sig_iff (f : Age G) : Continuous f.sig ↔ Continuous f := by
  constructor
  · intro h
    rw [funext f.apply_eq]
    exact (continuous_rt.inv₀ (fun z => (rt_pos z).ne')).mul h
  · exact continuous_rt.mul


theorem kernel_unique {M : Score G} {f k l} (hk : M.Kernel f k) (hl : M.Kernel f l) :
    k = l := by
  have le {k l} (hk : M.Kernel f k) (hl : M.Kernel f l) : k ≤ l := by
    intro z
    by_contra! h
    obtain ⟨p,-,cp,b,e,s⟩ := exists_bump z ((isOpen_lt hl.continuous hk.continuous).mem_nhds h)
    have cs := (continuous_sig_iff p).mpr cp
    have pos : 0 < ∫ x, p.sig x * k x - p.sig x * l x ∂kappa G := by
      refine integral_pos_of_integrable_nonneg_nonzero (x := z)
        ((cs.mul hk.continuous).sub (cs.mul hl.continuous))
        ((hk.integrable p).sub (hl.integrable p)) (fun x => ?_) ?_
      · simp only [Pi.zero_apply, ← mul_sub, sig_apply]
        by_cases hx : l x < k x
        · exact mul_nonneg (mul_nonneg (rt_pos x).le (b x).1) (sub_nonneg.mpr hx.le)
        · simp [s x hx]
      · rw [← mul_sub, sig_apply, e, mul_one]
        exact (mul_pos (rt_pos z) (sub_pos.mpr h)).ne'
    rw [integral_sub (hk.integrable p) (hl.integrable p), ← hk.inner, ← hl.inner, sub_self] at pos
    exact lt_irrefl _ pos
  exact le_antisymm (le hk hl) (le hl hk)

end OAI.Analysis.Langlands.Age
