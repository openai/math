module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Valid.EnergyLimit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Germ.Lid
import OAI.NumberTheory.Langlands.FundamentalCurve.ExactWavesProof

/-!
# Exact energy by finite cancellation

Extend the kernel height identity to profiles with controlled Fourier
tails. USC gives one direction; cancel a finite set of positive-cost modes,
at arbitrarily small mass, and compare kernels for the other direction.
Used to transport exact null invariance in background geometry.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Germ
open _root_.MeasureTheory TimeGroup ArithmeticIntersections Filter Topology
open scoped Analysis.Langlands.Frobenius ENNReal
variable {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : UDual G → Measure ℝ} {P Q : LProfile G}

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma costly_ne (hs : WaveSpectrum M) {p : TimeMode G} (hp : 0 < p.cost M) :
    p ≠ TimeMode.triv G := by rintro rfl; rw [hs.gap] at hp; exact lt_irrefl _ hp

lemma term_mono (p : TimeMode G)
    (h : 0 < p.cost M → ‖P.coord p‖ ≤ ‖Q.coord p‖) :
    term M P p ≤ term M Q p := fee_mono M p (norm_nonneg _) h

lemma term_zero (p : TimeMode G) (h : 0 < p.cost M → P.coord p = 0) :
    term M P p = 0 := by
  rcases (fee_nn M p).eq_or_lt with he | hp
  · simp [term, ← he]
  · simp [term, h ((fee_pos ..).mp hp)]

lemma pure_vanish {p q : TimeMode G} (h : PureWave M p P)
    (hne : q ≠ p) (hne' : q ≠ p.dual) (hc : 0 < q.cost M) : P.coord q = 0 := by
  simpa [atMode_csig] using h.csig.vanishes q hne hne' hc

private lemma cancel_one (hs : WaveSpectrum M) (P : LProfile G) {u : ℝ} (hu : P.mass < u)
    (p : TimeMode G) :
    ∃ Q, Good M Q ∧ (P + Q).mass < u ∧ term M (P + Q) p = 0 ∧
      ∀ q, term M (P + Q) q ≤ term M P q := by
  by_cases hp : 0 < p.cost M
  swap
  · refine ⟨0, Good.zero, ?_⟩
    simp [hu, term_zero p (P := P) (fun hc => (hp hc).elim)]
  obtain ⟨Q, hQ, e, hm⟩ := (hs.exactWaves (costly_ne hs hp)).onto_tiny
    (p.alg.neg_mem (P.coord_mem p)) (sub_pos.mpr hu)
  have he : (P + Q).coord p = 0 := by simp [e]
  refine ⟨Q, Good.pure_wave hs hQ, ?_, term_zero p (fun _ => he),
    fun q => term_mono q (fun hc => ?_)⟩
  · rw [LProfile.mass_add]; linarith
  by_cases h : q = p
  · subst q; simp only [he, norm_zero]; exact norm_nonneg _
  by_cases h' : q = p.dual
  · rw [h', norm_dual, he, norm_zero]; exact norm_nonneg _
  rw [LProfile.coord_add, pure_vanish hQ h h' hc, add_zero]

private lemma cancel (hs : WaveSpectrum M) (P : LProfile G) {u : ℝ} (hu : P.mass < u)
    (s : Finset (TimeMode G)) :
    ∃ Q, Good M Q ∧ (P + Q).mass < u ∧ term M (P + Q) ≤ term M P ∧
      ∀ p ∈ s, term M (P + Q) p = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Good.zero, by simpa⟩
  | @insert p s _ ih =>
    obtain ⟨Q, hQ, hm, hl, hz⟩ := ih
    obtain ⟨Y, hY, hm', hz', hl'⟩ := cancel_one hs _ hm p
    refine ⟨Q + Y, hQ.add hY, ?_⟩
    rw [← add_assoc]
    refine ⟨hm', fun q => (hl' q).trans (hl q), ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hz'
    exact le_antisymm ((hl' q).trans_eq (hz q hq)) (term_nn ..)

open scoped Ac

variable {R : Arith} [Arith.Compatible R] {t : VTape R G} (ht : t.Valid)
  (ha : HasAffineHeight t.k.height (fun f => spectralEnergy M (fun z => f z)))
  (hs : WaveSpectrum M)
include ht ha hs

private lemma tendsto_ker (h : Good M P) {u : ℝ} (hu : P.mass < u) :
    Tendsto (fun T => (t.k.T u).d (t.k.ker u (P.trunc T))) atTop
      (𝓝 ((-(t.k.mult * ((u - P.mass) * P.moment + bill M P)) : ℝ) : EReal)) := by
  refine (EReal.tendsto_coe.mpr (tendsto_const_nhds.mul
    (((tendsto_const_nhds.sub P.tendsto_mass_trunc).mul P.tendsto_moment_trunc).add
      h.tendsto_bill)).neg).congr' ?_
  filter_upwards [h.stop_energy hs] with T he
  have hm : (P.trunc T).mass < u :=
    (LProfile.mass_mono (P.clip_le T)).trans_lt hu
  rw [show (stop P T).csig = (fun z => ((P.trunc T).signal z : ℂ)) by
    funext z; simp [stop, LProfile.csig, LProfile.signal, Real.exp_half, TimeGroup.scale]] at he
  rw [ht.d_ker ha hm (by rw [he]; exact ENNReal.ofReal_ne_top), he,
    ENNReal.toReal_ofReal (bill_nn ..)]

omit ht ha hs in
private lemma lim_add {f g : ℝ → EReal} {a : EReal} {b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 ↑b)) :
    Tendsto (fun x => f x + g x) atTop (𝓝 (a + ↑b)) :=
  (EReal.continuousAt_add (p := (a, b)) (by simp) (by simp)).tendsto.comp (hf.prodMk_nhds hg)

private lemma upper (h : Good M P) (g : Good M Q) {u : ℝ}
    (hu : P.mass < u) (hv : (P + Q).mass < u) :
    (t.k.T u).d (t.kernel u P) ≤
      ((-(t.k.mult * ((u - P.mass) * P.moment + bill M P - bill M (P + Q))) : ℝ) : EReal) := by
  let f (Q : LProfile G) := -((P + Q).moment * (t.k.mult * (u - (P + Q).mass)))
  have hr : Tendsto (fun T => (f (Q.clip T) : EReal)) atTop (𝓝 (f Q : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simp only [f, LProfile.mass_add, LProfile.moment_add]
    exact ((tendsto_const_nhds.add Q.tendsto_moment_clip).mul (tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.add Q.tendsto_mass_clip)))).neg
  have e := le_of_tendsto_of_tendsto'
    (lim_add tendsto_const_nhds (tendsto_ker ht ha hs (h.add g) hv))
    (lim_add (tendsto_ker ht ha hs h hu) hr) (ht.d_kernel_compare P Q hv.le)
  rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
     ← EReal.coe_add, ← EReal.coe_sub] at e
  apply e.trans_eq
  congr 1; unfold f; ring

theorem Good.d_kernel (h : Good M P) {u : ℝ} (hu : P.mass < u) :
    (t.k.T u).d (t.kernel u P) =
      ((-(t.k.mult * ((u - P.mass) * P.moment + bill M P)) : ℝ) : EReal) := by
  refine le_antisymm ?_ (ht.d_kernel_ge (P.mass_nonneg.trans hu.le) P
    (tendsto_ker ht ha hs h hu))
  have hsP := h.summable
  have hl : Tendsto (fun s => ∑ p ∈ s, term M P p) atTop (𝓝 (bill M P)) := hsP.hasSum
  refine ge_of_tendsto' (EReal.tendsto_coe.mpr
    (tendsto_const_nhds.mul (tendsto_const_nhds.add hl)).neg) fun s => ?_
  obtain ⟨Q, g, hv, hQ, hz⟩ := cancel hs P hu s
  have hb : ∑ p ∈ s, term M P p ≤ bill M P - bill M (P + Q) := by
    have hsQ := (h.add g).summable
    rw [bill, bill, ← hsP.tsum_sub hsQ]
    apply le_trans _ ((hsP.sub hsQ).sum_le_tsum s (fun p _ => sub_nonneg.mpr (hQ p)))
    exact Finset.sum_le_sum fun p hp => by rw [hz p hp, sub_zero]
  apply (upper ht ha hs h g hu hv).trans
  rw [add_sub_assoc, EReal.coe_le_coe_iff, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (by gcongr) ht.mult_pos.le

end OAI.NumberTheory.Langlands.FundamentalCurve.Germ
