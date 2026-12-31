module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Oculus.ViewClock
public import OAI.NumberTheory.Langlands.FundamentalCurve.LCQBasic

/-!
# Continuous coefficients descend

Use finite principal covers of small oscillation, and the fact every point has
a generization in the image of the spectral map on spectra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Sites Cardinal Filter

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}


namespace Oculus

open PrimeSpectrum Topology

lemma dense_comap (v : Oculus R) : DenseRange (PrimeSpectrum.comap v.rf) := by
  rw [denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot v.rf).mp v.inj]
  exact bot_le

lemma gen (v : Oculus R) (y : PrimeSpectrum v.A) : ∃ x, PrimeSpectrum.comap v.rf x ≤ y := by
  obtain ⟨I,hI,h⟩ := Ideal.exists_minimalPrimes_le (J := y.asIdeal) bot_le
  obtain ⟨x,hx⟩ := (denseRange_comap_iff_minimalPrimes _).mp v.dense_comap I hI
  exact ⟨x,by rw [hx]; exact h⟩

/-- Descend a pointwise relation valid on sufficiently small open sets. -/
lemma sees_open {P : PrimeSpectrum R → PrimeSpectrum R → Prop}
    (hp : ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, P y z) :
    ∀ᶠ v in views R, ∀ x : PrimeSpectrum v.A, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      ∀ y' z', PrimeSpectrum.comap v.rf y' ≤ y → PrimeSpectrum.comap v.rf z' ≤ z → P y' z' := by
  have H x : ∃ a, x ∈ basicOpen a ∧ ∀ y ∈ basicOpen a, ∀ z ∈ basicOpen a, P y z := by
    obtain ⟨U,hU,J⟩ := hp x
    obtain ⟨_,⟨a,rfl⟩,hx,h⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp hU
    exact ⟨a,hx,fun y hy z hz => J y (h hy) z (h hz)⟩
  choose a ha h using H
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => basicOpen (a x))
    (fun x _ => (basicOpen (a x)).isOpen.mem_nhds (ha x))
  have hz : Ideal.span (Set.range fun i : t => a i.val) = ⊤ := by
    rw [← iSup_basicOpen_eq_top_iff]
    refine top_unique fun x hx => ?_
    obtain ⟨i,hx⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
    obtain ⟨hi,hx⟩ := Set.mem_iUnion.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hx⟩
  filter_upwards [sees_span _ hz,sees_count (fun i : t => a i.val)]
  rintro v hv ⟨b,hb⟩ x
  have hx : x ∈ ⨆ i, basicOpen (b i) := by
    rw [iSup_basicOpen_eq_top_iff.mpr (hv _ hb)]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨_, (basicOpen (b i)).isOpen.mem_nhds hi, ?_⟩
  intro y hy z hz y' z' h1 h2
  refine h (i : PrimeSpectrum R) _ ?_ _ ?_
  · rw [← hb]
    exact fun hn => hy (h1 hn)
  · rw [← hb]
    exact fun hn => hz (h2 hn)

lemma sees_continuous {M : Type} [MetricSpace M] (f : C(PrimeSpectrum R,M)) :
    ∀ᶠ v in views R, ∃ g : C(PrimeSpectrum v.A,M), ∀ x, g (PrimeSpectrum.comap v.rf x) = f x := by
  have H (q : ℚ) (hq : (0 : ℝ) < q) (x : PrimeSpectrum R) :
      ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, dist (f y) (f z) < (q : ℝ) := by
    refine ⟨_, f.continuous.continuousAt (Metric.ball_mem_nhds (f x) (half_pos hq)),
      fun y hy z hz => ?_⟩
    exact lt_of_le_of_lt (dist_triangle_right _ _ (f x))
      ((add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz)).trans_eq (add_halves _))
  filter_upwards [countably fun q => when fun hq => sees_open (H q hq)] with v hv
  choose r hr using v.gen
  refine ⟨⟨fun x => f (r x), continuous_iff_continuousAt.mpr fun x =>
    Metric.continuousAt_iff'.mpr ?_⟩, fun y => ?_⟩
  · intro ε hε
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hε
    obtain ⟨U,hU,h⟩ := hv q hq x
    filter_upwards [hU] with z hz
    exact (h z hz x (mem_of_mem_nhds hU) _ _ (hr z) (hr x)).trans hq'
  · change f (r (PrimeSpectrum.comap v.rf y)) = _
    by_contra hn
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (dist_pos.mpr hn)
    obtain ⟨U,hU,h⟩ := hv q hq (PrimeSpectrum.comap v.rf y)
    have hy := mem_of_mem_nhds hU
    exact (h _ hy _ hy _ y (hr _) le_rfl).not_ge hq'.le

lemma sees_lc {M : Type} {f : PrimeSpectrum R → M} (hf : IsLocallyConstant f) :
    ∀ᶠ v in views R, ∃ g, IsLocallyConstant g ∧ ∀ x, g (PrimeSpectrum.comap v.rf x) = f x := by
  have H x : ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, f y = f z := by
    obtain ⟨U,hU,hx,h⟩ := (IsLocallyConstant.iff_exists_open _).mp hf x
    exact ⟨_,hU.mem_nhds hx,fun _ hy _ hz => (h _ hy).trans (h _ hz).symm⟩
  filter_upwards [sees_open H] with v hv
  choose r hr using v.gen
  refine ⟨f ∘ r, (IsLocallyConstant.iff_exists_open _).mpr ?_, ?_⟩
  · intro x
    obtain ⟨U,hU,h⟩ := hv x
    obtain ⟨V,hsub,hV,hx⟩ := mem_nhds_iff.mp hU
    exact ⟨V,hV,hx,fun y hy => h y (hsub hy) x (hsub hx) _ _ (hr _) (hr _)⟩
  · intro x
    obtain ⟨U,hU,h⟩ := hv (PrimeSpectrum.comap v.rf x)
    exact h _ (mem_of_mem_nhds hU) _ (mem_of_mem_nhds hU) _ _ (hr _) le_rfl

lemma sees_real (a : Reals R) : ∀ᶠ v in views R, ∃ x, Reals.map v.rf x = a := by
  filter_upwards [sees_continuous a]
  rintro v ⟨x,hx⟩
  exact ⟨x,ContinuousMap.ext hx⟩

lemma sees_lcq (a : LCQ R) : ∀ᶠ v in views R, ∃ x, LCQ.map v.rf x = a := by
  filter_upwards [sees_lc a.isLocallyConstant]
  rintro v ⟨g,hg,h⟩
  exact ⟨LCQ.mk g hg,LCQ.ext h⟩

lemma norm_real (v : Oculus R) (x : Reals v.A) : ‖Reals.map v.rf x‖ = ‖x‖ := by
  refine le_antisymm (Reals.norm_map_le ..) ((x.norm_le (norm_nonneg _)).mpr ?_)
  intro z
  refine v.dense_comap.induction_on z
    (isClosed_le x.continuous.norm continuous_const) (fun i => ?_)
  exact (Reals.map v.rf x).norm_coe_le_norm i

lemma real_inj (v : Oculus R) : Function.Injective (Reals.map v.rf) :=
  ((AddMonoidHomClass.isometry_of_norm _ v.norm_real)).injective

lemma norm_lcq (v : Oculus R) (x : LCQ v.A) : ‖LCQ.map v.rf x‖ = ‖x‖ := by
  rw [← LCQ.norm_toReal,← LCQ.map_toReal,v.norm_real,LCQ.norm_toReal]

end Oculus
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
