module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaSampling
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cone extension

Patchwise dyadic reproduction with a mask inserted:

`∑ k, partner k (1_mask · band k u)`.

* Uniform Sobolev estimates by the square bounds.
* Continuity with moving domains.
* Exact locality on inward sets; the projector identity.
* Extension from interior derivative bounds.
* Localized sup and first-derivative estimates with logarithmic loss
  (splitting parameter is a dyadic index).

See V.A3.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open ParaLocal MeasureTheory Set Filter Topology
open scoped ContDiff FastInstances FastInstances.Normed ComplexConjugate

variable {n : ℕ} {D O U : Set (V n)} {u : Arr (Λ n)} {s r : ℝ}

/-! ## The series at a patch -/

namespace Patch

variable (p : Patch n)

def piece (D : Set (V n)) (k : ℕ) (u : Arr (Λ n)) : V n → ℂ :=
  D.indicator (synth (p.band k u))

def term (D : Set (V n)) (k : ℕ) (u : Arr (Λ n)) : Arr (Λ n) :=
  p.partner k (analyze (p.piece D k u))

theorem extTerm_eq (O : Set (V n)) (k) (u) :
    p.extTerm O k u = p.term (p.mask O) k u := by
  classical
  have he (d : Set (V n)) (f) : projOp d f = d.indicator f := by
    funext x
    rw [projOp_apply, indicator_apply]
  simp [extTerm, term, piece, he]

theorem bmf_piece (hd : TorOpen D) (hu : Distr u) (k) : BMF (p.piece D k u) :=
  (BMF.of_rapid (p.rapid_band k hu)).indicator hd

theorem rapid_term (hd : TorOpen D) (hu : Distr u) (k) : Rapid (p.term D k u) :=
  p.rapid_partner k (p.bmf_piece hd hu k).distr

theorem ball_piece (hd : MeasurableSet D) (hu : Distr u) {k}
    (h : Ball 1 (p.band k u) r) :
    Ball 1 (analyze (p.piece D k u)) r := by
  have hi := (BMF.of_rapid (p.rapid_band k hu)).lp
  exact ball_analyze_mono (hi.indicator hd) hi
    (.of_forall fun _ => norm_indicator_le_norm_self ..)
    (by rwa [analyze_synth (p.rapid_band k hu).summable])

theorem ball_sum (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u r}, Ball (sob s) u r → ∀ {D}, MeasurableSet D →
      ∀ S : Finset ℕ, Ball (sob s) (∑ k ∈ S, p.term D k u) (C*r) := by
  obtain ⟨C, hC, han⟩ := p.annular_δ.square s
  obtain ⟨B, hB, hsyn⟩ := p.annular_part.synthesis s
  refine ⟨B*C, mul_pos hB hC, fun {u r} hu _ hd S => ?_⟩
  rw [mul_assoc]
  refine hsyn S (fun k _ => p.ball_piece hd hu.fits.distr ?_)
    (mul_nonneg hC.le hu.nonneg) (han hu S)
  exact (show Fits 1 (p.band k u) from sob_zero ▸ p.rapid_band k hu.fits.distr 0).self

theorem term_dominate (s r : ℝ) (i : Λ n) :
    ∃ b : ℕ → ℝ, Summable b ∧
      ∀ {u}, Ball (sob s) u r → ∀ {D}, MeasurableSet D → ∀ k, ‖p.term D k u i‖ ≤ b k := by
  obtain ⟨C, _, hc⟩ := (p.annular_δ (s - 0)).bd
  obtain ⟨B, _, hb⟩ := p.annular_part.l1 (-s)
  have hs := summable_of_sum_le
    (fun k => mul_nonneg (Real.rpow_nonneg (dyad_pos _).le _) (norm_nonneg _))
    (hb (freq i))
  refine ⟨_, hs.mul_right (C*r), fun {u} hu _ hd k => ?_⟩
  have h := (hc k).ap hu
  rw [sob_zero, zero_sub] at h
  have e := (p.ball_piece hd hu.fits.distr h).coord i
  rw [Wt.one_apply, one_mul] at e
  rw [term, partner, diagOp_apply, norm_mul]
  refine (mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans ?_
  exact le_of_eq (by ring)

theorem extension_apply (O : Set (V n)) (u : Arr (Λ n)) (i) :
    p.extension O u i = hsum (fun k => p.term (p.mask O) k u i) := by
  simp only [extension, hseries_apply, extTerm_eq]

theorem hasSum_extension (ho : IsOpen O) (hu : Distr u) (i) :
    HasSum (fun k => p.term (p.mask O) k u i) (p.extension O u i) := by
  obtain ⟨s, r, h⟩ := hu
  obtain ⟨b, hb, hd⟩ := p.term_dominate s r i
  have hs := hb.of_norm_bounded (hd h (p.isOpen_mask ho).measurableSet)
  rw [extension_apply, hsum_eq hs]
  exact hs.hasSum

theorem tendsto_extension (ho : IsOpen O) (hu : Distr u) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, p.term (p.mask O) k u) atTop
      (𝓝 (p.extension O u)) :=
  tendsto_pi_nhds.mpr fun i => by
    simpa only [Finset.sum_apply] using (p.hasSum_extension ho hu i).tendsto_sum_nat

theorem weak_extension (ho : IsOpen O) (hu : Fits (sob s) u) :
    WeakAt s (fun N => ∑ k ∈ Finset.range N, p.term (p.mask O) k u) atTop
      (p.extension O u) :=
  let ⟨_, _, h⟩ := p.ball_sum s
  ⟨p.tendsto_extension ho hu.distr,
    _, .of_forall (fun _ => h hu.self (p.isOpen_mask ho).measurableSet _)⟩

theorem bd_extension (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, IsOpen O → Bd (sob s) (sob s) (p.extension O) C :=
  let ⟨C, hC, h⟩ := p.ball_sum s
  ⟨C, hC, fun ho => ⟨hC.le, fun hu =>
    Ball.of_tendsto (p.tendsto_extension ho hu.fits.distr)
      (.of_forall fun _ => h hu (p.isOpen_mask ho).measurableSet _)⟩⟩

theorem flip_term (D : Set (V n)) (k) (u) :
    flipConj (p.term D k u) = p.term D k (flipConj u) := by
  have e : star (p.piece D k u) = p.piece D k (flipConj u) := by
    funext x
    by_cases hx : x ∈ D <;> simp [piece, ← flip_band, synth_flipConj, hx]
  rw [term, flip_partner, flipConj_analyze, e]
  rfl

theorem flip_extension (O : Set (V n)) (u) :
    flipConj (p.extension O u) = p.extension O (flipConj u) := by
  funext i
  rw [flipConj_apply, extension_apply, conj_hsum, extension_apply]
  simp only [← flip_term, flipConj_apply]

/-! ## Moving domains -/

theorem integrable_piece (hd : MeasurableSet D) (hu : Distr u) (k) :
    Integrable (p.piece D k u) tvol :=
  (integrable_tvol (p.rapid_band k hu).smooth.continuous).indicator hd

variable {A : Type} {l : Filter A} [l.IsCountablyGenerated] [l.NeBot]
  {Ω : A → Set (V n)} {f : A → Arr (Λ n)}

theorem tendsto_term (hd : MeasurableSet D) (hΩ : ∀ᶠ a in l, MeasurableSet (Ω a))
    (hlim : ∀ᵐ x ∂tvol, ∀ᶠ a in l, x ∈ Ω a ↔ x ∈ D)
    (hf : WeakAt s f l u) (k) (i) :
    Tendsto (fun a => p.term (Ω a) k (f a) i) l (𝓝 (p.term D k u i)) := by
  let t := (n:ℝ)/2 + 1
  have hb : WeakAt t (fun a => p.band k (f a)) l (p.band k u) :=
    hf.map (p.annular_δ.maps s t k)
  obtain ⟨C, hC⟩ := hb.bounded
  have h1 := ball_one_sob (show (n:ℝ)/2 < t from lt_add_one _)
  have hc := synth_uniform h1.fits hb.tendsto hC
  have hi : ∀ᶠ a in l, Integrable (p.piece (Ω a) k (f a)) tvol := by
    obtain ⟨_, h⟩ := hf.bounded
    exact (hΩ.and h).mono fun _ ha => p.integrable_piece ha.1 ha.2.fits.distr k
  simp only [term, partner, diagOp_apply]
  refine Tendsto.const_mul _ ?_
  rw [analyze_eq (p.integrable_piece hd hf.fits.distr k)]
  refine Tendsto.congr' (hi.mono fun a ha => (analyze_eq ha i).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => embedC n t * C) ?_ ?_ (integrable_const _) ?_
  · exact hi.mono fun _ ha => (continuous_osc _).aestronglyMeasurable.mul ha.1
  · refine hC.mono fun a ha => .of_forall fun x => ?_
    rw [norm_mul, norm_osc, one_mul]
    exact (norm_indicator_le_norm_self _ _).trans (ha.synth_le h1 x)
  · classical
    refine hlim.mono fun x hx => Tendsto.const_mul _ ?_
    simp only [piece, indicator_apply]
    by_cases h : x ∈ D
    · rw [ite_eq_left h]
      exact (hc.tendsto_at x).congr' (hx.mono fun _ ha => (ite_eq_left (ha.mpr h)).symm)
    · rw [ite_eq_right h]
      exact tendsto_const_nhds.congr' (hx.mono fun _ ha => (ite_eq_right (mt ha.mp h)).symm)

theorem moving (ho : IsOpen O) (hΩ : ∀ᶠ a in l, IsOpen (Ω a))
    (hlim : ∀ᵐ x ∂tvol, ∀ᶠ a in l, x ∈ Ω a ↔ x ∈ O)
    (hf : WeakAt s f l u) :
    WeakAt s (fun a => p.extension (Ω a) (f a)) l (p.extension O u) := by
  obtain ⟨C, _, hc⟩ := p.bd_extension s
  obtain ⟨B, hb⟩ := hf.bounded
  refine ⟨tendsto_pi_nhds.mpr fun i => ?_,
    C*B, (hΩ.and hb).mono fun _ h => (hc h.1).ap h.2⟩
  have hm := hΩ.mono fun _ h => (p.isOpen_mask h).measurableSet
  obtain ⟨b, hs, hd⟩ := p.term_dominate s B i
  rw [← (p.hasSum_extension ho hf.fits.distr i).tsum_eq]
  refine Tendsto.congr' ((hΩ.and hb).mono fun _ h =>
    (p.hasSum_extension h.1 h.2.fits.distr i).tsum_eq) ?_
  exact tendsto_tsum_of_dominated_convergence hs
    (fun k => p.tendsto_term (p.isOpen_mask ho).measurableSet hm
      (hlim.mono fun _ h => h.mono fun _ hh => and_congr hh Iff.rfl) hf k i)
    ((hb.and hm).mono fun _ h => hd h.1 h.2)

end Patch

namespace Stencil

theorem bd_sextend' {n : ℕ} (st : Stencil n) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ O : Set (V n), IsOpen O →
      Bd (sob s) (sob s) (st.sextend O) C := by
  choose c hc hb using fun p : Patch n => p.bd_extension s
  obtain ⟨C, hC, hg⟩ := st.bd_glue s hc
  refine ⟨C, hC, fun O ho => ?_⟩
  rw [← mul_one C]
  exact hg (fun i => by simpa using hb (st.patch i) ho)

theorem flip_sextend' {n : ℕ} (st : Stencil n) (O : Set (V n)) (u : Arr (Λ n)) :
    flipConj (st.sextend O u) = st.sextend O (flipConj u) := by
  simp only [sextend, glue_apply, flip_blend, Patch.flip_extension]

theorem tendsto_sextend' {n : ℕ} (st : Stencil n) {A : Type} {l : Filter A} [l.IsCountablyGenerated]
    {Ω : A → Set (V n)} {O : Set (V n)} (hO : IsOpen O) (hΩ : ∀ᶠ a in l, IsOpen (Ω a))
    (hlim : ∀ᵐ x ∂tvol, ∀ᶠ a in l, x ∈ Ω a ↔ x ∈ O)
    {f : A → Arr (Λ n)} {u : Arr (Λ n)} {s r : ℝ}
    (hb : ∀ᶠ a in l, Ball (sob s) (f a) r) (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun a => st.sextend (Ω a) (f a)) l (𝓝 (st.sextend O u)) := by
  rcases l.eq_or_neBot with rfl|hl
  · exact tendsto_bot
  simp only [sextend, glue_apply]
  exact (WeakAt.blend st (fun i =>
    (st.patch i).moving hO hΩ hlim (s:=s) ⟨hf, r, hb⟩)).tendsto

end Stencil

/-! ## Locality -/

namespace Patch

variable (p : Patch n)

theorem term_univ (hu : Distr u) (k) :
    p.term univ k u = p.partner k (p.band k u) := by
  rw [term, piece, indicator_univ, analyze_synth (p.rapid_band k hu).summable]

theorem reproduce (hu : Fits (sob s) u) :
    WeakAt s (fun N => ∑ k ∈ Finset.range N, p.term univ k u) atTop u := by
  obtain ⟨_, _, h⟩ := p.ball_sum s
  refine ⟨tendsto_pi_nhds.mpr (fun i => ?_),
    _, .of_forall fun _ => h hu.self MeasurableSet.univ _⟩
  simpa only [Finset.sum_apply, p.term_univ hu.distr, partner, band, diagOp_apply,
    ← mul_assoc, ← Finset.sum_mul, one_mul] using (p.tendsto_part_δ (freq i)).mul_const (u i)

theorem reproduce_local (hd : TorOpen D) (hu : Distr u) {x : V n}
    (hx : p.cone x (1/4) ⊆ D) (k) :
    synth (p.term univ k u - p.term D k u) x = 0 := by
  rw [term, term, ← map_sub, ← map_sub]
  have h := p.here_partner (x:=x) k ((p.bmf_piece .univ hu k).sub (p.bmf_piece hd hu k))
    le_rfl (fun y hy => by simp [piece, hx hy])
  simpa using h.val

theorem gone_extension (ho : TorOpen O) (hu : Distr u)
    (h : ∀ x ∈ O, x ∈ tsupport p.χ → p.cone x (1/4) ⊆ p.mask O) :
    Gone O (p.weight (u - p.extension O u)) := by
  obtain ⟨s, hs⟩ := hu
  have hm := p.torOpen_mask ho
  refine (((p.reproduce hs).sub (p.weak_extension ho.isOpen hs)).map
    (p.weight_maps s)).gone (.of_forall fun N => ?_)
  rw [← Finset.sum_sub_distrib, map_sum]
  exact Gone.sum fun k _ => p.gone_weight
    ((p.rapid_term .univ hs.distr k).sub (p.rapid_term hm hs.distr k))
    (fun x hx ht => p.reproduce_local hm hs.distr (h x hx ht) k)

end Patch

namespace Stencil

theorem gone_sub_sextend' {n : ℕ} {st : Stencil n} {O : Set (V n)}
    (h : st.Inward O) {u : Arr (Λ n)} (hu : Distr u) :
    Gone O (u - st.sextend O u) := by
  rw [sextend, glue_apply]
  conv => rhs; lhs; rw [← st.blend_const u]
  rw [← map_sub, blend_eq]
  exact Gone.sum fun i _ => (st.patch i).gone_extension h.torOpen hu fun x hx hs =>
    ((st.patch i).cone_mono (by norm_num)).trans (h.self.cone_mask i hx hs)

theorem vanish_sub_extend' {n : ℕ} {st : Stencil n} {O : Set (V n)}
    (h : st.Inward O) {I : Type} {u : FSeq n I} (hu : VDistr u) :
    Vanish O (u - st.extend O u) :=
  fun i => gone_sub_sextend' h (hu.pr i)

theorem sextend_subdomain {st : Stencil n} (hd : D ⊆ O)
    (h : st.Samples U (O \ D)) (hu : Gone U u) :
    st.sextend O u = st.sextend D u := by
  simp only [sextend, glue_apply, blend_eq]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  let p := st.patch i
  have hp (k) : p.piece (p.mask O) k u = p.piece (p.mask D) k u := by
    funext x
    by_cases hb : x ∈ p.buffer
    · by_cases hx : x ∈ D
      · simp [Patch.piece, Patch.mask, hx, hd hx, hb]
      · by_cases ho : x ∈ O
        · have he := (p.band_vanish h.torOpen hu (x := x)
            ((p.cone_mono (by norm_num)).trans (h.sub i ⟨ho, hx⟩ hb)) k).eq_of_nhds
          simp [Patch.piece, Patch.mask, hb, ho, hx, he]
        · simp [Patch.piece, Patch.mask, ho, hx]
    · simp [Patch.piece, Patch.mask, hb]
  change p.extension O u = p.extension D u
  funext j
  simp only [Patch.extension_apply, Patch.term, hp]

theorem sextend_zero' {n : ℕ} {st : Stencil n} {O : Set (V n)}
    (h : st.Inward O) {u : Arr (Λ n)} (hu : Gone O u) :
    st.sextend O u = 0 := by
  rw [sextend_subdomain (empty_subset _) (h.self.mono sdiff_subset) hu, sextend_empty]
  rfl

theorem sextend_eq' {n : ℕ} {st : Stencil n} {O U : Set (V n)}
    (h : st.Samples U Oᶜ) {u : Arr (Λ n)} (hu : Gone U u) :
    st.sextend O u = u :=
  (sextend_subdomain (subset_univ _) (h.mono (sdiff_subset_compl _ _)) hu).symm.trans
    (sub_eq_zero.mp (gone_sub_sextend' st.inward_univ hu.distr).eq_zero).symm

end Stencil

/-! ## Intrinsic data -/

theorem ParaLocal.dyad_sum (N : ℕ) :
    ∑ k ∈ Finset.range N, (dyad k)⁻¹ = 2 * (1 - (dyad N)⁻¹) := by
  induction N with
  | zero => simp [dyad]
  | succ n ih => rw [Finset.sum_range_succ, ih, dyad_succ, mul_inv_rev]; ring

theorem ParaLocal.dyad_sum_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (dyad k)⁻¹ ≤ 2 := by
  rw [dyad_sum]; linarith [inv_pos.mpr (dyad_pos N)]

namespace Patch

variable (p : Patch n) {f : V n → ℂ}

def Sees (p : Patch n) (O : Set (V n)) : Prop :=
  ∀ x ∈ p.mask O, p.cone x (1/8) ⊆ O

theorem sees {st : Stencil n} (h : st.Inward O) (i) : (st.patch i).Sees O :=
  fun _ hx => ((st.patch i).cone_mono (by norm_num)).trans (h.self.sub i hx.1 hx.2)

theorem extension_grad (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, TorOpen O → p.Sees O →
      ∀ {r}, 0 ≤ r → ∀ {f}, BMF f →
      (∀ x ∈ O, ContDiffAt ℝ m f x ∧ ‖iteratedFDeriv ℝ m f x‖ ≤ r) →
      (∀ x ∈ O, ‖f x‖ ≤ r) →
      Ball (sob (m-1:ℝ)) (p.extension O (analyze f)) (C*r) := by
  obtain ⟨B, hB, hp⟩ := (p.annular_part (0 - ((m:ℝ)-1))).bd
  simp only [sub_zero, sob_zero] at hp
  have hc := mul_pos hB (p.bandCost_pos m)
  refine ⟨B * p.bandCost m * 2, mul_pos hc (by norm_num),
    fun {O} ho hs {r} hr {f} hf hd hv => ?_⟩
  have ht (k) : Ball (sob (m-1:ℝ)) (p.term (p.mask O) k (analyze f))
      (B * p.bandCost m * r * (dyad k)⁻¹) := by
    have hk := dyad_pos k
    have he : B * p.bandCost m * r * (dyad k)⁻¹ =
        B * dyad k ^ (m-1:ℝ) * (p.bandCost m * (r / dyad k ^ m)) := by
      rw [Real.rpow_sub hk, Real.rpow_natCast, Real.rpow_one]
      field_simp
    rw [he]
    refine (hp k).ap (ball_analyze_of_bound
      (p.bmf_piece (p.torOpen_mask ho) hf.distr k).meas.aestronglyMeasurable ?_)
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ p.mask O
    · rw [piece, indicator_of_mem hx]
      refine p.band_bound k hf ?_ (fun y hy => hv y (hs x hx hy))
      rintro y (rfl | hy)
      · exact hd _ hx.1
      · exact hd _ (hs x hx hy)
    · rw [piece, indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (p.bandCost_pos m).le (by positivity)
  refine Ball.of_tendsto (p.tendsto_extension ho.isOpen hf.distr)
    (.of_forall fun N => (Ball.sum (fun k _ => ht k)).mono ?_)
  rw [← Finset.mul_sum, mul_right_comm _ 2 r]
  exact mul_le_mul_of_nonneg_left (dyad_sum_le N) (mul_nonneg hc.le hr)

end Patch

namespace Stencil

theorem eqOn_synth_sextend {st : Stencil n} (h : st.Inward O)
    {f : V n → ℂ} (hf : BMF f) (hc : ContinuousOn f O)
    (hu : Summable (st.sextend O (analyze f))) :
    EqOn (synth (st.sextend O (analyze f))) f O := by
  let g := synth (st.sextend O (analyze f))
  have hg : Continuous g := continuous_synth hu
  have hm : BMF (f-g) := hf.sub (.of_cont (tper_synth _) hg)
  have hz : Gone O (analyze (f-g)) := by
    rw [map_sub, analyze_synth hu]
    exact gone_sub_sextend' h hf.distr
  exact fun _ hx => (sub_eq_zero.mp
    (hz.eqOn_of_analyze h.torOpen hm.per (hc.sub hg.continuousOn) hm.lp hx)).symm

theorem sextend_intrinsic' {n : ℕ} (st : Stencil n) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O → ∀ {f : V n → ℂ}, TPer (O.indicator f) →
      ContDiffOn ℝ k f O → ∀ {r : ℝ}, 0 ≤ r → (∀ x ∈ O, ‖f x‖ ≤ r) →
      (∀ x ∈ O, ‖iteratedFDeriv ℝ k f x‖ ≤ r) →
      let u := st.sextend O (analyze (O.indicator f))
      Ball (sob (k - 1 : ℝ)) u (C * r) ∧ (n+2 ≤ k → EqOn (synth u) f O) := by
  choose c hc hb using fun p : Patch n => p.extension_grad k
  obtain ⟨C, hC, hg⟩ := st.ball_blend (k-1:ℝ) hc
  refine ⟨C, hC, ?_⟩
  intro O h f hp hd r hr hv hj u
  have ho := h.torOpen.isOpen
  have hv' : ∀ x, ‖O.indicator f x‖ ≤ r :=
    fun x => by by_cases hx : x ∈ O <;> simp [hx, hv, hr]
  have hf : BMF (O.indicator f) := by
    classical
    refine ⟨hp, ?_, r, hv'⟩
    exact hd.continuousOn.measurable_piecewise (continuousOn_const (c := 0)) ho.measurableSet
  have he : EqOn (O.indicator f) f O := fun _ hx => indicator_of_mem hx f
  have hu : Ball (sob (k-1:ℝ)) u (C*r) := by
    simp only [u, sextend, glue_apply]
    refine hg (fun i => hb _ h.torOpen (Patch.sees h i) hr hf ?_ (fun x _ => hv' x))
    intro x hx
    have he := he.eventuallyEq_of_mem (ho.mem_nhds hx)
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    exact ⟨(hd.contDiffAt (ho.mem_nhds hx)).congr_of_eventuallyEq he, hj x hx⟩
  refine ⟨hu, fun hk =>
    (eqOn_synth_sextend h hf (hd.continuousOn.congr he) (hu.fits.summable_sob ?_)).trans he⟩
  have : (n:ℝ)+2 ≤ k := by exact_mod_cast hk
  linarith

end Stencil

/-! ## Logarithmic endpoint estimates -/

variable {x : V n} {m k : ℕ} {A B : ℝ}

namespace Patch

variable (p : Patch n) {f : V n → ℂ}

private theorem weight_here :
    ∃ C : ℝ, 0 < C ∧ ∀ {u}, Rapid u →
      ∀ {k x A}, Here k x u A → Here k x (p.weight u) (C * A) := by
  have hd := p.χC_smooth.of_le
    (show ((1:ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  obtain ⟨D, hD⟩ := p.χC_per.exists_jnorm hd
  have h0 (x) := (norm_le_jnorm ..).trans (hD x)
  have hd0 := (norm_nonneg _).trans (h0 0)
  refine ⟨2*D+1, by positivity, fun {u} hu {k x A} h => ?_⟩
  apply Here.mono _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h.nonneg)
  constructor
  · rw [p.synth_weight_rapid hu, Pi.mul_apply, norm_mul]
    exact mul_le_mul ((h0 x).trans (by linarith)) h.val (norm_nonneg _) (by positivity)
  · intro i
    have h1 : ‖pd i p.χC x‖ ≤ D :=
      (norm_pds_le_jnorm (l := [i]) hd.contDiffAt le_rfl).trans (hD x)
    rw [← (p.weight_rapid hu).pd, p.synth_weight_rapid hu, pd_mul
      (p.χC_smooth.differentiable (by simp) _) (hu.smooth.differentiable (by simp) _), hu.pd]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul]
    have hv := h.val.trans (le_mul_of_one_le_left h.nonneg (one_le_dyad k))
    refine (add_le_add (mul_le_mul h1 hv (norm_nonneg _) hd0)
      (mul_le_mul (h0 x) (h.grad i) (norm_nonneg _) hd0)).trans (le_of_eq ?_)
    ring

private theorem term_here (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, TorOpen O → p.Sees O →
      ∀ {f}, BMF f → ∀ {A}, 0 ≤ A →
      ∀ (x) (S : Set (V n)), O ∩ Metric.ball x p.reach ⊆ S →
      (∀ z ∈ S, ContDiffAt ℝ m f z ∧ ‖iteratedFDeriv ℝ m f z‖ ≤ A) →
      ∀ k, ((∀ z ∈ S, ‖f z‖ ≤ A) ∨ (0 < m ∧ m ≤ k)) →
      Here k x (p.weight (p.term (p.mask O) k (analyze f))) (C * (A / dyad k ^ m)) := by
  obtain ⟨D, hD, hw⟩ := p.weight_here
  refine ⟨D * p.partnerCost * p.bandCost m, mul_pos (mul_pos hD p.partnerCost_pos)
    (p.bandCost_pos _), ?_⟩
  intro O ho hs f hf A hA x S hS hd k hk
  have hm := p.torOpen_mask ho
  have hq := div_nonneg hA (pow_nonneg (dyad_pos k).le m)
  have hr := mul_nonneg (p.bandCost_pos m).le hq
  rw [mul_assoc, mul_assoc]
  refine hw (p.rapid_term hm hf.distr k)
    (p.here_partner k (p.bmf_piece hm hf.distr k) hr ?_)
  intro y hy
  by_cases hz : y ∈ p.mask O
  · rw [piece, indicator_of_mem hz]
    have hyS : y ∈ S :=
      hS ⟨hz.1, p.cone_subset_ball x (by norm_num) hy⟩
    have sub : p.cone y (1/8) ⊆ S :=
      fun z ht => hS ⟨hs y hz ht, p.cone_subset_ball x (by norm_num) (p.cone_add hy ht)⟩
    have hj : p.ConeJet m y f A :=
      fun _ ht => hd _ (insert_subset hyS sub ht)
    rcases hk with hv|⟨hm, hk⟩
    · exact p.band_bound k hf hj (fun z ht => hv z (sub ht))
    · exact (p.band_taylor hf hm hk hj).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hq)
  · rw [piece, indicator_of_notMem hz, norm_zero]; exact hr

end Patch

namespace ParaLocal

private structure Obs (x : V n) (m : ℕ) (L : Arr (Λ n) →ₗ[ℂ] ℂ) : Prop where
  tendsto {s : ℝ} {a : ℕ → Arr (Λ n)} {u : Arr (Λ n)} :
    (n:ℝ)/2 + 1 < s → WeakAt s a atTop u → Tendsto (fun k => L (a k)) atTop (𝓝 (L u))
  bound {u : Arr (Λ n)} {k : ℕ} {A : ℝ} : Here k x u A → ‖L u‖ ≤ dyad k ^ m * A

private theorem obs0 :
    Obs x 0 (LinearMap.proj x ∘ₗ synth) := by
  constructor
  · intro s a u hs h
    obtain ⟨_, hb⟩ := h.bounded
    exact (synth_uniform (fits_one_sob (by linarith)) h.tendsto hb).tendsto_at x
  · intro u k A h
    simpa using h.val

private theorem obs1 (i : Fin n) :
    Obs x 1 (LinearMap.proj x ∘ₗ synth ∘ₗ diffOp i) := by
  constructor
  · intro s a u hs h
    have ht := h.map (by simpa using (bd_diffOp_sob (s-1) i).maps :
      Maps (sob s) (sob (s-1)) (diffOp i))
    obtain ⟨_, hb⟩ := ht.bounded
    exact (synth_uniform (fits_one_sob (by linarith)) ht.tendsto hb).tendsto_at x
  · intro u k A h
    simpa using h.grad i

def logPrice (A B : ℝ) (N : ℕ) : ℝ :=
  ((N:ℝ)+1)*A + (dyad N)⁻¹*B

theorem logPrice_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ) :
    0 ≤ logPrice A B N := by
  have := dyad_pos N
  unfold logPrice
  positivity

private theorem log_sum {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ k, ‖a k‖ ≤ C * A)
    (h' : ∀ k, 2 ≤ k → ‖a k‖ ≤ C * B * (dyad k)⁻¹)
    (N M : ℕ) (hM : N+2 ≤ M) :
    ‖∑ k ∈ Finset.range M, a k‖ ≤ 2*C * logPrice A B N := by
  refine (norm_sum_le ..).trans ?_
  rw [← Finset.sum_range_add_sum_Ico _ hM, logPrice, mul_add]
  apply add_le_add
  · refine (Finset.sum_le_sum (fun k _ => h k)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith only [show 0 ≤ (N:ℝ) * C * A by positivity]
  · refine (Finset.sum_le_sum (fun k hk =>
      h' k ((Nat.le_add_left ..).trans (Finset.mem_Ico.mp hk).1))).trans ?_
    rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub _ hM, dyad_sum, dyad_sum]
    have hd : (dyad (N+2))⁻¹ ≤ (dyad N)⁻¹ :=
      inv_anti₀ (dyad_pos _) (dyad_mono (Nat.le_add_right ..))
    calc
      _ ≤ C * B * (2 * (dyad N)⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr (dyad_pos M)]) (mul_nonneg hC hB)
      _ = _ := by ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure LogData (m : ℕ) (S : Set (V n)) (f : V n → E) (A B : ℝ) : Prop where
  a : 0 ≤ A
  b : 0 ≤ B
  cd (x : V n) : x ∈ S → ContDiffAt ℝ ↑(m+1 : ℕ) f x
  val (x : V n) : x ∈ S → ‖f x‖ ≤ A
  lo (x : V n) : x ∈ S → ‖iteratedFDeriv ℝ m f x‖ ≤ A
  hi (x : V n) : x ∈ S → ‖iteratedFDeriv ℝ (m+1) f x‖ ≤ B

end ParaLocal

private theorem Patch.log_bound (p : Patch n) (hm : m ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, TorOpen O → p.Sees O →
      ∀ {f}, BMF f → ∀ {s}, (n:ℝ)/2 + 1 < s → Fits (sob s) (analyze f) →
      ∀ {x S}, O ∩ Metric.ball x p.reach ⊆ S →
      ∀ {A B}, LogData m S f A B → ∀ {L}, Obs x m L → ∀ N,
      ‖L (p.weight (p.extension O (analyze f)))‖ ≤ C * logPrice A B N := by
  obtain ⟨D, hD, lo⟩ := p.term_here m
  obtain ⟨D', _, hi⟩ := p.term_here (m+1)
  have hC : 0 < max D D' := hD.trans_le (le_max_left ..)
  refine ⟨2 * max D D', by positivity, ?_⟩
  intro O ho he f hf s hs hu x S hS A B hd L hL N
  have ht := (p.weak_extension ho.isOpen hu).map (p.weight_maps _)
  refine le_of_tendsto (hL.tendsto hs ht).norm ?_
  filter_upwards [eventually_ge_atTop (N+2)] with M hM
  rw [map_sum, map_sum]
  refine log_sum hC.le hd.a hd.b ?_ ?_ N M hM
  · intro k
    have h := lo ho he hf hd.a x S hS (fun z hz =>
      ⟨(hd.cd z hz).of_le (by exact_mod_cast Nat.le_succ _), hd.lo z hz⟩) k (.inl hd.val)
    have := dyad_pos k
    refine (hL.bound h).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_max_left ..) hd.a))
    field_simp
  · intro k hk
    have h := hi ho he hf hd.b x S hS (fun z hz =>
      ⟨hd.cd z hz, hd.hi z hz⟩) k (.inr ⟨Nat.succ_pos _, by omega⟩)
    have := dyad_pos k
    refine (hL.bound h).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hd.b) (by positivity)))
    rw [pow_succ]
    field_simp

namespace Stencil

variable (st : Stencil n)

private theorem scalar_log (hm : m ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O →
      ∀ {f}, BMF f → ∀ {s}, (n:ℝ)/2 + 1 < s → Fits (sob s) (analyze f) →
      ∀ {x S}, (∀ i, O ∩ Metric.ball x (st.patch i).reach ⊆ S) →
      ∀ {A B}, LogData m S f A B → ∀ {L}, Obs x m L → ∀ N,
      ‖L (st.sextend O (analyze f))‖ ≤ C * logPrice A B N := by
  have := st.patch_exists
  choose c hc h using fun i => (st.patch i).log_bound hm
  refine ⟨∑ i, c i, Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty, ?_⟩
  intro O ho f hf s hs hu x S hS A B hd L hL N
  rw [sextend, glue_apply, blend_eq, map_sum, Finset.sum_mul]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ =>
    h i ho.torOpen (Patch.sees ho i) hf hs hu (hS i) hd hL N)

end Stencil

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem ParaLocal.LogData.comp {f : V n → E} {S : Set (V n)}
    (h : LogData m S f A B) (P : E →L[ℝ] ℂ) (hp : ‖P‖ ≤ 1) :
    LogData m S (P ∘ f) A B where
  a := h.a
  b := h.b
  cd x hx := P.contDiff.contDiffAt.comp _ (h.cd x hx)
  val x hx := (P.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hp).trans (h.val x hx))
  lo x hx := by
    rw [P.iteratedFDeriv_comp_left (h.cd x hx) (by exact_mod_cast Nat.le_succ _)]
    exact (P.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hp).trans (h.lo x hx))
  hi x hx := by
    rw [P.iteratedFDeriv_comp_left (h.cd x hx) le_rfl]
    exact (P.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hp).trans (h.hi x hx))

namespace Stencil

variable [FiniteDimensional ℝ E] (st : Stencil n)

private theorem canon_pds (hm : m ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O →
      ∀ {f : V n → E} {s}, (n:ℝ)/2 + 1 < s →
      (torGauge (sob s)).mem f → st.extendPhys O f = f →
      ∀ {x S}, (∀ i, O ∩ Metric.ball x (st.patch i).reach ⊆ S) →
      ∀ {A B}, LogData m S f A B → ∀ N l, l.length = m →
      ‖pds l f x‖ ≤ C * logPrice A B N := by
  obtain ⟨C, hC, h⟩ := st.scalar_log hm
  refine ⟨C, hC, ?_⟩
  rintro O ho f s hs ⟨_, (hf : TorBall ..)⟩ he x S hS A B hd N l rfl
  have hs0 : (n:ℝ)/2 < s := by linarith
  have hsl : l.length + (n:ℝ)/2 < s := by
    have : (l.length:ℝ) ≤ 1 := by exact_mod_cast hm
    linarith
  obtain ⟨_, _, hb⟩ := st.bd_sextend' s
  have hc : Physical.Sends (st.sextend O) f f := by
    nth_rw 2 [← he]
    exact hf.sends_lift_sob (hb _ ho.torOpen.isOpen).maps (st.flip_sextend' O) hs0
  refine real_dual_norm fun L hL => ?_
  let P := Complex.ofRealCLM.comp L
  have hp : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun v => by
    simpa [P] using (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hr := (hf.ray L).fits
  have hf' : BMF (P ∘ f) := .of_cont (hf.per.map P) (P.continuous.comp hf.continuous)
  have ob : Obs x l.length (LinearMap.proj x ∘ₗ synth ∘ₗ diffsOp l) := by
    match l with
    | [] => rw [diffsOp_nil]; exact obs0
    | [i] => rw [diffsOp_cons, diffsOp_nil]; exact obs1 i
    | _::_::_ => simp at hm
  have hv := h ho hf' hs hr hS (hd.comp P hp) ob N
  change ‖synth (diffsOp l (st.sextend O (rayAnalyze L f))) x‖ ≤ _ at hv
  have ex : synth (rayAnalyze L f) = (fun x => P (f x)) := hf.synth_ray (fits_one_sob hs0) L
  rw [← hc.ray, ← hr.pds_synth hsl, ex,
      pds_clm_comp P (hf.contDiff hsl).contDiffAt] at hv
  simpa [P] using hv

theorem canon_log0 :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O →
      ∀ {f : V n → E} {s}, (n:ℝ)/2 + 1 < s →
      (torGauge (sob s)).mem f → st.extendPhys O f = f →
      ∀ {x S}, (∀ i, O ∩ Metric.ball x (st.patch i).reach ⊆ S) →
      (∀ y ∈ S, ContDiffAt ℝ 1 f y) →
      ∀ {A B}, 0 ≤ A → 0 ≤ B →
      (∀ y ∈ S, ‖f y‖ ≤ A) →
      (∀ y ∈ S, ‖fderiv ℝ f y‖ ≤ B) →
      ∀ N, ‖f x‖ ≤ C * logPrice A B N := by
  obtain ⟨C, hC, h⟩ := st.canon_pds (E:=E) (Nat.zero_le 1)
  refine ⟨C, hC, ?_⟩
  intro O ho f s hs hf he x S hS hd A B ha hb hv hj N
  refine h ho hs hf he hS ⟨ha, hb, by simpa, hv, ?_, ?_⟩ N [] rfl
  · simpa [norm_iteratedFDeriv_zero]
  · simpa [norm_iteratedFDeriv_one]

theorem canon_log1 :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O →
      ∀ {f : V n → E} {s}, (n:ℝ)/2 + 1 < s →
      (torGauge (sob s)).mem f → st.extendPhys O f = f →
      ∀ {x S}, (∀ i, O ∩ Metric.ball x (st.patch i).reach ⊆ S) →
      (∀ y ∈ S, ContDiffAt ℝ 2 f y) →
      ∀ {A B}, 0 ≤ A → 0 ≤ B →
      (∀ y ∈ S, ‖f y‖ ≤ A) →
      (∀ y ∈ S, ‖fderiv ℝ f y‖ ≤ A) →
      (∀ y ∈ S, ‖iteratedFDeriv ℝ 2 f y‖ ≤ B) →
      ‖f x‖ ≤ C * A ∧ ∀ N, ‖fderiv ℝ f x‖ ≤ C * logPrice A B N := by
  obtain ⟨C, hC, h0⟩ := st.canon_log0 (E:=E)
  obtain ⟨D, _, h1⟩ := st.canon_pds (E:=E) le_rfl
  refine ⟨max (C*2) (n*D), lt_of_lt_of_le (by positivity) (le_max_left ..), ?_⟩
  intro O ho f s hs hf he x S hS hd A B ha hb hv hj hk
  constructor
  · refine (h0 ho hs hf he hS (fun y hy => (hd y hy).of_le (by decide))
      ha ha hv hj 0).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) ha))
    simp [logPrice, dyad, mul_assoc, two_mul]
  · intro N
    refine (norm_fderiv_le_sum_pd f x).trans ?_
    have H := h1 ho hs hf he hS ⟨ha, hb, hd, hv, by simpa [norm_iteratedFDeriv_one], hk⟩ N
    refine (Finset.sum_le_sum (fun i _ => H [i] rfl)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (logPrice_nonneg ha hb N)

theorem tame_zero' {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (st : Stencil n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O →
      ∀ {g : V n → E}, (torGauge (sob (n+2))).mem g → st.extendPhys O g = g →
      ContDiffOn ℝ 1 g O →
      ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ x ∈ O, ‖g x‖ ≤ A) →
      (∀ x ∈ O, ‖fderiv ℝ g x‖ ≤ B) →
      ∀ x (N : ℕ), ‖g x‖ ≤ C * ((N+1)*A + (dyad N)⁻¹ * B) := by
  obtain ⟨C, hC, h⟩ := st.canon_log0 (E:=E)
  refine ⟨C, hC, ?_⟩
  intro O ho g hg he hd A B ha hb hv hj x
  exact h ho (by linarith) hg he (fun _ => inter_subset_left)
    (fun y hy => hd.contDiffAt (ho.torOpen.isOpen.mem_nhds hy)) ha hb hv hj

theorem tame_one' {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (st : Stencil n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O →
      ∀ {g : V n → E}, (torGauge (sob (n+2))).mem g → st.extendPhys O g = g →
      ContDiffOn ℝ 2 g O →
      ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ x ∈ O, ‖g x‖ ≤ A) →
      (∀ x ∈ O, ‖fderiv ℝ g x‖ ≤ A) →
      (∀ x ∈ O, ‖iteratedFDeriv ℝ 2 g x‖ ≤ B) →
      ∀ x, ‖g x‖ ≤ C * A ∧
        ∀ N : ℕ, ‖fderiv ℝ g x‖ ≤ C * ((N+1)*A + (dyad N)⁻¹ * B) := by
  obtain ⟨C, hC, h⟩ := st.canon_log1 (E:=E)
  refine ⟨C, hC, ?_⟩
  intro O ho g hg he hd A B ha hb hv hj hk x
  exact h ho (by linarith) hg he (fun _ => inter_subset_left)
    (fun y hy => hd.contDiffAt (ho.torOpen.isOpen.mem_nhds hy)) ha hb hv hj hk

end Stencil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
