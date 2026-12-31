module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall

/-!
# Physical smoothers and extension

Consequences of the scalar Fourier results in `ParaAPI`. Work on the real
side with values in any finite-dimensional normed space. This file proves
the corresponding part of `ParaPhysAPI` (some bounds are stronger here).

When estimating extension of regular functions at low or negative order,
we retain a qualitative high membership hypothesis; this ensures literal
transport between synthesis and analysis. Also an order-zero estimate using
only L² on the source domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff FastInstances FastInstances.Normed

variable {n : ℕ} {s t : ℝ} {O U : Set (V n)}

/-- Preliminary: L² data vanishing on a set vanishes distributionally there. -/
theorem Gone.of_memLp {f : V n → ℂ} (hf : MemLp f 2 tvol) (hz : EqOn f 0 O) :
    Gone O (analyze f) where
  distr := ⟨0, by rw [sob_zero]; exact fits_analyze hf⟩
  test {v} hv hs := by
    rw [← analyze_synth hv.summable, pair_analyze (memLp_tvol (continuous_synth hv.summable) _) hf]
    convert integral_zero (V n) ℂ using 2
    ext x
    by_cases hx : x ∈ tsupport (synth v)
    · simp [hz (hs hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]

variable [ParaAPI]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : V n → E}

open Physical
namespace Stencil

variable (st : Stencil n)

/-! ## Extension -/

theorem sends_extendPhys (hO : IsOpen O) (hs : (n:ℝ)/2 < s)
    (hf : (torGauge (sob s)).mem f) :
    Sends (st.sextend O) f (st.extendPhys O f) :=
  let ⟨_, _, h⟩ := st.bd_sextend s
  let ⟨_, (hf : TorBall _ _ _)⟩ := hf
  hf.sends_lift_sob (h _ hO).maps (st.flip_sextend O) hs

/-- Estimate at any level (including negative ones). -/
theorem bd_extendPhys_low (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, IsOpen O →
      ∀ {s : ℝ}, (n:ℝ)/2 < s → ∀ {f : V n → E}, (torGauge (sob s)).mem f →
      ∀ {A}, TorBall (sob t) f A → TorBall (sob t) (st.extendPhys O f) (C*A) :=
  let ⟨C, hC, h⟩ := st.bd_sextend t
  ⟨C, hC, fun hO _ hs _ hf _ ht => (st.sends_extendPhys hO hs hf).torBall ht (h _ hO)⟩

namespace Samples

variable {st} {O : Set (V n)}

theorem sextend_analyze_congr (h : st.Inward O) {f g : V n → ℂ}
    (hf : MemLp f 2 tvol) (hg : MemLp g 2 tvol) (he : EqOn f g O) :
    st.sextend O (analyze f) = st.sextend O (analyze g) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact h.sextend_zero (.of_memLp (hf.sub hg) (fun x hx => sub_eq_zero.mpr (he hx)))

end Samples

/-- L² control on just the domain suffices to bound extension at order zero. -/
theorem bd_extendPhys_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O →
      ∀ {s : ℝ}, (n:ℝ)/2 < s → ∀ {f : V n → E}, (torGauge (sob s)).mem f →
      ∀ {A : ℝ}, 0 ≤ A → (∫ x in O, ‖f x‖^2 ∂tvol) ≤ A^2 →
      TorBall (sob 0) (st.extendPhys O f) (C*A) := by
  obtain ⟨C, hC, h⟩ := st.bd_sextend 0
  refine ⟨C, hC, ?_⟩
  intro O hO s hs f hf A hA hl
  have hM := hO.torOpen.isOpen.measurableSet
  have he := st.sends_extendPhys hO.torOpen.isOpen hs hf
  obtain ⟨_, hf : TorBall _ _ _⟩ := hf
  refine .of_test he.per he.continuous fun L hL => ?_
  let g : V n → ℂ := fun x => (L (f x) : ℝ)
  have hg : MemLp g 2 tvol := memLp_tvol (Complex.continuous_ofReal.comp
    (L.continuous.comp hf.continuous)) _
  rw [he.ray, rayAnalyze_def,
    hO.sextend_analyze_congr hg (hg.indicator hM) (fun x hx => (indicator_of_mem hx g).symm)]
  apply (h _ hO.torOpen.isOpen).ap
  rw [sob_zero, ball_analyze_iff (hg.indicator hM)]
  rw [← integral_indicator hM] at hl
  refine ⟨hA, le_trans ?_ hl⟩
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_tvol (hf.continuous.norm.pow 2)).indicator hM)
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ O
  · simp only [indicator_of_mem hx, Pi.pow_apply]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [show ‖g x‖ = ‖L (f x)‖ from Complex.norm_real _]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  · simp [hx]

lemma bd_extendPhys' (hs : (n:ℝ)/2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, IsOpen O → ∀ {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob s) (st.extendPhys O f) (C * A) :=
  let ⟨C, hC, h⟩ := st.bd_extendPhys_low (E := E) s
  ⟨C, hC, fun hO _ _ hf => h hO hs ⟨_, hf⟩ hf⟩

namespace Samples

variable {st}

omit [ParaAPI] [FiniteDimensional ℝ E] in
lemma gone_ray (hz : EqOn f 0 O) (hc : Continuous f) (L : E →L[ℝ] ℝ) :
    Gone O (rayAnalyze L f) :=
  .of_memLp (memLp_tvol (Complex.continuous_ofReal.comp (L.continuous.comp hc)) _) (by
    intro x hx
    simp [hz hx])

lemma extendPhys_zero' (h : st.Inward O) (hc : Continuous f) (hz : EqOn f 0 O) :
    st.extendPhys O f = 0 := by
  ext1 x
  refine real_dual_ext fun L => ?_
  rw [extendPhys, lift_real, h.sextend_zero (gone_ray hz hc L)]
  simp

lemma extendPhys_indicator' (h : st.Inward O) (hc : Continuous f) :
    st.extendPhys O (O.indicator f) = st.extendPhys O f := by
  ext1 x
  refine real_dual_ext fun L => ?_
  rw [extendPhys, lift_real, lift_real, rayAnalyze_def, rayAnalyze_def]
  let g : V n → ℂ := fun x => (L (f x) : ℝ)
  have hg : MemLp g 2 tvol := memLp_tvol (Complex.continuous_ofReal.comp (L.continuous.comp hc)) _
  have he : (fun x => (L (O.indicator f x) : ℂ)) = O.indicator g := by
    ext1 y; by_cases hy : y ∈ O <;> simp [hy, g]
  rw [he, h.sextend_analyze_congr (hg.indicator h.torOpen.isOpen.measurableSet) hg
        (fun x hx => indicator_of_mem hx g)]

omit [FiniteDimensional ℝ E] in
lemma zero_of_gone_ray (hO : TorOpen O) (hp : TPer f) (hc : Continuous f)
    (hz : ∀ L, Gone O (rayAnalyze L f)) : EqOn f 0 O := by
  intro x hx
  refine real_dual_ext fun L => ?_
  let g : V n → ℂ := fun x => (L (f x) : ℝ)
  have gp : TPer g := by intro x k; simp [g, hp x k]
  have gc : Continuous g := Complex.continuous_ofReal.comp (L.continuous.comp hc)
  have := (gone_analyze_iff hO gp gc).mp (hz L) hx
  simpa [g] using this

lemma eqOn_extendPhys' (h : st.Inward O) (hs : (n:ℝ)/2 < s)
    (hf : (torGauge (sob s)).mem f) :
    EqOn (st.extendPhys O f) f O := by
  have he := st.sends_extendPhys h.torOpen.isOpen hs hf
  obtain ⟨_, hf : TorBall _ _ _⟩ := hf
  have hd := (sends_id hf.per hf.continuous).sub he
  have hz := zero_of_gone_ray h.torOpen hd.per hd.continuous fun L => by
    rw [hd.ray]
    exact h.gone_sub_sextend ⟨s, (hf.ray L).fits⟩
  exact fun x hx => (sub_eq_zero.mp (hz hx)).symm

lemma extendPhys_eq' (h : st.Samples U Oᶜ) (hs : (n:ℝ)/2 < s)
    (hf : (torGauge (sob s)).mem f) (hz : EqOn f 0 U) :
    st.extendPhys O f = f := by
  obtain ⟨_, hf : TorBall _ _ _⟩ := hf
  ext1 x
  refine real_dual_ext fun L => ?_
  rw [extendPhys, lift_real, h.sextend_eq (gone_ray hz hf.continuous L),
    hf.synth_ray (fits_one_sob hs)]
  rfl

end Samples

lemma extendPhys_intrinsic' {k : ℕ} (hk : n + 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O → ∀ {f : V n → E}, TPer (O.indicator f) →
      ContDiffOn ℝ k f O → ∀ {A : ℝ}, 0 ≤ A → (∀ x ∈ O, ‖f x‖ ≤ A) →
      (∀ x ∈ O, ‖iteratedFDeriv ℝ k f x‖ ≤ A) →
      let g := st.extendPhys O (O.indicator f)
      TorBall (sob (k - 1 : ℝ)) g (C * A) ∧ EqOn g f O := by
  obtain ⟨C, hC, h⟩ := st.sextend_intrinsic k
  refine ⟨C, hC, ?_⟩
  intro O hO f hp hc A hA hf hd g
  have hg (L : E →L[ℝ] ℝ) :
      let a := st.sextend O (rayAnalyze L (O.indicator f))
      Ball (sob (k-1:ℝ)) a (C * (‖L‖ * A)) ∧ EqOn (synth a) (fun x => (L (f x) : ℂ)) O := by
    let M := Complex.ofRealCLM.comp L
    have hM : ‖M‖ ≤ ‖L‖ := M.opNorm_le_bound (norm_nonneg _) fun x => by
      simpa [M] using L.le_opNorm x
    have he : O.indicator (M ∘ f) = M ∘ O.indicator f := by
      ext1 x; by_cases hx : x ∈ O <;> simp [hx]
    have hp' : TPer (O.indicator (M ∘ f)) := by
      rw [he]; intro x j; simp [hp x j]
    have hd' (x) (hx : x ∈ O) : ‖iteratedFDeriv ℝ k (M ∘ f) x‖ ≤ ‖L‖ * A := by
      rw [M.iteratedFDeriv_comp_left ((hc x hx).contDiffAt (hO.torOpen.isOpen.mem_nhds hx)) le_rfl]
      exact (M.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul hM (hd x hx)
        (norm_nonneg _) (norm_nonneg _))
    have hh := h hO hp' (M.contDiff.comp_contDiffOn hc) (mul_nonneg (norm_nonneg _) hA)
      (fun x hx => (M.le_opNorm _).trans (mul_le_mul hM (hf x hx)
        (norm_nonneg _) (norm_nonneg _))) hd'
    rw [he] at hh
    exact ⟨hh.1, hh.2 (by omega)⟩
  have hk' : (n:ℝ)/2 < k-1 := by
    have : (n:ℝ) + 3 ≤ k := by exact_mod_cast hk
    linarith
  have hs : Sends (st.sextend O) (O.indicator f) g :=
    sends_lift (st.flip_sextend O) (fun L => (hg L).1.fits.summable (fits_one_sob hk'))
  constructor
  · refine .of_test hs.per hs.continuous fun L hL => ?_
    rw [hs.ray]
    exact (hg L).1.mono (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hA hL) hC.le)
  · intro x hx
    refine real_dual_ext fun L => ?_
    unfold g
    rw [extendPhys, lift_real, (hg L).2 hx]
    rfl

end Stencil

/-! ## Finite-ray convergence helpers -/

section
variable {ι : Type*} {l : Filter ι}
omit [ParaAPI]

lemma tendsto_of_ray {x : ι → E} {a : E}
    (h : ∀ L : E →L[ℝ] ℝ, Tendsto (fun i => L (x i)) l (𝓝 (L a))) :
    Tendsto x l (𝓝 a) := by
  let b := Module.finBasis ℝ E
  rw [← b.sum_repr a, ← show (fun i => ∑ j, b.repr (x i) j • b j) = x from
    funext fun i => b.sum_repr _]
  exact tendsto_finsetSum _ fun j _ => (h (LinearMap.toContinuousLinearMap (b.coord j))).smul
    tendsto_const_nhds

lemma tor_small_of_ray {w : Wt (Λ n)} {u : ι → V n → E}
    (hu : ∀ᶠ i in l, TPer (u i) ∧ Continuous (u i))
    (h : ∀ (L : E →L[ℝ] ℝ) (δ : ℝ), 0 < δ → ∀ᶠ i in l, Ball w (rayAnalyze L (u i)) δ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, TorBall w (u i) ε := by
  let b := Module.finBasis ℝ E
  let δ := ε / (∑ j, ‖b j‖ + 1)
  let L (j) := LinearMap.toContinuousLinearMap (b.coord j)
  have hδ : 0 < δ := by unfold δ; positivity
  have hall : ∀ᶠ i in l, ∀ j, Ball w (rayAnalyze (L j) (u i)) δ :=
    eventually_all.mpr fun j => h _ _ hδ
  filter_upwards [hu, hall] with i hi hb
  have hcoord (j) : TorBall w (fun x => L j (u i x)) δ :=
    torBall_real_iff.mpr ⟨fun x k => congrArg (L j) (hi.1 x k),
      (L j).continuous.comp hi.2, hb j⟩
  refine (TorBall.of_basis b (a := fun _ => δ) hcoord).mono ?_
  rw [← Finset.sum_mul, mul_comm]
  unfold δ
  rw [div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le

end

namespace Stencil

variable (st : Stencil n)

lemma tendsto_extendPhys' {A : Type} {l : Filter A} [l.IsCountablyGenerated]
    {Ω : A → Set (V n)} (hO : IsOpen O) (hΩ : ∀ᶠ a in l, IsOpen (Ω a))
    (hlim : ∀ᵐ x ∂tvol, ∀ᶠ a in l, x ∈ Ω a ↔ x ∈ O)
    (hs : (n:ℝ)/2 < s) {f : A → V n → E} {u : V n → E} {r}
    (hb : ∀ᶠ a in l, TorBall (sob s) (f a) r) (hf : Tendsto f l (𝓝 u)) :
    Tendsto (fun a => st.extendPhys (Ω a) (f a)) l (𝓝 (st.extendPhys O u)) := by
  rcases eq_or_ne l ⊥ with rfl|h
  · exact tendsto_bot
  have := neBot_iff.mpr h
  have hw := fits_one_sob hs
  have hu := TorBall.of_tendsto hw hf hb
  refine tendsto_pi_nhds.mpr fun x => tendsto_of_ray fun L => ?_
  simp only [extendPhys, lift_real]
  have ht := (wtendsto_ray_uniform hu.continuous (hb.mono fun _ h => h.continuous)
    (torBall_uniform hw hf hb) L).tendsto
  have hbt := hb.mono fun _ h => h.ray L
  have hte := st.tendsto_sextend hO hΩ hlim hbt ht
  obtain ⟨C, _, hc⟩ := st.bd_sextend s
  have hbe := (hΩ.and hbt).mono fun _ h => (hc _ h.1).ap h.2
  exact (Complex.continuous_re.tendsto _).comp ((synth_uniform hw hte hbe).tendsto_at x)

/-- Sup version of the order-zero estimate on canonical representatives. -/
lemma tor_canon_local' (hs : (n:ℝ)/2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {O}, st.Inward O →
      ∀ {g : V n → E}, (torGauge (sob s)).mem g → st.extendPhys O g = g →
      ∀ {A : ℝ}, 0 ≤ A → (∀ x ∈ O, ‖g x‖ ≤ A) → TorBall (sob 0) g (C * A) := by
  obtain ⟨C, hC, h⟩ := st.bd_extendPhys_L2 (E := E)
  refine ⟨C, hC, ?_⟩
  intro O hO g hg he A hA hnorm
  rw [← he]
  apply h hO hs hg hA
  rw [← integral_indicator hO.torOpen.isOpen.measurableSet]
  have hn (x) : 0 ≤ O.indicator (fun x => ‖g x‖^2) x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  refine (integral_mono_of_nonneg (.of_forall hn) (integrable_const (A^2)) ?_).trans (by simp)
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ O
  · simpa only [indicator_of_mem hx] using pow_le_pow_left₀ (norm_nonneg _) (hnorm x hx) 2
  · simpa only [indicator_of_notMem hx] using sq_nonneg A

/-! ## Smoothing -/

theorem sends_smoothPhys (k) (hc : Continuous f) :
    Sends (st.ssmooth k) f (st.smoothPhys k f) := by
  apply sends_lift (st.flip_ssmooth k)
  intro L
  have hd : Distr (rayAnalyze L f) := by
    refine ⟨0, ?_⟩
    rw [sob_zero]
    exact fits_analyze (memLp_tvol (Complex.continuous_ofReal.comp (L.continuous.comp hc)) _)
  exact (st.rapid_ssmooth k hd).summable

lemma bd_smoothPhys' (hle : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob t) (st.smoothPhys k f) (C * dyad k ^ (t - s) * A) :=
  let ⟨C, hC, h⟩ := st.bd_ssmooth hle
  ⟨C, hC, fun k _ _ hf => (st.sends_smoothPhys k hf.continuous).torBall hf (h k)⟩

lemma bd_sub_smoothPhys' (hle : t ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ k {f : V n → E} {A}, TorBall (sob s) f A →
      TorBall (sob t) (f - st.smoothPhys k f) (C * dyad k ^ (t - s) * A) :=
  let ⟨C, hC, h⟩ := st.bd_sub_ssmooth hle
  ⟨C, hC, fun k _ _ hf => ((sends_id hf.per hf.continuous).sub
    (st.sends_smoothPhys k hf.continuous)).torBall hf (h k)⟩

lemma tendsto_smoothPhys' (hf : (torGauge (sob s)).mem f) :
    (torGauge (sob s)).Tendsto (fun k => st.smoothPhys k f) atTop f := by
  obtain ⟨_, hf : TorBall _ _ _⟩ := hf
  have hd (k) := (st.sends_smoothPhys k hf.continuous).sub (sends_id hf.per hf.continuous)
  intro ε hε
  refine tor_small_of_ray (.of_forall fun k => ⟨(hd k).per, (hd k).continuous⟩)
    (fun L δ hδ => ?_) hε
  filter_upwards [st.tendsto_ssmooth (hf.ray L).fits hδ] with k hk
  rw [(hd k).ray]
  exact hk

variable {st} in
lemma Samples.support_smoothPhys' (h : st.Samples O U) (k)
    (hc : Continuous f) (hz : EqOn f 0 O) :
    tsupport (st.smoothPhys k f) ⊆ Uᶜ := by
  intro x hx hxu
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
  let b := Module.finBasis ℝ E
  suffices ht : ∀ᶠ y in 𝓝 x, ∀ j, b.repr (st.smoothPhys k f y) j = b.repr 0 j from
    ht.mono fun _ hy => b.ext_elem hy
  rw [eventually_all]
  intro j
  let L := LinearMap.toContinuousLinearMap (b.coord j)
  have hs := h.support_ssmooth k (gone_ray hz hc L)
  have hn : x ∉ tsupport _ := fun hx => hs hx hxu
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
  change L (st.smoothPhys k f y) = L 0
  rw [smoothPhys, lift_real, hy, map_zero]
  rfl

end Stencil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
