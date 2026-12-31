module

public import OAI.Analysis.Langlands.Age.Walk.Rademacher
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Limits of spectral annihilators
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

section

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [Nonempty X]

open TopologicalSpace

private theorem extract {f : ℕ → X → ℝ} {B : ℝ} (bd : ∀ n x, |f n x| ≤ B)
    (ec : ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x, ∀ n, dist (f n z) (f n x) ≤ ε) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ g, Continuous g ∧
      ∀ x, Tendsto (fun n => f (p n) x) atTop (𝓝 (g x)) := by
  obtain ⟨a,-,p,hp,h⟩ := (isCompact_univ_pi (fun _ : ℕ =>
    isCompact_Icc (a := -B) (b := B))).tendsto_subseq
      (x := fun n i => f n (denseSeq X i)) (fun n i _ => abs_le.mp (bd _ _))
  have c (x) : CauchySeq (fun n => f (p n) x) := by
    refine Metric.cauchySeq_iff.mpr fun ε ep => ?_
    obtain ⟨i,hi⟩ := (denseRange_denseSeq X).mem_nhds (ec x (ε/3) (by positivity))
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp
      (tendsto_pi_nhds.mp h i).cauchySeq (ε/3) (by positivity)
    refine ⟨N,fun m hm n hn => lt_of_le_of_lt (dist_triangle4 _ (f (p m) (denseSeq X i))
      (f (p n) (denseSeq X i)) _) ?_⟩
    exact (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt
      ((dist_comm ..).trans_le (hi _)) (hN m hm n hn)) (hi _)).trans_eq (by ring)
  choose g hg using fun x => cauchySeq_tendsto_of_complete (c x)
  refine ⟨p,hp,g,continuous_iff_continuousAt.mpr (fun x => Metric.tendsto_nhds.mpr
    (fun ε ep => ?_)), hg⟩
  filter_upwards [ec x _ (half_pos ep)] with z hz
  exact (le_of_tendsto' ((hg z).dist (hg x)) (fun _ => hz _)).trans_lt (half_lt_self ep)

end


theorem Steady.extract {f : ℕ → Age G} (h : Steady f)
    (ec : ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 x, ∀ n, dist ((f n).sig z) ((f n).sig x) ≤ ε) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ g : Age G, Continuous g ∧
      (∀ z, Tendsto (fun n => f (p n) z) atTop (𝓝 (g z))) ∧
      ∀ {P B}, (∀ n, Modulus (f n).sig P B) → Modulus g.sig P B := by
  obtain ⟨L,-,pk⟩ := h.peak
  obtain ⟨C,hc,b⟩ := h.envelope
  obtain ⟨p,hp,g,c,t⟩ := Age.extract pk ec
  have hm {P B} (m : ∀ n, Modulus (f n).sig P B) : Modulus g P B := by
    intro u a s hu
    have hp := shift_preserving P u a s
    let w (z : TimeGroup G) := C * Real.exp (-|z.1.toAdd|)
    have iw : Integrable w (kappa G) := by
      simpa [w] using (integrable_exp (G := G) zero_lt_one).const_mul C
    refine le_of_tendsto' (x := atTop) ?_ (fun n => m (p n) u a s hu)
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (int_delta (f (p n)).regular.integrable ..).aestronglyMeasurable)
      ((hp.integrable_comp_of_integrable iw).add iw) (fun n => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ((t _).sub (t _)).norm)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le ..).trans (add_le_add (b ..) (b ..))
  have r : Regular g := by
    refine ⟨c.measurable,ae_of_all _ fun _ => c.continuousAt,
      ⟨C,hc,fun z => le_of_tendsto' (t z).abs fun _ => b ..⟩,fun P => ?_⟩
    obtain ⟨B,hb⟩ := h.modulus P
    exact ⟨max B 0,le_max_right ..,(hm hb).mono (le_max_left ..)⟩
  refine ⟨p,hp,ofSig g r,(continuous_sig_iff _).mp (by simpa),fun z => ?_,?_⟩
  · simp_rw [apply_eq _ z, sig_ofSig]
    exact (t z).const_mul _
  · rw [sig_ofSig]; exact @hm


namespace Walk

variable {f : Age G}

private theorem trans_ec (cf : Continuous f) (z : TimeGroup G) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∀ x, |transSig f y x - transSig f z x| ≤ Real.exp |x| * ε := by
  obtain ⟨B,-,b⟩ := f.regular.bounded
  let K := (2*B) / ε
  have cs := (continuous_sig_iff f).mpr cf
  have op : IsOpen {p : TimeGroup G × ℝ | |transSig f p.1 p.2 - transSig f z p.2| < ε} := by
    unfold transSig
    exact isOpen_lt (by fun_prop) continuous_const
  obtain ⟨u,v,ou,-,iu,iv,h⟩ := generalized_tube_lemma (isCompact_singleton (x := z))
    (isCompact_Icc (a := -K) (b := K)) op (by rintro ⟨_,x⟩ ⟨rfl : _ = z,_⟩; simpa)
  filter_upwards [ou.mem_nhds (iu rfl)] with y hy x
  rcases le_total |x| K with hx|hx
  · exact (le_of_lt (h (a := (y,x)) ⟨hy,iv (abs_le.mp hx)⟩)).trans
      (le_mul_of_one_le_left ep.le (Real.one_le_exp (abs_nonneg _)))
  · apply le_trans (abs_sub ..)
    apply le_trans (add_le_add (b _) (b _))
    rw [← two_mul,← div_le_iff₀ ep]
    exact hx.trans (by linarith [Real.add_one_le_exp |x|])


/-- A limit of walks with bounded cost. -/
@[expose] def Limit (f g : Age G) (d : ℝ) : Prop :=
  ∃ W : ℕ → Walk, (∀ n, (W n).Cost d) ∧ ∀ z, Tendsto (fun n => (W n).act f z) atTop (𝓝 (g z))

theorem steady_act (f : Age G) {W : ℕ → Walk} {d} (h : ∀ n, (W n).Cost d) :
    Steady (fun n => (W n).act f) where
  bounded :=
    let ⟨_,hc,b⟩ := f.abs_le_barrier
    ⟨_,fun n => bound_act _ hc b (h n)⟩
  modulus P :=
    let ⟨_,_,m⟩ := f.regular.modulus P
    ⟨_,fun _ => modulus_act _ m⟩

theorem extract_act (cf : Continuous f) {W : ℕ → Walk} {d} (h : ∀ n, (W n).Cost d) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ g : Age G, Continuous g ∧
      (∀ z, Tendsto (fun n => (W (p n)).act f z) atTop (𝓝 (g z))) ∧
      ∀ {P B}, Modulus f.sig P B → Modulus g.sig P B := by
  obtain ⟨p,hp,g,c,t,m⟩ := (steady_act f h).extract (by
    intro z ε ep
    let δ := ε / (2 * Real.exp d)
    have dp : 0 < δ := by unfold δ; positivity
    filter_upwards [trans_ec cf z dp] with y hy n
    rw [Real.dist_eq,sig_act,sig_act,← Finset.sum_sub_distrib]
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (h n).abs_one dp.le).trans
      (by rw [show _ * δ = ε from mul_div_cancel₀ _ (by positivity)]))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ((W n).nonneg i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hy _) ((W n).nonneg i))
  exact ⟨p,hp,g,c,t,fun hm => m (fun _ => modulus_act _ hm)⟩


variable {g : Age G} {d : ℝ}

theorem sample_act_tendsto {W : ℕ → Walk} (h : ∀ n, (W n).Cost d)
    (l : ∀ z, Tendsto (fun n => (W n).act f z) atTop (𝓝 (g z))) (ρ t) :
    Tendsto (fun n => ((W n).act f).sample ρ t) atTop (𝓝 (g.sample ρ t)) :=
  fades_sample ρ t ⟨(steady_act f h).sub (steady_const g), ae_of_all _ fun z =>
    tendsto_sub_nhds_zero_iff.mpr (l z)⟩

theorem Limit.of_zero (h : Limit f g d) (ρ t) (hz : f.sample ρ t = 0) :
    g.sample ρ t = 0 := by
  obtain ⟨W,c,l⟩ := h
  exact tendsto_nhds_unique (sample_act_tendsto c l ρ t) (by simp [sample_act,hz])

theorem Limit.close (h : Limit f g d) {ε : ℝ}
    (b : ∀ W : Walk, W.Cost d → |W.act f - f| ≤ ε • barrier G) :
    |g - f| ≤ ε • barrier G := by
  obtain ⟨W,c,l⟩ := h
  exact fun z => le_of_tendsto' ((l z).sub_const (f z)).abs fun n => b (W n) (c n) z

theorem Limit.barrier (h : Limit (barrier G) g d) :
    Age.barrier G ≤ (2 * Real.exp d) • g := by
  obtain ⟨W,c,l⟩ := h
  exact fun z => ge_of_tendsto' ((l z).const_mul (2 * Real.exp d)) fun n => barrier_le _ (c n) z

theorem Limit.scalar (h : Limit f g d) (hf : f.Scalar) : g.Scalar := by
  obtain ⟨W,_,l⟩ := h
  intro z
  refine tendsto_nhds_unique (l z) ((l (z.1,1)).congr (fun n => ?_))
  simp only [act,slide,sum_apply,smul_apply,left_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf,hf ((ofAdd _,_)⁻¹*z)]
  rfl

variable {ι : Type*} {u : ι → ℝ}

theorem zeros_seq (nu : ∀ i, u i ≠ 0) (hu : Summable (fun i => fee (u i)))
    (b : (∑' i, fee (u i)) ≤ d) :
    ∃ W : ℕ → Walk, (∀ n, (W n).Cost d) ∧ ∀ i, ∀ᶠ n in atTop, (W n).symbol (u i) = 0 := by
  have : Countable ι := by
    refine countable_univ_iff.mp (hu.countable_support.mono fun i _ => ?_)
    change fee (u i) ≠ 0
    unfold fee
    have := nu i
    positivity
  obtain ⟨s,t⟩ := (atTop (α := Finset ι)).exists_seq_tendsto
  choose W c z using fun n => zeros (s n) u (fun i _ => nu i)
  refine ⟨W,fun n => (c n).mono ((hu.sum_le_tsum _ (fun _ _ => fee_nonneg _)).trans b),
    fun i => ?_⟩
  filter_upwards [t.eventually (eventually_ge_atTop ({i} : Finset ι))] with n hn
  exact z n i (hn (Finset.mem_singleton_self _))


theorem exists_limit_zeros (cf : Continuous f) (nu : ∀ i, u i ≠ 0)
    (hu : Summable (fun i => fee (u i))) (b : (∑' i, fee (u i)) ≤ d) :
    ∃ g : Age G, Limit f g d ∧ Continuous g ∧
      (∀ ρ i, g.sample ρ (u i) = 0) ∧
      ∀ {P B}, Modulus f.sig P B → Modulus g.sig P B := by
  obtain ⟨W,c,z⟩ := zeros_seq nu hu b
  obtain ⟨p,hp,g,cg,t,m⟩ := extract_act cf c
  have c' (n) := c (p n)
  refine ⟨g,⟨W ∘ p,c',t⟩,cg,fun ρ i => ?_,m⟩
  refine tendsto_nhds_unique (sample_act_tendsto c' t ρ (u i)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hp.tendsto_atTop.eventually (z i)] with n hn
  rw [sample_act,hn,zero_smul]

end Walk
end OAI.Analysis.Langlands.Age
