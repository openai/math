module

public import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Convergence of integrable laws

Topology of pointwise convergence of call curves, plus mass and mean.
Also study positive and negative *escape of first moment* in weak limits.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.BSD.Law

variable {ι : Type*} {l : Filter ι} {f g : ι → Law} {m n : Law}
variable {r d r' d' : ℝ}

/-- Defects at ±∞. The law argument is the weak limit.
This presentation, using only cash prices, is amenable to convolution. -/
structure Escape (l : Filter ι) (f : ι → Law) (m : Law) (r d : ℝ) : Prop where
  mass : Tendsto (fun i => (f i).mass) l (𝓝 m.mass)
  call (s : ℝ) : Tendsto (fun i => (f i).call s) l (𝓝 (m.call s + r))
  put (s : ℝ) : Tendsto (fun i => (f i).put s) l (𝓝 (m.put s + d))

lemma Escape.mean (h : Escape l f m r d) :
    Tendsto (fun i => (f i).mean) l (𝓝 (m.mean + r - d)) := by
  have h0 (m : Law) : m.mean = m.call 0 - m.put 0 := by cash [m.call_sub_put 0]
  rw [show m.mean + r - d = m.call 0 + r - (m.put 0 + d) by cash [h0 m]]
  exact ((h.call 0).sub (h.put 0)).congr fun i => (h0 _).symm

lemma Escape.absMean (h : Escape l f m r d) :
    Tendsto (fun i => (f i).absMean) l (𝓝 (m.absMean + r + d)) := by
  rw [show m.absMean + r + d = m.call 0 + r + (m.put 0 + d) by rw [absMean_eq]; ring]
  exact ((h.call 0).add (h.put 0)).congr fun i => (absMean_eq _).symm

lemma escape_of_call (hm : Tendsto (fun i => (f i).mass) l (𝓝 m.mass))
    (he : Tendsto (fun i => (f i).mean) l (𝓝 (m.mean + r - d)))
    (hc : ∀ s, Tendsto (fun i => (f i).call s) l (𝓝 (m.call s + r))) : Escape l f m r d := by
  refine ⟨hm, hc, fun s => ?_⟩
  rw [show m.put s + d = m.call s + r - (m.mean + r - d) + s * m.mass by rw [put_eq]; ring]
  exact (((hc s).sub he).add (hm.const_mul s)).congr fun i => (put_eq ..).symm

lemma isEmbedding : Topology.IsEmbedding (fun m : Law => (m.mass, m.mean, m.call)) :=
  ⟨⟨rfl⟩, fun _ _ h => ext_call (congrFun (congrArg (·.2.2) h))⟩

instance : T2Space Law := isEmbedding.t2Space

lemma tendsto_iff :
    Tendsto f l (𝓝 m) ↔
      Tendsto (fun i => (f i).mass) l (𝓝 m.mass) ∧
      Tendsto (fun i => (f i).mean) l (𝓝 m.mean) ∧
      ∀ s, Tendsto (fun i => (f i).call s) l (𝓝 (m.call s)) := by
  rw [isEmbedding.isInducing.tendsto_nhds_iff]
  exact ⟨fun h => ⟨h.fst_nhds, h.snd_nhds.fst_nhds, tendsto_pi_nhds.mp h.snd_nhds.snd_nhds⟩,
    fun h => h.1.prodMk_nhds (h.2.1.prodMk_nhds (tendsto_pi_nhds.mpr h.2.2))⟩

lemma escape_zero_iff : Escape l f m 0 0 ↔ Tendsto f l (𝓝 m) := by
  rw [tendsto_iff]
  exact ⟨fun h => ⟨h.mass, by simpa using h.mean, fun s => by simpa using h.call s⟩,
    fun h => escape_of_call h.1 (by simpa using h.2.1) (fun s => by simpa using h.2.2 s)⟩

lemma _root_.Filter.Tendsto.law_escape (h : Tendsto f l (𝓝 m)) : Escape l f m 0 0 :=
  escape_zero_iff.mpr h

lemma Escape.call' (h : Escape l f m r d) {s : ι → ℝ} {t : ℝ} (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => (f i).call (s i)) l (𝓝 (m.call t + r)) := by
  have h0 : Tendsto (fun i => |(f i).call (s i) - (f i).call t|) l (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun i => call_lip ..)
      (by simpa using h.mass.mul (hs.sub_const t).abs)
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr h0).add (h.call t)

lemma Escape.rev (h : Escape l f m r d) :
    Escape l (fun i => (f i).rev) m.rev d r :=
  ⟨by simpa using h.mass, fun s => by simpa using h.put (-s), fun s => by simpa using h.call (-s)⟩

lemma Escape.put' (h : Escape l f m r d) {s : ι → ℝ} {t : ℝ} (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => (f i).put (s i)) l (𝓝 (m.put t+d)) := by simpa using h.rev.call' hs.neg

lemma _root_.Filter.Tendsto.law_mass (h : Tendsto f l (𝓝 m)) :
    Tendsto (fun i => (f i).mass) l (𝓝 m.mass) :=
  h.law_escape.mass

@[fun_prop] lemma continuous_mass : Continuous mass :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_id.law_mass

lemma _root_.Filter.Tendsto.law_mean (h : Tendsto f l (𝓝 m)) :
    Tendsto (fun i => (f i).mean) l (𝓝 m.mean) :=
  by simpa using h.law_escape.mean

@[fun_prop] lemma continuous_mean : Continuous mean :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_id.law_mean

lemma _root_.Filter.Tendsto.law_absMean (h : Tendsto f l (𝓝 m)) :
    Tendsto (fun i => (f i).absMean) l (𝓝 m.absMean) :=
  by simpa using h.law_escape.absMean

@[fun_prop] lemma continuous_absMean : Continuous absMean :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_id.law_absMean

lemma _root_.Filter.Tendsto.law_call (h : Tendsto f l (𝓝 m)) (s : ℝ) :
    Tendsto (fun i => (f i).call s) l (𝓝 (m.call s)) :=
  by simpa using h.law_escape.call s

lemma _root_.Filter.Tendsto.law_call' (h : Tendsto f l (𝓝 m)) {s : ι → ℝ} {t : ℝ} (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => (f i).call (s i)) l (𝓝 (m.call t)) := by
  simpa using h.law_escape.call' hs

@[fun_prop] lemma continuous_call₂ : Continuous (fun p : Law × ℝ => p.1.call p.2) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_id.fst_nhds.law_call' tendsto_id.snd_nhds

lemma _root_.Filter.Tendsto.law_put (h : Tendsto f l (𝓝 m)) (s : ℝ) :
    Tendsto (fun i => (f i).put s) l (𝓝 (m.put s)) :=
  by simpa using h.law_escape.put s

lemma _root_.Filter.Tendsto.law_put' (h : Tendsto f l (𝓝 m)) {s : ι → ℝ} {t : ℝ} (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => (f i).put (s i)) l (𝓝 (m.put t)) := by
  simpa using h.law_escape.put' hs

@[fun_prop] lemma continuous_put₂ : Continuous (fun p : Law × ℝ => p.1.put p.2) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_id.fst_nhds.law_put' tendsto_id.snd_nhds

lemma _root_.Filter.Tendsto.law_rev (h : Tendsto f l (𝓝 m)) :
    Tendsto (fun i => (f i).rev) l (𝓝 m.rev) :=
  escape_zero_iff.mp h.law_escape.rev

@[fun_prop] lemma continuous_rev : Continuous rev :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_id.law_rev

@[fun_prop] lemma continuous_dirac : Continuous dirac := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff.mpr ?_
  simp
  refine ⟨tendsto_id,fun s => ?_⟩
  exact (tendsto_id.sub_const s).max tendsto_const_nhds

lemma Escape.add (h : Escape l f m r d) (k : Escape l g n r' d') :
    Escape l (fun i => f i + g i) (m+n) (r+r') (d+d') := by
  refine ⟨?_, fun s => ?_, fun s => ?_⟩
  · simpa using h.mass.add k.mass
  · simp_rw [call_add]
    rw [add_add_add_comm]
    exact (h.call s).add (k.call s)
  · simp_rw [put_add]
    rw [add_add_add_comm]
    exact (h.put s).add (k.put s)

lemma Escape.smul (h : Escape l f m r d) {c : ι → ℝ≥0} {a : ℝ≥0} (hc : Tendsto c l (𝓝 a)) :
    Escape l (fun i => c i • f i) (a • m) (a*r) (a*d) :=
  have hc' : Tendsto (fun i => (c i : ℝ)) l (𝓝 (a : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hc
  ⟨by simpa using hc'.mul h.mass, fun s => by simpa [← mul_add] using hc'.mul (h.call s),
    fun s => by simpa [← mul_add] using hc'.mul (h.put s)⟩

lemma Escape.shift (h : Escape l f m r d) {c : ι → ℝ} {a : ℝ} (hc : Tendsto c l (𝓝 a)) :
    Escape l (fun i => (f i).shift (c i)) (m.shift a) r d :=
  ⟨by simpa using h.mass, fun s => by simpa using h.call' (hc.const_sub s),
    fun s => by simpa using h.put' (hc.const_sub s)⟩

instance : ContinuousAdd Law where
  continuous_add := continuous_iff_continuousAt.mpr fun p => by
    apply escape_zero_iff.mp
    have h := tendsto_id (α := Law × Law) (x := 𝓝 p)
    simpa using h.fst_nhds.law_escape.add h.snd_nhds.law_escape

instance : ContinuousSMul ℝ≥0 Law where
  continuous_smul := continuous_iff_continuousAt.mpr fun p => by
    apply escape_zero_iff.mp
    have h := tendsto_id (α := ℝ≥0 × Law) (x := 𝓝 p)
    simpa using h.snd_nhds.law_escape.smul h.fst_nhds

@[fun_prop] lemma continuous_amp : Continuous (fun p : Law × ℝ => p.1.amp p.2) := by
  unfold amp
  fun_prop

@[fun_prop] lemma continuous_shift : Continuous (fun p : Law × ℝ => p.1.shift p.2) :=
  continuous_iff_continuousAt.mpr fun _ =>
    escape_zero_iff.mp (tendsto_id.fst_nhds.law_escape.shift tendsto_id.snd_nhds)

lemma continuousAt_normed (hm : m ≠ 0) : ContinuousAt normed m :=
  continuous_amp.continuousAt.comp
    (continuousAt_id.prodMk (continuous_mass.continuousAt.inv₀ (mass_pos.mpr hm).ne'))

lemma call_scale_lip (m : Law) (a b s : ℝ) :
    |(m.scale a).call s - (m.scale b).call s| ≤ |a-b| * m.absMean := by
  have hi (a : ℝ) : Integrable (fun x => max (a*x-s) 0) m.μ :=
    ((m.int.const_mul _).sub (integrable_const s)).sup (integrable_const _)
  rw [scale, scale, call_of, call_of, ← integral_sub (hi _) (hi _), absMean, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono ((hi a).sub (hi b)).abs
    (m.int.abs.const_mul _) (fun x => by
      change |max (a*x-s) 0 - max (b*x-s) 0| ≤ _
      rw [← abs_mul]
      cash))

lemma Escape.scale_const (h : Escape l f m r d) {c : ℝ} (hc : 0 ≤ c) :
    Escape l (fun i => (f i).scale c) (m.scale c) (c*r) (c*d) := by
  have hm : Tendsto (fun i => ((f i).scale c).mass) l (𝓝 (m.scale c).mass) := by simpa using h.mass
  refine escape_of_call hm ?_ fun s => ?_
  · simpa [mul_sub, mul_add] using h.mean.const_mul c
  rcases hc.eq_or_lt with rfl | hc
  · simp_rw [scale, call_of]
    simpa [Law.mass] using h.mass.mul_const (max (-s) 0)
  · simpa [call_scale _ hc, mul_add] using (h.call (s/c)).const_mul c

lemma rev_scale_neg (m : Law) (a : ℝ) : m.rev.scale (-a) = m.scale a := by
  apply μ_injective
  rw [μ_scale, μ_scale, μ_rev, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

lemma Escape.scale (h : Escape l f m r d) {c : ι → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hc : Tendsto c l (𝓝 a)) :
    Escape l (fun i => (f i).scale (c i)) (m.scale a) (a*r) (a*d) := by
  refine escape_of_call (by simpa using h.mass) (by simpa [mul_sub,mul_add] using hc.mul h.mean)
    fun s => ?_
  have hm := (h.scale_const ha).call s
  have hh : Tendsto (fun i => ((f i).scale (c i)).call s - ((f i).scale a).call s) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => call_scale_lip ..)
        (by simpa using (hc.sub_const a).abs.mul h.absMean))
  simpa using hh.add hm

lemma _root_.Filter.Tendsto.law_scale (h : Tendsto f l (𝓝 m)) {c : ι → ℝ} {a : ℝ}
    (hc : Tendsto c l (𝓝 a)) :
    Tendsto (fun i => (f i).scale (c i)) l (𝓝 (m.scale a)) := by
  apply escape_zero_iff.mp
  rcases le_total 0 a with ha|ha
  · simpa using h.law_escape.scale ha hc
  · simpa [rev_scale_neg] using h.law_escape.rev.scale (neg_nonneg.mpr ha) hc.neg

@[fun_prop] lemma continuous_scale : Continuous (fun p : Law × ℝ => p.1.scale p.2) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_id.fst_nhds.law_scale tendsto_id.snd_nhds

lemma Escape.congr (h : Escape l f m r d) (e : f =ᶠ[l] g) : Escape l g m r d :=
  ⟨h.mass.congr' (e.fun_comp Law.mass), fun s => (h.call s).congr' (e.fun_comp (·.call s)),
    fun s => (h.put s).congr' (e.fun_comp (·.put s))⟩

lemma Escape.comp (h : Escape l f m r d) {κ : Type*} {k : Filter κ} {j : κ → ι} (hj : Tendsto j k l) :
    Escape k (fun i => f (j i)) m r d :=
  ⟨h.mass.comp hj, fun s => (h.call s).comp hj, fun s => (h.put s).comp hj⟩

lemma Escape.right_nonneg [l.NeBot] (h : Escape l f m r d) : 0 ≤ r := by
  simpa using ge_of_tendsto' (m.call_tendsto.add_const r)
    (fun s => ge_of_tendsto' (h.call s) (fun _ => call_nonneg ..))

lemma Escape.left_nonneg [l.NeBot] (h : Escape l f m r d) : 0 ≤ d := h.rev.right_nonneg

lemma Escape.right_le [l.NeBot] (h : Escape l f m r d) (k : Escape l g n r' d')
    (hc : ∀ s, ∀ᶠ i in l, (f i).call s ≤ (g i).call s) : r ≤ r' := by
  simpa using le_of_tendsto_of_tendsto' (m.call_tendsto.add_const r) (n.call_tendsto.add_const r')
    (fun s => le_of_tendsto_of_tendsto (h.call s) (k.call s) (hc s))

lemma Escape.left_le [l.NeBot] (h : Escape l f m r d) (k : Escape l g n r' d')

    (hp : ∀ s, ∀ᶠ i in l, (f i).put s ≤ (g i).put s) : d ≤ d' :=
  h.rev.right_le k.rev fun s => by simpa using hp (-s)

lemma Escape.unique [l.NeBot] (h : Escape l f m r d) (k : Escape l f n r' d') :
    m = n ∧ r = r' ∧ d = d' := by
  have e := le_antisymm (h.right_le k (by simp)) (k.right_le h (by simp))
  refine ⟨ext_call fun s => ?_, e, le_antisymm (h.left_le k (by simp)) (k.left_le h (by simp))⟩
  simpa [e] using tendsto_nhds_unique (h.call s) (k.call s)

/-! ## Uniform integrability -/

lemma both_tendsto (m : Law) :
    Tendsto (fun s => m.call s + m.put (-s)) atTop (𝓝 0) := by
  simpa using m.call_tendsto.add (m.put_tendsto.comp tendsto_neg_atTop_atBot)

lemma _root_.Filter.Tendsto.law_ui (h : Tendsto f l (𝓝 m)) : UI l f := by
  obtain ⟨C,hC⟩ := exists_gt m.mass
  refine ⟨⟨C,h.law_mass.eventually_le_const hC⟩, fun ε hε => ?_⟩
  obtain ⟨s,hs⟩ := (m.both_tendsto.eventually_lt_const hε).exists
  exact ⟨s, ((h.law_call s).add (h.law_put (-s))).eventually_le_const hs⟩

lemma UI.bdd (h : UI l f) : ∃ C, ∀ᶠ i in l, (f i).mass + (f i).absMean ≤ C := by
  obtain ⟨B,hB⟩ := h.1
  obtain ⟨T,hT⟩ := h.2 1 zero_lt_one
  refine ⟨B + 1 + 2*B*|T|, ?_⟩
  filter_upwards [hB, hT] with i hb ht
  have ha := (abs_le.mp ((f i).call_lip T 0)).1
  have hd := (abs_le.mp ((f i).put_lip (-T) 0)).1
  simp only [sub_zero, abs_neg] at ha hd
  rw [absMean_eq]
  linarith [mul_le_mul_of_nonneg_right hb (abs_nonneg T)]

lemma UI.mono (h : UI l f) {l' : Filter ι} (hl : l' ≤ l) : UI l' f :=
  ⟨h.1.imp fun _ e => hl e, fun _ hε => (h.2 _ hε).imp fun _ e => hl e⟩

lemma UI.comp (h : UI l f) {κ : Type*} {k : Filter κ} {j : κ → ι} (hj : Tendsto j k l) :
    UI k (fun i => f (j i)) :=
  ⟨h.1.imp fun _ => hj.eventually, fun _ hε => (h.2 _ hε).imp fun _ => hj.eventually⟩

lemma Escape.ui_iff [l.NeBot] (h : Escape l f m r d) : UI l f ↔ r = 0 ∧ d = 0 := by
  refine ⟨fun hu => ?_, by rintro ⟨rfl,rfl⟩; exact (escape_zero_iff.mp h).law_ui⟩
  suffices r + d ≤ 0 by constructor <;> linarith [h.right_nonneg,h.left_nonneg]
  apply le_of_forall_pos_le_add

  intro ε hε
  obtain ⟨s,hs⟩ := hu.2 ε hε
  linarith [le_of_tendsto ((h.call s).add (h.put (-s))) hs, m.call_nonneg s,m.put_nonneg (-s)]

lemma Escape.tendsto (h : Escape l f m r d) (hu : UI l f) : Tendsto f l (𝓝 m) := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · exact tendsto_bot
  · have : l.NeBot := ⟨hl⟩
    obtain ⟨rfl,rfl⟩ := h.ui_iff.mp hu
    exact escape_zero_iff.mp h

end OAI.NumberTheory.BSD.Law
