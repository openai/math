module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Layer
public import OAI.NumberTheory.Langlands.GridAPI
import OAI.NumberTheory.Langlands.BlochKato.HS.Gallery
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cauchy property via tail energy

Truncation of the layer integral at any fixed endpoints is continuous.
On finite-step flags control its difference from any larger truncation by
distance to *any* flag in range of the truncation. Pass to all flags by
range-preserving density. This bypasses absolute-integrability/density
statements of SW:X7:weak.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.LayerBound

open _root_.Filter Topology Set MeasureTheory

variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma approx [Degree.GridAPI.{0}] (x : Score2 L) :
    ∃ y : ℕ → Score2 L, Tendsto y atTop (𝓝 x) ∧
      ∀ n, (y n).FiniteStep ∧ cuts (y n) ⊆ cuts x := by
  have : x ∈ closure {y : Score2 L | y.FiniteStep ∧ cuts y ⊆ cuts x} := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨_,C,s,_,hc,hd⟩ := Degree.GridAPI.samples_point x hε
    refine ⟨_, ⟨C.finiteStep_point _, ?_⟩, by rwa [dist_comm]⟩
    rintro y (rfl|rfl|⟨t,rfl⟩|⟨t,rfl⟩)
    · exact bot_mem_cuts _
    · exact top_mem_cuts _
    · rw [C.ge_point]; exact hc _
    · rw [C.gt_point]; exact hc _
  obtain ⟨_,hs,ht⟩ := mem_closure_iff_seq_limit.mp this
  exact ⟨_,ht,hs⟩

variable {d : L → H} {S : Set (Score2 L)} {K : ℝ} (h : LayerBound d S K)


private def clip (a b x : ℝ) := max a (min b x)
private lemma mono_clip (a b) : Monotone (clip a b) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

private lemma clip_mem {a b x y} (hy : y ∈ Icc a b) :
    clip a b x ∈ Icc (min x y) (max x y) :=
  ⟨le_max_of_le_right (le_min ((min_le_right ..).trans hy.2) (min_le_left ..)),
    max_le (hy.1.trans (le_max_right ..)) ((min_le_right ..).trans (le_max_left ..))⟩

private lemma clip_dist (x : Score2 L) {a b a' b'} {y : Score2 L}
    (h : y.InRange a b) (h' : y.InRange a' b') :
    (x.map _ (mono_clip a b)).d2 (x.map _ (mono_clip a' b')) ≤ dist x y := by
  have rx := x.realizes_fst y
  have ry := x.realizes_snd y
  rw [Score2.dist_eq, (rx.map _ _).d2 (rx.map _ _), rx.d2 ry]
  apply Real.sqrt_le_sqrt
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (((rx.memLp x.l2).sub (ry.memLp y.l2)).integrable_sq) ?_
  rw [← Score.ae_mem_iff, ry.law] at h h'
  have h := ae_of_ae_map ry.meas.aemeasurable h
  have h' := ae_of_ae_map ry.meas.aemeasurable h'
  filter_upwards [h,h'] with p hp hp'
  have u := clip_mem (x := p.1) hp
  have v := clip_mem (x := p.1) hp'
  rw [sq_le_sq, abs_le, ← max_sub_min_eq_abs, max_comm, min_comm]
  exact ⟨by rw [neg_sub]; exact sub_le_sub u.1 v.2, sub_le_sub u.2 v.1⟩

variable [CompleteSpace H]
include h

private lemma tail_simple {a b a' b'} (hab : a ≤ b) (hab' : a' ≤ b') {y : Score2 L}
    (hy : y.InRange a b) (hy' : y.InRange a' b')
    {x} (hx : x ∈ S) (hf : x.FiniteStep) :
    dist (window d a b x) (window d a' b' x) ≤ K * dist x y := by
  obtain ⟨m,C,s,hc,hs,e,hr⟩ := hf.exists_point
  have e := Score2.toScore_injective e
  subst x
  have hu := (mono_clip a b).comp_antitone hs.antitone
  have hv := (mono_clip a' b').comp_antitone hs.antitone
  have hd := clip_dist (C.point s) hy hy'
  rw [C.map_point, C.map_point, ← Score2.dist_eq] at hd
  apply le_trans _ (mul_le_mul_of_nonneg_left hd h.nonneg)
  apply le_of_sq_le_sq _ (mul_nonneg h.nonneg dist_nonneg)
  rw [window_point C hab hs.antitone h.bot, window_point C hab' hs.antitone h.bot,
    dist_eq_norm, ← Finset.sum_sub_distrib, mul_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.energy hx C
    (by rw [hr]; rintro _ ⟨_,rfl⟩; exact ge_mem_cuts ..)) (sq_nonneg _))
  rw [Gallery.metric C hu hv]
  unfold pathEnergy
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => div_nonneg (sq_nonneg _) (C.mass_nonneg i))
    (fun i _ => mul_nonneg (C.mass_nonneg i) (sq_nonneg _)) (fun i _ => ?_)
  have hm : 0 < C.mass i := C.mass_pos.mpr (hc Fin.castSucc_lt_succ)
  rw [← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← mul_assoc, div_mul_cancel₀ _ hm.ne', mul_comm]
  exact le_rfl

variable [Degree.GridAPI.{0}]

lemma tail {a b a' b'} (hab : a ≤ b) (hab' : a' ≤ b') {y : Score2 L}
    (hy : y.InRange a b) (hy' : y.InRange a' b') {x} (hx : x ∈ S) :
    dist (window d a b x) (window d a' b' x) ≤ K * dist x y := by
  let T := {z : Score2 L | cuts z ⊆ cuts x}
  have xt : x ∈ T := Subset.rfl
  have g : LayerBound d T K := {
    bot := h.bot
    nonneg := h.nonneg
    holder := fun hau hbv ha hb => h.holder hx hx (hau ha) (hbv hb)
    energy := fun hz _ C hc => h.energy hx C (hc.trans hz)
  }
  obtain ⟨z,hz,hf⟩ := approx x
  have hzt := tendsto_nhdsWithin_iff.mpr
    ⟨hz, Eventually.of_forall (fun n => show z n ∈ T from (hf n).2)⟩
  exact le_of_tendsto_of_tendsto'
    (((g.window_continuous hab x xt).tendsto.comp hzt).dist
      ((g.window_continuous hab' x xt).tendsto.comp hzt))
    (tendsto_const_nhds.mul (hz.dist tendsto_const_nhds))
    (fun n => g.tail_simple hab hab' hy hy' (hf n).2 (hf n).1)

omit h [CutOK L] [Degree.GridAPI.{0}] in
private lemma eventual_range {y : Score2 L} (hy : y.Bounded) :
    ∀ᶠ b in atTop, -b ≤ b ∧ y.InRange (-b) b := by
  obtain ⟨m,M,hm,hM⟩ := hy
  filter_upwards [eventually_ge_atTop (-m), eventually_ge_atTop M,
    eventually_ge_atTop 0] with b h h' h0
  exact ⟨by linarith, (Score.constant_mono (show -b ≤ m by linarith)).trans hm,
    hM.trans (Score.constant_mono h')⟩

omit h in
private lemma close_to_bounded (x : Score2 L) (K : ℝ) {ε} (hε : 0 < ε) :
    ∃ y : Score2 L, y.Bounded ∧ K * dist x y < ε := by
  obtain ⟨z,hz,hf⟩ := approx x
  have t := (tendsto_const_nhds (x := K)).mul ((tendsto_const_nhds (x := x)).dist hz)
  rw [dist_self, mul_zero] at t
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds hε)).exists
  exact ⟨z n, (hf n).1.bounded, hn⟩

lemma tendsto {x} (hx : x ∈ S) :
    Tendsto (fun b => window d (-b) b x) atTop (𝓝 (layer d x)) := by
  let W b := window d (-b) b x
  suffices c : Cauchy (map W atTop) by
    obtain ⟨z,(hz : Tendsto W atTop (𝓝 z))⟩ := cauchy_iff_exists_le_nhds.mp c
    change Tendsto W _ (𝓝 (limUnder _ W))
    rwa [hz.limUnder_eq]
  refine Metric.cauchy_iff.mpr ⟨by infer_instance, fun ε hε => ?_⟩
  obtain ⟨y,hy,hd⟩ := close_to_bounded x K hε
  refine ⟨_, image_mem_map (eventual_range hy), ?_⟩
  rintro _ ⟨b,⟨hb,hb'⟩,rfl⟩ _ ⟨c,⟨hc,hc'⟩,rfl⟩
  exact (h.tail hb hc hb' hc' hx).trans_lt hd

lemma truncate {x} (hx : x ∈ S) {a b} (hab : a ≤ b) {y : Score2 L} (hy : y.InRange a b) :
    dist (layer d x) (window d a b x) ≤ K * dist x y :=
  le_of_tendsto ((h.tendsto hx).dist tendsto_const_nhds)
    ((eventual_range ⟨_,_,hy⟩).mono fun _ hc => h.tail hc.1 hab hc.2 hy hx)

lemma eq_window {x} (hx : x ∈ S) {a b} (hab : a ≤ b) (hr : x.InRange a b) :
    layer d x = window d a b x := by simpa using h.truncate hx hab hr

lemma continuous : ContinuousOn (layer d) S := by
  intro x hx
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨y,hy,hd⟩ := close_to_bounded x K (half_pos hε)
  obtain ⟨b,hb,hr⟩ := (eventual_range hy).exists
  have ti : Tendsto (fun z => z) (𝓝[S] x) (𝓝 x) := continuousWithinAt_id
  have t := ((tendsto_const_nhds (x := K)).mul (ti.dist
    (tendsto_const_nhds (x := y)))).add ((h.window_continuous hb x hx).tendsto.dist
      (tendsto_const_nhds (x := layer d x)))
  have lt : K * dist x y + dist (window d (-b) b x) (layer d x) < ε := by
    rw [dist_comm _ (layer d x)]
    linarith only [hd, h.truncate hx hb hr]
  filter_upwards [self_mem_nhdsWithin, t.eventually (gt_mem_nhds lt)] with z hz h'
  exact ((dist_triangle _ (window d (-b) b z) _).trans
    (add_le_add (h.truncate hz hb hr) le_rfl)).trans_lt h'

end OAI.NumberTheory.Langlands.BlochKato.HS.LayerBound
