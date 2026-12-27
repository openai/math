module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Trace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open SharedCat Filter Topology

variable {L K : Type*}
variable [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]

/-- Conditions on transfer from a smaller to a larger system. In particular,
we do **not** require top to go to top. -/
structure IsEnlargement (φ : L → K) : Prop where
  bot : φ ⊥ = ⊥
  inf : ∀ x y, φ (x ⊓ y) = φ x ⊓ φ y
  sup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y
  continuous : Continuous φ

variable {φ : L → K}

namespace IsEnlargement

omit [LengthLattice L] [LengthLattice K] [CompleteSpace L] [CompleteSpace K] in
lemma mono (h : IsEnlargement φ) : Monotone φ := Monotone.of_map_inf h.inf

omit [LengthLattice K] [CompleteSpace K] in
lemma identity : IsEnlargement (id : K → K) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, continuous_id⟩

end IsEnlargement

namespace Score

/-- Convergence from above in integrated gap. -/
structure Overrun (x : Score K) (X : ℕ → Score K) : Prop where
  li : x.L1
  ls : ∀ n, (X n).L1
  dominates : ∀ᶠ n in atTop, x ≤ X n
  area : Tendsto (fun n => x.d₁ (X n)) atTop (𝓝 0)

variable {x y : Score K} {X Y : ℕ → Score K}

namespace Overrun

lemma shift (h : Overrun x X) (b : ℝ) :
    Overrun (x.shift b) (fun n => (X n).shift b) where
  li := h.li.shift _
  ls n := (h.ls n).shift _
  dominates := h.dominates.mono fun _ h => shift_mono h le_rfl
  area := h.area.congr fun n => (d₁_shift h.li (h.ls n) b).symm

lemma scale (h : Overrun x X) {b} (hb : 0 < b) :
    Overrun (x.scale b) (fun n => (X n).scale b) where
  li := h.li.scale _
  ls n := (h.ls n).scale _
  dominates := h.dominates.mono fun _ h => scale_mono _ h
  area := by
    simpa only [d₁_scale h.li (h.ls _) hb.le, mul_zero] using h.area.const_mul b

lemma sup_const (h : Overrun x X) (a : ℝ) :
    Overrun (x ⊔ const a) (fun n => X n ⊔ const a) where
  li := h.li.sup (Bounded.const a).l1
  ls n := (h.ls n).sup (Bounded.const a).l1
  dominates := h.dominates.mono fun _ h => sup_le_sup h le_rfl
  area := squeeze_zero (fun _ => d₁_nonneg _ _)
    (fun n => d₁_sup h.li (h.ls n) (Bounded.const a).l1) h.area

lemma inf (h : Overrun x X) (k : Overrun y Y) :
    Overrun (x ⊓ y) (fun n => X n ⊓ Y n) where
  li := h.li.inf k.li
  ls n := (h.ls n).inf (k.ls n)
  dominates := (h.dominates.and k.dominates).mono fun _ p => inf_le_inf p.1 p.2
  area := by
    have ht := h.area.add k.area
    rw [add_zero] at ht
    refine squeeze_zero (fun _ => d₁_nonneg _ _) (fun n => ?_) ht
    apply (d₁_triangle (h.li.inf k.li) ((h.ls n).inf k.li) ((h.ls n).inf (k.ls n))).trans
    apply add_le_add (d₁_inf h.li (h.ls n) k.li)
    rw [inf_comm (X n) y, inf_comm (X n) (Y n)]
    exact d₁_inf k.li (k.ls n) (h.ls n)

lemma add (h : Overrun x X) (k : Overrun y Y) :
    Overrun (x + y) (fun n => X n + Y n) where
  li := h.li.add k.li
  ls n := (h.ls n).add (k.ls n)
  dominates := (h.dominates.and k.dominates).mono fun _ p => add_mono p.1 p.2
  area := by
    have ht := h.area.add k.area
    rw [add_zero] at ht
    refine squeeze_zero (fun _ => d₁_nonneg _ _) (fun n => ?_) ht
    apply (d₁_triangle (h.li.add k.li) ((h.ls n).add k.li) ((h.ls n).add (k.ls n))).trans
    apply add_le_add (d₁_add h.li (h.ls n) k.li)
    rw [add_comm (X n) y, add_comm (X n) (Y n)]
    exact d₁_add k.li (k.ls n) (h.ls n)

open MeasureTheory

lemma tendsto (h : Overrun x X) (t) :
    Tendsto (fun n => (X n).level t) atTop (𝓝 (x.level t)) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  have ig n := integrable_gap h.li (h.ls n)
  have hm : TendstoInMeasure volume
      (fun n s => dist (x.level s) ((X (u n)).level s)) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (g := 0) one_ne_zero
    simpa only [sub_zero, eLpNorm_one_eq_lintegral_enorm (ig _).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (ig _), Real.norm_of_nonneg dist_nonneg,
      ENNReal.ofReal_zero] using! ENNReal.tendsto_ofReal (h.area.comp hu)
  obtain ⟨v,hv,hae⟩ := hm.exists_seq_tendsto_ae
  refine ⟨v, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨r, hr, close⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp (x.tendsto_level_left t) _ (half_pos hε))
  have : ∃ᵐ s ∂volume, s ∈ Set.Ioo r t :=
    frequently_ae_iff.mpr (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr hr)).ne'
  obtain ⟨s,hs,ht⟩ := (this.and_eventually hae).exists
  filter_upwards [(hu.comp hv.tendsto_atTop).eventually h.dominates,
    ht.eventually (gt_mem_nhds (half_pos hε))] with n hn hn'
  change x ≤ X (u (v n)) at hn
  have st := (X (u (v n))).antitone hs.2.le
  have near : dist ((X (u (v n))).level s) (x.level t) < ε := by
    apply (dist_triangle _ (x.level s) _).trans_lt
    rw [dist_comm _ (x.level s)]
    exact add_halves ε ▸ add_lt_add hn' (close hs)
  rw [dist_eq_size_sub ((hn t).trans st)] at near
  rw [dist_eq_size_sub (hn t)]
  exact (sub_le_sub_right (size_mono st) _).trans_lt near

end Overrun

/-- The extension by $-∞$, then truncated from below at $a$.
So it's an ordinary `Score`. -/
def Floors (φ : L → K) (f : Score L) (a : ℝ) (x : Score K) : Prop :=
  ∀ t, x.level t = φ (f.level t) ⊔ (const a).level t

variable {f g : Score L} {a c M : ℝ}

namespace Floors

omit [MetricSpace L] [MetricSpace K] [LengthLattice L] [LengthLattice K]
    [CompleteSpace L] [CompleteSpace K] in
lemma level (h : Floors φ f a x) {t} (h' : a < t) :
    x.level t = φ (f.level t) := by rw [h, level_const, _root_.ite_eq_right h'.not_ge, sup_bot_eq]

omit [MetricSpace L] [MetricSpace K] [LengthLattice L] [LengthLattice K]
    [CompleteSpace L] [CompleteSpace K] in
lemma shift (h : Floors φ f (a-c) x) : Floors φ (f.shift c) a (x.shift c) := by
  intro t
  simp only [level_shift, h (t-c), level_const, sub_le_sub_iff_right]

omit [MetricSpace L] [MetricSpace K] [LengthLattice L] [LengthLattice K]
    [CompleteSpace L] [CompleteSpace K] in
lemma scale (h : Floors φ f (a/c) x) (hc : 0 < c) :
    Floors φ (f.scale c) a (x.scale c) := by
  intro t
  simp only [level_scale _ hc, h (t/c), level_const, div_le_div_iff_of_pos_right hc]

lemma inf (i : IsEnlargement φ) (h : Floors φ f a x) (k : Floors φ g a y) :
    Floors φ (f ⊓ g) a (x ⊓ y) := by
  intro t
  rw [level_inf, level_inf, h, k, level_const, i.inf]
  split <;> simp

lemma add (i : IsEnlargement φ) (h : Floors φ f c x) (k : Floors φ g c y)
    (hc : c + M < a) (hx : x ≤ const M) (hy : y ≤ const M) :
    Floors φ (f + g) a ((x + y) ⊔ const a) := by
  intro t
  rw [level_sup, level_const]
  split
  · simp
  rw [sup_bot_eq, sup_bot_eq]
  apply le_antisymm
  · apply ge_of_tendsto ((i.continuous.tendsto _).comp ((f+g).tendsto_level_left t))
    have ht : a < t := lt_of_not_ge ‹_›
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    change _ ≤ φ ((f+g).level s)
    refine ((x+y).level_le_strict hs.2).trans (strict_add_le_iff.mpr fun u v huv => ?_)
    have hsa := hs.1
    rcases le_or_gt u c with hu|hu
    · apply inf_le_right.trans ((hy v).trans _)
      rw [level_const, _root_.ite_eq_right (by linarith)]
      exact bot_le
    rcases le_or_gt v c with hv|hv
    · apply inf_le_left.trans ((hx u).trans _)
      rw [level_const, _root_.ite_eq_right (by linarith)]
      exact bot_le
    rw [h.level hu, k.level hv, ← i.inf]
    exact i.mono (inf_le_level_add huv.le)
  · apply le_level_add_iff.mpr
    intro u v huv
    rw [h,k]
    refine (i.mono (level_add_le_sup huv.le)).trans ?_
    rw [i.sup]
    exact sup_le_sup le_sup_left le_sup_left

end Floors

/-- Approximate the extension by a sequence of ordinary scores.
We ask for a uniform upper bound and (on truncating at each real
floor) $d₁$ convergence and eventual domination. -/
structure Masked (φ : L → K) (f : Score L) (F : ℕ → Score K) : Prop where
  upper : ∃ M, ∀ n, F n ≤ const M
  agrees : ∀ a, ∃ x X, Floors φ f a x ∧ (∀ n, Floors id (F n) a (X n)) ∧ Overrun x X

namespace Masked

variable {F G : ℕ → Score K}

section
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L]

lemma tendsto (h : Masked φ f F) (t) :
    Tendsto (fun n => (F n).level t) atTop (𝓝 (φ (f.level t))) := by
  obtain ⟨a,ha⟩ := exists_lt t
  obtain ⟨_,_,hx,hX,r⟩ := h.agrees a
  rw [← hx.level ha]
  exact (r.tendsto t).congr fun n => (hX n).level ha

lemma shift (h : Masked φ f F) (c) :
    Masked φ (f.shift c) (fun n => (F n).shift c) where
  upper := by
    obtain ⟨b, hb⟩ := h.upper
    exact ⟨_, fun n => (shift_mono (hb n) le_rfl).trans (shift_const ..).le⟩
  agrees a := by
    obtain ⟨_,_,hx,hX,r⟩ := h.agrees (a-c)
    exact ⟨_,_, hx.shift, fun n => (hX n).shift, r.shift c⟩

lemma scale (h : Masked φ f F) (hc : 0 < c) :
    Masked φ (f.scale c) (fun n => (F n).scale c) where
  upper := by
    obtain ⟨b, hb⟩ := h.upper
    exact ⟨_, fun n => (scale_mono _ (hb n)).trans (scale_const hc.le b).le⟩
  agrees a := by
    obtain ⟨_,_,hx,hX,r⟩ := h.agrees (a/c)
    exact ⟨_,_, hx.scale hc, fun n => (hX n).scale hc, r.scale hc⟩

end

lemma inf (i : IsEnlargement φ) (h : Masked φ f F) (k : Masked φ g G) :
    Masked φ (f ⊓ g) (fun n => F n ⊓ G n) where
  upper := by
    obtain ⟨b, hb⟩ := h.upper
    exact ⟨_, fun n => inf_le_left.trans (hb n)⟩
  agrees a := by
    obtain ⟨_,_,hx,hX,r⟩ := h.agrees a
    obtain ⟨_,_,hy,hY,s⟩ := k.agrees a
    exact ⟨_,_, hx.inf i hy, fun n => (hX n).inf .identity (hY n), r.inf s⟩

lemma add (i : IsEnlargement φ) (h : Masked φ f F) (k : Masked φ g G) :
    Masked φ (f + g) (fun n => F n + G n) := by
  obtain ⟨m, hf⟩ := h.upper
  obtain ⟨m',hg⟩ := k.upper
  refine ⟨⟨_, fun n => (add_mono (hf n) (hg n)).trans (const_add_const ..).le⟩, fun a => ?_⟩
  let M := max m m'
  obtain ⟨c,hc⟩ := exists_lt (min M (a - M))
  obtain ⟨hcM,hc'⟩ := lt_min_iff.mp hc
  have hp := lt_sub_iff_add_lt.mp hc'
  obtain ⟨x,X,hx,hX,r⟩ := h.agrees c
  obtain ⟨y,Y,hy,hY,s⟩ := k.agrees c
  have ux n : X n ≤ const M := fun t => by
    rw [hX]
    exact sup_le ((hf n).trans (const_mono (le_max_left ..)) t) (const_mono hcM.le t)
  have uy n : Y n ≤ const M := fun t => by
    rw [hY]
    exact sup_le ((hg n).trans (const_mono (le_max_right ..)) t) (const_mono hcM.le t)
  obtain ⟨n,ex,ey⟩ := (r.dominates.and s.dominates).exists
  exact ⟨_, _, hx.add i hy hp (ex.trans (ux n)) (ey.trans (uy n)),
    fun k => (hX k).add .identity (hY k) hp (ux k) (uy k), (r.add s).sup_const _⟩

end Masked

/-- Build the extension by minus infinity (truncated below). -/
lemma Floors.exists_of (i : IsEnlargement φ) (f : Score L) (a : ℝ) :
    ∃ x, Floors φ f a x := by
  refine ⟨ofValid _ (valid_of_limits
    ((i.mono.comp_antitone f.antitone).sup (const a).antitone) ?_ ?_ ?_), fun _ => rfl⟩
  · exact fun t => ((i.continuous.tendsto _).comp (f.tendsto_level_left t)).sup_nhds
      ((const a).tendsto_level_left t)
  · simpa using! ((i.continuous.tendsto _).comp f.tendsto_level_atBot).sup_nhds
      (const a).tendsto_level_atBot
  · simpa [i.bot] using! ((i.continuous.tendsto _).comp f.tendsto_level_atTop).sup_nhds
      (const a).tendsto_level_atTop

open MeasureTheory

lemma Overrun.of_tendsto (low : const a ≤ x)
    (lo : ∀ n, const a ≤ X n) (hi : ∀ n, X n ≤ const M)
    (dom : ∀ᶠ n in atTop, x ≤ X n)
    (lim : ∀ t, Tendsto (fun n => (X n).level t) atTop (𝓝 (x.level t))) :
    Overrun x X := by
  obtain ⟨n,hn⟩ := dom.exists
  have high := hn.trans (hi n)
  have ix := Bounded.l1 ⟨_,_,low,high⟩
  have iX k := Bounded.l1 ⟨_,_,lo k,hi k⟩
  refine ⟨ix,iX,dom,?_⟩
  unfold d₁
  rw [← integral_zero (α := ℝ) ℝ (μ := volume)]
  apply tendsto_integral_of_dominated_convergence _
    (fun k => (integrable_gap ix (iX k)).aestronglyMeasurable)
    (integrable_gap (L := K) (Bounded.const M).l1 (Bounded.const a).l1)
  · refine fun k => .of_forall fun t => ?_
    rw [Real.norm_of_nonneg dist_nonneg, LengthLattice.dist_eq,
      dist_eq_size_sub (low.trans high t)]
    exact sub_le_sub (size_mono (sup_le (high t) (hi k t))) (size_mono (le_inf (low t) (lo k t)))
  · exact .of_forall fun t =>
      dist_self (x.level t) ▸ tendsto_const_nhds.dist (lim t)

/-- Starting criterion (for atoms and constants). -/
lemma Masked.of_level {F : ℕ → Score K} (i : IsEnlargement φ)
    (upper : ∀ n, F n ≤ const M)
    (dom : ∀ᶠ n in atTop, ∀ t, φ (f.level t) ≤ (F n).level t)
    (lim : ∀ t, Tendsto (fun n => (F n).level t) atTop (𝓝 (φ (f.level t)))) :
    Masked φ f F := by
  refine ⟨⟨_,upper⟩, fun a => ?_⟩
  obtain ⟨x,hx⟩ := Floors.exists_of i f a
  refine ⟨x, fun n => F n ⊔ const a, hx, fun n t => level_sup .., ?_⟩
  apply Overrun.of_tendsto (a := a) (M := max M a)
  · exact fun t => by rw [hx]; exact le_sup_right
  · exact fun _ => le_sup_right
  · exact fun n => sup_le ((upper n).trans (const_mono (le_max_left ..)))
      (const_mono (le_max_right ..))
  · exact dom.mono fun n h t => by rw [hx, level_sup]; exact sup_le_sup (h t) le_rfl
  · intro t
    rw [hx]
    simp only [level_sup]
    exact (lim t).sup_nhds tendsto_const_nhds

end Score
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
