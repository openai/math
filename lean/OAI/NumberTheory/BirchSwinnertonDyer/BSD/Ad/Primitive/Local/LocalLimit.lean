module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Primitive.Local.LocalPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ChargeLSC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.FlatBase

/-!
# Lower semicontinuity for primitives

First, on a compact subset of the torus, compare nearby g to fixed f.
Swap on an inner compact and use lower semicontinuity of **total** energy
on one output. We obtain a bound uniform even in the primitive.
This transfers to patch subsets, then yields measure lower semicontinuity.

Finally, convergence of energies on finite-Dirichlet pieces
whenever pairwise distances are dominated by those of the pointwise limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate


namespace Primitive
namespace Local
open W

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

lemma gap {f : Torus → X} (hf : ∀ z, NiceAt f z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g, (∀ z, NiceAt g z) → (∀ z, dist (f z) (g z) ≤ δ) →
      energy f - ε ≤ energy g := by
  by_contra! h
  have : Nonempty (Torus → X) := ⟨f⟩
  choose! g hg hd he using h
  have u : TendstoUniformly g f (𝓝[>] (0:ℝ)) := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr z using (hd r hr.1 z).trans_lt hr.2
  obtain ⟨r,hr,h⟩ := (eventually_mem_nhdsWithin.and
    (energy_lsc (l:=𝓝[>] 0) (eventually_mem_nhdsWithin.mono hg) hf u
      (sub_lt_self _ hε))).exists
  exact h.not_gt (he r hr)

lemma local_gap {f : Torus → X} (hf : ∀ z, NiceAt f z)
    {k K : Set Torus} (hk : IsCompact k) (hK : IsCompact K)
    (hkK : ∀ z ∈ k, K ∈ 𝓝 z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g, (∀ z ∈ K, NiceAt g z) → (∀ z ∈ K, dist (f z) (g z) ≤ δ) →
      ∀ e : Primitive X, (e.mass f).real k ≤ (e.mass g).real K + ε := by
  obtain ⟨b,hb,hl⟩ := gap hf (half_pos hε)
  obtain ⟨φ,hφ,h0⟩ := shade_exists hk hkK
  let θ z := π * φ z
  have hθ z : NiceAt θ z := niceAt_const.mul (hφ.nice z)
  have hoff z (hz : z ∉ K) : θ z = 0 := by simp [θ,h0 z hz]
  obtain ⟨δ,⟨hδ,hd⟩,he⟩ : ∃ δ ∈ Ioc 0 b, δ^2 * ((dir ℝ).mass θ).real K < ε := by
    have hc : Continuous (fun δ => δ^2 * ((dir ℝ).mass θ).real K) := by fun_prop
    exact (Eventually.and (Ioc_mem_nhdsGT hb) (mem_nhdsWithin_of_mem_nhds
      ((hc.tendsto 0).eventually (gt_mem_nhds (by simpa))))).exists
  refine ⟨δ,hδ,fun g hg hdg e => ?_⟩
  have same : EqOn f (turn θ f g) Kᶜ := by
    intro z hz
    simp [turn,hoff z hz]
  have hturn z : NiceAt (turn θ f g) z := by
    by_cases hz : z ∈ K
    · exact (share_nice (hθ z)).mix (hf z) (hg z hz)
    · exact (hf z).congr (same.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz))
  have hlt := hl _ hturn (fun z => by
    by_cases hz : z ∈ K
    · rw [turn,dist_mix_left (share_mem _)]
      exact ((mul_le_of_le_one_left dist_nonneg (share_mem _).2).trans (hdg z hz)).trans hd
    · rw [← same hz,dist_self]
      exact hb.le)
  have low : (e.mass f).real k ≤ (e.mass (turn θ g f)).real K := by
    rw [measureReal_def,e.congr hk.measurableSet (g:=turn θ g f) (fun z hz =>
      (hφ.one z hz).mono fun y hy => by simp [turn,θ,hy])]
    exact measureReal_mono (fun z hz => mem_of_mem_nhds (hkK z hz))
      (Store.mass_lt_top e hK (fun z hz =>
        (share_nice (hθ z)).mix (hg z hz) (hf z))).ne
  have hs := swap e (f Classical.ofNonempty) (p:=Patch.refl _) (subset_univ _) hK
    (fun z _ => hf z) hg hdg (fun z _ => hθ z) hoff
  replace hs := hs.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_self _ measureReal_nonneg) (by norm_num)))
  linarith only [hs,he,low,hlt,delta e hK.isClosed hf hturn same]

variable {R : Type} [TopologicalSpace R] [Surface R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R] [T2Space R]

lemma patch_gap {f : R → X} (o : X)
    {k K : Set R} (hk : IsCompact k) (hK : IsCompact K) (hkK : k ⊆ interior K)
    {p : Patch R Torus} (hp : K ⊆ p.source)
    (hf : ∀ z ∈ K, NiceAt f z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g, (∀ z ∈ K, NiceAt g z) → (∀ z ∈ K, dist (f z) (g z) ≤ δ) →
      ∀ e : Primitive X, (e.mass f).real k ≤ (e.mass g).real K + ε := by
  obtain ⟨F,hF,r⟩ := extend_one p hK hp hf o
  have rk := r.mono (hkK.trans interior_subset)
  obtain ⟨δ,hδ,h⟩ := local_gap hF (rk.compact hk) (r.compact hK) (by
    rintro _ ⟨z,hz,rfl⟩
    rw [← p.map_nhds_eq (rk.source hz)]
    rw [Filter.mem_map]
    exact mem_of_superset (mem_interior_iff_mem_nhds.mp (hkK hz)) (subset_preimage_image _ _)) hε
  refine ⟨δ,hδ,fun g hg hd e => ?_⟩
  obtain ⟨G,hG,s⟩ := extend_one p hK hp hg o
  rw [rk.real e.toCharge hk.measurableSet,s.real e.toCharge hK.measurableSet]
  refine h _ (fun z _ => hG z) ?_ e
  rintro _ ⟨z,hz,rfl⟩
  simpa [(r.germ z hz).eq_of_nhds,(s.germ z hz).eq_of_nhds] using hd z hz

variable {ι : Type*} {q : ι → Primitive X} {l : Filter ι} {e : Primitive X}
variable {g : ι → R → X} {f : R → X} {u : Set R}

lemma lsc (he : Converges q l e)
    (hu : IsOpen u)
    (hg : ∀ᶠ i in l, ∀ z ∈ u, NiceAt (g i) z) (hf : ∀ z ∈ u, NiceAt f z)
    (h : TendstoLocallyUniformlyOn g f l u) :
    e.mass f u ≤ liminf (fun i => (q i).mass (g i) u) l := by
  have := Surface.locallyCompact R
  apply measure_lsc_local hu
  intro x _
  obtain ⟨p,hp⟩ := patch_exists (T:=Torus) x
  refine ⟨_,p.source_mem_nhds hp, ?_⟩
  intro k w hk hw hkw hwu hwp
  obtain ⟨K,hK,hkK,hKw⟩ := exists_compact_between hk hw hkw
  have ku := hkw.trans hwu
  have hn := (Store.mass_lt_top e hk (fun z hz => hf z (ku hz))).ne
  have lim := (ENNReal.tendsto_toReal hn).comp (he.test _ hk.measurableSet
    (dir_mass_lt_top hk (fun z hz => hf z (ku hz))))
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  have an := (ha.trans_le le_top).ne
  obtain ⟨b,hb,hb'⟩ := exists_between ((ENNReal.toReal_lt_toReal an hn).mpr ha)
  have Ku := hKw.trans hwu
  obtain ⟨δ,hδ,hgap⟩ := patch_gap (f x) hk hK hkK (hKw.trans hwp)
    (fun z hz => hf z (Ku hz)) (sub_pos.mpr hb)
  refine le_liminf_of_le (h:=?_)
  filter_upwards [hg,lim.eventually (le_mem_nhds hb'),
    Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hu).mp h _ Ku hK) δ hδ] with i hi hb hd
  have nice z (hz : z ∈ K) := hi z (Ku hz)
  have low := hgap (g i) nice (fun z hz => (hd z hz).le) (q i)
  refine le_trans ((ENNReal.toReal_le_toReal an (Store.mass_lt_top (q i) hK nice).ne).mp ?_)
    (measure_mono hKw)
  rw [measureReal_def,measureReal_def] at low
  change b ≤ ((q i).mass f k).toReal at hb
  linarith only [hb,low]

/-! ### Contractive approximations -/

variable (he : Converges q l e)
    (hg : ∀ᶠ i in l, ∀ x y, dist (g i x) (g i y) ≤ dist (f x) (f y))
    (h : ∀ x, Tendsto (fun i => g i x) l (𝓝 (f x)))
include he hg h

lemma open_lower (hu : IsOpen u) (hf : ∀ z ∈ u, NiceAt f z)
    {a} (ha : a < e.mass f u) :
    ∀ᶠ i in l, a < (q i).mass (g i) u := by
  refine eventually_lt_of_lt_liminf (ha.trans_le (lsc he hu ?_ hf ?_))
  · exact hg.mono fun _ hi z hz => (hf z hz).of_dist_le (C:=1)
      (.of_forall fun _ => by rw [one_mul]; exact hi _ _)
  · rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    have h₃ : 0 < ε/3 := by positivity
    refine ⟨_, mem_nhdsWithin_of_mem_nhds
      ((hf x hx).continuousAt.preimage_mem_nhds (ball_mem_nhds _ h₃)), ?_⟩
    filter_upwards [hg, Metric.tendsto_nhds.mp (h x) _ h₃] with i hi hx y hy
    change dist (f y) (f x) < ε/3 at hy
    rw [dist_comm]
    refine (dist_triangle4 _ (g i x) (f x) _).trans_lt ?_
    rw [dist_comm (f x)]
    linarith [hi y x]

lemma lower (hu : MeasurableSet u) (hf : ∀ z ∈ u, NiceAt f z) (hb : (dir X).mass f u < ∞)
    {a} (ha : a < e.mass f u) :
    ∀ᶠ i in l, a < (q i).mass (g i) u := by
  have := Surface.locallyCompact R
  have : IsFiniteMeasure ((e.mass f).restrict u) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Store.bound e f u).trans_lt (ENNReal.mul_lt_top (by simp) hb)⟩
  obtain ⟨k,hku,hk,ha⟩ := hu.exists_lt_isCompact (μ:=(e.mass f).restrict u) (r:=a) (by simpa)
  rw [Measure.restrict_apply hk.measurableSet,inter_eq_self_of_subset_left hku] at ha
  obtain ⟨K,hK,hkK,hn⟩ := exists_compact_between hk isOpen_niceAt
    (fun z hz => hf z (hku hz))
  let μ := ((dir X).mass f).restrict K
  have : IsFiniteMeasure μ :=
    ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact dir_mass_lt_top hK (fun _ hz => hn hz)⟩
  obtain ⟨ε,hε,heps⟩ : ∃ ε > (0 : ℝ≥0∞), a + (ε+ε) < e.mass f k := by
    have hc : Continuous (fun ε => a + (ε+ε)) := by fun_prop
    exact ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ≥0∞))).and
      (mem_nhdsWithin_of_mem_nhds ((hc.tendsto 0).eventually
        (gt_mem_nhds (by simpa))))).exists
  obtain ⟨v,hkv,hv,-,hμ⟩ := hk.measurableSet.exists_isOpen_sdiff_lt
    (measure_ne_top μ k) hε.ne'
  let w := v ∩ interior K
  have hw : IsOpen w := hv.inter isOpen_interior
  have nw z (hz : z ∈ w) : NiceAt f z := hn (interior_subset hz.2)
  have low : a + (ε+ε) < e.mass f w :=
    heps.trans_le (measure_mono (subset_inter hkv hkK))
  filter_upwards [hg,open_lower he hg h hw nw low] with i hi hlo
  have hiμ : (dir X).mass (g i) (w \ u) ≤ ε := by
    unfold μ at hμ
    rw [Measure.restrict_apply (hv.measurableSet.diff hk.measurableSet)] at hμ
    refine (dir_le' (hw.measurableSet.diff hu) (fun z hz => nw z hz.1)
      (fun _ _ _ _ => hi _ _)).trans ((measure_mono ?_).trans hμ.le)
    exact fun z hz => ⟨⟨hz.1.1, fun he => hz.2 (hku he)⟩,interior_subset hz.1.2⟩
  rw [← measure_inter_add_sdiff w hu] at hlo
  by_contra! h
  refine hlo.not_ge (add_le_add ((measure_mono inter_subset_right).trans h)
    ((Store.bound _ _ _).trans ?_))
  rw [two_mul]
  exact add_le_add hiμ hiμ

lemma tendsto (hu : MeasurableSet u) (hf : ∀ z ∈ u, NiceAt f z)
    (hb : (dir X).mass f u < ∞) :
    Tendsto (fun i => (q i).mass (g i) u) l (𝓝 (e.mass f u)) := by
  refine tendsto_order.mpr ⟨fun _ => lower he hg h hu hf hb, fun b hlt => ?_⟩
  let w := ofMirror ⁻¹' u
  let F := f ∘ ofMirror
  let G i := g i ∘ ofMirror
  have fin : 2 * (dir X).mass f u < ∞ := ENNReal.mul_lt_top (by simp) hb
  have fin' : e.mass F w ≠ ∞ := by
    rw [← e.balance.eq] at fin
    exact (ENNReal.add_lt_top.mp fin).2.ne
  have lo : ∀ a, a < e.mass F w → ∀ᶠ i in l, a < (q i).mass (G i) w :=
    fun _ => lower (f:=F) (g:=G) (u:=w) he (hg.mono fun _ hi _ _ => hi _ _) (fun _ => h _) hu
      (fun _ hz => (niceAt_ofMirror ..).mpr (hf _ hz))
      ((dir_mass_mirror f u).trans_lt hb)
  have bd : 2 * (dir X).mass f u < b + e.mass F w := by
    rw [← e.balance.eq]
    exact ENNReal.add_lt_add_of_lt_of_le fin' hlt le_rfl
  have t : Tendsto (fun i => min (e.mass F w) ((q i).mass (G i) w)) l
      (𝓝 (e.mass F w)) :=
    tendsto_order.mpr ⟨fun a ha => (lo a ha).mono fun _ hi => lt_min ha hi,
      fun _ ha => .of_forall fun _ => (min_le_left ..).trans_lt ha⟩
  filter_upwards [hg,(t.const_add b).eventually (lt_mem_nhds bd)] with i hi he
  by_contra! h
  apply he.not_ge
  calc
    _ ≤ (q i).mass (g i) u + (q i).mass (G i) w := add_le_add h (min_le_right ..)
    _ = 2 * (dir X).mass (g i) u := (q i).balance.eq _ _
    _ ≤ _ := mul_le_mul_right (dir_le' hu hf (fun _ _ _ _ => hi ..)) 2

end Local
end Primitive
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
