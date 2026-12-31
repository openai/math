module

public import OAI.NumberTheory.Langlands.BLine.Access
public import OAI.NumberTheory.Langlands.BLine.HighBasic
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import OAI.NumberTheory.Langlands.BLine.Radius
import OAI.NumberTheory.Langlands.BLine.Trim

/-!
# Generic values

Peak on a punctured closed disk is the extension at its vertex.
Along the radius we can sample these values simultaneously via access,
also respecting any residual restrictions (in the classically continuous case).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BLine

open Filter Set Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [IsAlgClosed K] [CompleteSpace K]

/-- Access, finished by residual sampling in arbitrarily small neighborhoods. -/
def brush (x : BLine K) : Filter K :=
  x.access.bind (fun z => 𝓝 z ⊓ residual K)

lemma tendsto_bind {α β γ : Type*} [TopologicalSpace γ] {l : Filter α}
    {F : α → Filter β} {f : α → γ} {g : β → γ} {b : γ}
    (hf : Tendsto f l (𝓝 b)) (h : ∀ᶠ i in l, Tendsto g (F i) (𝓝 (f i))) :
    Tendsto g (l.bind F) (𝓝 b) := by
  intro S hS
  change ∀ᶠ z in l.bind F, g z ∈ S
  rw [eventually_bind]
  filter_upwards [h, hf.eventually (eventually_eventually_nhds.mpr hS)]
    with i hi hi' using hi.eventually hi'

lemma bind_neBot {α β : Type*} {l : Filter α} [l.NeBot] {F : α → Filter β}
    (h : ∀ i, (F i).NeBot) : (l.bind F).NeBot := by
  rw [Filter.neBot_iff, Ne, ← empty_mem_iff_bot]
  intro he
  obtain ⟨i, hi⟩ := ((eventually_bind (p := fun _ => False)).mp he).exists
  exact hi.exists.choose_spec

instance (x : BLine K) : x.brush.NeBot := by
  have (z : K) : (𝓝 z ⊓ residual K).NeBot :=
    inf_neBot_iff.mpr (fun _ hs _ ht =>
      mem_closure_iff_nhds.mp (dense_of_mem_residual ht z) _ hs)
  exact bind_neBot this

lemma brush_residual (x : BLine K) : x.brush ≤ residual K :=
  fun _ h => eventually_bind.mpr (Eventually.of_forall fun _ => mem_inf_of_right h)

lemma brush_pt (x : BLine K) : Tendsto pt x.brush (𝓝 x) :=
  tendsto_bind x.tendsto_pt_access
    (Eventually.of_forall fun _ => continuous_pt.continuousAt.mono_left inf_le_left)

lemma WPSHAt.tendsto_brush {x : BLine K} {f : K → ℝ} (hf : WPSHAt x f)
    (hc : ∀ᶠ z in x.cn, ContinuousAt f z) :
    Tendsto f x.brush (𝓝 (extend f x)) :=
  tendsto_bind hf.tendsto_access (x.access_le (hc.mono fun _ hz => hz.mono_left inf_le_left))

/-- Simultaneous access, residual and *inside* open disk, even for non-strict radius. -/
def fog (a : K) (r : ℝ) : Filter K :=
  (𝓝[<] r).bind (fun s => (gauss a s).brush)

instance (a : K) (r : ℝ) : (fog a r).NeBot :=
  bind_neBot (fun _ => inferInstance)

lemma fog_residual (a : K) (r : ℝ) : fog a r ≤ residual K :=
  fun _ h => eventually_bind.mpr (Eventually.of_forall fun _ => brush_residual _ h)

lemma fog_pt (a : K) (r : ℝ) : Tendsto pt (fog a r) (𝓝 (gauss a r)) :=
  tendsto_bind ((continuous_gauss a).continuousAt.mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall fun _ => brush_pt _)

lemma fog_dist (a : K) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z => dist z a) (fog a r) (𝓝[<] r) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [hr.le] using tendsto_iff.mp (fog_pt a r) a
  · rw [fog, eventually_bind]
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hr)] with s hs hs'
    exact (tendsto_iff.mp (brush_pt _) a).eventually
      (eventually_lt_nhds ((gauss_self a hs'.le).trans_lt hs))

lemma WPSHAt.tendsto_fog {a : K} {r : ℝ} {f : K → ℝ} (hf : WPSHAt (gauss a r) f)
    (hc : ∀ᶠ z in (gauss a r).cn, ContinuousAt f z) :
    Tendsto f (fog a r) (𝓝 (extend f (gauss a r))) := by
  refine tendsto_bind (hf.continuousAt_expand.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [((continuous_gauss a).continuousAt.mono_left nhdsWithin_le_nhds).eventually
    (hf.eventually.and (eventually_cn hc))] with s hs
    using hs.1.tendsto_brush hs.2

omit [IsAlgClosed K] [CompleteSpace K] in
/-- Approach the radius avoiding it. -/
lemma tendsto_pt_of_miss {a : K} {r : ℝ} {l : Filter K}
    (h : Tendsto (fun z => dist z a) l (𝓝[≠] r)) :
    Tendsto pt l (𝓝 (gauss a r)) := by
  apply tendsto_iff.mpr
  intro b
  rw [gauss_apply, max_comm]
  refine ((tendsto_nhds_of_tendsto_nhdsWithin h).max tendsto_const_nhds).congr' ?_
  have he : ∀ᶠ z in l, dist z a ≠ dist a b := by
    rcases eq_or_ne r (dist a b) with rfl | hn
    · exact h.eventually eventually_mem_nhdsWithin
    · exact (tendsto_nhds_of_tendsto_nhdsWithin h).eventually (eventually_ne_nhds hn)
  filter_upwards [he] with z hz using
    (IsUltrametricDist.dist_eq_max_of_dist_ne_dist z a b hz).symm

namespace Scale

variable (s : Scale) {b c : ℝ} {f : K → ℝ}

lemma continuous_rad : Continuous s.rad :=
  Real.continuous_exp.comp (continuous_id'.neg.div_const _)

omit [IsAlgClosed K] [CompleteSpace K] in
lemma gauss_mem (hc : b < c) : gauss 0 (s.rad c) ∈ (s.band b : Set (BLine K)) := by
  refine ⟨(s.rad_pos c).trans_eq (gauss_self _ (s.rad_pos c).le).symm, ?_⟩
  rw [v, gauss_self _ (s.rad_pos c).le, dep_rad]
  exact hc

omit [IsAlgClosed K] [CompleteSpace K] in
lemma collar_exists {S : Set K} (hS : S ∈ (gauss 0 (s.rad c)).cn) :
    ∃ a > c, ∀ z : K, pt z ∈ s.band c → s.v (pt z) < a → z ∈ S := by
  let l := comap (fun z : K => dist z 0) (𝓝[≠] s.rad c)
  have ht : Tendsto pt l (𝓝 (gauss 0 (s.rad c))) :=
    tendsto_pt_of_miss tendsto_comap
  have hm : S ∈ l := (map_le_iff_le_comap.mp ht) hS
  obtain ⟨T,hT,sub⟩ := hm
  obtain ⟨ε,e,hε⟩ := Metric.mem_nhdsWithin_iff.mp hT
  obtain ⟨a,ha,ha'⟩ := (frequently_gt_nhds c).and_eventually
    (s.continuous_rad.continuousAt.eventually
      (eventually_gt_nhds (sub_lt_self (s.rad c) e))) |>.exists
  refine ⟨a,ha,fun z hz he => sub (hε ?_)⟩
  have hu : dist z 0 < s.rad c := lt_of_not_ge (fun hn =>
    hz.2.not_ge ((s.dep_le (s.rad_pos c) hn).trans_eq (s.dep_rad _)))
  have hl : s.rad a < dist z 0 := lt_of_not_ge (fun hn =>
    he.not_ge ((s.dep_rad _).symm.trans_le (s.dep_le hz.1 hn)))
  refine ⟨?_, hu.ne⟩
  rw [Metric.mem_ball, dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hu),
    sub_lt_comm]
  exact ha'.trans hl

omit [CompleteSpace K] in
lemma gauss_cont (hc : b < c) (hf : WPSHOn (s.band b) f) :
    ContinuousAt (fun t => extend f (gauss 0 (s.rad t))) c :=
  ((hf _ (s.gauss_mem hc)).continuousAt_expand).comp s.continuous_rad.continuousAt

lemma gauss_upper (hc : b < c) (hf : WPSHOn (s.band b) f)
    (hb : ∃ M, ∀ z : K, pt z ∈ s.band b → f z ≤ M)
    (z : K) (hz : pt z ∈ s.band b) (he : c ≤ s.v (pt z)) :
    f z ≤ extend f (gauss 0 (s.rad c)) := by
  apply ge_of_tendsto ((s.gauss_cont hc hf).mono_left (nhdsWithin_le_nhds (s := Iio c)))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hc),
    eventually_mem_nhdsWithin] with d hd hd'
  let C := extend f (gauss 0 (s.rad d))
  have hS := s.band_anti (K := K) hd.le
  apply sub_nonpos.mp
  apply s.band_max (g := fun y => f y - C) (b := d) _ _ _ z ⟨hz.1, lt_of_lt_of_le hd' he⟩
  · intro x hx
    exact (hf x (hS hx)).add (wpshAt_const (-C))
  · obtain ⟨M,hm⟩ := hb
    exact ⟨M-C, fun z hz => sub_le_sub_right (hm _ (hS hz)) _⟩
  · intro ε e
    exact s.collar_exists
      ((((hf _ (s.gauss_mem hd)).boundedAt).eventually_lt
        (lt_add_of_pos_left C e)).mono fun _ h => sub_le_iff_le_add.mpr h.le)

lemma fog_v (c : ℝ) :
    Tendsto (fun z => s.v (pt z)) (fog (0 : K) (s.rad c)) (𝓝[>] c) := by
  have h := fog_pt (0 : K) (s.rad c)
  have he := gauss_self (0 : K) (s.rad_pos c).le
  have hp := (s.rad_pos c).trans_eq he.symm
  apply tendsto_nhdsWithin_iff.mpr
  have hv : s.v (gauss (0 : K) (s.rad c)) = c := by rw [v, he, dep_rad]
  constructor
  · simpa only [hv, Function.comp_def] using (s.cont hp).tendsto.comp h
  · filter_upwards [(fog_dist (0 : K) (s.rad_pos c)).eventually eventually_mem_nhdsWithin,
      (tendsto_iff.mp h 0).eventually (eventually_gt_nhds hp)] with z hz hp
    exact (s.dep_rad _).symm.trans_lt (s.dep_lt hp hz)

lemma fog_band (hc : b < c) :
    ∀ᶠ z in fog (0 : K) (s.rad c), pt z ∈ s.band b :=
  (fog_pt ..).eventually ((s.isOpen_band b).mem_nhds (s.gauss_mem hc))

lemma tendsto_fog (hc : b < c) (hf : WPSHOn (s.band b) f)
    (hcont : ∀ z, pt z ∈ s.band b → ContinuousAt f z) :
    Tendsto f (fog 0 (s.rad c)) (𝓝 (extend f (gauss 0 (s.rad c)))) := by
  refine (hf _ (s.gauss_mem hc)).tendsto_fog ?_
  filter_upwards [tendsto_pt_cn _ ((s.isOpen_band b).mem_nhds
    (s.gauss_mem hc))] with z hz using hcont z hz

end Scale
end OAI.NumberTheory.Langlands.BLine
