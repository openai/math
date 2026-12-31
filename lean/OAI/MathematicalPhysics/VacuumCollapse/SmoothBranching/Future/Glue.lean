module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureFull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import Mathlib.Analysis.ODE.ExistUnique
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Topology.Algebra.Module.Cardinality
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalHorizon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Vacuum branching in patches; gluing the futures

For "Smooth futures" (proofs An2–An3). At any smooth horizon point we get
a lab for inserting new futures (`exists_ready`); also allowing Λ.

Here is the domain-of-dependence geometry needed in the experiments.
For vacuum propagation we use a simple wide cone with coercive walls. For pre-side
agreement we compare with the mother metric, using *its* causal structure (that of
the mother); this is crucial at the null sheet itself, yielding in turn the sheet
condition needed on the new metrics.

Then we arrange and paste the tiles in which we do branching, establishing
the basic geometry of the new futures.
`Tile`, `Quilt`, `Quilt.family`, `Quilt.good` are the main interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff

section
open SmoothBranching.Extensions
open scoped RealArith
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Wide cone -/

namespace Zone
open Cone.Extensions
open PDE

/-- Elementary cone properties used in propagation, available uniformly
near Minkowski. -/
public structure Nice (g : Mat 4 4) : Prop where
  sliced : Sliced g
  vertical : (Cone.ofSlice g).time (Pi.single 0 1)
  speed : ∀ v, (Cone.ofSlice g).causal v → ‖v‖ ≤ 2 * (v 0)

public lemma Nice.mono {m : Mat 4 4} (h : Nice m) (hnull : bil m⁻¹ ν ν = 0) :
    (Cone.ofSlice m).mono ν := by
  refine (h.sliced.good.mono_iff_bil h.vertical).mpr ⟨hnull.le, ?_⟩
  rw [ν_dotProduct, depth, Pi.single_eq_same, Pi.single_eq_of_ne (by decide)]
  exact add_nonneg zero_le_one le_rfl

variable {τ a b : ℝ} {g : V 4 → Mat 4 4} {p : V 4}

/-- A double truncated cone with walls faster than light. -/
def dome (τ : ℝ) (I : Set ℝ) : Set (V 4) :=
  slab I ∩ {p | ‖p‖ + 2 * |p 0| ≤ 200 * τ}

lemma dome_mono {I J : Set ℝ} (h : I ⊆ J) : dome τ I ⊆ dome τ J :=
  fun _ hp => ⟨h hp.1, hp.2⟩

lemma dome_bound {I : Set ℝ} (hp : p ∈ dome τ I) : ‖p‖ ≤ 200 * τ :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) (abs_nonneg _))).trans hp.2

lemma isCompact_dome : IsCompact (dome τ (Icc a b)) := by
  refine (isCompact_closedBall (0 : V 4) (200 * τ)).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_le (continuous_norm.add (continuous_const.mul (continuous_apply 0).abs))
        continuous_const)
  · intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    exact dome_bound hp

lemma box_subset_dome : box 100 τ ⊆ dome τ (window τ) := by
  intro p hp
  have ht : |p 0| ≤ 2 * τ :=
    abs_le.mpr ⟨by rarith [hp.1.1, hp.1.2], hp.1.2.le⟩
  have hτ := pos_of_mem_window hp.1
  have hn := norm_le_of_coord (ht.trans (by rarith [hτ])) hp.2.le
  exact ⟨hp.1, show ‖p‖ + 2 * |p 0| ≤ 200 * τ by rarith [hn, ht, hτ]⟩

lemma dome_subset_box : dome τ (window τ) ⊆ box 300 τ := by
  intro p hp
  exact ⟨hp.1, ((norm_sp_le p).trans (dome_bound hp)).trans_lt
    (by rarith [pos_of_mem_window hp.1])⟩

private lemma small_step (hn : Nice (g p)) (v : V 4)
    (ht : 0 < v 0) (hv : bil (g p) v v < 0) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < (h • v) 0 ∧ (h • v) 0 < r ∧ ‖h • v‖ ≤ 2 * (h • v) 0 := by
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr ht)] with h hh
  rcases hh with ⟨hh, hh'⟩
  refine ⟨mul_pos hh ht, (lt_div_iff₀ ht).mp hh', ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hh.le, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hn.speed v (hn.sliced.good.causal_of_time ⟨hv, ht⟩)) hh.le

private lemma dome_pastStep (hn : Nice (g p)) (ha : a ≤ 0)
    (hp : p ∈ dome τ (Icc a b)) (h : 0 < p 0) : PastStep g (dome τ (Icc a b)) p := by
  intro v ht hv
  filter_upwards [small_step hn v ht hv _ h] with s hw
  generalize s • v = w at hw ⊢
  have hw' : 0 < p 0 - w 0 := sub_pos.mpr hw.2.1
  refine ⟨⟨ha.trans hw'.le, (sub_le_self _ hw.1.le).trans hp.1.2⟩, ?_⟩
  change ‖p - w‖ + 2 * |p 0 - w 0| ≤ _
  have hp' : ‖p‖ + 2 * |p 0| ≤ _ := hp.2
  rw [abs_of_pos h] at hp'
  rw [abs_of_pos hw']
  rarith [hp', hw.2.2, norm_sub_le p w]

private lemma dome_futureStep (hn : Nice (g p)) (hb : 0 ≤ b)
    (hp : p ∈ dome τ (Icc a b)) (h : p 0 < 0) : FutureStep g (dome τ (Icc a b)) p := by
  intro v ht hv
  filter_upwards [small_step hn v ht hv _ (neg_pos.mpr h)] with s hw
  generalize s • v = w at hw ⊢
  have hw' : p 0 + w 0 < 0 := by rarith [hw.2.1]
  refine ⟨⟨hp.1.1.trans (le_add_of_nonneg_right hw.1.le), hw'.le.trans hb⟩, ?_⟩
  change ‖p + w‖ + 2 * |p 0 + w 0| ≤ _
  have hp' : ‖p‖ + 2 * |p 0| ≤ _ := hp.2
  rw [abs_of_neg h] at hp'
  rw [abs_of_neg hw']
  rarith [hp', hw.2.2, norm_add_le p w]

lemma depends_dome (hn : ∀ p ∈ slab (window τ), Nice (g p)) :
    Depends g (dome τ (window τ)) {p | p 0 = 0} := by
  intro p hp
  have hs : uIcc 0 (p 0) ⊆ window τ :=
    ordConnected_Ioo.uIcc_subset (zero_mem_window (pos_of_mem_window hp.1)) hp.1
  refine ⟨_, isCompact_dome, ⟨right_mem_uIcc, hp.2⟩, dome_mono hs, 0, ?_⟩
  intro q hq
  have hnice := hn q (hs hq.1)
  rcases lt_trichotomy 0 (q 0) with h | h | h
  · exact .inl (.inl ⟨h, dome_pastStep hnice (min_le_left ..) hq h⟩)
  · exact .inr h.symm
  · exact .inl (.inr ⟨h, dome_futureStep hnice (le_max_left ..) hq h⟩)

lemma eventually_eta_nice : ∀ᶠ m in 𝓝 (eta 4), m.IsSymm → Nice m := by
  have hneg : ∀ᶠ m in 𝓝 (eta 4), m 0 0 < 0 :=
    (tendsto_id.matrix_elem 0 0).eventually_lt tendsto_const_nhds
      (by rw [eta_zero]; exact neg_one_lt_zero)
  filter_upwards [(sliced_eta 4).eventually_symm, hneg, eventually_eta_speed one_lt_two]
    with m h hm hs hsymm
  refine ⟨h hsymm, ⟨?_, ?_⟩, ?_⟩
  · rw [bil_single]; exact hm
  · rw [Pi.single_eq_same]; exact zero_lt_one
  · intro v hv
    obtain ⟨hv, ht⟩ := (h hsymm).causal_iff.mp hv
    simpa only [abs_of_nonneg ht] using hs v hv

lemma nearFlat_nice (hτ : τ < 1 / 2) :
    NearFlat (fun g => ∀ p ∈ slab (window τ), Nice (g p)) := by
  intro ι l g hg htends
  have hsub : Icc (-τ) (2 * τ) ⊆ wide := Icc_subset_Ioo (by rarith [hτ]) (by rarith [hτ])
  let K := txCLE 3 '' (Icc (-τ) (2 * τ) ×ˢ cube)
  have hc : IsCompact K :=
    (isCompact_Icc.prod isCompact_cube).image (txCLE 3).continuous
  have hk : K ⊆ slab wide := by
    rintro _ ⟨_, hx, rfl⟩
    exact hsub hx.1
  have hev : ∀ᶠ z in l ×ˢ 𝓝ˢ K, (g z.1 z.2).IsSymm → Nice (g z.1 z.2) :=
    hc.mem_prod_nhdsSet_of_forall fun p hp =>
      (htends p (hk hp)).tendsto.eventually eventually_eta_nice
  filter_upwards [hg, hev.curry] with i hgi hevi
  intro p hp
  have ht : p 0 ∈ Icc (-τ) (2 * τ) := Ioo_subset_Icc_self hp
  obtain ⟨y, hy, heq⟩ := (hgi.per _ (hsub ht)).exists_mem_cube (sp p)
  change g i (tx (p 0) y) = g i (tx (p 0) (sp p)) at heq
  rw [tx_sp] at heq
  rw [← heq]
  have hty : tx (p 0) y ∈ K := ⟨(_, y), ⟨ht, hy⟩, rfl⟩
  exact hevi.self_of_nhdsSet _ hty (hgi.symm _ (hk hty))

/-! ## Propagation -/

open PDE.Ein

def Want (τ : ℝ) (g : V 4 → Mat 4 4) : Prop :=
  (∀ p ∈ slab (window τ), Nice (g p)) ∧ (Sheet 100 τ g → HasTubes τ g) ∧
    (Optical 100 τ g → HasDeepTubes τ g)

variable {Λ : ℝ} {m : V 4 → Mat 4 4} {σ : V 4 → Settings}

lemma Valid.cd (hg : Valid τ Λ m (Want τ) σ g) (hτ : τ < 1 / 2) :
    ContDiffOn ℝ ∞ g (slab (window τ)) :=
  hg.wide.cd.mono fun _ hp => window_subset_wide hτ.le hp

private lemma cd_lower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {k : ℕ∞ω}
    (hf : ContDiffOn ℝ ∞ f (slab (window τ))) (hk : k ≤ ∞) (hp : p ∈ slab (window τ)) :
    ContDiffAt ℝ k f p :=
  (hf.contDiffAt ((isOpen_slab isOpen_window).mem_nhds hp)).of_le hk

section Propagation

variable [Ein.Evolution] (hτ : τ < 1 / 2) (hσ : S (window τ) univ σ)
include hτ hσ

lemma Valid.propagate (hg : Valid τ Λ m (Want τ) σ g) (hp : p ∈ box 100 τ) :
    C σ g p = 0 ∧ grad (C σ g) p = 0 ∧ Coord.ricci g p = Λ • g p := by
  refine Evolution.vanish Λ
    (fun _ h => cd_lower hσ.cd (by decide) h.1)
    (fun _ h => cd_lower (hg.cd hτ) (by decide) h.1)
    ?_ ?_ (depends_dome hg.pred.1) ?_ p (box_subset_dome hp)
  · intro q hq
    filter_upwards [(isOpen_slab isOpen_window).mem_nhds hq.1] using hg.sliced
  · intro q hq
    filter_upwards [isOpen_box.mem_nhds (dome_subset_box hq)] using hg.reduced
  · exact fun q hq => hg.gauge _ (dome_subset_box hq.1) hq.2

lemma Valid.copies (hg : Valid τ Λ m (Want τ) σ g)
    (hp : p ∈ copies4 (box 100 τ)) : FΛ Λ σ g p = 0 ∧ C σ g p = 0 := by
  have hper := hg.wide.per.mono (window_subset_wide hτ.le)
  obtain ⟨n, hn⟩ := hp
  have ht : p ∈ slab (window τ) := (add_latt4_mem_slab n).mp hn.1
  have eσ := hσ.per.eventuallyEq isOpen_window ht n
  have eg := hper.eventuallyEq isOpen_window ht n
  rw [← FΛ_congr Λ eσ eg, FΛ_translate, ← C_congr eσ eg, C_translate]
  exact ⟨hg.reduced _ (box_mono (by rarith) hn), (hg.propagate hτ hσ hn).1⟩

/-- Uniqueness forward from a portion of the seam. Truncate the wide
cone also by a causal plane, for the reference solution. -/
lemma Valid.cut (hg : Valid τ Λ m (Want τ) σ g)
    {g' : V 4 → Mat 4 4} (hg' : Valid τ Λ m (Want τ) σ g')
    {l : V 4} (hp : p ∈ box 100 τ) (ht : 0 ≤ p 0) (hc : l ⬝ᵥ p ≤ b)
    (hmono : ∀ x ∈ dome τ (Icc 0 (p 0)), (Cone.ofSlice (g x)).mono l)
    (hinit : ∀ x ∈ box 300 τ, x 0 = 0 → l ⬝ᵥ x ≤ b →
      g x = g' x ∧ grad g x = grad g' x) :
    g p = g' p := by
  have hs : Icc 0 (p 0) ⊆ window τ :=
    Icc_subset_Ioo (zero_mem_window (pos_of_mem_window hp.1)).1 hp.1.2
  let K := dome τ (Icc 0 (p 0)) ∩ {x | l ⬝ᵥ x ≤ b}
  have sub : K ⊆ box 300 τ := fun _ hx => dome_subset_box (dome_mono hs hx.1)
  have dep : Depends g K {x | x 0 = 0} := by
    apply Depends.forward (isCompact_dome.inter_right (isClosed_le
      (continuous_const.dotProduct continuous_id') continuous_const))
    intro x hx
    rcases hx.1.1.1.lt_or_eq with h | h
    · have hn := hg.pred.1 x (sub hx).1
      refine Or.inl ((dome_pastStep hn le_rfl hx.1 h).inter ?_)
      intro v ht hv
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hpos := hmono x hx.1 v (hn.sliced.good.causal_of_time ⟨hv, ht⟩)
      exact (sub_le_self _ (mul_nonneg (le_of_lt hr) hpos)).trans hx.2
    · exact Or.inr h.symm
  exact (Evolution.unique Λ
    (fun _ h => cd_lower hσ.cd (by decide) (sub h).1)
    (fun _ h => cd_lower (hg.cd hτ) (by decide) (sub h).1)
    (fun _ h => cd_lower (hg'.cd hτ) (by decide) (sub h).1)
    (fun _ h => hg.sliced _ (sub h).1)
    (fun _ h => hg'.sliced _ (sub h).1)
    (fun _ h => (hg.reduced _ (sub h)).trans (hg'.reduced _ (sub h)).symm)
    dep (fun x h => hinit x (sub h.1) h.2 h.1.2)
    p ⟨⟨⟨ht, le_rfl⟩, (box_subset_dome hp).2⟩, hc⟩).1

lemma Valid.runs (hg : Valid τ Λ m (Want τ) σ g) (hm : Valid τ Λ m (Want τ) σ m)
    (ho : Optical 300 τ m) : Runs τ Λ m g := by
  refine ⟨Lor.einstein_flat.mpr ⟨?_, fun _ hp => (hg.propagate hτ hσ hp).2.2⟩,
    fun _ hp => (hg.pred.1 _ hp.1).speed, fun p hp ht hd => ?_⟩
  · exact Lor.regular_ofSlice (fun _ hp => hg.sliced _ hp.1) isOpen_box
      ((hg.cd hτ).mono fun _ hp => hp.1)
  · rw [← ν_dotProduct] at hd
    refine (hm.cut hτ hσ hg hp ht hd ?_ ?_).symm
    · have hs := ordConnected_Ioo.out (zero_mem_window (pos_of_mem_window hp.1)) hp.1
      intro x hx
      have hb := dome_subset_box (dome_mono hs hx)
      exact (hm.pred.1 x hb.1).mono (ho x hb)
    · intro x hx h0 hd
      rw [ν_dotProduct] at hd
      obtain ⟨e, e'⟩ := hg.pre x hx h0 hd
      exact ⟨e.symm, e'.symm⟩

end Propagation

open Controls

public lemma Trial.tends_cone {P} (t : Trial τ Λ m P)
    {v : t.u.Space} (hv : v ∈ t.u.inner) (hp : p ∈ slab (window τ)) :
    Tendsto (fun z => Cone.ofSlice (t.a.g z.1.val z.2))
      (𝓝 v ×ˢ 𝓝 p) (𝓝 (Cone.ofSlice (t.a.g v.val p))) := by
  refine (t.a.tends_g hv tendsto_id p hp).tendsto.cone_ofSlice
    ((t.valid (inner_small hv)).sliced p hp) ?_
  filter_upwards [near_small hv tendsto_fst, tendsto_snd.eventually
    ((isOpen_slab isOpen_window).mem_nhds hp)] with _ h h'
  exact ((t.valid h).sliced _ h').isSymm

/-- The barrier can also be used near the mother, with a
slight tilt. This is for the triangular prescription argument,
where we need agreement including at some positive depths.

`b`: level on the seam; `a < b`: level we want at observations.
-/
lemma Trial.tilted [Ein.Evolution] (t : Trial τ Λ m (Want τ))
    (hτ : τ < 1 / 2) (ht : 0 < τ) (ho : Optical 300 τ m)
    (hb : b ∈ Icc (0 : ℝ) (1 / 8)) (ha : a < b) :
    ∀ᶠ vw : t.u.Space × t.u.Space in 𝓝 (0, 0),
      vw.1.val - vw.2.val ∈ raised b →
      ∀ p ∈ patch τ, depth p ≤ a → t.a.g vw.1.val p = t.a.g vw.2.val p := by
  let u := 3 * τ / 2
  have hu : 0 < u := by unfold u; positivity
  let δ := (b - a) / u
  have hδ : 0 < δ := div_pos (sub_pos.mpr ha) hu
  let l := ν + δ • Pi.single 0 1
  have val (p) : l ⬝ᵥ p = depth p + δ * p 0 := by
    unfold l
    rw [add_dotProduct, ν_dotProduct, smul_dotProduct, single_one_dotProduct, smul_eq_mul]
  have sub : Icc 0 u ⊆ window τ :=
    Icc_subset_Ioo (by rarith [ht]) (by unfold u; rarith [ht])
  have ev : ∀ᶠ z in 𝓝 (0 : t.u.Space) ×ˢ 𝓝ˢ (dome τ (Icc 0 u)),
      (Cone.ofSlice (t.a.g z.1.val z.2)).temporal l := by
    refine isCompact_dome.mem_prod_nhdsSet_of_forall fun p hp => ?_
    have hb := dome_subset_box (dome_mono sub hp)
    refine (t.tends_cone zero_mem_inner hb.1).eventually_temporal tendsto_const_nhds ?_
    change (Cone.ofSlice (t.a.g 0 p)).temporal l
    rw [t.base]
    have hn := t.mom.pred.1 p hb.1
    exact (hn.mono (ho p hb)).add_temporal (hn.sliced.temporal.smul hδ)
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst.eventually ev.curry,
    near_small zero_mem_inner tendsto_fst, near_small zero_mem_inner tendsto_snd]
    with vw he hv hw hdiff p hp hd
  have hu' : p 0 ≤ u := by
    have h : dist (p 0) (center τ 0) < τ / 2 := (dist_le_pi_dist ..).trans_lt hp
    rw [center, tx_zero, Real.dist_eq] at h
    unfold u
    rarith [(abs_lt.mp h).2]
  have hl : l ⬝ᵥ p ≤ b := by
    rw [val]
    have h : δ * u = b - a := div_mul_cancel₀ _ hu.ne'
    rarith [hd, h, mul_le_mul_of_nonneg_left hu' hδ.le]
  refine (t.valid hv).cut hτ t.σ_ok (t.valid hw) (patch_subset_box (by rarith) hp)
    (time_pos_of_mem_patch hp).le hl ?_ ?_
  · intro x hx
    exact (he.self_of_nhdsSet x (dome_mono (Icc_subset_Icc_right hu') hx)).mono
  · intro x hx h0 hl
    rw [val, h0, mul_zero, add_zero] at hl
    exact t.agree hb hv hw hdiff x hx h0 hl

end Zone

/-! ## Labs -/

open Zone Controls PDE PDE.Ein

namespace BoxLab

@[expose] public section
variable {R : TrialSet} {S : Scene} (s : BoxLab R S)

abbrev E := s.trial.u.Space
abbrev U := s.trial.u.inner

/-- The solution in normalized coordinates. -/
def g (v : s.E) := s.trial.a.g v.val

lemma open_U : IsOpen s.U := inner_open
lemma zero_mem : 0 ∈ s.U := zero_mem_inner
lemma base : s.g 0 = s.m := s.trial.base
lemma run {v} (hv : v ∈ s.U) :
    Runs s.τ (S.Λ * s.r ^ 2) s.m (s.g v) := s.runs _ (inner_small hv)

/-- Extra quantitative and optical features needed to do branching:
* null structure on all levels for the mother solution;
* tubes (needed to carry packets);
* residual vanishing even on the periodic copies of the box;
* triangular dependence on control near zero.
Use control in the open set U. -/
structure Ready : Prop where
  scene : S.Basic
  optical : Optical 300 s.τ s.m
  deep : HasDeepTubes s.τ s.m
  tubes {v} : v ∈ s.U → HasTubes s.τ (s.g v)
  nice {v} : v ∈ s.U → ∀ p ∈ slab (window s.τ), Nice (s.g v p)
  copies {v} : v ∈ s.U → ∀ p ∈ copies4 (box 100 s.τ), s.trial.a.R (s.g v) p = 0
  tilted {a b : ℝ} : a < b → b ∈ Icc (0 : ℝ) (1 / 8) →
    ∀ᶠ vw : s.E × s.E in 𝓝 (0, 0), vw.1.val - vw.2.val ∈ raised b →
      ∀ p ∈ patch s.τ, depth p ≤ a → s.g vw.1 p = s.g vw.2 p

/-- A ready lab can be obtained at any point. -/
theorem exists_ready [CurvatureAPI] [Ein.Evolution] [TubeAPI] [TubePlusAPI]
    (hr : Supplies R) (hs : S.Basic) {x : S.N} (hx : x ∈ S.H) :
    ∃ s : BoxLab R S, s.Ready ∧ s.x = x := by
  -- Choose the box size, in normalized units.
  obtain ⟨τ, get, tubes, deep, hτ, tiny⟩ := (hr.and (TubeAPI.tubes.and (TubePlusAPI.deep.and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2000 by rarith))))).exists
  have small : τ < 1 / 2 := by rarith [tiny]
  -- Set up the trial with the required properties.
  obtain ⟨m, r, htends, htends', hm⟩ :=
    normalize hs.einstein hs.panels (hs.horizon hx) hx hτ tiny
  have hw : NearFlat (Want τ) := fun hg ht =>
    (nearFlat_nice small hg ht).and ((tubes hg ht).and (deep hg ht))
  obtain ⟨n, t, ht⟩ := (get _ _ (fun i => (hm i).1) htends htends' hw).exists
  obtain ⟨mother, optical, e, zoom⟩ := hm n
  -- Propagation applies on the whole box; this gives a lab.
  let s : BoxLab R S := {
    x, τ, e
    r := r n
    m := m n
    pos := hτ
    tiny, mother, zoom
    prop := Want τ
    trial := t
    cert := ht
    runs := fun _ hv => (t.valid hv).runs small t.σ_ok t.mom optical
  }
  have good {v} (hv : v ∈ s.U) := t.valid (inner_small hv)
  have ho : Optical 100 τ (m n) := fun p hp => optical p (box_mono (by rarith) hp)
  refine ⟨s, ⟨hs, optical, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact t.mom.pred.2.2 ho
  · intro v hv
    have sh : Sheet 100 s.τ (s.g v) := by
      intro p hp ht hd
      rw [(s.run hv).pre p hp ht hd.le]
      exact ho p hp
    exact (good hv).pred.2.1 sh
  · exact fun hv => (good hv).pred.1
  · intro v hv p hp
    obtain ⟨h, h'⟩ := (good hv).copies small t.σ_ok hp
    rw [s.trial.residual]
    exact Prod.ext h h'
  · exact fun h hb => t.tilted small hτ optical hb h

/-! ## Patch geometry -/

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-- Metric in the box, in physical units. -/
def localG (v : s.E) : Lor (flat 4) := (Lor.ofSlice (s.g v)).scale (s.r ^ 2)

lemma square_pos : 0 < s.r ^ 2 := sq_pos_of_pos s.zoom.pos

lemma iso (v : s.E) :
    (s.metric v).IsoEmb (s.localG v) ∞ s.e.source (box 100 s.τ) s.e where
  isOpen := s.e.open_source
  mapsTo := s.zoom.maps
  cd := by simpa using s.zoom.chart.cdOn
  cone := fun _ _ => rfl
  det := fun _ => (s.zoom.chart.of_le (by decide)).det_jac_ne
  injOn := s.e.injOn

lemma local_einstein {v} (hv : v ∈ s.U) :
    (s.localG v).Einstein S.Λ ∞ (box 100 s.τ) := by
  have h := (s.run hv).einstein.scale s.square_pos
  rw [mul_div_cancel_right₀ _ s.square_pos.ne'] at h
  exact h

lemma metric_base : EqOn (s.metric 0).cone S.g.cone s.e.source :=
  fun _ hx => s.zoom.agree hx (congrFun s.base _)

lemma iso_base : S.g.IsoEmb (s.localG 0) ∞ s.e.source (box 100 s.τ) s.e :=
  (s.iso 0).congr_cone s.metric_base.symm fun _ _ => rfl

lemma Ready.metric_einstein [CurvatureAPI] {s : BoxLab R S} (h : s.Ready) {v} (hv : v ∈ s.U) :
    (s.metric v).Einstein S.Λ ∞ s.e.source :=
  (s.iso v).einstein (by decide) (s.local_einstein hv) h.scene.einstein.reg₂

variable {y : S.N} {v : s.E}

lemma open_foot : IsOpen s.foot :=
  s.e.isOpen_inter_preimage isOpen_patch

lemma sub : s.foot ⊆ S.P := fun _ hy => s.zoom.sub hy.1

lemma mem_foot : s.x ∈ s.foot :=
  ⟨s.zoom.mem, show s.e s.x ∈ _ from s.zoom.center.symm ▸ center_mem_patch s.pos⟩

lemma mem_H : s.x ∈ S.H :=
  (s.zoom.panel _ s.zoom.mem).mpr (s.zoom.center.symm ▸ depth_center _)

/-- Signed depth on the chart. -/
def level (y : S.N) := depth (s.e y)

/-- Box time. -/
def seat (y : S.N) := s.e y 0

lemma side (hy : y ∈ s.foot) : y ∈ S.M ↔ s.level y < 0 :=
  s.zoom.side _ hy.1

lemma panel (hy : y ∈ s.foot) : y ∈ S.H ↔ s.level y = 0 :=
  s.zoom.panel _ hy.1

def depthL : V 4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ) + (ContinuousLinearMap.proj 1 : V 4 →L[ℝ] ℝ)

lemma map_level (hy : y ∈ s.foot) :
    map s.level (𝓝 y) = 𝓝 (s.level y) := by
  have ho : IsOpenMap depth :=
    depthL.isOpenMap (fun t => ⟨tx t 0, by change t + 0 = t; exact add_zero t⟩)
  change map (depth ∘ s.e) _ = _
  rw [← map_map, s.e.map_nhds_eq hy.1]
  exact ho.map_nhds_eq continuous_depth.continuousAt

lemma closure_side (hy : y ∈ s.foot) :
    y ∈ closure S.M ↔ s.level y ≤ 0 := by
  rw [mem_closure_iff_frequently]
  have h : ∀ᶠ z in 𝓝 y, z ∈ S.M ↔ s.level z ∈ Iio 0 :=
    eventually_of_mem (s.open_foot.mem_nhds hy) fun _ hz => s.side hz
  rw [frequently_congr h,
    ← frequently_map (m := s.level) (P := fun x => x ∈ Iio 0),
    s.map_level hy, ← mem_closure_iff_frequently, closure_Iio, mem_Iic]

lemma frontier_side (hy : y ∈ s.foot) :
    y ∈ frontier S.M ↔ s.level y = 0 := by
  have hoop : y ∈ interior S.M ↔ s.level y < 0 := by
    refine ⟨fun h => (s.side hy).mp (interior_subset h), fun h =>
      mem_interior_iff_mem_nhds.mpr ?_⟩
    have ht : Tendsto s.level (𝓝 y) (𝓝 (s.level y)) := (s.map_level hy).le
    exact (ht.eventually (Iio_mem_nhds h) |>.and
      (eventually_mem_set.mpr (s.open_foot.mem_nhds hy))).mono fun _ hz => (s.side hz.2).mpr hz.1
  rw [frontier, Set.mem_sdiff, s.closure_side hy, hoop, not_lt, le_antisymm_iff]

lemma post_side (hy : y ∈ s.foot) (hd : 0 ≤ s.level y) :
    ∃ᶠ z in 𝓝 y, 0 < s.level z := by
  rw [← frequently_map (m := s.level) (P := (0 < ·)), s.map_level hy]
  exact (frequently_gt_nhds _).mono fun _ hz => hd.trans_lt hz

lemma agree (hv : v ∈ s.U) (hy : y ∈ s.foot) (h : y ∈ closure S.M) :
    (s.metric v).cone y = S.g.cone y :=
  s.zoom.agree hy.1 ((s.run hv).pre _ (s.zoom.maps hy.1)
    (time_pos_of_mem_patch hy.2).le ((s.closure_side hy).mp h))

open scoped _root_.Matrix

private theorem clm_cd (l : V 4 →L[ℝ] ℝ) (x) :
    CdAt (flat 4) line 1 l x :=
  (cdAt_iff_contDiffAt (flat 4) line).mpr l.contDiff.contDiffAt

private theorem clm_jac (l : V 4 →L[ℝ] ℝ) (x v) :
    (jac (flat 4) line l x *ᵥ v) 0 = l v := by
  rw [jac_mulVec, l.fderiv]
  rfl

lemma cd_level (hy : y ∈ s.foot) : CdAt S.N line 1 s.level y :=
  (clm_cd depthL _).comp _ (s.iso_base.cdAt_one hy.1)

lemma level_jac (hy : y ∈ s.foot) (w) :
    (jac S.N line s.level y *ᵥ w) 0 = depth (jac S.N (flat 4) s.e y *ᵥ w) := by
  change (jac S.N line (depthL ∘ s.e) y *ᵥ w) 0 = _
  rw [jac_comp _ (clm_cd depthL _) (s.iso_base.cdAt_one hy.1), ← Matrix.mulVec_mulVec]
  exact clm_jac depthL _ _

lemma ν_ne : ν ≠ 0 := by
  intro h
  have k := congrFun h 0
  simp [ν] at k

namespace Ready

variable {s} (h : s.Ready) {p : V 4}
include h

lemma mono (hp : p ∈ box 100 s.τ) : ((s.localG 0).cone p).mono ν := by
  apply ((Cone.ofSlice _).scale_mono s.square_pos).mpr
  refine (h.nice s.zero_mem _ hp.1).mono ?_
  rw [s.base]
  exact h.optical _ (box_mono (by rarith) hp)

lemma depth_pos (hp : p ∈ box 100 s.τ) {w}
    (hw : (s.localG 0).time p w) : 0 < depth w := by
  rw [← ν_dotProduct]
  exact ((s.local_einstein s.zero_mem).good _ hp).mono_dot_pos (h.mono hp) ν_ne hw

lemma weak (hy : y ∈ s.foot) : S.g.WTimeAt s.level y := by
  refine ⟨s.cd_level hy, fun w hw => ?_⟩
  rw [s.level_jac hy, ← ν_dotProduct]
  exact h.mono (s.zoom.maps hy.1) _ ((s.iso_base.causal_iff hy.1).mpr hw)

lemma transverse (hy : y ∈ s.foot) {w} (hw : S.g.time y w) :
    0 < (jac S.N line s.level y *ᵥ w) 0 := by
  rw [s.level_jac hy]
  exact h.depth_pos (s.zoom.maps hy.1) ((s.iso_base.time_iff hy.1).mpr hw)

lemma temporal [Lor.PathCalc] (hv : v ∈ s.U) :
    (s.metric v).TemporalOn s.seat s.foot := by
  intro y hy
  let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  refine (s.iso v).pull_temporalAt hy.1 ⟨clm_cd t _, fun w hw hw0 => ?_⟩
  rw [clm_jac]
  exact (h.nice hv _ (s.zoom.maps hy.1).1).sliced.causal_pos
    (((Cone.ofSlice _).scale_causal s.square_pos).mp hw) hw0

private lemma step_coord [Lor.PathCalc] (hp : p ∈ box 100 s.τ)
    {W : Set (V 4)} (hw : W ∈ 𝓝 p) :
    ∃ q, q ≠ p ∧ (s.localG 0).Causal (W ∩ {z | depth z = depth p}) q p := by
  -- Follow the null normal; depth is a first integral by opticality.
  let k x := -((s.g 0 x)⁻¹ *ᵥ ν)
  have det := (h.nice s.zero_mem _ hp.1).sliced.det_ne
  have ne : k p ≠ 0 := neg_ne_zero.mpr (mulVec_ne_zero
    (mulVec_injective_iff_det_ne.mpr (mat_inv_det_ne det)) ν_ne)
  have cd : ContDiffAt ℝ 1 (s.g 0) p := by
    rw [s.base]; exact s.mother.cd.contDiffAt.of_le (by decide)
  have hk : ContDiffAt ℝ 1 k p :=
    ((cd.matrix_inv det).matrix_mulVec contDiffAt_const).neg
  obtain ⟨a, ha⟩ := hk.exists_eventually_eq_hasDerivAt 0
  let z := a p
  obtain ⟨zero, d⟩ : z 0 = p ∧ HasDerivAt z (k (z 0)) 0 :=
    ha.curry.self_of_nhds.self_of_nhds
  have ht : Tendsto z (𝓝 0) (𝓝 p) := zero ▸ d.continuousAt
  have ev : ∀ᶠ t in 𝓝 0, HasDerivAt z (k (z t)) t ∧ z t ∈ W ∩ box 100 s.τ :=
    (ha.curry.self_of_nhds.mono fun _ h => h.2).and
      (ht.eventually (inter_mem hw (isOpen_box.mem_nhds hp)))
  obtain ⟨⟨u, b⟩, hz, sub⟩ := (nhds_basis_Ioo _).mem_iff.mp ev
  have hd {t} (ht : t ∈ Ioo u b) : HasDerivAt (depth ∘ z) 0 t := by
    have h' : depthL (k (z t)) = 0 := by
      change depth (-((s.g 0 _)⁻¹ *ᵥ ν)) = 0
      rw [← ν_dotProduct, dotProduct_neg, neg_eq_zero, s.base]
      exact h.optical _ (box_mono (by rarith) (sub ht).2.2)
    rw [← h']
    exact depthL.hasFDerivAt.comp_hasDerivAt t (sub ht).1
  have maps : MapsTo z (Ioo u b) (W ∩ {x | depth x = depth p}) := by
    intro t ht
    have e : depth (z t) = depth (z 0) :=
      isOpen_Ioo.is_const_of_deriv_eq_zero (f := depth ∘ z) isPreconnected_Ioo
        (fun _ hr => (hd hr).differentiableAt.differentiableWithinAt)
        (fun _ hr => (hd hr).deriv) ht hz
    rw [zero] at e
    exact ⟨(sub ht).2.1, e⟩
  have hc : (s.localG 0).CausalOn z (Ioo u b) := by
    refine .of_deriv (fun _ ht => (sub ht).1.differentiableAt) ?_
    intro t ht
    rw [(sub ht).1.deriv]
    apply ((Cone.ofSlice _).scale_causal s.square_pos).mpr
    have he := (sub ht).2.2
    exact (h.nice s.zero_mem _ he.1).sliced.good.mono_iff.mp
      (((Cone.ofSlice _).scale_mono s.square_pos).mp (h.mono he))
  rw [zero] at d
  have ev' : ∀ᶠ t in 𝓝[<] (0 : ℝ), z t ≠ p :=
    (d.eventually_ne ne).filter_mono (nhdsLT_le_nhdsNE _)
  obtain ⟨t, ht, htu, ht0⟩ := (ev'.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT hz.1))).exists
  have back := hc.causal_of_le maps ht0.le (Icc_subset_Ioo htu hz.2)
  rw [zero] at back
  exact ⟨_, ht, back⟩

/-- We can go back along the panel by a causal path. -/
lemma step [Lor.PathCalc] (hy : y ∈ s.foot) (hh : y ∈ S.H)
    {W : Set S.N} (hw : W ∈ 𝓝 y) :
    ∃ z, z ≠ y ∧ S.g.Causal (W ∩ S.H) z y := by
  have hd := (s.panel hy).mp hh
  have nhw : s.e.target ∩ s.e.symm ⁻¹' (W ∩ s.foot) ∈ 𝓝 (s.e y) :=
    inter_mem (s.e.open_target.mem_nhds (s.e.map_source hy.1))
      ((s.e.tendsto_symm hy.1) (inter_mem hw (s.open_foot.mem_nhds hy)))
  obtain ⟨q, ne, hc⟩ := h.step_coord (s.zoom.maps hy.1) nhw
  have back : S.g.Causal (W ∩ S.H) (s.e.symm q) (s.e.symm (s.e y)) := by
    refine s.iso_base.symm.map_causal' (fun _ hp => hp.1.1) ?_ hc
    rintro p ⟨⟨hp, hw, hfoot⟩, he⟩
    refine ⟨hw, (s.panel hfoot).mpr ?_⟩
    rw [level, s.e.right_inv hp]
    exact Eq.trans he hd
  rw [s.e.left_inv hy.1] at back
  refine ⟨_, fun he => ne ?_, back⟩
  exact (s.e.right_inv hc.left_mem.1.1).symm.trans (congrArg s.e he)

end Ready

lemma coneLimit (hv : v ∈ s.U) (hy : y ∈ s.foot) :
    (s.metric v).ConeLimit (𝓝 v ×ˢ 𝓝 y) (fun z => s.metric z.1) Prod.snd y := by
  let l := 𝓝 v ×ˢ 𝓝 y
  have he : Tendsto (s.e ∘ Prod.snd) l (𝓝 (s.e y)) :=
    (s.e.continuousAt hy.1).tendsto.comp tendsto_snd
  have hx := s.zoom.maps hy.1
  have h : (Lor.ofSlice (s.g v)).ConeLimit l (fun z => Lor.ofSlice (s.g z.1))
      (s.e ∘ Prod.snd) (s.e y) :=
    Lor.coneLimit_flat.mpr ⟨(s.run hv).einstein.good _ hx, he,
      (s.trial.tends_cone hv hx.1).comp (tendsto_fst.prodMk he)⟩
  exact (h.scale tendsto_const_nhds s.square_pos).pullback tendsto_snd
    (s.iso_base.cdAt_one hy.1) (s.iso_base.det y hy.1)

lemma tends (hv : v ∈ s.U) :
    TendsCOn ∞ (𝓝 v) s.g (s.g v) (slab (window s.τ)) :=
  s.trial.a.tends_g hv tendsto_id

end
end BoxLab

end

@[expose] public section

open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open TopologicalSpace MeasureTheory

/-! ## Auxiliary lemmas for simultaneous observation -/

/-- Disjoint open patches, sufficient to include almost every crossing.
Instead of choosing box faces null *in the horizon*, we choose boundaries with null
pre-image under the crossing map. This avoids any change of variables. -/
theorem disjoint_patches {L Y : Type*} [TopologicalSpace L] [MeasurableSpace L]
    [OpensMeasurableSpace L] {μ : Measure L} [NeZero μ] [SFinite μ]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SecondCountableTopology Y]
    {z : L → Y} {s : Set L} (hs : IsOpen s) (hμ : ∀ᵐ ℓ ∂μ, ℓ ∈ s)
    (hz : ContinuousOn z s) (W : s → Set Y) (hW : ∀ ℓ : s, W ℓ ∈ 𝓝 (z ℓ)) :
    ∃ (V : ℕ → Set Y) (e : ℕ → s), (∀ n, IsOpen (V n)) ∧
      (∀ n, V n ⊆ W (e n)) ∧ Pairwise (Function.onFun Disjoint V) ∧
      ∀ᵐ ℓ ∂μ, z ℓ ∈ ⋃ n, V n := by
  classical
  let := pseudoMetrizableSpacePseudoMetric Y
  have select (ℓ : s) : ∃ r > (0 : ℝ), Metric.ball (z ℓ) r ⊆ W ℓ ∧
      ∀ᵐ ℓ' ∂μ, dist (z ℓ') (z ℓ) ≠ r := by
    obtain ⟨b, hb, hsub⟩ := Metric.mem_nhds_iff.mp (hW ℓ)
    have hm : AEMeasurable (fun x => dist (z x) (z ℓ)) μ := by
      have hc : ContinuousOn (fun x => dist (z x) (z ℓ)) s :=
        (continuous_id.dist continuous_const).comp_continuousOn hz
      refine ⟨_, hc.measurable_piecewise (g := fun _ => 0) continuousOn_const hs.measurableSet, ?_⟩
      exact hμ.mono fun _ hx => Eq.symm <| piecewise_eq_of_mem _ _ _ hx
    have hc := Measure.countable_meas_level_set_pos₀ hm.nullMeasurable
    obtain ⟨r, ⟨hr, hrb⟩, r_good⟩ := hc.dense_compl ℝ |>.inter_open_nonempty _
      isOpen_Ioo (nonempty_Ioo.mpr hb)
    refine ⟨r, hr, (Metric.ball_subset_ball hrb.le).trans hsub, ?_⟩
    simpa [ae_iff] using r_good
  choose r pos sub good using select
  let B (ℓ : s) := Metric.ball (z ℓ) (r ℓ)
  have cov : z '' s ⊆ ⋃ ℓ, B ℓ := by
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact mem_iUnion.mpr ⟨⟨ℓ, hℓ⟩, Metric.mem_ball_self (pos _)⟩
  have : Nonempty s := nonempty_coe_sort.mpr hμ.exists
  obtain ⟨e, cov'⟩ := (HereditarilyLindelofSpace.isLindelof _).indexed_countable_subcover B
    (fun _ => Metric.isOpen_ball) cov
  let V (n : ℕ) := B (e n) ∩ ⋂ m ∈ Finset.range n,
    {y | r (e m) < dist y (z (e m))}
  have openV (n) : IsOpen (V n) :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun _ _ =>
      isOpen_lt continuous_const (continuous_id.dist continuous_const))
  refine ⟨V, e, openV, fun n => inter_subset_left.trans (sub _), ?_, ?_⟩
  · have pair {m n} (lt : m < n) : Disjoint (V m) (V n) := by
      refine disjoint_left.mpr fun y hym hyn => ?_
      exact lt_asymm (Metric.mem_ball.mp hym.1)
        (mem_iInter₂.mp hyn.2 m (Finset.mem_range.mpr lt))
    exact fun _ _ ne => ne.lt_or_gt.elim pair (fun gt => (pair gt).symm)
  · filter_upwards [hμ, ae_all_iff.mpr fun n => good (e n)] with ℓ hℓ hgood
    have ex := mem_iUnion.mp (cov' (mem_image_of_mem _ hℓ))
    refine mem_iUnion.mpr ⟨Nat.find ex, Nat.find_spec ex, mem_iInter₂.mpr fun m hm => ?_⟩
    exact lt_of_le_of_ne (not_lt.mp (Nat.find_min ex (Finset.mem_range.mp hm))) (hgood m).symm

private theorem frequently_deriv {f g f' g' : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, HasDerivAt f (f' y) y)
    (hg : ∀ᶠ y in 𝓝 x, HasDerivAt g (g' y) y)
    (h : ∃ᶠ y in 𝓝[≠] x, f y = g y) :
    ∃ᶠ y in 𝓝[≠] x, f' y = g' y := by
  have hx := tendsto_nhds_unique_of_frequently_eq hf.self_of_nhds.continuousAt.continuousWithinAt
    hg.self_of_nhds.continuousAt.continuousWithinAt h
  intro he
  obtain ⟨a, b, hxb, hI, sub⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((hf.and hg).and (eventually_nhdsWithin_iff.mp he))
  obtain ⟨y, hy, hyb, hyx⟩ := (h.and_eventually
    (inter_mem (mem_nhdsWithin_of_mem_nhds hI) self_mem_nhdsWithin)).exists
  change y ≠ x at hyx
  have hsub := (uIcc_subset_Icc hxb hyb).trans sub
  have hd : ∀ z ∈ uIcc x y, HasDerivAt (f - g) ((f' - g') z) z := fun z hz =>
    (hsub hz).1.1.sub (hsub hz).1.2
  have hc : ContinuousOn (f - g) (uIcc x y) := fun z hz =>
    (hd z hz).continuousAt.continuousWithinAt
  have heq : (f - g) (min x y) = (f - g) (max x y) := by
    rcases le_total x y with hxy|hyx
    · simp [min_eq_left hxy, max_eq_right hxy, hx, hy]
    · simp [min_eq_right hyx, max_eq_left hyx, hx, hy]
  obtain ⟨c, hc, hz⟩ := exists_hasDerivAt_eq_zero (min_lt_max.mpr hyx.symm) hc heq
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
  have hcx : c ≠ x := ne_of_mem_of_not_mem (show c ∈ uIoo x y from hc) left_notMem_uIoo
  exact (hsub (Ioo_subset_Icc_self hc)).2 hcx (sub_eq_zero.mp hz)

/-- Accumulation of coincidence points forces the tidal derivative jets to agree. -/
theorem jet_eq_of_frequently {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ i, ∀ᶠ y in 𝓝 x, HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i+1) f y) y)
    (hg : ∀ i, ∀ᶠ y in 𝓝 x, HasDerivAt (iteratedDeriv i g) (iteratedDeriv (i+1) g y) y)
    (h : ∃ᶠ y in 𝓝[≠] x, f y = g y) (i : ℕ) :
    iteratedDeriv i f x = iteratedDeriv i g x := by
  have he : ∃ᶠ y in 𝓝[≠] x, iteratedDeriv i f y = iteratedDeriv i g y := by
    induction i with
    | zero => simpa using h
    | succ i ih => exact frequently_deriv (hf i) (hg i) ih
  exact tendsto_nhds_unique_of_frequently_eq
    (hf i).self_of_nhds.continuousAt.continuousWithinAt
    (hg i).self_of_nhds.continuousAt.continuousWithinAt he

/-! ## Causal tools -/

open Lor

section
variable {N : Mfd 4} {g h : Lor N} {U W : Set N} {x y : N}

theorem causal_congr (he : EqOn g.cone h.cone U) (hc : g.Causal U x y) : h.Causal U x y :=
  hc.change fun _ hz _ => by rw [causal, causal, he hz]; exact id

theorem temporal_congr {τ : N → ℝ} (he : EqOn g.cone h.cone U) (ht : g.TemporalOn τ U) :
    h.TemporalOn τ U :=
  fun z hz => ⟨(ht z hz).cdAt, by
    intro v hv
    apply (ht z hz).pos
    unfold causal
    rwa [he hz]⟩

theorem cauchy_congr {A} (he : EqOn g.cone h.cone U) (hc : g.Cauchy U A) :
    h.Cauchy U A := by
  refine ⟨hc.subset, fun _ hx _ hy _ a b =>
    hc.acausal hx hy (causal_congr he.symm a) (causal_congr he.symm b), ?_⟩
  intro p hp
  exact hc.meets ⟨hp.causalOn.change (fun t _ v => by
    rw [causal, causal, he (hp.mem t)]; exact id), hp.mem, hp.future, hp.past⟩

theorem lift_strong (hAC : ∀ {a b}, g.Causal W a b → h.Causal W a b)
    (hs : h.StrongAt W x) {O} (ho : O ∈ 𝓝 x)
    (between : ∀ a ∈ O, ∀ b ∈ O, ∀ z, g.Causal U a z → g.Causal U z b → z ∈ W) :
    g.StrongAt U x := by
  intro V hV
  obtain ⟨Z, hZ, incl⟩ := hs V hV
  refine ⟨O ∩ Z, inter_mem ho hZ, fun a ha b hb z az zb => ?_⟩
  specialize between _ ha.1 _ hb.1
  exact incl ha.2 hb.2
    (hAC (az.restrict fun _ aw wz => between _ aw (wz.trans zb)))
    (hAC (zb.restrict fun _ zw wb => between _ (az.trans zw) wb))

/-- If we can always take a step back, we can make a past-inextendible causal path. -/
theorem exists_ray [PathTheory] [LimitAPI] (hg : g.GoodOn W)
    (hw : IsLocallyClosed W) {τ} (ht : g.TemporalOn τ W)
    (step : ∀ y ∈ W, ∃ z, z ≠ y ∧ g.Causal W z y)
    (hx : x ∈ W) : ∃ r, g.reverse.Ray W r ∧ r 0 = x := by
  by_contra! h
  have hc := hg.reverse.isCompact_future_of_no_ray hw isCompact_singleton
    (singleton_subset_iff.mpr hx) h
  obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn ⟨x, x, rfl, Causal.refl hx⟩ (f := τ)
    (fun _ hz => (ht _ (future_subset hz)).cdAt.continuousAt.continuousWithinAt)
  obtain ⟨z, ne, hz⟩ := step y (future_subset hy)
  exact (hz.temporal_lt hg ht ne).not_ge (hmin (hz.reverse.mem_future hy))

variable [PathTheory] [LimitAPI]

/-- Compute the dependence domain and horizon of a Cauchy set in an open past set,
given existence of past-inextendible rays in the complement. -/
private theorem horizon {A} (d : g.PastDev U W A)
    (rays : ∀ z ∈ U, z ∉ W → ∃ p, g.reverse.Ray U p ∧ p 0 = z ∧ ∀ t, 0 ≤ t → p t ∉ W) :
    g.depend U A = W ∧ g.horizon U A = U ∩ frontier W := by
  have dep : g.depend U A = W := by
    apply Subset.antisymm _ (d.cauchy.subset_depend d.om d.sub)
    intro z hz
    by_contra hw
    obtain ⟨p, hp, rfl, out⟩ := rays z hz.1 hw
    obtain ⟨q, hq, e⟩ := d.good.exists_ray d.op hz.1
    obtain ⟨r, hr, _, er⟩ := hq.glue hp e
    have hr0 : r 0 = p 0 := (er self_mem_Iic).trans (congrArg p (neg_zero))
    obtain ⟨t, ht⟩ := hz.2 r hr ⟨0, hr0⟩
    have mem := d.cauchy.subset ht
    rcases le_total t 0 with h|h
    · rw [er h] at mem
      exact out _ (neg_nonneg.mpr h) mem
    · rw [← hr0] at hw
      exact hw (d.past (hr.causal h) mem)
  subst W
  exact ⟨rfl, d.acausal.horizon_eq d.good d.op d.om d.past⟩

end

/-! ## Quilting -/

open Zone

variable (R : TrialSet) (S : Scene)

/-- An open tile in a patch; each component must attach to M. -/
structure Tile where
  s : BoxLab R S
  ready : s.Ready
  O : Set S.N
  isOpen : IsOpen O
  sub : O ⊆ s.foot
  attach : ∀ x ∈ O, ∃ V, x ∈ V ∧ IsPreconnected V ∧ V ⊆ O ∧ (V ∩ S.M).Nonempty

/-- Tiles disjoint; the new spacetime will be M together with these tiles. -/
structure Quilt (ι : Type) where
  t : ι → Tile R S
  pairwise : Pairwise (fun i j => Disjoint (t i).O (t j).O)
  scene : S.Basic

variable {R S} {ι α : Type}

namespace Tile

variable (t : Tile R S) {x : S.N}

def Traps : Prop :=
  ∀ x ∈ t.O, ∀ y ∈ t.O, ∀ z, S.g.Causal S.P x z → S.g.Causal S.P z y → z ∈ t.s.foot

lemma front (hx : x ∈ t.O) : x ∈ frontier S.M ↔ x ∈ S.H := by
  rw [t.s.frontier_side (t.sub hx), t.s.panel (t.sub hx)]

lemma not_mem (hx : x ∈ t.O) (h : x ∈ S.H) : x ∉ S.M :=
  ((t.ready.scene.isOpen.frontier_eq.subset ((t.front hx).mpr h))).2

def room : Set S.N := t.O ∪ S.M ∩ t.s.foot

lemma room_sub : t.room ⊆ t.s.foot := union_subset t.sub inter_subset_right

lemma temporal [PathCalc] {v} (hv : v ∈ t.s.U) :
    (t.s.metric v).TemporalOn t.s.seat t.room :=
  (t.ready.temporal hv).mono t.room_sub

end Tile

namespace Quilt

variable (q : Quilt R S ι)

/-- The set we glue on. -/
def D : Set S.N := S.M ∪ ⋃ i, (q.t i).O

/-- The part of the panel through which we extend. -/
def face : Set S.N := q.D ∩ frontier S.M

abbrev Settings := ∀ i, (q.t i).s.U

variable {x y : S.N} {i j : ι}

lemma isOpen : IsOpen q.D := q.scene.isOpen.union (isOpen_iUnion fun i => (q.t i).isOpen)

lemma sub : q.D ⊆ S.P :=
  union_subset q.scene.subset (iUnion_subset fun i => (q.t i).sub.trans (q.t i).s.sub)

lemma inc : S.M ⊆ q.D := subset_union_left

lemma tile_sub (i) : (q.t i).O ⊆ q.D := fun _ hx => .inr (mem_iUnion.mpr ⟨i, hx⟩)

lemma room_sub (i) : (q.t i).room ⊆ q.D :=
  union_subset (q.tile_sub i) (inter_subset_left.trans q.inc)

lemma cases (hx : x ∈ q.D) : x ∈ S.M ∨ ∃ i, x ∈ (q.t i).O :=
  hx.imp_right mem_iUnion.mp

lemma find (hx : x ∈ q.D) (hm : x ∉ S.M) : ∃ i, x ∈ (q.t i).O :=
  (q.cases hx).resolve_left hm

lemma unique (hx : x ∈ (q.t i).O) (hx' : x ∈ (q.t j).O) : i = j := by
  by_contra h
  exact disjoint_left.mp (q.pairwise h) hx hx'

lemma at_face (hx : x ∈ (q.t i).O) : x ∈ q.face ↔ x ∈ S.H :=
  (and_iff_right (q.tile_sub _ hx)).trans ((q.t i).front hx)

lemma face_not_mem (hx : x ∈ q.face) : x ∉ S.M :=
  (q.scene.isOpen.frontier_eq.subset hx.2).2

lemma face_tile (hx : x ∈ q.face) : ∃ i, x ∈ (q.t i).O :=
  q.find hx.1 (q.face_not_mem hx)

lemma face_sub : q.face ⊆ S.H := by
  intro x hx
  obtain ⟨i, hx'⟩ := q.face_tile hx
  exact (q.at_face hx').mp hx

lemma connected (hc : IsConnected S.M) : IsConnected q.D := by
  obtain ⟨x, hx⟩ := hc.nonempty
  refine ⟨⟨x, q.inc hx⟩, isPreconnected_of_forall x fun y hy => ?_⟩
  rcases q.cases hy with hm|⟨i, ho⟩
  · exact ⟨_, q.inc, hx, hm, hc.isPreconnected⟩
  · obtain ⟨V, hyv, hv, sub, z, hz, hz'⟩ := (q.t i).attach y ho
    exact ⟨_, union_subset (sub.trans (q.tile_sub i)) q.inc, .inr hx, .inl hyv,
      IsPreconnected.union z hz hz' hv hc.isPreconnected⟩

variable (v : q.Settings)

open Classical in
/-- Pasted metric. -/
def g : Lor S.N :=
  ⟨fun x => if h : ∃ i, x ∈ (q.t i).O then
    ((q.t h.choose).s.metric (v h.choose)).cone x
  else S.g.cone x⟩

def family (a : α → q.Settings) : Family S α := ⟨q.D, fun n => q.g (a n)⟩

lemma tile (i) : EqOn (q.g v).cone ((q.t i).s.metric (v i)).cone (q.t i).O := by
  intro x hx
  have h : ∃ j, x ∈ (q.t j).O := ⟨i, hx⟩
  unfold g
  dsimp only
  rw [dite_eq_left h, q.unique h.choose_spec hx]

lemma agree : EqOn (q.g v).cone S.g.cone (closure S.M) := by
  intro x hx
  unfold g
  dsimp only
  split
  · rename_i h
    exact (q.t h.choose).s.agree (v h.choose).property
      ((q.t h.choose).sub h.choose_spec) hx
  · rfl

lemma pre : EqOn (q.g v).cone S.g.cone S.M := (q.agree v).mono subset_closure

lemma room (i) : EqOn (q.g v).cone ((q.t i).s.metric (v i)).cone (q.t i).room :=
  (q.tile v i).union fun _ hx =>
    (q.pre v hx.1).trans ((q.t i).s.agree (v i).property hx.2 (subset_closure hx.1)).symm

lemma einstein [CurvatureAPI] : (q.g v).Einstein S.Λ ∞ q.D := by
  have orig := q.scene.einstein
  refine einstein_of_locally orig.reg₂ q.isOpen fun x hx => ?_
  rcases q.cases hx with hm|⟨i, ho⟩
  · exact ⟨_, hm, (orig.mono q.scene.isOpen q.scene.subset).congr (q.pre v)⟩
  · have ein := (q.t i).ready.metric_einstein (v i).property
    exact ⟨_, ho, (ein.mono (q.t i).isOpen (fun _ hz => ((q.t i).sub hz).1)).congr (q.tile v i)⟩

lemma panels : (q.g v).Panels S.M q.face := by
  intro x hx
  obtain ⟨i, hx'⟩ := q.face_tile hx
  obtain ⟨f, U, hU, mem, cd, hf⟩ := q.scene.panels _ (q.face_sub hx)
  refine ⟨f, _, hU.inter (q.t i).isOpen, ⟨mem, hx'⟩, cd.mono inter_subset_left,
    fun y hy => ?_⟩
  obtain ⟨m, h, k⟩ := hf y hy.1
  have e := (q.at_face hy.2).trans h
  refine ⟨m, e, fun h0 => ?_⟩
  unfold causal mat
  rw [q.agree v (frontier_subset_closure (e.mpr h0).2)]
  exact k h0

def used [TopologicalSpace α] (a : α → q.Settings) (i : ι)
    (hc : Continuous fun x => (a x i).val) : Used (q.family a) R (q.t i).O where
  lab := (q.t i).s
  v x := (a x i).val
  continuous := hc
  open_patch := (q.t i).isOpen
  subset := subset_inter (q.tile_sub i) (q.t i).sub
  small x := Controls.inner_small (a x i).property
  realizes x := q.tile (a x) _

/-! ## Causal geometry of the extension -/

lemma temporal [PathCalc] (i) : (q.g v).TemporalOn (q.t i).s.seat (q.t i).room :=
  temporal_congr (q.room v i).symm ((q.t i).temporal (v i).property)

section
variable [PathCalc]

lemma past : (q.g v).PastSet q.D S.M := by
  intro x y h
  refine h.of_local (fun a b => b ∈ S.M → a ∈ S.M) (fun ab bc c => ab (bc c))
    (fun z hz => ?_)
  rcases q.cases hz with hm|⟨i, ho⟩
  · exact ⟨_, q.scene.isOpen.mem_nhds hm, fun _ _ hab _ => hab.left_mem.2⟩
  refine ⟨_, (q.t i).isOpen.mem_nhds ho, fun a b hab hb => ?_⟩
  by_contra ha
  obtain ⟨c, hc, _, hcb⟩ := hab.enter q.scene.isOpen ha hb
  have ref := causal_congr ((q.agree v).mono inter_subset_right) hcb
  have le := ref.test_le (fun _ hp => (q.t i).ready.weak ((q.t i).sub hp.1.2))
  rw [((q.t i).s.frontier_side ((q.t i).sub ref.left_mem.1.2)).mp hc] at le
  exact le.not_gt (((q.t i).s.side ((q.t i).sub hab.right_mem.2)).mp hb)

lemma pre_causal (h : (q.g v).Causal q.D x y) (hy : y ∈ S.M) : S.g.Causal S.P x y :=
  (causal_congr (q.pre v) ((q.past v).causal h hy)).mono q.scene.subset

omit [PathCalc] in
lemma closure_tile (hx : x ∈ closure (q.t i).O) (hd : x ∈ q.D)
    (hm : x ∉ S.M) : x ∈ (q.t i).O := by
  obtain ⟨j, hj⟩ := q.find hd hm
  obtain ⟨_, hy, hz⟩ := mem_closure_iff.mp hx _ (q.t j).isOpen hj
  rwa [q.unique hz hy]

lemma same_tile (h : (q.g v).Causal q.D x y) (hy : y ∈ (q.t i).O)
    (hm : x ∉ S.M) : x ∈ (q.t i).O := by
  by_contra hx
  obtain ⟨z, hz, h1, _⟩ := h.enter (q.t i).isOpen hx hy
  rw [(q.t i).isOpen.frontier_eq] at hz
  exact hz.2 (q.closure_tile hz.1 h1.right_mem (fun hz => hm (q.past v h1 hz)))

lemma up_to_tile (h : (q.g v).Causal q.D x y) (hy : y ∈ (q.t i).O) (hx : x ∈ S.M) :
    ∃ z ∈ (q.t i).O, S.g.Causal S.P x z := by
  by_cases hm : y ∈ S.M
  · exact ⟨y, hy, q.pre_causal v h hm⟩
  obtain ⟨z, hz, h1, h2⟩ := h.exit q.scene.isOpen hx hm
  rw [q.scene.isOpen.frontier_eq] at hz
  exact ⟨z, q.same_tile v h2 hy hz.2, (causal_congr
    ((q.agree v).mono inter_subset_right) h1).mono (inter_subset_left.trans q.sub)⟩

/-- Paths with endpoints in a tile stay in a temporal room: the post
part stays in the tile; any pre part ends in the tile, so is trapped by the
geometry of the original scene. -/
lemma between (ht : (q.t i).Traps) (a) (ha : a ∈ (q.t i).O)
    (b) (hb : b ∈ (q.t i).O) (z)
    (az : (q.g v).Causal q.D a z) (zb : (q.g v).Causal q.D z b) :
    z ∈ (q.t i).room := by
  by_cases hm : z ∈ S.M
  · obtain ⟨w, hw, h⟩ := q.up_to_tile v zb hb hm
    exact .inr ⟨hm, ht a ha w hw z (q.pre_causal v az hm) h⟩
  · exact .inl (q.same_tile v zb hb hm)

theorem strong [CurvatureAPI] [LimitAPI] (hs : S.g.StronglyCausal S.P)
    (ht : ∀ i, (q.t i).Traps) : (q.g v).StronglyCausal q.D := by
  intro x hx
  rcases q.cases hx with hm|⟨i, ho⟩
  · exact lift_strong (causal_congr (q.pre v)) (hs.mono q.scene.subset hm)
      (q.scene.isOpen.mem_nhds hm) (fun _ _ _ hb _ _ zb => q.past v zb hb)
  · have h := (q.temporal v i).stronglyCausal
      ((q.einstein v).toGoodOn.mono (q.room_sub i))
    exact lift_strong id (h (.inl ho)) ((q.t i).isOpen.mem_nhds ho) (q.between v (ht i))

end

variable [CurvatureAPI] [PathTheory] [LimitAPI]

private theorem rays (hx : x ∈ q.D) (hm : x ∉ S.M) :
    ∃ p, (q.g v).reverse.Ray q.D p ∧ p 0 = x ∧ ∀ t, 0 ≤ t → p t ∉ S.M := by
  obtain ⟨i, ho⟩ := q.find hx hm
  let W := (q.t i).O \ S.M
  have hw : IsLocallyClosed W :=
    ⟨_, _, (q.t i).isOpen, q.scene.isOpen.isClosed_compl, rfl⟩
  have sub : W ⊆ q.D := sdiff_subset.trans (q.tile_sub i)
  have hg := (q.einstein v).toGoodOn.mono sub
  have ht := (q.temporal v i).mono (show W ⊆ _ from fun _ hz => .inl hz.1)
  have step (y) (hy : y ∈ W) : ∃ z, z ≠ y ∧ (q.g v).Causal W z y := by
    have no := (q.t i).isOpen.mem_nhds hy.1
    by_cases hm : y ∈ closure S.M
    · -- Panel points: step back along the panel.
      have hh := ((q.t i).front hy.1).mp
        (q.scene.isOpen.frontier_eq.symm.subset ⟨hm, hy.2⟩)
      obtain ⟨z, ne, hz⟩ := (q.t i).ready.step ((q.t i).sub hy.1) hh no
      have eq : EqOn (q.g v).cone S.g.cone ((q.t i).O ∩ S.H) :=
        fun _ h => q.agree v (frontier_subset_closure (((q.t i).front h.1).mpr h.2))
      exact ⟨z, ne, (causal_congr eq.symm hz).mono (fun _ h =>
        ⟨h.1, (q.t i).not_mem h.1 h.2⟩)⟩
    · have nw : W ∈ 𝓝 y := inter_mem no (mem_interior_iff_mem_nhds.mp
        (show y ∈ interior S.Mᶜ by rw [interior_compl]; exact hm))
      obtain ⟨z, hz⟩ := (hg.frequent_chron nw).2.exists
      exact ⟨z, ne_of_apply_ne _ (hz.temporal_lt hg ht).ne, hz.causal hg⟩
  obtain ⟨p, hp, e⟩ := exists_ray hg hw ht step ⟨ho, hm⟩
  refine ⟨p, hp.of_closed sub ?_, e, fun _ ht => (hp.mapsTo ht).2⟩
  intro z hz
  have hm : z ∉ S.M :=
    closure_minimal (show W ⊆ S.Mᶜ from fun _ hx => hx.2) q.scene.isOpen.isClosed_compl hz.1
  exact ⟨q.closure_tile (closure_mono sdiff_subset hz.1) hz.2 hm, hm⟩

theorem horizon_eq {A} (hc : S.g.Cauchy S.M A) :
    (q.g v).depend q.D A = S.M ∧ (q.g v).horizon q.D A = q.face :=
  Future.horizon ⟨(q.einstein v).toGoodOn, q.isOpen, q.scene.isOpen, q.inc,
    q.past v, cauchy_congr (q.pre v).symm hc⟩ (fun _ => q.rays v)

/-- Geometric conclusions for the family. -/
theorem good (hs : S.Good) (ht : ∀ i, (q.t i).Traps) (hf : q.face.Nonempty)
    (a : α → q.Settings) : (q.family a).Good where
  proper := by
    obtain ⟨x, hx⟩ := hf
    exact ⟨q.inc, fun h => q.face_not_mem hx (h hx.1)⟩
  subset := q.sub
  connected := q.connected hs.connected
  nonempty := hf
  sub := q.face_sub
  einstein i := q.einstein (a i)
  agree i := (q.agree (a i)).mono (union_subset subset_closure
    (fun _ hx => frontier_subset_closure hx.2))
  panels i := q.panels (a i)
  strong i := q.strong (a i) hs.strong ht
  past i := q.past (a i)
  horizon_eq i _ hc := (q.horizon_eq (a i) hc).2
end Quilt

/-! ## Making tile arrangements -/

variable {x : S.N}

namespace Tile

/-- Post points near the panel. -/
lemma post (t : Tile R S) (hx : x ∈ t.O) (hh : x ∈ S.H) :
    ∃ᶠ y in 𝓝 x, y ∈ t.O ∧ y ∉ closure S.M :=
  ((t.s.post_side (t.sub hx) ((t.s.panel (t.sub hx)).mp hh).ge).and_eventually
    (eventually_mem_set.mpr (t.isOpen.mem_nhds hx))).mono fun _ h =>
  ⟨h.2, fun he => h.1.not_ge ((t.s.closure_side (t.sub h.2)).mp he)⟩

lemma small {s : BoxLab R S} (hs : s.Ready) {W} (hw : W ∈ 𝓝 s.x) :
    ∃ t : Tile R S, t.s = s ∧ s.x ∈ t.O ∧ t.O ⊆ W ∧ IsConnected t.O := by
  obtain ⟨V, sub, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hw (s.open_foot.mem_nhds s.mem_foot))
  let O := connectedComponentIn V s.x
  have mem : s.x ∈ O := mem_connectedComponentIn hx
  have openO := ho.connectedComponentIn (x := s.x)
  have conn : IsConnected O := ⟨⟨_, mem⟩, isPreconnected_connectedComponentIn⟩
  have inc := (connectedComponentIn_subset _ s.x).trans sub
  have hc := (s.closure_side s.mem_foot).mpr ((s.panel s.mem_foot).mp s.mem_H).le
  exact ⟨⟨s, hs, O, openO, inc.trans inter_subset_right,
    fun _ hy => ⟨O, hy, conn.2, subset_rfl, mem_closure_iff.mp hc O openO mem⟩⟩,
    rfl, mem, inc.trans inter_subset_left, conn⟩

lemma trim {t : Tile R S} (ht : t.Traps) {W} (hw : IsOpen W) (hsub : W ⊆ t.O) :
    ∃ tile : Tile R S, tile.Traps ∧ tile.O ⊆ W ∧ W ∩ S.H ⊆ tile.O := by
  let O := ⋃ x ∈ W ∩ S.H, connectedComponentIn W x
  have openO : IsOpen O := isOpen_biUnion fun _ _ => hw.connectedComponentIn
  have sub : O ⊆ W := iUnion₂_subset fun _ _ => connectedComponentIn_subset _ _
  have inc := sub.trans hsub
  refine ⟨⟨t.s, t.ready, O, openO, inc.trans t.sub, ?_⟩,
    fun a ha b hb => ht a (inc ha) b (inc hb), sub,
    fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_connectedComponentIn hx.1⟩⟩
  intro y hy
  obtain ⟨x, hx, h⟩ := mem_iUnion₂.mp hy
  have hc := frontier_subset_closure ((t.front (hsub hx.1)).mpr hx.2)
  exact ⟨_, h, isPreconnected_connectedComponentIn,
    fun _ hz => mem_iUnion₂.mpr ⟨x, hx, hz⟩,
    mem_closure_iff.mp hc _ hw.connectedComponentIn (mem_connectedComponentIn hx.1)⟩
end Tile

def Equipped (S : Scene) (R : TrialSet) : Prop :=
  ∀ x ∈ S.H, ∃ s : BoxLab R S, s.Ready ∧ s.x = x

lemma equipped [CurvatureAPI] [PDE.Ein.Evolution] [TubeAPI] [TubePlusAPI]
    (hr : Supplies R) (hs : S.Basic) : Equipped S R :=
  fun _ => BoxLab.exists_ready hr hs

namespace Equipped

variable (h : Equipped S R)
include h

lemma tile (hs : S.g.StronglyCausal S.P) (hx : x ∈ S.H) {W} (hw : W ∈ 𝓝 x) :
    ∃ t : Tile R S, x ∈ t.O ∧ t.Traps ∧ t.O ⊆ W := by
  obtain ⟨s, ready, rfl⟩ := h _ hx
  obtain ⟨V, hv, trap⟩ := hs (s.sub s.mem_foot) _ (s.open_foot.mem_nhds s.mem_foot)
  obtain ⟨t, rfl, mem, sub, _⟩ := Tile.small ready (inter_mem hw hv)
  exact ⟨t, mem, (fun _ ha _ hb _ hz => trap (sub ha).2 (sub hb).2 hz),
    sub.trans inter_subset_left⟩

/-- Single tile to mark, respecting a given clock. -/
theorem single [PathTheory] (hx : x ∈ S.H) {W} (hw : W ∈ 𝓝 x)
    {τ} (ht : S.g.TemporalAt τ x) :
    ∃ q : Quilt R S Unit,
      let t := q.t ()
      x ∈ t.O ∧ t.O ⊆ W ∧ IsConnected t.O ∧
      ∀ᶠ v in 𝓝 (0 : t.s.E), (t.s.metric v).TemporalOn τ t.O := by
  obtain ⟨s, ready, rfl⟩ := h _ hx
  have ht' : (s.metric 0).TemporalAt τ s.x := by
    refine ⟨ht.cdAt, ?_⟩
    unfold causal
    rw [s.metric_base s.mem_foot.1]
    exact ht.pos
  obtain ⟨Z, hz, V, hv, incl⟩ := mem_prod_iff.mp
    (ht'.eventually_limit (s.coneLimit s.zero_mem s.mem_foot))
  obtain ⟨t, rfl, mem, sub, hc⟩ := Tile.small ready (inter_mem hw hv)
  exact ⟨⟨fun _ => t, (fun ⟨⟩ ⟨⟩ ne => (ne rfl).elim), ready.scene⟩,
    mem, sub.trans inter_subset_left, hc,
    eventually_of_mem hz fun v hv y hy => incl (a := (v, y)) ⟨hv, (sub hy).2⟩⟩

/-- Two independent tiles: one to prescribe and one to mark. -/
theorem two [PathCalc] (hs : S.Good) (hx : x ∈ S.H) :
    ∃ q : Quilt R S Bool, (∀ i, (q.t i).Traps) ∧ x ∈ (q.t false).O ∧
      ((q.t true).O ∩ S.H).Nonempty := by
  obtain ⟨s, ready, rfl⟩ := h _ hx
  obtain ⟨y, ne, hy⟩ := ready.step s.mem_foot hx univ_mem
  obtain ⟨U, V, hU, hV, hu, hv, dis⟩ := t2_separation ne.symm
  obtain ⟨t, ht, tr, sub⟩ := h.tile hs.strong hx (hU.mem_nhds hu)
  obtain ⟨t', ht', tr', sub'⟩ := h.tile hs.strong hy.left_mem.2 (hV.mem_nhds hv)
  refine ⟨⟨fun i => cond i t' t, ?_, hs.toBasic⟩, ?_, ht, y, ht', hy.left_mem.2⟩
  · have d := dis.mono sub sub'
    rintro (_|_) (_|_) hi
    · exact (hi rfl).elim
    · exact d
    · exact d.symm
    · exact (hi rfl).elim
  · rintro (_|_)
    · exact tr
    · exact tr'

/-- Countably many tiles for simultaneous observers. -/
theorem many (hs : S.Good)
    {L : Type} [TopologicalSpace L] [MeasurableSpace L] [OpensMeasurableSpace L]
    {μ : Measure L} [NeZero μ] [SFinite μ] {A} (ha : Full μ A)
    {z : L → S.N} (hc : ContinuousOn z A) (hz : MapsTo z A S.H) :
    ∃ q : Quilt R S ℕ, (∀ i, (q.t i).Traps) ∧ q.face.Nonempty ∧
      ∃ U ⊆ A, Full μ U ∧ MapsTo z U q.face := by
  choose T mem trap _ using fun l : A => h.tile hs.strong (hz l.property) univ_mem
  obtain ⟨V, e, ho, sub, dis, ae⟩ := disjoint_patches ha.1 ha.2 hc _
    (fun l => (T l).isOpen.mem_nhds (mem l))
  choose t traps sub' inc using fun i => Tile.trim (trap (e i)) (ho i) (sub i)
  let q : Quilt R S ℕ :=
    ⟨t, (fun _ _ ne => (dis ne).mono (sub' _) (sub' _)), hs.toBasic⟩
  let U := A ∩ z ⁻¹' (⋃ i, V i)
  have maps : MapsTo z U q.face := by
    intro l hl
    obtain ⟨i, hi⟩ := mem_iUnion.mp hl.2
    have mem : z l ∈ (q.t i).O := inc i ⟨hi, hz hl.1⟩
    exact (q.at_face mem).mpr (hz hl.1)
  have full : Full μ U :=
    ⟨hc.isOpen_inter_preimage ha.1 (isOpen_iUnion ho), ha.2.and ae⟩
  obtain ⟨l, hl⟩ := full.2.exists
  exact ⟨q, traps, ⟨_, maps hl⟩, U, inter_subset_left, full, maps⟩

end Equipped

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
