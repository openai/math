module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Box.SolveShape
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Box geometry and collars -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

/-- From local uniformity about an interval, allow endpoint perturbations. -/
lemma eventually_ball_Icc {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {a b : ℝ}
    {P : ι → ℝ → Prop} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ x ∈ Icc a b, ∀ᶠ z in l ×ˢ 𝓝 x, P z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ Icc (f i) (g i), P i x := by
  obtain ⟨a', ha⟩ := exists_lt a
  obtain ⟨b', hb⟩ := exists_gt b
  have H : ∀ᶠ z in l ×ˢ 𝓝ˢ (Icc a' b'), z.2 ∈ Icc (f z.1) (g z.1) → P z.1 z.2 := by
    refine isCompact_Icc.mem_prod_nhdsSet_of_forall fun x _ => ?_
    rcases lt_or_ge x a with hx | hx
    · filter_upwards [tendsto_snd.eventually_lt (hf.comp tendsto_fst) hx] with z hz h
      exact (hz.not_ge h.1).elim
    rcases lt_or_ge b x with hx' | hx'
    · filter_upwards [(hg.comp tendsto_fst).eventually_lt tendsto_snd hx'] with z hz h
      exact (hz.not_ge h.2).elim
    exact (h x ⟨hx, hx'⟩).mono fun _ hy _ => hy
  filter_upwards [H.curry, hf.eventually (lt_mem_nhds ha), hg.eventually (gt_mem_nhds hb)]
    with i hi ha hb x hx
  exact hi.self_of_nhdsSet x (Icc_subset_Icc ha.le hb.le hx) hx

namespace Box

variable {B : Box} {p : Pt} {v : ℝ}

def footprint (B : Box) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc B.lo B.hi ∧ x.2 ∈ Icc (B.bot x.1) (B.top x.1)}

lemma set_eq (B : Box) : B.set = B.footprint ×ˢ {u | u ≠ 0} := by
  ext; exact and_assoc.symm

lemma set_subset_quadrant (B : Box) : B.set ⊆ B.quadrant :=
  fun _ hp => ⟨hp.1.1, hp.2.1.1, hp.2.2⟩

lemma Good.tidy (h : B.Good) : B.Tidy :=
  ⟨h.time.le, h.cd_bot, h.cd_top⟩

lemma Tidy.cont_bot (h : B.Tidy) (hv : v ∈ Icc B.lo B.hi) : ContinuousAt B.bot v :=
  (h.cd_bot v hv).self_of_nhds.continuousAt

lemma Tidy.cont_top (h : B.Tidy) (hv : v ∈ Icc B.lo B.hi) : ContinuousAt B.top v :=
  (h.cd_top v hv).self_of_nhds.continuousAt

lemma Tidy.compact (h : B.Tidy) : IsCompact B.footprint := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun _ hv => (h.cont_bot hv).continuousWithinAt)
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun _ hv => (h.cont_top hv).continuousWithinAt)
  have c₁ : IsClosed {x : ℝ × ℝ | x.1 ∈ Icc B.lo B.hi} :=
    isClosed_Icc.preimage continuous_fst
  have c₂ : IsClosed {x : ℝ × ℝ | x.1 ∈ Icc B.lo B.hi ∧ B.bot x.1 ≤ x.2} :=
    c₁.isClosed_le
      (fun _ hx => ((h.cont_bot hx).comp continuousAt_fst).continuousWithinAt)
      continuous_snd.continuousOn
  have c₃ : IsClosed {x : ℝ × ℝ | (x.1 ∈ Icc B.lo B.hi ∧ B.bot x.1 ≤ x.2) ∧ x.2 ≤ B.top x.1} :=
    c₂.isClosed_le continuous_snd.continuousOn
      (fun _ hx => ((h.cont_top hx.1).comp continuousAt_fst).continuousWithinAt)
  have c : IsClosed B.footprint := by simpa only [footprint, mem_Icc, and_assoc] using c₃
  apply (show IsCompact (Icc B.lo B.hi ×ˢ Icc (-L) U) from
    isCompact_Icc.prod isCompact_Icc).of_isClosed_subset c
  intro x hx
  exact ⟨hx.1, (abs_le.mp (hL _ hx.1)).1.trans hx.2.1,
    hx.2.2.trans (abs_le.mp (hU _ hx.1)).2⟩

variable {δ ε : ℝ}

@[simp] lemma grow_zero (B : Box) : B.grow 0 = B := by
  cases B; simp [grow]

lemma grow_grow (B : Box) (δ ε : ℝ) : (B.grow δ).grow ε = B.grow (δ + ε) := by
  simp [grow, add_assoc]

lemma grow_quadrant (B : Box) (δ : ℝ) : (B.grow δ).quadrant = B.quadrant := rfl

@[simp] lemma fatten_zero (B : Box) : B.fatten 0 = B := by
  cases B; simp [fatten]

lemma fatten_fatten (B : Box) (δ ε : ℝ) :
    (B.fatten δ).fatten ε = B.fatten (δ + ε) := by
  simp [fatten, add_assoc, sub_sub]

lemma grow_mono (B : Box) (h : δ ≤ ε) : (B.grow δ).set ⊆ (B.grow ε).set :=
  fun _ hp => ⟨Icc_subset_Icc le_rfl (add_le_add_right h _) hp.1,
    Icc_subset_Icc le_rfl (add_le_add_right h _) hp.2.1, hp.2.2⟩

lemma fatten_mono (B : Box) (h : δ ≤ ε) : (B.fatten δ).set ⊆ (B.fatten ε).set :=
  fun _ hp => ⟨Icc_subset_Icc (sub_le_sub_left h _) (add_le_add_right h _) hp.1,
    Icc_subset_Icc (sub_le_sub_left h _) (add_le_add_right h _) hp.2.1, hp.2.2⟩

lemma subset_grow (B : Box) (hδ : 0 ≤ δ) : B.set ⊆ (B.grow δ).set := by
  simpa only [grow_zero] using B.grow_mono hδ

lemma subset_fatten (B : Box) (hδ : 0 ≤ δ) : B.set ⊆ (B.fatten δ).set := by
  simpa only [fatten_zero] using B.fatten_mono hδ

lemma grow_subset_fatten (B : Box) (hδ : 0 ≤ δ) : (B.grow δ).set ⊆ (B.fatten δ).set :=
  fun _ hp => ⟨Icc_subset_Icc (sub_le_self _ hδ) le_rfl hp.1,
    Icc_subset_Icc (sub_le_self _ hδ) le_rfl hp.2.1, hp.2.2⟩

lemma Tidy.nhds_fatten (h : B.Tidy) (hp : p ∈ B.set) (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 p, q ∈ (B.fatten δ).set := by
  have v : ContinuousAt Pt.v p := continuousAt_fst.fst
  have w : ContinuousAt Pt.w p := continuousAt_fst.snd
  filter_upwards [
    v (Icc_mem_nhds ((sub_lt_self _ hδ).trans_le hp.1.1)
      (hp.1.2.trans_lt (lt_add_of_pos_right _ hδ))),
    (((h.cont_bot hp.1).comp v).sub continuousAt_const).eventually_lt w
      ((sub_lt_self _ hδ).trans_le hp.2.1.1),
    w.eventually_lt (((h.cont_top hp.1).comp v).add continuousAt_const)
      (hp.2.1.2.trans_lt (lt_add_of_pos_right _ hδ)),
    continuousAt_snd.eventually_ne hp.2.2]
    with q a b c d using ⟨a, ⟨b.le, c.le⟩, d⟩

lemma Tidy.nhds_grow (h : B.Tidy) (hp : p ∈ B.set) (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 p, q ∈ B.quadrant → q ∈ (B.grow δ).set := by
  filter_upwards [h.nhds_fatten hp hδ] with q inBox hq
    using ⟨⟨hq.1, inBox.1.2⟩, ⟨hq.2.1, inBox.2.1.2⟩, hq.2.2⟩

private lemma lim_sub (a : ℝ) : Tendsto (fun δ => a - δ) (𝓝[>] 0) (𝓝 a) := by
  have h : Tendsto (fun x => x) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  simpa only [sub_zero] using h.const_sub a

private lemma lim_add (a : ℝ) : Tendsto (fun δ => a + δ) (𝓝[>] 0) (𝓝 a) := by
  have h : Tendsto (fun x => x) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  simpa only [add_zero] using h.const_add a

lemma collar_Icc {a b : ℝ} {P : ℝ → Prop}
    (h : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ Icc (a - δ) (b + δ), P y :=
  eventually_ball_Icc (lim_sub a) (lim_add b) (fun x hx => tendsto_snd.eventually (h x hx))

lemma Tidy.fatten (h : B.Tidy) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (B.fatten δ).Tidy := by
  filter_upwards [self_mem_nhdsWithin, collar_Icc
    (fun v hv => (h.cd_bot v hv).eventually_nhds),
    collar_Icc (fun v hv => (h.cd_top v hv).eventually_nhds)]
    with δ hδ b t
  change 0 < δ at hδ
  exact ⟨(sub_le_self _ hδ.le).trans (h.time.trans (le_add_of_nonneg_right hδ.le)),
    fun v hv => (b v hv).mono fun _ cb => cb.sub contDiffAt_const,
    fun v hv => (t v hv).mono fun _ ct => ct.add contDiffAt_const⟩

lemma Tidy.grow (h : B.Tidy) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (B.grow δ).Tidy := by
  filter_upwards [self_mem_nhdsWithin, collar_Icc
    (fun v hv => (h.cd_bot v hv).eventually_nhds),
    collar_Icc (fun v hv => (h.cd_top v hv).eventually_nhds)]
    with δ hδ b t
  change 0 < δ at hδ
  have sub : Icc B.lo (B.hi + δ) ⊆ Icc (B.lo - δ) (B.hi + δ) :=
    Icc_subset_Icc (sub_le_self _ hδ.le) le_rfl
  exact ⟨h.time.trans (le_add_of_nonneg_right hδ.le),
    fun v hv => b v (sub hv),
    fun v hv => (t v (sub hv)).mono fun _ ct => ct.add contDiffAt_const⟩

lemma Good.grow (h : B.Good) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (B.grow δ).Good := by
  filter_upwards [self_mem_nhdsWithin, h.tidy.grow, collar_Icc
    (fun v hv => (h.tidy.cont_bot hv).eventually_lt
      (h.tidy.cont_top hv) (h.depth v hv))]
    with δ hδ tidy sep
  change 0 < δ at hδ
  refine ⟨h.time.trans (lt_add_of_pos_right _ hδ), fun v hv => ?_, tidy.cd_bot, tidy.cd_top⟩
  exact (sep v (Icc_subset_Icc (sub_le_self _ hδ.le) le_rfl hv)).trans
    (lt_add_of_pos_right _ hδ)

lemma Good.fatten (h : B.Good) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (B.fatten δ).Good := by
  filter_upwards [self_mem_nhdsWithin, h.tidy.fatten, collar_Icc
    (fun v hv => (h.tidy.cont_bot hv).eventually_lt
      (h.tidy.cont_top hv) (h.depth v hv))]
    with δ hδ tidy sep
  change 0 < δ at hδ
  exact ⟨(sub_lt_self _ hδ).trans (h.time.trans (lt_add_of_pos_right _ hδ)),
    fun v hv => (sub_lt_self _ hδ).trans ((sep v hv).trans (lt_add_of_pos_right _ hδ)),
    tidy.cd_bot, tidy.cd_top⟩

lemma Tidy.collar (h : B.Tidy) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝ˢ B.footprint) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (B.fatten δ).footprint ⊆ U := by
  have H : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v ∈ Icc (B.lo - δ) (B.hi + δ),
      ∀ w ∈ Icc (B.bot v - δ) (B.top v + δ), (v, w) ∈ U := by
    refine eventually_ball_Icc (lim_sub _) (lim_add _) fun v hv => ?_
    have t : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 v) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have b := ((h.cont_bot hv).tendsto.comp tendsto_snd).sub t
    rw [sub_zero] at b
    have d := ((h.cont_top hv).tendsto.comp tendsto_snd).add t
    rw [add_zero] at d
    refine eventually_ball_Icc b d fun w hw => ?_
    exact ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
      (mem_nhdsSet_iff_forall.mp hU (v, w) ⟨hv, hw⟩)
  exact H.mono fun _ h x hx => h _ hx.1 _ hx.2

def axisBox (B : Box) : Box := { B with hi := B.lo }
def baseBox (B : Box) : Box := { B with top := B.bot }

lemma Tidy.axisBox (h : B.Tidy) : B.axisBox.Tidy where
  time := le_rfl
  cd_bot v hv := h.cd_bot v (Icc_subset_Icc le_rfl h.time hv)
  cd_top v hv := h.cd_top v (Icc_subset_Icc le_rfl h.time hv)

lemma Tidy.axisBox_set (h : B.Tidy) : B.axisBox.set = B.axis := by
  ext p; constructor
  · intro hp
    exact ⟨⟨Icc_subset_Icc le_rfl h.time hp.1, hp.2⟩, hp.1.2.antisymm hp.1.1⟩
  · intro hp; exact ⟨⟨hp.2.ge, hp.2.le⟩, hp.1.2⟩

lemma Tidy.baseBox (h : B.Tidy) : B.baseBox.Tidy :=
  ⟨h.time, h.cd_bot, h.cd_bot⟩

lemma baseBox_set_of (h : ∀ v ∈ Icc B.lo B.hi, B.bot v ≤ B.top v) :
    B.baseBox.set = B.base := by
  ext p; constructor
  · intro hp
    exact ⟨⟨hp.1, Icc_subset_Icc le_rfl (h _ hp.1) hp.2.1, hp.2.2⟩, hp.2.1.2.antisymm hp.2.1.1⟩
  · intro hp; exact ⟨hp.1.1, ⟨hp.2.ge, hp.2.le⟩, hp.1.2.2⟩

lemma Good.baseBox_set (h : B.Good) : B.baseBox.set = B.base :=
  baseBox_set_of fun v hv => (h.depth v hv).le

end Box

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
