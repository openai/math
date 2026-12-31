module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalPassage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar

/-!
# A supporting panel even at a crease

Ik3, for the single-observer prescription of Ia2.2. Through any point of the
physical horizon we find a smooth null sheet whose pre side locally contains
`M`. Enlarge `M` by this pre side, to apply smooth futures on a panel as-is.
In particular, a marking of the enlarged past restricts to one of the
original past, and the crossing observer's launch and precrossing trajectory
are unchanged. We don't need a Cauchy property of the enlarged past.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

noncomputable section
section

open Set Filter
open scoped ContDiff Matrix Topology

/-- Supply padding and a smooth panel at any horizon point. -/
public class SupportAPI : Prop where
  support {N : Mfd 4} {g : Lor N} {M P H : Set N} {σ : V 3 → N} {x : N} :
    g.Passage ∞ M σ P H → IsOpen M → IsConnected M → x ∈ H →
    ∃ M' H', IsOpen M' ∧ IsConnected M' ∧ M ⊆ M' ∧ M' ⊆ P ∧ x ∈ H' ∧ H' ⊆ P ∧ g.Panels M' H'

namespace Support

variable {N : Mfd 4} {g : Lor N} {M P H U : Set N} {σ : V 3 → N} {x : N}

/-- On a line missing the initial surface, take a short step back
(allowing that the line might stop for a while). -/
lemma vertex (h : g.Passage ∞ M σ P H)
    (hx : x ∈ P) (hnot : x ∉ M) (hn : U ∈ 𝓝 x) :
    ∃ y, g.Causal U y x ∧ y ≠ x ∧ y ∉ M := by
  rw [← h.depend_eq] at hnot
  change ¬(_ ∧ _) at hnot
  obtain ⟨p, hp, ⟨t, rfl⟩, hm⟩ :
      ∃ p, g.Line P p ∧ x ∈ range p ∧ ¬ ∃ t, p t ∈ range σ := by
    by_contra! hall
    exact hnot ⟨hx, hall⟩
  obtain ⟨W, hw, hl⟩ := h.strong hx U hn
  have wx : p t ∈ interior W := mem_interior_iff_mem_nhds.mpr hw
  obtain ⟨a, ha, hne⟩ : ∃ a ≤ t, p a ≠ p t := by
    by_contra! he
    exact hp.past _ hx <| tendsto_nhds_of_eventually_eq <| eventually_atBot.mpr ⟨t, he⟩
  have hpc : IsPreconnected (p '' Iic t) :=
    isPreconnected_Iic.image p hp.continuous.continuousOn
  obtain ⟨_, ⟨s, hs, rfl⟩, ws, ns⟩ :=
    hpc (interior W) {p t}ᶜ isOpen_interior isClosed_singleton.isOpen_compl
      (by intro y _; rcases eq_or_ne y (p t) with rfl | e; exact .inl wx; exact .inr e)
      ⟨_, ⟨_, le_refl t, rfl⟩, wx⟩ ⟨_, ⟨_, ha, rfl⟩, hne⟩
  refine ⟨p s, (hp.causalOn.mono (subset_univ _)).causal hs ?_, ns, fun hmem ↦ ?_⟩
  · exact fun _ hi ↦ hl (interior_subset ws) (interior_subset wx)
      (hp.causal hi.1) (hp.causal hi.2)
  · rw [← h.depend_eq] at hmem
    exact hm (hmem.2 p hp ⟨s, rfl⟩)

/-- Negative world function cuts out the sheet. Restrict to where z is
not in y's causal past, so the nonnegative side means the causal future. -/
lemma cut [GeoAPI] [NormalAPI] {y z : N} (hn : g.Normal U) (hr : g.Regular ∞ U)
    (hy : y ∈ U) (hz : z ∈ U) (hno : ¬g.Causal U z y) :
    let f p := -g.world U p y
    (0 ≤ f z ↔ g.Causal U y z) ∧
    CdAt N line ∞ f z ∧
    (f z = 0 → ∃ k : SmoothBranching.V 4, k ≠ 0 ∧ g.causal z k ∧ bil (g.mat z) k k = 0 ∧
       jac N line f z 0 = -(g.mat z *ᵥ k)) := by
  intro f
  let v := (g.log U z y).vec
  have forb : ¬g.causal z v := mt (hn.causal_iff hz hy).mpr hno
  have hm := hn.good z hz
  have rot : g.Causal U y z ↔ g.causal z (-v) := by
    rw [hn.causal_iff hy hz]
    change _ ↔ g.IsCausal (-(g.log U z y))
    rw [hn.log_swap hy hz,
      show ∀ p : Tangent N, - -p = p from fun p => Tangent.ext rfl (neg_neg _)]
    exact ((hn.lives_log hy hz).flow_causal_iff hn.toRegular).symm
  have sign : 0 ≤ f z ↔ g.causal z (-v) := by
    change 0 ≤ -(bil (g.mat z) v v / 2) ↔ _
    rw [neg_nonneg, div_le_iff₀ (by norm_num), zero_mul]
    refine ⟨fun h ↦ (hm.causal_or_neg h).resolve_left forb, fun h ↦ ?_⟩
    simpa only [bil_neg_left, bil_neg_right, neg_neg] using h.1
  have cd := hn.world_smooth (k := ∞) (by simpa using hr) (by decide) le_rfl hz hy
  refine ⟨sign.trans rot.symm, cd.neg, fun h ↦ ⟨-v, ?_, sign.mp h.ge, ?_, ?_⟩⟩
  · intro hv
    exact forb ((neg_eq_zero.mp hv).symm ▸ (g.cone z).causal_zero)
  · rw [bil_neg_left, bil_neg_right, neg_neg]
    change -(bil (g.mat z) v v / 2) = 0 at h
    exact (div_eq_zero_iff.mp (neg_eq_zero.mp h)).resolve_right (by norm_num)
  · rw [(cd.hasJacAt (by decide)).neg.jac, Matrix.mulVec_neg, neg_neg]
    funext i
    have he := hn.world_jac hz hy (Pi.single i 1)
    rw [bil_eq_dot hm.isSymm, dotProduct_single_one, Matrix.mulVec_single_one] at he
    exact neg_eq_iff_eq_neg.mpr he

lemma enlarge_connected [PathCalc] (hg : g.GoodOn U) {b : N}
    (hc : IsConnected M) (hb : b ∈ M) (y : N) :
    IsConnected (M ∪ {z | g.Chron U b z ∧ ¬g.Causal U y z}) := by
  refine ⟨⟨b, .inl hb⟩, isPreconnected_of_forall b ?_⟩
  rintro z (hz | ⟨⟨p, hp, hm, rfl, rfl⟩, hy⟩)
  · exact ⟨M, subset_union_left, hb, hz, hc.isPreconnected⟩
  refine ⟨p '' Icc 0 1, ?_, mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one),
    mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one),
    isPreconnected_Icc.image _ hp.continuousOn⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact .inl hb
  refine .inr ⟨hp.chron_of_lt hm ht0 (Icc_subset_Icc_right ht.2), fun hz ↦ hy (hz.trans ?_)⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · exact .refl (hm ht)
  exact (hp.chron_of_lt hm ht1 (Icc_subset_Icc_left ht.1)).causal hg

end Support

public theorem make_support [GeoAPI] [NormalAPI] [PathTheory] : SupportAPI := by
  constructor
  intro N g M P H σ x h ho hc hx
  rw [← h.frontier_eq, ho.frontier_eq] at hx
  have fx := mem_closure_iff_frequently.mp hx.2.1
  obtain ⟨U, hn, xu, hp⟩ := h.vacuum.two.toRegular.exists_normal hx.1 univ_mem
  have hU := hn.isOpen.mem_nhds xu
  have hsub := hp.trans inter_subset_left
  have hg := hn.toGoodOn
  have hr := h.vacuum.toRegular.mono hn.isOpen hsub
  obtain ⟨y, hxy, hne, hy⟩ := Support.vertex h hx.1 hx.2.2 hU
  -- b is chosen so points on the new past side
  -- can all be joined back to b, ensuring connectedness.
  obtain ⟨W, hw, hs⟩ := h.strong hx.1 {y}ᶜ (compl_singleton_mem_nhds hne.symm)
  obtain ⟨b, bx, bw⟩ := ((hg.frequent_chron hU).2.and_eventually hw).exists
  have bm : b ∈ M := by
    obtain ⟨z, hz, bz⟩ := (fx.and_eventually (bx.eventually_right hg hn.isOpen)).exists
    exact h.past ((bz.causal hg).mono hsub) hz
  let V := {z | g.Chron U b z}
  have vo : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hz ↦
    Chron.eventually_right hz hg hn.isOpen
  have forb {z} (hz : z ∈ V) (zy : g.Causal U z y) : False :=
    hs bw (mem_of_mem_nhds hw)
      (((Chron.causal hz hg).trans zy).mono hsub) (hxy.mono hsub) rfl
  let f z := -g.world U z y
  let M' := M ∪ {z ∈ V | ¬g.Causal U y z}
  have sv : V ⊆ U := fun _ hz ↦ Chron.right_mem hz
  have cut {z} (hz : z ∈ V) :=
    Support.cut hn hr hxy.left_mem (sv hz) (forb hz)
  have side {z} (hz : z ∈ V) : z ∈ M' ↔ f z < 0 := by
    rw [← not_le, (cut hz).1]
    exact ⟨fun h' ↦ h'.elim (fun hm yz ↦ hy (h.past (yz.mono hsub) hm)) And.right,
      fun hyz ↦ .inr ⟨hz, hyz⟩⟩
  have ct {z} (hz : z ∈ V) : ContinuousAt f z := (cut hz).2.1.continuousAt
  refine ⟨M', {z ∈ V | f z = 0}, ?_, Support.enlarge_connected hg hc bm y,
    subset_union_left,
    union_subset h.subset (fun z hz ↦ hsub (sv hz.1)),
    ⟨bx, le_antisymm ?_ ((cut bx).1.mpr hxy)⟩,
    fun z hz ↦ hsub (sv hz.1), ?_⟩
  · refine isOpen_iff_mem_nhds.mpr ?_
    intro z hz
    rcases hz with hm | hnew
    · exact mem_of_superset (ho.mem_nhds hm) subset_union_left
    have hz := hnew.1
    filter_upwards [vo.mem_nhds hz,
      (ct hz).eventually (gt_mem_nhds ((side hz).mp (.inr hnew)))] with a ha hf
    exact (side ha).mpr hf
  · exact le_of_tendsto_of_frequently (ct bx)
      ((fx.and_eventually (vo.mem_nhds bx)).mono fun z hz ↦
        ((side hz.2).mp (.inl hz.1)).le)
  · intro z hz
    exact ⟨f, V, vo, hz.1, fun _ hu ↦ (cut hu).2.1.cdWithinAt,
      fun _ hu ↦ ⟨side hu, and_iff_right hu, (cut hu).2.2⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Lor.make_support

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
