module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalCBG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI

/-!
# Initial development

For maximal globally hyperbolic development existence, one needs a seed:
an initial (possibly nonmaximal) development of given smooth vacuum data.
Here we isolate the causal shrink argument converting local PDE existence
along the whole noncompact slice into a seed with the Cauchy property.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

section
namespace Lor

open Set Filter
open scoped Topology ContDiff

variable {N : Mfd 4}

/-- One half of a small Cauchy neighborhood for a temporal slice.
An event is "safe" if some compact box protects its past back to time zero:
the event is inside and no path reaches it from the frontier at nonnegative time.

We define it without imposing the nonnegative-time condition at the event
itself, for openness at the slice. -/
private def Safe (g : Lor N) (V : Set N) (τ : N → ℝ) (x : N) : Prop :=
  ∃ K : Set N, IsCompact K ∧ K ⊆ V ∧ x ∈ interior K ∧
    ∀ y ∈ frontier K, 0 ≤ τ y → ¬ g.Causal K y x

variable {g : Lor N} {V : Set N} {τ : N → ℝ} {x : N}

private theorem Safe.mem (h : Safe g V τ x) : x ∈ V := by
  obtain ⟨_, _, hs, hx, _⟩ := h
  exact hs (interior_subset hx)

private theorem ct (ht : g.TemporalOn τ V) (hx : x ∈ V) :
    ContinuousAt τ x :=
  (ht _ hx).cdAt.continuousAt

variable [PathTheory] [LimitAPI]

private theorem safe_of_nonpos (hg : g.GoodOn V) (ho : IsOpen V)
    (ht : g.TemporalOn τ V) (hx : x ∈ V) (hn : τ x ≤ 0) : Safe g V τ x := by
  obtain ⟨K, hxK, hK, hKV, _⟩ := hg.exists_compact_temporal ho.isLocallyClosed hx
    self_mem_nhdsWithin
  rw [ho.nhdsWithin_eq hx, ← mem_interior_iff_mem_nhds] at hxK
  refine ⟨K, hK, hKV, hxK, ?_⟩
  intro y hy hy' h
  have hne : y ≠ x := by rintro rfl; exact hy.2 hxK
  exact ((h.mono hKV).temporal_lt hg ht hne).not_ge (hn.trans hy')

omit [PathTheory] in
private theorem open_safe (hg : g.GoodOn V) (ht : g.TemporalOn τ V) :
    IsOpen {x | Safe g V τ x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨K, hK, hKV, hx, hs⟩
  have Kf : frontier K ⊆ K := frontier_subset_iff_isClosed.mpr hK.isClosed
  have c : IsCompact (frontier K ∩ τ ⁻¹' Ici 0) := by
    have cont : ContinuousOn τ (frontier K) := fun _ hy =>
      (ct ht (hKV (Kf hy))).continuousWithinAt
    exact hK.of_isClosed_subset (cont.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Ici)
      (inter_subset_left.trans Kf)
  have cg := hg.mono hKV
  have ev : ∀ᶠ z in 𝓝 x, ∀ y ∈ frontier K ∩ τ ⁻¹' Ici 0, ¬ g.Causal K y z := by
    apply c.eventually_forall_of_forall_eventually
    intro y hy
    apply ((((ht.mono hKV).stronglyCausal cg).isClosed_causal cg hK).isOpen_compl.preimage
      continuous_swap).mem_nhds
    exact hs y hy.1 hy.2
  filter_upwards [ev, isOpen_interior.mem_nhds hx] with z hz hzK
  exact ⟨K, hK, hKV, hzK, fun y hy hy' => hz y ⟨hy, hy'⟩⟩

/-- The past half of a line cannot stay at nonnegative times. It would be
locked in the initial point's compact box: even the closed past to time zero
there (`A` below) is covered by the safety rule. -/
private theorem not_line {U : Set N} {p : ℝ → N}
    (hg : g.GoodOn V) (ht : g.TemporalOn τ V)
    (left : ∀ x ∈ U, g.Safe V τ x)
    (right : ∀ x, 0 ≤ τ x → g.Safe V τ x → x ∈ U)
    (hp : g.Line U p) (hn : ∀ t, 0 ≤ τ (p t)) : False := by
  obtain ⟨K, hK, hKV, hx, hs⟩ := left _ (hp.mem 0)
  have cg := hg.mono hKV
  let A := {y | g.Causal K y (p 0)} ∩ τ ⁻¹' Ici 0
  have closed : IsClosed {y | g.Causal K y (p 0)} :=
    (((ht.mono hKV).stronglyCausal cg).isClosed_causal cg hK).preimage
      (continuous_id.prodMk continuous_const)
  have cont : ContinuousOn τ {y | g.Causal K y (p 0)} := fun _ hy =>
    (ct ht (hKV (Causal.left_mem hy))).continuousWithinAt
  have hc : IsCompact A := hK.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed closed isClosed_Ici)
    (fun _ hy => Causal.left_mem hy.1)
  have hAU : A ⊆ U := by
    rintro y ⟨hy : g.Causal K _ _, hy'⟩
    refine right y hy' ⟨K, hK, hKV, ?_, fun z h h' hz => hs z h h' (hz.trans hy)⟩
    by_contra h
    exact hs y ⟨subset_closure hy.left_mem, h⟩ hy' hy
  have hUV : U ⊆ V := fun _ hy => (left _ hy).mem
  have sc : g.StronglyCausal U := fun _ hy =>
    (ht.stronglyCausal hg (hUV hy)).mono hUV
  obtain ⟨t, ht0, htA⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hp.reverse.ray.escapes sc.reverse hc hAU)).exists
  rcases (hp.causal (neg_nonpos.mpr ht0)).reverse.exit_or isOpen_interior hx with
    h | ⟨z, hz, h, h'⟩
  · exact htA ⟨h.of_reverse.mono (inter_subset_right.trans interior_subset), hn _⟩
  · have hcl : closure (interior K) ⊆ K := closure_minimal interior_subset hK.isClosed
    have htz := h'.of_reverse.temporal_le (ht.mono hUV)
    exact hs z (frontier_interior_subset hz) ((hn _).trans htz)
      (h.of_reverse.mono (inter_subset_right.trans hcl))

/-- A temporal slice has a Cauchy neighborhood, also when noncompact. -/
public theorem cauchy_neighborhood (hg : g.GoodOn V) (ho : IsOpen V) (ht : g.TemporalOn τ V) :
    ∃ U, IsOpen U ∧ U ⊆ V ∧ g.Cauchy U {x ∈ V | τ x = 0} := by
  let U := {x | g.Safe V τ x} ∩ {x | g.reverse.Safe V (-τ) x}
  have gr := PathTheory.good_reverse hg
  have tr := ht.reverse
  have sub : U ⊆ V := fun _ hx => Safe.mem hx.1
  refine ⟨U, (open_safe hg ht).inter (open_safe gr tr), sub, ?_, ?_, ?_⟩
  · rintro x ⟨hx, he⟩
    exact ⟨safe_of_nonpos hg ho ht hx he.le,
      safe_of_nonpos gr ho tr hx (neg_nonpos.mpr he.ge)⟩
  · rintro a ⟨_, ha⟩ b ⟨_, hb⟩ x hax hxb
    by_contra h
    exact ((hax.mono sub).temporal_lt hg ht h).not_ge
      (((hxb.mono sub).temporal_le ht).trans (hb.trans ha.symm).le)
  intro p hp
  obtain ⟨a, ha⟩ : ∃ t, τ (p t) < 0 := by
    by_contra! h
    exact not_line hg ht (U := U) (fun _ hx => hx.1)
      (fun _ hx hs => ⟨hs, safe_of_nonpos gr ho tr hs.mem (neg_nonpos.mpr hx)⟩) hp h
  obtain ⟨b, hb⟩ : ∃ t, 0 < τ (p t) := by
    by_contra! h
    exact not_line gr tr (U := U) (fun _ hx => hx.2)
      (fun _ hx hs => ⟨safe_of_nonpos hg ho ht hs.mem (neg_nonneg.mp hx), hs⟩)
      hp.reverse (fun _ => neg_nonneg.mpr (h _))
  have cont : Continuous (τ ∘ p) := continuous_iff_continuousAt.mpr fun t =>
    (ct ht (sub (hp.mem t))).comp hp.continuous.continuousAt
  obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
    cont.continuousOn (show (0 : ℝ) ∈ _ from ⟨ha.le, hb.le⟩)
  exact ⟨t, sub (hp.mem t), ht⟩

end Lor
end

open Set
open scoped Topology ContDiff

public section

/-- A development to seed the maximality construction. -/
class Cau.DevSeed : Prop where
  exists_dev {d : Data} (hd : d.SmoothVac) :
    ∃ (N : Mfd 4) (g : Lor N), ∃ U σ, g.Dev U σ ∧ g.data σ = d

namespace Data.SmoothVac
export Cau.DevSeed (exists_dev)

/-- Existence of a maximal globally hyperbolic development of smooth vacuum data. -/
theorem exists_mg [Cau.DevSeed] [Cau.CBG] {d : Data} (hd : d.SmoothVac) :
    ∃ (N : Mfd 4) (g : Lor N) (σ : V 3 → N), g.MG univ σ ∧ g.data σ = d := by
  obtain ⟨_, _, _, _, hs, hd'⟩ := hd.exists_dev
  obtain ⟨_, _, _, h, h'⟩ := hs.exists_mg
  exact ⟨_, _, _, h, h'.trans hd'⟩

end Data.SmoothVac

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-- Seed from vacuum existence along the noncompact slice. -/
theorem Cau.DevSeed.of_solution [Lor.PathTheory] [Lor.LimitAPI]
    (solve : ∀ d : Data, d.SmoothVac →
      ∃ g : Lor (flat 4), ∃ V, g.RicciFlat ∞ V ∧ range (tx 0) ⊆ V ∧
        g.data (tx 0) = d ∧ g.TemporalOn (fun z : SmoothBranching.V 4 => z 0) V) :
    Cau.DevSeed := by
  constructor
  intro d hd
  obtain ⟨g, S, hg, hS, hdata, ht⟩ := solve d hd
  obtain ⟨U, hu, hUS, hc⟩ := Lor.cauchy_neighborhood hg.toGoodOn hg.isOpen ht
  have yr : {z : V 4 | z ∈ S ∧ z 0 = 0} = range (tx 0) := by
    ext z
    exact ⟨fun hz => ⟨sp z, hz.2 ▸ tx_sp z⟩, fun hz => ⟨hS hz, by obtain ⟨_, rfl⟩ := hz; rfl⟩⟩
  have c : g.Cauchy U (range (tx 0)) := yr ▸ hc
  have gu := hg.mono hu hUS
  have e : Topology.IsEmbedding (tx 0 : V 3 → V 4) :=
    (txCLE 3).toHomeomorph.isEmbedding.comp (isEmbedding_prodMkRight 0)
  refine ⟨_, g, U, tx 0, ⟨⟨gu, ?_⟩, ?_, e, ?_, c⟩, hdata⟩
  · exact c.isConnected gu.toGoodOn hu (isConnected_range e.continuous)
  · exact cdOn_flat_iff.mpr ((txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  · intro x
    rw [hdata]
    exact (hd.vac x).pos

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
