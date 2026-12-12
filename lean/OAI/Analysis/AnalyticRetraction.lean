module

public import OAI.Analysis.AnalyticPathAvoidance
public import OAI.Analysis.AnalyticPlots

/-!
# Local analytic retracts

Local analytic retractions give local analytic parametrizations, and
they allow paths to avoid subsets cut out by analytic equations.
-/

@[expose] public noncomputable section

namespace OAI.Analysis

open Set Filter _root_.Topology

variable {X : Type} [TopologicalSpace X]

variable {ι : Type} [Fintype ι]

/-- At each point, locally given as a retract. The retraction function
need satisfy no conditions away from that point. -/
def HasLocalAnalyticRetractions (s : Set (ι → ℂ)) : Prop :=
  ∀ z : s, ∃ R : (ι → ℂ) → s, AnalyticAt ℂ (Subtype.val ∘ R) z.val ∧
    ∀ᶠ (w : s) in 𝓝 z, R w = w

variable {s : Set (ι → ℂ)}

private theorem exists_eventually_subtype_val {T E : Type} {U : Set E} (hn : U.Nonempty) {g : T → E}
    {l : Filter T} (h : ∀ᶠ t in l, g t ∈ U) :
    ∃ r : T → U, g =ᶠ[l] (Subtype.val ∘ r) := by
  classical
  refine ⟨fun t => if ht : g t ∈ U then ⟨_, ht⟩ else hn.coe_sort.some, h.mono fun t ht => ?_⟩
  simp [ht]

theorem hasLocalAnalyticRetractions_of_eventually
    (h : ∀ z ∈ s, ∃ r, AnalyticAt ℂ r z ∧ (∀ᶠ w in 𝓝 z, r w ∈ s) ∧ r =ᶠ[𝓝[s] z] id) :
    HasLocalAnalyticRetractions s := by
  intro z
  obtain ⟨r, ra, rm, re⟩ := h z z.2
  obtain ⟨R, eq⟩ := exists_eventually_subtype_val ⟨_, z.2⟩ rm
  refine ⟨R, ra.congr eq, ?_⟩
  have t : Tendsto Subtype.val (𝓝 z) (𝓝[s] z.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt, .of_forall fun _ => Subtype.property _⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually eq, t.eventually re]
  exact fun _ h e => Subtype.ext (h.symm.trans e)

open Metric in
theorem HasLocalAnalyticRetractions.analyticAvoidanceAt (h : HasLocalAnalyticRetractions s) {B : Set s}
    (cut : ∀ w ∈ B, ∃ f : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ f s ∧
      f w ≠ 0 ∧ ∀ u : s, u ∉ B → f u = 0) (z : s) :
    HasAnalyticAvoidanceAt B z := by
  obtain ⟨R, ra, re⟩ := h z
  obtain ⟨a, ap, ab⟩ := Metric.mem_nhds_iff.mp ra.eventually_analyticAt
  let U := ball z.val a
  have zu : z.val ∈ U := mem_ball_self ap
  have jm : ∀ᶠ w in 𝓝 z, w.val ∈ U :=
    continuous_subtype_val.continuousAt.eventually (isOpen_ball.eventually_mem zu)
  obtain ⟨j, je⟩ := exists_eventually_subtype_val ⟨_, zu⟩ jm
  have rc : ContinuousOn R U :=
    IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr (AnalyticOnNhd.continuousOn ab)
  refine ⟨ι, inferInstance, U, isOpen_ball, convex_ball ..,
    ⟨U.domRestrict R, rc.domRestrict⟩, j, ?_, ?_⟩
  · filter_upwards [je.eventuallyEq_nhds, re] with w hw he
    exact ⟨IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
      (continuous_subtype_val.continuousAt.congr_of_eventuallyEq hw.symm),
      (congrArg R hw.self_of_nhds.symm).trans he⟩
  · intro y hy
    obtain ⟨f, fa, ne, zero⟩ := cut _ hy
    exact ⟨f ∘ (Subtype.val ∘ R),
      fun x hx => (fa ((Subtype.val ∘ R) x) (R x).2).comp (ab hx), ne, fun _ h => zero _ h⟩


theorem HasLocalAnalyticRetractions.hasAnalyticParametrizations (hs : HasLocalAnalyticRetractions s) :
    HasAnalyticParametrizations ((↑) : s → (ι → ℂ)) := by
  intro z
  obtain ⟨R, ra, re⟩ := hs z
  have rc : ∀ᶠ w in 𝓝 z.val, ContinuousAt R w :=
    ra.eventually_analyticAt.mono fun _ hw =>
      IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr hw.continuousAt
  have eq := re.self_of_nhds
  refine ⟨ι, inferInstance, z.val, R, ⟨rc, ra⟩, eq, le_antisymm ?_ ?_⟩
  · simpa only [eq] using! rc.self_of_nhds.tendsto
  · intro t ht
    have e := continuous_subtype_val.continuousAt (x := z)
    filter_upwards [e.eventually (eventually_mem_set.mpr ht), re] with w hw he
    exact he ▸ (hw : R w ∈ t)

/-- Plot-holomorphic iff locally analytic in ambient coordinates,
also on any space locally homeomorphic to the piece. -/
theorem HasLocalAnalyticRetractions.analyticAlongPlots_iff (hs : HasLocalAnalyticRetractions s)
    {p : X → s} (hp : IsLocalHomeomorph p)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : X → E) :
    AnalyticAlongPlots (Subtype.val ∘ p) f ↔
      ∀ x, ∃ g, AnalyticAt ℂ g (p x).val ∧ f =ᶠ[𝓝 x] (fun y => g (p y).val) := by
  constructor
  · intro h x
    obtain ⟨e, hx, rfl⟩ := hp x
    obtain ⟨R, ra, re⟩ := hs (e x)
    have rc : ∀ᶠ w in 𝓝 (e x).val, ContinuousAt R w :=
      ra.eventually_analyticAt.mono fun _ hw =>
        IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr hw.continuousAt
    have rt := rc.self_of_nhds.eventually (e.open_target.eventually_mem
      (by rw [re.self_of_nhds]; exact e.map_source hx))
    refine ⟨_, h (φ := e.symm ∘ R) ⟨?_, ?_⟩, ?_⟩
    · filter_upwards [rt, rc] with w ht hc using (e.symm.continuousAt ht).comp hc
    · exact ra.congr (rt.mono fun _ ht => congrArg Subtype.val (e.right_inv ht).symm)
    · filter_upwards [(e.continuousAt hx).eventually re, e.open_source.eventually_mem hx]
      simp only [Function.comp_apply]
      exact fun _ he hy => by rw [he, e.left_inv hy]
  · intro h n _ v φ hφ
    obtain ⟨g, ga, ge⟩ := h (φ v)
    exact (ga.comp_of_eq hφ.analyticAt rfl).congr (hφ.eventually_continuousAt.self_of_nhds.eventually ge.symm)

end OAI.Analysis
