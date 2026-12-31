module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone

/-!
# Past sets from directional stepping

A closed set invariant under small straight past-timelike steps is invariant
under causal paths (in an open region with regular metric). We propagate
the condition to timelike paths by chord induction; then use push-up.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

open Filter Set
open scoped Topology

section
open Cone.Extensions
variable {U : Set (V 4)} {x y : V 4}

/-- Chord induction in one chart, using only straight timelike segments. -/
public lemma Chron.of_segments [PathTheory] {g : Lor (flat 4)}
    (h : g.Chron U x y) (hg : g.GoodOn U) (ho : IsOpen U)
    (R : V 4 → V 4 → Prop) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (seg : ∀ a b, segment ℝ a b ⊆ U → (∀ z ∈ segment ℝ a b, g.time z (b - a)) → R a b) :
    R x y := by
  refine h.of_chords R trans fun p hp v hv => ?_
  change V 4 at p
  have hc := hg.continuousOn.continuousAt (ho.mem_nhds hp)
  have he := (hc.tendsto.comp (continuous_fst.tendsto (p,v))).eventually_time
    (continuous_snd.tendsto (p,v)) (hg.good p hp) hv
  obtain ⟨A, hA, D, hD, sub⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨ε, hε, sub'⟩ := Metric.mem_nhds_iff.mp (inter_mem hA (ho.mem_nhds hp))
  let B := Metric.ball p ε
  have key {a b} (ha : a ∈ B) (hb : b ∈ B) {c : ℝ} (hc : 0 < c)
      (hd : c • (b - a) ∈ D) : R a b := by
    have hs := ((convex_ball p ε).segment_subset ha hb).trans sub'
    refine seg a b (hs.trans inter_subset_right) fun z hz => ?_
    exact ((hg.good _ (hs hz).2).time_smul_iff hc).mp (sub (a := (z, _)) ⟨(hs hz).1, hd⟩)
  have pb : p ∈ B := Metric.mem_ball_self hε
  refine ⟨D, hD, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hε)] with q hq
  intro c hd
  refine ⟨fun h => key pb hq h hd, fun h => key hq pb (neg_pos.mpr h) ?_⟩
  rw [neg_smul, ← smul_neg, neg_sub]
  exact hd

variable [PathTheory] {K : Set (V 4)} {g : V 4 → Mat 4 4}

lemma Chron.mem_of_pastStep (h : (ofSlice g).Chron U x y)
    (hg : (ofSlice g).GoodOn U) (ho : IsOpen U) (hK : IsClosed K)
    (step : ∀ z ∈ U ∩ K, PDE.PastStep g K z) (hy : y ∈ K) : x ∈ K := by
  refine h.of_segments hg ho (fun a b => b ∈ K → a ∈ K)
    (fun hab hbc hc => hab (hbc hc)) (fun a b sub time hb => ?_) hy
  let p := fun t : ℝ => b - t • (b - a)
  have hc : Continuous p :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have all : Icc 0 1 ⊆ p ⁻¹' K := by
    refine ((hK.preimage hc).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      (by simpa [p]) fun s hs => ?_
    have hm : p s ∈ segment ℝ a b := by
      rw [segment_symm, segment_eq_image']
      refine ⟨s, Ico_subset_Icc_self hs.2, ?_⟩
      dsimp only
      rw [← neg_sub, smul_neg, ← sub_eq_add_neg]
    have tend : Tendsto (fun t => t - s) (𝓝[>] s) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hi : Tendsto id (𝓝[>] s) (𝓝 s) := tendsto_id'.mpr nhdsWithin_le_nhds
          simpa using hi.sub_const s)
        (eventually_mem_nhdsWithin.mono fun t h => show 0 < t - s from sub_pos.mpr h)
    filter_upwards [tend.eventually (step _ ⟨sub hm, hs.1⟩ _ (time _ hm).2 (time _ hm).1)]
      with t ht
    rw [show p s - (t - s) • (b - a) = p t by
      unfold p; rw [sub_smul, sub_sub_sub_cancel_right]] at ht
    exact ht
  simpa [p] using all (right_mem_Icc.mpr zero_le_one)

/-- A closed set has past invariance within an open regular region
if it has the local stepping property there. -/
public lemma pastSet_of_pastStep [PushAPI]
    (hg : (ofSlice g).Regular 1 U) (hK : IsClosed K)
    (step : ∀ z ∈ U ∩ K, PDE.PastStep g K z) :
    (ofSlice g).PastSet U K := by
  intro x y h hy
  apply hK.mem_of_frequently_of_tendsto _ tendsto_id
  exact (hg.toGoodOn.frequent_chron (hg.isOpen.mem_nhds h.left_mem)).2.mono fun z hz =>
    (hg.pushUp.left hz h).mem_of_pastStep hg.toGoodOn hg.isOpen hK step hy

end

/-- The interior of a past set is a past set. -/
public lemma PastSet.interior_of_pushUp [PathTheory] {M : Mfd 4} {g : Lor M} {U K : Set M}
    (h : g.PastSet U K) (hg : g.GoodOn U) (ho : IsOpen U) (hp : g.PushUp U) :
    g.PastSet U (interior K) := by
  intro x y hxy hy
  obtain ⟨z, hyz, hz⟩ := ((hg.frequent_chron (ho.mem_nhds hxy.right_mem)).1.and_eventually
    (mem_interior_iff_mem_nhds.mp hy)).exists
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(hp.right hxy hyz).eventually_left hg ho] with x hx using h (hx.causal hg) hz

/-- An open set equal to the interior of its closure has past invariance
if its closure has the local stepping property. -/
public lemma pastSet_of_pastStep_closure [PathTheory] [PushAPI]
    {U D : Set (V 4)} {g : V 4 → Mat 4 4}
    (hg : (ofSlice g).Regular 1 U) (hD : interior (closure D) = D)
    (step : ∀ z ∈ U ∩ closure D, PDE.PastStep g (closure D) z) :
    (ofSlice g).PastSet U D := by
  rw [← hD]
  exact (pastSet_of_pastStep hg isClosed_closure step).interior_of_pushUp
    hg.toGoodOn hg.isOpen hg.pushUp

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
