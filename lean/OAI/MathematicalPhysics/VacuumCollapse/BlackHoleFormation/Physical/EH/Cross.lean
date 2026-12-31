module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoPath

/-!
# No crossing of a future Cauchy horizon by event-horizon generators

Local corner argument for §JG5 at regular endpoints, phrased in terms of
illumination instead of hypersurface data on the Cauchy horizon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH

set_option autoImplicit false

open SmoothBranching
open Set Filter SmoothBranching.Lor
open scoped Topology

variable {M : Mfd 4} {g : Lor M} {V U : Set M}
variable [PathTheory] [LimitAPI] [GeoAPI] [NormalAPI]

omit [LimitAPI] in
private lemma compare (h : g.Normal U) {x y z w : M}
    (hxy : g.Causal U x y) (hne : x ≠ y)
    (hyz : g.Causal U y z) (hnz : ¬ g.Chron U x z)
    (hyw : g.Causal U y w) (hnw : ¬ g.Chron U x w) :
    g.Causal U z w ∨ g.Causal U w z := by
  let p := g.log U x y
  have hx := hxy.left_mem
  have hp : g.IsCausal p := (h.causal_iff hx hxy.right_mem).mp hxy
  have later {z} (hz : g.Causal U y z) (hn : ¬ g.Chron U x z) :
      ∃ t, g.Lives U p t ∧ g.pos U p t = z := by
    obtain ⟨t, -, e⟩ := h.log_collinear hxy hz hn hne
    have e : g.log U x z = t • p := Tangent.ext (by simp [p]) e
    have hl := h.lives_log hx hz.right_mem
    rw [e, h.toRegular.lives_smul, mul_one] at hl
    exact ⟨t, hl, by rw [← hl.exp_smul h.toRegular, ← e, h.exp_log hx hz.right_mem]⟩
  obtain ⟨s, hs, rfl⟩ := later hyz hnz
  obtain ⟨t, ht, rfl⟩ := later hyw hnw
  exact (le_total _ _).imp (h.causal_pos hp hs ht) (h.causal_pos hp ht hs)

/-- Escape funnel: an achronal boundary ray lying also in the edge of some
larger past set near its endpoint controls a whole local past cone.

Here the smaller past set V (visible including Scri) escapes U to Scri.
The larger D is the retained set. A ray through D \\ V arriving at a point p
(in closure V) forces distant members of the causal past of p to reach a fixed
compact subset of D. Thus if p is illuminated by an emitter escaping D
to the future with no accumulation at p, such a ray is impossible by GH.

Indeed p admits a local successor y in closure V, by taking the limit of
signals up to their first exit. Any local predecessor z of p outside D
therefore lies on the continuation backwards of the generator p→y. But
so does the tail of the given ray, a contradiction since D is past.
-/
public lemma funnel {A D : Set M} (hg : g.Regular 2 U) (hU : U ⊆ A)
    (hD : g.PastSet A D) (hV : g.PastSet A V) (hVD : V ⊆ D)
    (escape : ∀ x ∈ V, ∃ y ∈ V \ U, g.Causal A x y)
    {q : ℝ → M} (hq : g.CausalOn q (Ici 0)) (hqm : MapsTo q (Ici 0) (D \ V))
    {p : M} (hp : p ∈ U) (hpv : p ∈ closure V) (he : Tendsto q atTop (𝓝 p))
    {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ x ∉ W, g.Causal A x p → x ∈ g.past A K := by
  obtain ⟨T, hT, τ, ht⟩ := hg.exists_temporalOn hp
  rw [hg.isOpen.nhdsWithin_eq hp] at hT
  obtain ⟨N, hn, hpN, hN⟩ := hg.reverse.exists_normal hp (inter_mem hT hW)
  have hNU := hN.trans inter_subset_left
  have hNA := hNU.trans hU
  have hNg := hg.toGoodOn.mono hNU
  have htN := ht.mono ((hN.trans inter_subset_right).trans inter_subset_left)
  obtain ⟨K, hkc, hpi, hk⟩ := exists_compact_subset hn.isOpen hpN
  have hpk := interior_subset hpi
  let F := K \ interior K
  have hf : IsCompact F := hkc.diff isOpen_interior
  have hki : closure (interior K) ⊆ K := closure_minimal interior_subset hkc.isClosed
  have hfk : frontier (interior K) ⊆ F := by
    rw [isOpen_interior.frontier_eq]; exact sdiff_subset_sdiff_left hki
  have hgk := hNg.mono hk
  have gh := ((htN.mono hk).stronglyCausal hgk).gh_of_compact hgk hkc
  obtain ⟨y, ⟨hy, hyv⟩, hpy⟩ : p ∈ g.past K (F ∩ closure V) := by
    apply gh.relClosed_past (hf.inter_right isClosed_closure) (fun _ h => h.1.1)
    refine ⟨hpk, mem_closure_iff_frequently.mpr ?_⟩
    refine ((mem_closure_iff_frequently.mp hpv).and_eventually (isOpen_interior.mem_nhds hpi)).mono ?_
    rintro x ⟨hx, hxi⟩
    obtain ⟨z, ⟨hz, hzU⟩, hxz⟩ := escape _ hx
    rcases hxz.exit_or isOpen_interior hxi with a | ⟨y, hy, hxy, hyz⟩
    · exact (hzU (hNU (hk (interior_subset a.right_mem.2)))).elim
    · exact ⟨y, ⟨hfk hy, subset_closure (hV hyz hz)⟩, hxy.mono fun _ h => hki h.2⟩
  have ny : y ≠ p := fun e => hy.2 (e.symm ▸ hpi)
  have nyc {x} (hx : x ∉ V) (h : g.reverse.Chron N y x) : False := by
    obtain ⟨z, hz, hxz⟩ := ((mem_closure_iff_frequently.mp hyv).and_eventually
      (h.of_reverse.eventually_right hNg hn.isOpen)).exists
    exact hx (hV ((hxz.causal hNg).mono hNA) hz)
  refine ⟨g.past K {p} ∩ F, gh.isCompact_past_inter isCompact_singleton
    (singleton_subset_iff.mpr hpk) hf (fun _ h => h.1), ?_, ?_⟩
  · rintro z ⟨hzp, hz⟩
    by_contra hzd
    have hzpN := (mem_past_singleton.mp hzp).mono hk
    have nz : z ≠ p := fun e => hz.2 (e.symm ▸ hpi)
    obtain ⟨t, ht⟩ : ∃ t, ∀ s ≥ t, 0 ≤ s ∧ q s ∈ N ∧ τ z < τ (q s) := by
      exact eventually_atTop.mp ((eventually_ge_atTop 0).and
        ((he.eventually (hn.isOpen.mem_nhds hpN)).and
          (((htN p hpN).cdAt.continuousAt.tendsto.comp he).eventually
            (lt_mem_nhds (hzpN.temporal_lt hNg htN nz)))))
    have ht0 := (ht t le_rfl).1
    have htp : g.Causal N (q t) p :=
      (hq.mono (Ici_subset_Ici.mpr ht0)).causal_upper ordConnected_Ici
        (fun s hs => (ht s hs).2.1) self_mem_Ici (by rwa [upperEnd_Ici]) hpN
    rcases compare hn (hpy.mono hk).reverse ny hzpN.reverse
        (nyc (fun h => hzd (hVD h))) htp.reverse (nyc (hqm ht0).2) with hzq | hqz
    · exact ((ht t le_rfl).2.2).not_ge (hzq.of_reverse.temporal_le htN)
    · exact hzd (hD (hqz.of_reverse.mono hNA) (hqm ht0).1)
  · intro x hx hxp
    have hxi : x ∉ interior K := fun h => hx (hN (hk (interior_subset h))).2.2
    obtain ⟨z, hz, hxz, hzp⟩ := hxp.enter isOpen_interior hxi hpi
    exact ⟨z, ⟨mem_past_singleton.mpr (hzp.mono fun _ h => hki h.2), hfk hz⟩, hxz⟩

omit [PathTheory] [GeoAPI] [NormalAPI] in
/-- The missing boundary of the past of a relatively closed set is ruled by
endless rays (here we'll take T to be Scri). -/
public lemma ray {D T : Set M} (hg : g.GoodOn D) (hl : IsLocallyClosed D)
    (ht : closure T ∩ D ⊆ T) (hv : g.past D T = V)
    {x : M} (hx : x ∈ D) (hxv : x ∈ closure V \ V) :
    ∃ q, g.Ray D q ∧ q 0 = x ∧ MapsTo q (Ici 0) (closure V \ V) := by
  subst V
  let E := D ∩ closure (g.past D T)
  have he : E ⊆ D := inter_subset_left
  have hpa : g.PastSet D (g.past D T) := pastSet_past ..
  obtain ⟨f, hf⟩ : ∃ f : M → M, ∀ x ∈ g.past D T, f x ∈ T ∧ g.Causal E x (f x) := by
    apply (Classical.skolem (p := fun x y : M => x ∈ g.past D T → y ∈ T ∧ g.Causal E x y)).mp
    intro y
    by_cases hy : y ∈ g.past D T
    · obtain ⟨z, hz, hyz⟩ := hy
      refine ⟨z, fun _ => ⟨hz, hyz.restrict ?_⟩⟩
      intro w _ hw
      exact ⟨hw.left_mem, subset_closure ⟨z, hz, hw⟩⟩
    · exact ⟨y, fun h => (hy h).elim⟩
  have hlE : IsLocallyClosed E := by
    obtain ⟨O, C, h1, h2, rfl⟩ := hl
    exact ⟨O, _, h1, h2.inter isClosed_closure, inter_assoc ..⟩
  obtain ⟨l, hv, hx'⟩ := mem_closure_iff_ultrafilter.mp hxv.1
  rcases (hg.mono he).ray_or_limit (l := l) (p := id) (q := f)
    hlE ⟨hx, hxv.1⟩ hx'
    (mem_of_superset hv fun _ hi => (hf _ hi).2)
    with ⟨q, hq, rfl⟩ | ⟨y, hy, hxy⟩
  · refine ⟨q, hq.of_closed he ?_, rfl, ?_⟩
    · exact fun _ h => ⟨h.2, closure_minimal inter_subset_right isClosed_closure h.1⟩
    · exact fun _ hs => ⟨(hq.mapsTo hs).2, fun h =>
        hxv.2 (hpa ((hq.causal le_rfl hs).mono he) h)⟩
  · have hyT := isClosed_closure.mem_of_tendsto hy
      (mem_of_superset hv fun _ hi => subset_closure (hf _ hi).1)
    exact (hxv.2 ⟨y, ht ⟨hyT, he hxy.right_mem⟩, hxy.mono he⟩).elim

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EH
