module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation.PropagateGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MiddlePatch

/-!
# Compact evolution through margins

Using the middle-region solver of SB on a compact region. Two useful
features are:

* two-sided margins around any compact set which is dependent (in
  an infinitesimal sense) on the slice;
* **exact agreement** with prescribed local continuations through
  the slice, if supplied as part of a comparison field converging
  sufficiently well. This works because the comparison also sets
  the gauge in the reduced system.

See `Evolve.solve`. Margin convergence and local comparisons are
spoken of here in fixed coordinates. Only later do we address the
change of gauge required for the AP chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

@[expose] public section

/-!
## Thickening the domain of dependence
-/

section Domain
open SmoothBranching.PDE

/-- Closed under small strict-timelike steps towards time zero. -/
structure BaseSet (g : V 4 → Mat 4 4) (K : Set (V 4)) : Prop where
  compact : IsCompact K
  past {p} : p ∈ K → 0 < p 0 → PastStep g K p
  future {p} : p ∈ K → p 0 < 0 → FutureStep g K p
  cd : ∀ p ∈ K, ContDiffAt ℝ 1 g p
  sliced : ∀ p ∈ K, Sliced (g p)

namespace BaseSet

variable {K : Set (V 4)} {g : V 4 → Mat 4 4}

/-- A fixed larger domain still depending on the slice,
for sufficiently close metrics. -/
private theorem thicken (h : BaseSet g K) {U : Set (V 4)} (hU : U ∈ 𝓝ˢ K) :
    ∃ L, L ∈ 𝓝ˢ K ∧ IsCompact L ∧ L ⊆ U ∧
      ∃ δ > 0, ∀ u : V 4 → Mat 4 4, (∀ p ∈ L, dist (u p) (g p) ≤ δ) →
        Depends u L {p | p 0 = 0} := by
  obtain ⟨ε, hε, hu⟩ := h.compact.exists_cthickening_subset_open isOpen_interior
    (show K ⊆ interior U from fun p hp =>
      mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hU p hp))
  obtain ⟨A, cA, nA, dA, a, ha, sA⟩ :=
    Propagation.stable h.compact (s := -1) (by norm_num) h.cd h.sliced hε
  obtain ⟨B, cB, nB, dB, b, hb, sB⟩ :=
    Propagation.stable h.compact (s := 1) (by norm_num) h.cd h.sliced hε
  let L := (A ∩ {p | 0 ≤ p 0}) ∪ (B ∩ {p | p 0 ≤ 0})
  have cL : IsCompact L :=
    (cA.inter_right (isClosed_le continuous_const (continuous_apply 0))).union
      (cB.inter_right (isClosed_le (continuous_apply 0) continuous_const))
  refine ⟨L, ?_, cL, ?_, min a b, lt_min ha hb, ?_⟩
  · rw [mem_nhdsSet_iff_forall]
    intro p hp
    filter_upwards [nA p hp, nB p hp] with q qa qb
    exact (le_total 0 (q 0)).imp (fun h => ⟨qa, h⟩) (fun h => ⟨qb, h⟩)
  · intro p hp
    obtain ⟨x, hx, hd⟩ := hp.elim (fun h => dA p h.1) (fun h => dB p h.1)
    exact interior_subset (hu (Metric.mem_cthickening_of_dist_le _ _ _ _ hx hd))
  · intro u hd
    refine Depends.compact cL 0 fun p hp => ?_
    rcases lt_trichotomy 0 (p 0) with ht | ht | ht
    · refine .inl (.inl ⟨ht, ?_⟩)
      have hA := hp.resolve_right (fun h => ht.not_ge h.2)
      -- Otherwise a failure to step on the original set, at
      -- some x no earlier than p (similarly for negative times).
      rcases sA u p hA.1 (le_min_iff.mp (hd p hp)).1 with hs | ⟨x, hx, _, hle, hn⟩
      · exact PastStep.mono ((Propagation.step_neg.mp hs).inter (.of_mem_nhds
          (((continuous_apply 0).tendsto p) (le_mem_nhds ht)))) subset_union_left
      · simp only [neg_mul, one_mul, neg_le_neg_iff] at hle
        exact absurd (Propagation.step_neg.mpr (h.past hx (ht.trans_le hle))) hn
    · exact .inr ht.symm
    · refine .inl (.inr ⟨ht, ?_⟩)
      have hB := hp.resolve_left (fun h => ht.not_ge h.2)
      rcases sB u p hB.1 (le_min_iff.mp (hd p hp)).2 with hs | ⟨x, hx, _, hle, hn⟩
      · exact FutureStep.mono ((Propagation.step_pos.mp hs).inter (.of_mem_nhds
          (((continuous_apply 0).tendsto p) (ge_mem_nhds ht)))) subset_union_right
      · simp only [one_mul] at hle
        exact absurd (Propagation.step_pos.mpr (h.future hx (hle.trans_lt ht))) hn

private lemma singleton {p : V 4} (ht : p 0 = 0) (hg : ContDiffAt ℝ 1 g p)
    (hs : Sliced (g p)) : BaseSet g {p} where
  compact := isCompact_singleton
  past := by rintro _ rfl hl; exact absurd hl (not_lt.mpr ht.le)
  future := by rintro _ rfl hl; exact absurd hl (not_lt.mpr ht.ge)
  cd := by rintro _ rfl; exact hg
  sliced := by rintro _ rfl; exact hs

variable {ι : Type*} {l : Filter ι}

/-- Local uniform assertion propagated on a compact dependency set. -/
private lemma propagate (h : BaseSet g K)
    {u : ι → V 4 → Mat 4 4} {k : ℕ∞ω}
    (hu : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, TendsCAt k l u g q)
    (P Q : ι → V 4 → Prop)
    (hP : ∀ p ∈ K, ∀ᶠ z in l ×ˢ 𝓝 p, P z.1 z.2)
    (hPQ : ∀ i (L : Set (V 4)), Depends (u i) L {q | q 0 = 0} →
      (∀ p ∈ L, P i p) → ∀ p ∈ L, Q i p) :
    ∀ p ∈ K, ∀ᶠ z in l ×ˢ 𝓝 p, Q z.1 z.2 := by
  have hev : ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z.1 z.2 :=
    h.compact.mem_prod_nhdsSet_of_forall hP
  obtain ⟨_, hi, A, hA, he⟩ := eventually_prod_iff.mp hev
  have hset : {q | TendsCAt k l u g q} ∈ 𝓝ˢ K :=
    mem_nhdsSet_iff_forall.mpr hu
  obtain ⟨L, hL, hc, hs, δ, hδ, hd⟩ := h.thicken (inter_mem hset hA)
  have close : ∀ᶠ i in l, ∀ p ∈ L, dist (u i p) (g p) ≤ δ := by
    refine hc.eventually_all fun p hp => ?_
    have ht : TendsCAt k l u g p := (hs hp).1
    exact (ht.tendsto.dist (ht.contDiffAt.continuousAt.tendsto.comp tendsto_snd)).eventually
      (ge_mem_nhds (by rwa [dist_self]))
  intro p hp
  filter_upwards [tendsto_fst.eventually close, tendsto_fst.eventually hi,
    tendsto_snd.eventually (mem_nhdsSet_iff_forall.mp hL p hp)] with z hz hzi hzL
  exact hPQ z.1 L (hd _ hz) (fun q hq => he hzi (hs hq).2) z.2 hzL

end BaseSet

end Domain

/-!
## Compact vacuum evolution

Contract for through-boundary finite-regularity evolution. Slice
data converge strongly, with margins. One may prescribe a comparison
field through the slab; where it is an actual continuation (in a
uniform germ at the bottom), the solver can be made to agree there.
This uses the middle patch solver with weight one.
-/

namespace Evolve

abbrev Metric := V 4 → Mat 4 4

structure Comparison (n : ℕ) (K : Set (V 4)) (g : Metric) (cmp : ℕ → Metric) : Prop where
  exact_sol : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Sliced (g q) ∧ Coord.ricci g q = 0
  sym : ∀ p ∈ K, ∀ᶠ z in atTop ×ˢ 𝓝 p, (cmp z.1 z.2).IsSymm
  tends : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, TendsCAt n atTop cmp g q

structure Initial (n : ℕ) (K : Set (V 4)) (g : Metric) (d : ℕ → Data) : Prop where
  vac {x} : tx 0 x ∈ K → ∀ᶠ z in atTop ×ˢ 𝓝 x, (d z.1).VacAt z.2
  tends {x} : tx 0 x ∈ K → ∀ᶠ y in 𝓝 x, TendsCAt n atTop d (Coord.sliceData g 0) y

structure Result (n : ℕ) (K : Set (V 4)) (g : Metric) (cmp : ℕ → Metric)
    (d : ℕ → Data) (u : ℕ → Metric) : Prop where
  tends : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, TendsCAt n atTop u g q
  vac : ∀ p ∈ K, ∀ᶠ z in atTop ×ˢ 𝓝 p,
    ContDiffAt ℝ n (u z.1) z.2 ∧ Sliced (u z.1 z.2) ∧ Coord.ricci (u z.1) z.2 = 0
  data {x} : tx 0 x ∈ K → ∀ᶠ z in atTop ×ˢ 𝓝 x, Coord.sliceData (u z.1) 0 z.2 = d z.1 z.2
  agree {x} : tx 0 x ∈ K →
    (∀ᶠ z in atTop ×ˢ 𝓝 (tx 0 x), Coord.ricci (cmp z.1) z.2 = 0) →
    (∀ᶠ z in atTop ×ˢ 𝓝 x, Coord.sliceData (cmp z.1) 0 z.2 = d z.1 z.2) →
    ∀ᶠ z in atTop ×ˢ 𝓝 (tx 0 x), u z.1 z.2 = cmp z.1 z.2

end Evolve
end

/-!
## Compact vacuum evolution from the middle patch solver

* Comparison fields are approximate solutions in the sense of
  that solver: at unit weight the Ricci error estimate required
  there follows simply from Cᵏ convergence. Similarly treat the
  initial data error.
* Store `Reduced` through margins. Propagate both vanishing and
  local equality by the previous thickening lemma (for equality,
  apply even just to a singleton at the slice).
-/

namespace Evolve
open SmoothBranching.PDE SmoothBranching.PDE.Ein SmoothBranching.Middle

variable {n : ℕ} {K : Set (V 4)} {cmp u : ℕ → Metric} {g : Metric} {d : ℕ → Data}
  {p : V 4}

lemma cmp_approx (hc : Comparison (n+12) K g cmp) (hp : p ∈ K) :
    ∀ᶠ q in 𝓝 p, Approx (n+10+1+1) atTop (fun _ => 1) cmp g q := by
  filter_upwards [hc.tends p hp, (hc.exact_sol p hp).eventually_nhds,
    enear (hc.sym p hp)] with q h he hy
  have ht : TendsCAt (n+10+1+1) atTop cmp g q := h.of_le (by norm_cast)
  have hs := he.self_of_nhds.1
  refine ⟨ht, hs, ?_, ?_⟩
  · filter_upwards [ht.eventually_contDiffAt (k := 3) (by norm_cast; omega) (by decide),
      egerm (ht.tendsto.eventually_sliced hs hy)] with _ d s using ⟨d, s⟩
  · intro m hm
    have hle : m ≤ ∞ :=
      le_self_add.trans (le_self_add.trans (hm.trans (by norm_cast; exact (nat_lt_smooth _).le)))
    have hr := ((Pair.refl (w := fun _ => 1) (ht.of_le hm)).ricci hs hle).left
    exact hr.congr (.of_forall fun _ => by simp) (he.mono fun _ h => h.2)

lemma input (hc : Comparison (n+12) K g cmp) (hd : Initial (n+12) K g d) (hp : p ∈ K) :
    ∀ᶠ q in 𝓝 p, Input (n+10+1) atTop (fun _ => 1) cmp g d q := by
  by_cases ht : p 0 = 0
  · have hh : tx 0 (sp p) ∈ K := by rwa [← ht, tx_sp]
    filter_upwards [cmp_approx hc hp, continuous_sp.continuousAt.eventually (hd.tends hh),
      continuous_sp.continuousAt.eventually (enear (hd.vac hh))] with q a h v
    refine ⟨a, fun hq => ⟨?_, v.mono fun _ h => h.toValidAt⟩⟩
    have a' : Approx (n+10+1+1) atTop (fun _ => 1) cmp g (tx 0 (sp q)) := by
      rwa [← hq, tx_sp]
    have hs := a'.tends.sliceData tendsto_const_nhds a'.sliced
    simpa only [Tracks, one_smul, sub_self] using!
      (h.of_le (by norm_cast; omega)).sub hs
  · filter_upwards [cmp_approx hc hp, (continuous_apply 0).continuousAt.eventually_ne ht]
      with q a h using ⟨a, fun hq => (h hq).elim⟩

structure ReducedOut (n : ℕ) (K : Set (V 4)) (g : Metric) (cmp : ℕ → Metric)
    (d : ℕ → Data) (u : ℕ → Metric) : Prop where
  tends : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, TendsCAt n atTop u g q
  red : ∀ p ∈ K, ∀ᶠ z in atTop ×ˢ 𝓝 p, Reduced (cmp z.1) (u z.1) (d z.1) z.2

lemma obtain_reduced [Evolution] [Reduction] [CauchyAPI] [SecondAPI] [CurvatureAPI]
    (hn : 10 ≤ n) (h : BaseSet g K)
    (hc : Comparison (n+12) K g cmp) (hd : Initial (n+12) K g d) :
    ∃ u, ReducedOut n K g cmp d u := by
  let s := {p | Input (n+10+1) atTop (fun _ => 1) cmp g d p}
  have hi : K ⊆ interior s :=
    fun _ hp => mem_interior_iff_mem_nhds.mpr (input hc hd hp)
  obtain ⟨L, hL, hs, hl⟩ := exists_compact_between h.compact isOpen_interior hi
  obtain ⟨u, hu⟩ := Patch.solve (n := n) (by exact_mod_cast hn)
    (by norm_cast; exact nat_lt_smooth _) weight_one hL isOpen_interior hl
    (fun _ hp => interior_subset hp)
  refine ⟨u, ?_, fun p hp => (hu p (interior_subset (hs hp))).ev⟩
  intro p hp
  filter_upwards [mem_interior_iff_mem_nhds.mp (hs hp), hc.tends p hp] with q hq ht
  exact (hu q hq).track.tends weight_one (ht.of_le (by norm_cast; omega))

variable [Evolution] [CauchyAPI]

lemma vac [SecondAPI]
    (h : BaseSet g K) (hd : Initial (n+12) K g d)
    (r : ReducedOut n K g cmp d u) :
    ∀ p ∈ K, ∀ᶠ z in atTop ×ˢ 𝓝 p, Coord.ricci (u z.1) z.2 = 0 := by
  refine h.propagate r.tends
    (fun i p => (∀ᶠ q in 𝓝 p, Reduced (cmp i) (u i) (d i) q) ∧
      (p 0 = 0 → ∀ᶠ x in 𝓝 (sp p), (d i).VacAt x))
    (fun i p => Coord.ricci (u i) p = 0) ?_ ?_
  · intro p hp
    have hv := egerm (r.red p hp)
    by_cases ht : p 0 = 0
    · have hb : tx 0 (sp p) ∈ K := by rwa [← ht, tx_sp]
      filter_upwards [hv, evia (continuous_sp.tendsto p) (egerm (hd.vac hb))]
        with z hz hv using ⟨hz, fun _ => hv⟩
    · filter_upwards [hv,
        tendsto_snd.eventually ((continuous_apply 0).continuousAt.eventually_ne ht)]
        with z hz hv using ⟨hz, fun h => (hv h).elim⟩
  · intro i L hdep hP p hp
    have a p hp := (hP p hp).1.self_of_nhds
    simpa only [zero_smul] using! (Evolution.vanish 0
      (fun x hx => (a x hx).cmp.settings_cd2)
      (fun x hx => (a x hx).reg.cd)
      (fun x hx => (a x hx).reg.ev)
      (fun x hx => (hP x hx).1.mono fun _ hy => hy.solves)
      hdep
      (fun x hx => fault_jet hx.2 (hP x hx.1).1 ((hP x hx.1).2 hx.2))
      p hp).2.2

lemma agree [Reduction]
    (h : BaseSet g K) (r : ReducedOut n K g cmp d u)
    {x} (hx : tx 0 x ∈ K)
    (hv : ∀ᶠ z in atTop ×ˢ 𝓝 (tx 0 x), Coord.ricci (cmp z.1) z.2 = 0)
    (hd : ∀ᶠ z in atTop ×ˢ 𝓝 x, Coord.sliceData (cmp z.1) 0 z.2 = d z.1 z.2) :
    ∀ᶠ z in atTop ×ˢ 𝓝 (tx 0 x), u z.1 z.2 = cmp z.1 z.2 := by
  have e : ∀ᶠ z in atTop ×ˢ 𝓝 (tx 0 x), Reduced (cmp z.1) (cmp z.1) (d z.1) z.2 := by
    have hsp : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by
      simpa using continuous_sp.tendsto (tx 0 x)
    filter_upwards [r.red _ hx, hv, evia hsp hd] with z a v da
    exact ⟨a.cmp, a.cmp,
      neg_eq_zero.mp (by rw [residual_neg a.cmp, v, smul_zero]),
      fun _ => ⟨rfl, da, (Meets.self _ _).ok⟩⟩
  have single := BaseSet.singleton rfl (h.cd _ hx) (h.sliced _ hx)
  refine single.propagate (u := u) (k := n) (by rintro _ rfl; exact r.tends _ hx)
    (fun i p => (∀ᶠ q in 𝓝 p, Reduced (cmp i) (u i) (d i) q) ∧
      (∀ᶠ q in 𝓝 p, Reduced (cmp i) (cmp i) (d i) q))
    (fun i p => u i p = cmp i p) ?_ ?_ _ rfl
  · rintro _ rfl
    exact (egerm (r.red _ hx)).and (egerm e)
  · intro i L hdep hP p hp
    have a q hq := (hP q hq).1.self_of_nhds
    have b q hq := (hP q hq).2.self_of_nhds
    exact (Evolution.unique 0
      (fun q hq => (a q hq).cmp.settings_cd2)
      (fun q hq => (a q hq).reg.cd.of_le (by decide))
      (fun q hq => (b q hq).reg.cd.of_le (by decide))
      (fun q hq => (a q hq).reg.sliced)
      (fun q hq => (b q hq).reg.sliced)
      (fun q hq => (a q hq).solves.trans (b q hq).solves.symm)
      hdep
      (fun q hq => equal_jet hq.2 (hP q hq.1).1 (hP q hq.1).2)
      p hp).1

public theorem solve [Reduction] [SecondAPI] [CurvatureAPI]
    (hn : 10 ≤ n) (h : BaseSet g K)
    (hc : Comparison (n+12) K g cmp) (hd : Initial (n+12) K g d) :
    ∃ u, Result n K g cmp d u := by
  obtain ⟨u, r⟩ := obtain_reduced hn h hc hd
  refine ⟨u, r.tends, ?_, ?_, agree h r⟩
  · intro p hp
    filter_upwards [(r.tends p hp).self_of_nhds.eventually_contDiffAt le_rfl (nat_lt_smooth n).ne,
      r.red p hp, vac h hd r p hp] with z hz ha hv using ⟨hz, ha.reg.sliced, hv⟩
  · intro x hx
    have ht : ContinuousAt (tx 0) x := continuousAt_const.tx continuousAt_id
    filter_upwards [evia ht.tendsto (r.red _ hx)] with z a
    exact (a.meets rfl).data

end Evolve

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
