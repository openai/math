module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Outflow domains (V A5.1, A5.3)

The domain is time dependent; `tube` takes the periodic interior on each slice.
We use a geometric formulation of outflow. This includes, for example, tubes
locally given by finitely many smooth spacetime inequalities `f < 0` such that
`df` at relative boundary points with `f = 0` is positive on future-timelike vectors.
In particular, characteristic boundaries are allowed.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Set Filter
open scoped Topology

/-- Time slab. -/
def slab (I : Set ℝ) : Set (X 4) := {x | x 0 ∈ I}

/-- Spacetime domain corresponding to evolving spatial periodic interiors. -/
def tube (D : ℝ → Set (X 3)) : Set (X 4) :=
  {x | x.tail ∈ Torus.cell (D (x 0))}

/--
On an interval of times, the tube must be relatively open and backwards invariant
under C¹ timelike arcs. Thus also under causal arcs, given regularity of `p` (file Back).
-/
structure Outflow (p : X 4 → WP) (I : Set ℝ) (D : ℝ → Set (X 3)) : Prop where
  nhds : ∀ x ∈ slab I, x ∈ tube D → tube D ∈ 𝓝[slab I] x
  back : ∀ x v : ℝ → X 4, MapsTo x (Icc 0 1) (slab I) →
    ContinuousOn v (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (v t) (Icc 0 1) t ∧
      Timelike (p (x t)).metric dtCov (v t)) →
    x 1 ∈ tube D → x 0 ∈ tube D

/-- To propagate an open condition backwards along an arc,
propagate it over a hypothetical last failure. -/
lemma Outflow.back_of_step {s u : Set (X 4)}
    (ho : ∀ x ∈ s, x ∈ u → u ∈ 𝓝[s] x)
    {x : ℝ → X 4} (hx : MapsTo x (Icc 0 1) s) (hc : ContinuousOn x (Icc 0 1))
    (step : ∀ t ∈ Icc 0 1, t < 1 → MapsTo x (Ioc t 1) (s ∩ u) →
      MapsTo x (Icc t 1) (closure (s ∩ u)) → x t ∈ u)
    (h : x 1 ∈ u) : x 0 ∈ u := by
  have closed : IsClosed ({t | x t ∉ u} ∩ Icc 0 1) := by
    refine isClosed_iff_frequently.mpr fun t hf => ?_
    have m := isClosed_iff_frequently.mp isClosed_Icc t (hf.mono fun _ h => h.2)
    refine ⟨fun e => hf ?_, m⟩
    have ev := (hc t m).tendsto_nhdsWithin hx (ho _ (hx m) e)
    exact (eventually_nhdsWithin_iff.mp ev).mono fun _ e h => h.1 (e h.2)
  by_contra n0
  have hcpt := isCompact_Icc.of_isClosed_subset closed inter_subset_right
  obtain ⟨t, ⟨n, m⟩, hm⟩ := hcpt.exists_isMaxOn ⟨0, n0, le_rfl, zero_le_one⟩ continuousOn_id
  have l := m.2.lt_of_ne (by rintro rfl; exact n h)
  have sub := Icc_subset_Icc_left (b := 1) m.1
  have after : MapsTo x (Ioc t 1) (s ∩ u) := by
    intro z hz
    have mz := sub (Ioc_subset_Icc_self hz)
    exact ⟨hx mz, not_not.mp fun no => hz.1.not_ge (hm ⟨no, mz⟩)⟩
  refine n (step t m l after ?_)
  rw [← closure_Ioc l.ne]
  exact after.closure_of_continuousOn (by rw [closure_Ioc l.ne]; exact hc.mono sub)

/-- One-sided test for rising barriers. -/
lemma Outflow.rises {f : ℝ → ℝ} {t a : ℝ}
    (hd : HasDerivWithinAt f a (Ioi t) t) (ha : 0 < a) :
    ∀ᶠ s in 𝓝[>] t, f t < f s := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [sdiff_singleton_eq_self (show t ∉ Ioi t from lt_irrefl t)] at hs
  filter_upwards [self_mem_nhdsWithin, hs.eventually (lt_mem_nhds ha)] with s hts hp
  rw [slope_def_field] at hp
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hts)).mp hp)

/-- Barrier criterion phrased on future-timelike arcs in an arbitrary spacetime subset. -/
theorem arc_back_of_barrier {g : X 4 → Mat 4} {s u : Set (X 4)}
    (ho : ∀ x ∈ s, x ∈ u → u ∈ 𝓝[s] x)
    (hb : ∀ x ∈ s, x ∈ closure (s ∩ u) → x ∉ u →
      ∃ f : X 4 → ℝ, DifferentiableAt ℝ f x ∧
        (∀ᶠ y in 𝓝[s ∩ u] x, f y ≤ f x) ∧
        ∀ v, Timelike (g x) dtCov v → 0 < fderiv ℝ f x v)
    {x v : ℝ → X 4} (hx : MapsTo x (Icc 0 1) s)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (v t) (Icc 0 1) t ∧
      Timelike (g (x t)) dtCov (v t))
    (h : x 1 ∈ u) : x 0 ∈ u := by
  refine Outflow.back_of_step ho hx (fun t m => (hv t m).1.continuousWithinAt) ?_ h
  intro t m l after closed
  by_contra n
  obtain ⟨f, df, ev, pos⟩ := hb _ (hx m) (closed (left_mem_Icc.mpr l.le)) n
  -- Just afterwards, the barrier is too high to be inside.
  have dx : HasDerivWithinAt x (v t) (Ioi t) t :=
    (hv t m).1.mono_of_mem_nhdsWithin <| mem_of_superset (Ioc_mem_nhdsGT l) <|
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_left m.1)
  have lt := Outflow.rises (df.hasFDerivAt.comp_hasDerivWithinAt t dx) (pos _ (hv t m).2)
  have up := dx.continuousWithinAt.eventually (eventually_nhdsWithin_iff.mp ev)
  obtain ⟨z, ⟨gt, e⟩, mz⟩ := ((lt.and up).and (Ioc_mem_nhdsGT l)).exists
  exact gt.not_ge (e (after mz))

variable {p : X 4 → WP} {I J : Set ℝ} {D : ℝ → Set (X 3)}

theorem Outflow.of_barrier
    (ho : ∀ x ∈ slab I, x ∈ tube D → tube D ∈ 𝓝[slab I] x)
    (hb : ∀ x ∈ slab I, x ∈ closure (slab I ∩ tube D) → x ∉ tube D →
      ∃ f : X 4 → ℝ, DifferentiableAt ℝ f x ∧
        (∀ᶠ y in 𝓝[slab I ∩ tube D] x, f y ≤ f x) ∧
        ∀ v, Timelike (p x).metric dtCov v → 0 < fderiv ℝ f x v) :
    Outflow p I D :=
  ⟨ho, fun _ _ hx _ hv => arc_back_of_barrier (g := fun x => (p x).metric) ho hb hx hv⟩

theorem Outflow.mono (h : Outflow p I D) (hs : J ⊆ I) : Outflow p J D := by
  have st : slab J ⊆ slab I := fun _ hx => hs hx
  exact ⟨fun x hx hd => nhdsWithin_mono x st (h.nhds x (st hx) hd),
    fun x v hx => h.back x v (hx.mono_right st)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
