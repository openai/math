module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Joints
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import Mathlib.Topology.MetricSpace.HausdorffDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Thin webs

Choose finitely many port points witnessing the hits. At each, the
necessary ray set for one sight, periodized, is still closed (the deep
past is out of the tube). The union protects the hits and is small
enough for subsequent clearance work.
-/

set_option autoImplicit false
noncomputable section

open SmoothBranching
open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar Set Filter SmoothBranching.Ultra Smoke MeasureTheory
open scoped Topology

variable {φ : Farm} {r : ℝ} {s : Shell} {c : Code.Circuit} {π : Hb.Program}
    {z : V 4} {p : V 3}

public lemma Hits.list (h : Hits φ c s π) :
    ∃ A : Set (V 4), A.Finite ∧ (∀ z ∈ A, Port φ s z) ∧
      (∀ i ∈ c.nodes, ∃ t, π.bridgePoint s.i i t ∈ A) ∧
      (∀ l ∈ c.links, π.event (.link l) ∈ A) := by
  choose t ht using fun i : c.nodes => h.bridge i i.property
  let f (i : c.nodes) := π.bridgePoint s.i i (t i)
  let g (l : c.links) := π.event (.link l)
  refine ⟨_, (finite_range f).union (finite_range g), ?_, ?_, ?_⟩
  · rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact ht i
    · exact h.link l l.property
  · exact fun i hi => ⟨_, .inl ⟨⟨i, hi⟩, rfl⟩⟩
  · exact fun l hl => .inr ⟨⟨l, hl⟩, rfl⟩

@[expose] public def wake (φ : Farm) (s : Shell) (z : V 4) (p : V 3) : Set (V 4) :=
  {x | ∃ (k : ℤ), ∃ y ∈ ink φ s z p, y + tx (k * s.P) 0 = x}

public lemma wake_periodic : Function.Periodic (· ∈ wake φ s z p) (tx s.P 0) := by
  intro x
  apply propext
  constructor
  · rintro ⟨k, y, hy, e⟩
    refine ⟨k - 1, y, hy, add_right_cancel (b := tx s.P 0) ?_⟩
    simpa [add_assoc, ← tx_add, sub_mul]
  · rintro ⟨k, y, hy, rfl⟩
    exact ⟨k + 1, y, hy, by simp [add_assoc, ← tx_add, add_mul]⟩

lemma wake_thin : μH[2] (wake φ s z p) = 0 := by
  let U := {t | Lives s.i (z 0) (sp z, p) t}
  let f (k : ℤ) (t : ℝ) := Bichar.event s.i (z 0) (sp z, p) t + tx (k * s.P) 0
  have hc (k : ℤ) (t : ℝ) (ht : t ∈ U) : ContDiffAt ℝ 1 (f k) t :=
    ((Lives.cd1_event ht).comp t (contDiffAt_const.prodMk
      (contDiffAt_const.prodMk contDiffAt_id))).add contDiffAt_const
  have hsub : wake φ s z p ⊆ ⋃ k, f k '' U := by
    rintro _ ⟨k, y, ⟨hy, _⟩, rfl⟩
    exact mem_iUnion.mpr ⟨k, y 0, hy.through.lives, by simp [f, Bichar.event, hy.pos]⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  have h : dimH (f k '' U) ≤ dimH U := by
    refine dimH_image_le_of_locally_lipschitzOn fun t ht => ?_
    obtain ⟨K, V, hv, h⟩ := (hc k t ht).exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hv, h⟩
  have hd := h.trans (dimH_mono (subset_univ U))
  rw [Real.dimH_univ_eq_finrank] at hd
  simpa using hausdorffMeasure_of_dimH_lt (d := 2) (hd.trans_lt (by norm_num))

variable [SiteCore] [HeaderFace] [HeaderWeak] [BeamAPI]
    [Sector.API] [BasinAPI] [GentleTransferAPI] [ChangeAPI]

public lemma wake_closed (hs : Header φ r s) (hp : Sight φ s z p) :
    IsClosed (wake φ s z p) := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x₀ h₀ =>
    eventually_iff_near.mpr fun x hx => ev_not.mpr fun he => ?_)
  obtain ⟨k, hk⟩ := ev_exists.mp he
  obtain ⟨y, hy⟩ := ev_exists.mp hk
  have h := hs.strongLimit hs.coated.strong_const
  have f := Drift.mk h hp tendsto_const_nhds tendsto_const_nhds (ev_const.mpr hp.tube)
  obtain ⟨y₀, hi, hn⟩ := f.traces (y := y)
    (hy.mono fun h => (hs.beams.visionI hp).fake.mp h.1.1) (hy.mono fun h => h.1.2)
  obtain ⟨m, hm⟩ := h.stationary (time hn) (k := k)
    ((time hx).tendsto.congr' (hy.mono fun h => by simp [← h.2]))
  exact h₀ ⟨m, y₀, hi, tendsto_nhds_unique_of_eventuallyEq
    (hn.tendsto.add tendsto_const_nhds) hx.tendsto
    ((hy.and hm).mono fun h => by simp [← h.2, h.1.2])⟩

lemma web (h : Hits φ c s π) (hs : Header φ r s) : ∃ W, Web φ c s π W := by
  obtain ⟨A, hA, ha, hb, hl⟩ := h.list
  have := hA.fintype
  choose p hp using fun z : A => (ha z z.property).2
  let W := ⋃ z : A, wake φ s z (p z)
  have strings z (hz : z ∈ A) : Strings φ s W z :=
    ⟨(ha z hz).1, _, hp ⟨z, hz⟩, fun _ hi =>
      mem_iUnion.mpr ⟨⟨z, hz⟩, 0, _, hi, by simp⟩⟩
  refine ⟨W, {
    closed := isClosed_iUnion_of_finite fun z => wake_closed hs (hp z)
    periodic := ?_
    tube := ?_
    clean := disjoint_left.mpr ?_
    thin := measure_iUnion_null fun _ => wake_thin
    bridge := ?_
    link := fun l hm => strings _ (hl l hm)
  }⟩
  · intro x
    simp only [W, mem_iUnion]
    exact propext (exists_congr fun z => iff_of_eq (wake_periodic x))
  · intro x hx
    obtain ⟨z, k, y, hy, rfl⟩ := mem_iUnion.mp hx
    simpa [sp_add] using hy.2
  · intro x hx
    obtain ⟨z, k, y, hy, rfl⟩ := mem_iUnion.mp hx
    rw [hs.echo_dirty]
    exact (hs.beams.visionI (hp z)).clean hy.1
  · intro i hi
    obtain ⟨t, ht⟩ := hb i hi
    exact ⟨_, strings _ ht⟩

public theorem makePort [PortTailAPI] [RayAPI] [LabelAPI] [HeaderPast] :
    PortAPI where
  ports := HeaderLimit.port_stability
  web := web

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cal.makePort

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
