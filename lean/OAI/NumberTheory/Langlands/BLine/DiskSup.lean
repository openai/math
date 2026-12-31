module

public import OAI.NumberTheory.Langlands.BLine.PSH
import OAI.NumberTheory.Langlands.BLine.Access

/-! # Classical suprema on disks and circles -/

@[expose] public section

noncomputable section
open Set Topology Filter

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

variable {d : Disk K} {f : K → ℝ} {x : BLine K}

private theorem sector {S : Set (BLine K)}
    (hc : IsClosed S) (hs : S ⊆ d.closed)
    (hi : S \ {d.g} ⊆ interior S)
    (hf : WPSHOn S f) (hx : x ∈ S) :
    extend f x ≤ extend f d.g := by
  refine max_principle (d.compact_closed.of_isClosed_subset hc hs) hi ?_
    (fun y hy => (hf y hy).upper) (fun y hy => (hf y hy.1).strong_max)
    (by simp) _ hx
  rintro U hu h ⟨y,hy⟩
  have hconn : IsConnected d.closed := by rw [← d.box_set]; exact d.box.isConnected
  have hsub := hconn.isPreconnected.subset_isClopen hu ⟨y,hs (h hy).1,hy⟩
  exact (h (hsub d.g_mem_closed)).2 rfl

theorem WPSHOn.opened_le (hf : WPSHOn (closure d.opened) f)
    (hx : x ∈ closure d.opened) : extend f x ≤ extend f d.g := by
  refine sector isClosed_closure
    (closure_minimal d.opened_subset_closed d.compact_closed.isClosed) ?_ hf hx
  rw [← d.frontier_opened]
  rintro y ⟨hy,hy'⟩
  exact interior_mono subset_closure (not_not.mp fun h => hy' ⟨hy,h⟩)

theorem WPSHOn.circle_le (hf : WPSHOn {y : BLine K | y d.c = d.r} f)
    (hx : x d.c = d.r) : extend f x ≤ extend f d.g := by
  refine sector (isClosed_eq (continuous_eval _) continuous_const) (fun _ h => h.le) ?_ hf hx
  rintro y ⟨hy,hy'⟩
  change y d.c = d.r at hy
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [d.closed_mem_nhds hy.le hy', d.compl_opened_mem_nhds hy.ge.not_gt hy']
    with _ h h' using le_antisymm h (not_lt.mp h')

theorem WPSHOn.isLUB_opened (hf : WPSHOn (closure d.opened) f) :
    IsLUB (f '' Metric.ball d.c d.r) (extend f d.g) := by
  refine ⟨?_,fun _ h => (hf _ d.g_mem_closure_opened).extend_le_of_opened fun _ hz =>
    h ⟨_,hz,rfl⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  have hx : pt z ∈ closure d.opened := subset_closure hz
  rw [← (hf _ hx).extend_pt]
  exact hf.opened_le hx

theorem WPSHOn.isLUB_residue (hf : WPSHOn {y : BLine K | y d.c = d.r} f)
    {a : K} (ha : dist a d.c = d.r) :
    IsLUB (f '' Metric.ball a d.r) (extend f d.g) := by
  let e := {d with c := a}
  rw [show d.g = e.g from (gauss_congr ha.le).symm]
  apply WPSHOn.isLUB_opened (d := e)
  exact hf.mono (closure_minimal (fun y hy =>
    (eval_of_lt_dist (show y a < dist a d.c from hy.trans_eq ha.symm)).trans ha)
    (isClosed_eq (continuous_eval _) continuous_const))

theorem WPSHOn.isLUB_closed (hf : WPSHOn d.closed f) :
    IsLUB (f '' Metric.closedBall d.c d.r) (extend f d.g) := by
  refine ⟨?_,fun _ h => (hf _ d.g_mem_closed).extend_le_of_opened fun _ hz =>
    h ⟨_,d.opened_subset_closed hz,rfl⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  have hx : pt z ∈ d.closed := hz
  rw [← (hf _ hx).extend_pt]
  exact hf.disk_le hx

theorem WPSHOn.isLUB_circle (hf : WPSHOn {y : BLine K | y d.c = d.r} f) :
    IsLUB (f '' Metric.sphere d.c d.r) (extend f d.g) := by
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    rw [← (hf (pt z) hz).extend_pt]
    exact hf.circle_le hz
  · intro r hr
    obtain ⟨a,ha⟩ := d.strict
    have he : dist (a + d.c) d.c = d.r := by simpa [dist_eq_norm] using ha
    refine (hf.isLUB_residue he).2 ?_
    rintro _ ⟨z,hz,rfl⟩
    exact hr ⟨_,(eval_of_lt_dist (x := pt z) (lt_of_lt_of_eq hz he.symm)).trans he,rfl⟩

variable [CompleteSpace K] {ι : Type*} [Finite ι]
  {u : ι → K → ℝ} {r : ι → ℝ}

/-- Raising finitely many lower bounds simultaneously in a disk. -/
theorem raise_disk (hu : ∀ i, WPSHOn d.closed (u i))
    (h : ∀ i, ∃ z, dist z d.c ≤ d.r ∧ r i < u i z) :
    ∃ z, dist z d.c < d.r ∧ ∀ i, r i < u i z := by
  have h' : ∀ᶠ z in d.g.access, ∀ i, r i < u i z := by
    rw [eventually_all]
    intro i
    obtain ⟨z,hz,hz'⟩ := h i
    exact (hu i _ d.g_mem_closed).tendsto_access
      (lt_mem_nhds (hz'.trans_le ((hu i).isLUB_closed.1 ⟨z,hz,rfl⟩)))
  exact (d.frequently_access.and_eventually h').exists

theorem raise_open {a : K} {R : ℝ} (hR : 0 < R)
    (hu : ∀ i, WPSHOn {y : BLine K | y a < R} (u i))
    (h : ∀ i, ∃ z, dist z a < R ∧ r i < u i z) :
    ∃ z, dist z a < R ∧ ∀ i, r i < u i z := by
  choose z hz hz' using h
  have : ∀ᶠ t in 𝓝[<] R, ∀ i, dist (z i) a ≤ t :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (le_mem_nhds (hz i))
  obtain ⟨t,ht,ht'⟩ := (this.and (Ico_mem_nhdsLT hR)).exists
  obtain ⟨d,rfl,hd,hd'⟩ := Disk.exists_between a ht'.1 ht'.2
  obtain ⟨w,hw,hw'⟩ := raise_disk (d := d)
    (fun i => (hu i).mono fun _ hy => lt_of_le_of_lt hy hd')
    (fun i => ⟨z i,(ht i).trans hd.le,hz' i⟩)
  exact ⟨w,hw.trans hd',hw'⟩

end OAI.NumberTheory.Langlands.BLine
