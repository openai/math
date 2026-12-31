module

public import OAI.NumberTheory.Langlands.BLine.Box
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-! # Cofinitely many residue classes, small strict disks -/

@[expose] public section

noncomputable section
open Filter Topology Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

/-- Small strict disks at a given center. -/
def buds (z : K) : Filter (Disk K) where
  sets := {s | ∃ r > 0, ∀ d : Disk K, d.c = z → d.r < r → d ∈ s}
  univ_sets := ⟨1, zero_lt_one, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨r, p, h⟩ i
    exact ⟨r, p, fun d e l => i (h d e l)⟩
  inter_sets := by
    rintro _ _ ⟨r, p, h⟩ ⟨t, q, g⟩
    exact ⟨_, lt_min p q, fun d e l =>
      ⟨h d e (lt_min_iff.mp l).1, g d e (lt_min_iff.mp l).2⟩⟩

theorem eventually_buds {z : K} {P : Disk K → Prop} :
    (∀ᶠ d in buds z, P d) ↔ ∃ r > 0, ∀ d : Disk K, d.c = z → d.r < r → P d := Iff.rfl

theorem buds_center (z : K) : ∀ᶠ d in buds z, d.c = z :=
  ⟨1, zero_lt_one, fun _ e _ => e⟩

instance (z : K) : (buds z).NeBot := by
  rw [← frequently_true_iff_neBot]
  rintro ⟨r, p, h⟩
  obtain ⟨x, m, l⟩ := NormedField.exists_norm_lt K p
  exact h ⟨z, _, m, x, rfl⟩ rfl l trivial

namespace Disk

variable (d : Disk K)

open scoped Classical in
/-- Inside all but finitely many residue classes of the disk. -/
def fronds : Filter K where
  sets := {s | ∃ w : Finset K, ∀ y ∈ Metric.closedBall d.c d.r,
    (∀ x ∈ w, d.r ≤ dist y x) → y ∈ s}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨w, h⟩ i
    exact ⟨w, fun y m l => i (h y m l)⟩
  inter_sets := by
    rintro _ _ ⟨v, g⟩ ⟨w, h⟩
    refine ⟨v ∪ w, fun y m l => ⟨g y m ?_, h y m ?_⟩⟩
    · exact fun x e => l x (Finset.mem_union_left _ e)
    · exact fun x e => l x (Finset.mem_union_right _ e)

theorem eventually_fronds {P : K → Prop} :
    (∀ᶠ y in d.fronds, P y) ↔ ∃ w : Finset K, ∀ y ∈ Metric.closedBall d.c d.r,
      (∀ x ∈ w, d.r ≤ dist y x) → P y := Iff.rfl

theorem fronds_mem : ∀ᶠ y in d.fronds, y ∈ Metric.closedBall d.c d.r :=
  ⟨∅, fun _ m _ => m⟩

variable [IsUltrametricDist K] [IsAlgClosed K]

theorem exists_branch {P : K → Prop} (h : ∀ᶠ y in d.fronds, P y) :
    ∃ a ∈ Metric.closedBall d.c d.r, ∀ y ∈ Metric.ball a d.r, P y := by
  obtain ⟨w, h⟩ := h
  obtain ⟨a, m, k⟩ := d.free_center w
  refine ⟨a, m.le, fun y hy => h y ?_ ?_⟩
  · exact (dist_triangle_max y a d.c).trans (max_le (show dist _ _ < _ from hy).le m.le)
  intro x e
  have l : d.r ≤ dist a x := by
    rw [k x e]
    simp [g, gauss]
  have t := le_max_iff.mp (l.trans (dist_triangle_max a y x))
  rw [dist_comm a y] at t
  exact t.resolve_left (not_le_of_gt hy)

instance : d.fronds.NeBot := by
  rw [← frequently_true_iff_neBot]
  intro h
  obtain ⟨a, _, k⟩ := d.exists_branch h
  exact k a (Metric.mem_ball_self d.pos) trivial

end Disk

theorem buds_fronds {z : K} {P : K → Prop} (h : ∀ᶠ y in 𝓝 z, P y) :
    ∀ᶠ d in buds z, ∀ᶠ y in d.fronds, P y := by
  obtain ⟨r, p, i⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r, p, fun d e l => d.fronds_mem.mono fun y hy => i ?_⟩
  exact lt_of_le_of_lt (by rwa [← e]) l

theorem buds_closed [IsUltrametricDist K] [IsAlgClosed K]
    {z : K} {U} (h : U ∈ 𝓝 (pt z)) : ∀ᶠ d in buds z, d.closed ⊆ U := by
  obtain ⟨V, hv, c, i⟩ := exists_mem_nhds_isClosed_subset h
  obtain ⟨r, p, k⟩ := Metric.mem_nhds_iff.mp (continuous_pt.continuousAt hv)
  have e (x : BLine K) : r ≤ x z ∨ x ∈ V := by
    refine denseRange_pt.induction_on x (isClosed_le continuous_const
      (continuous_eval z) |>.union c) ?_
    intro y
    by_cases b : dist y z < r
    · exact .inr (k b)
    · exact .inl (not_lt.mp b)
  refine ⟨r, p, fun d a b x hx => i ((e x).resolve_left ?_)⟩
  rw [← a]
  exact not_le_of_gt (lt_of_le_of_lt hx b)

end OAI.NumberTheory.Langlands.BLine
