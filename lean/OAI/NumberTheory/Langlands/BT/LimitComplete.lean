module

public import OAI.NumberTheory.Langlands.BT.Limit
public import OAI.NumberTheory.Langlands.CAT0ResidualMetric
public import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete

/-!
# Tight and full ultralimits

A limit relation induces a projection from the full pointed ultralimit,
whose restriction to the tight part (zero residual distance to zero)
is isometric with dense image, hence surjective if the full limit is complete.
The BT limit is thus complete for complete inputs or countably incomplete
ultrafilters.
-/

@[expose] public section

noncomputable section
open Filter Topology Set

namespace OAI.NumberTheory.Langlands.BT
variable {ι : Type*} {u : Ultrafilter ι}
    {X : ι → Type*} [∀ i, Zero (X i)] [∀ i, MetricSpace (X i)]
    {x y z : ∀ i, X i}

variable (u X) in
abbrev Full := UltraLimit u (fun _ => 1) (fun i => (0 : X i))

theorem bounded_iff :
    Bounded u x ↔ UltraBound u (fun _ => 1) (fun _ => 0) x := by
  simp [Bounded, UltraBound]

theorem full_tendsto_dist {a b : Full u X} (ha : UltraLimit.Represents x a)
    (hb : UltraLimit.Represents y b) :
    Tendsto (fun i => dist (x i) (y i)) u (𝓝 (dist a b)) := by
  simpa using ha.tendsto_dist hb

variable [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
    {Y : Type*} [Zero Y] [Lattice Y] [Ranked Y] [BT Y]
    {L : Limit u X Y} {p q r : Y}

namespace Limit
variable (L : Limit u X Y) {a b : Full u X}

/-- Projection from the full pointed metric ultralimit. -/
def projection (a : Full u X) : Y :=
  ((L.rep_iff a.rep).mpr (bounded_iff.mpr a.represents_rep.bound)).choose

theorem rep_projection_rep (a : Full u X) : L.Rep a.rep (L.projection a) :=
  ((L.rep_iff a.rep).mpr (bounded_iff.mpr a.represents_rep.bound)).choose_spec

variable [∀ i, BTMetric (X i)] [MetricSpace Y] [BTMetric Y]

theorem rep_projection (ha : UltraLimit.Represents x a) : L.Rep x (L.projection a) :=
  (L.rep_projection_rep a).of_dist
    (by simpa using full_tendsto_dist a.represents_rep ha)

@[simp] theorem projection_zero : L.projection 0 = 0 :=
  (L.rep_projection UltraLimit.represents_zero).unique L.rep_zero

theorem hasResidual_projection : HasResidual L.projection where
  dist_le a b :=
    (L.rep_projection_rep a).dist_le (L.rep_projection_rep b)
      (full_tendsto_dist a.represents_rep b.represents_rep)
  triangle a b c :=
    (L.rep_projection_rep a).residual_triangle (L.rep_projection_rep b) (L.rep_projection_rep c)
      (full_tendsto_dist a.represents_rep c.represents_rep)
      (full_tendsto_dist a.represents_rep b.represents_rep)
      (full_tendsto_dist b.represents_rep c.represents_rep)

theorem lipschitz_projection : LipschitzWith 1 L.projection := by
  refine LipschitzWith.of_dist_le_mul ?_
  simpa using L.hasResidual_projection.dist_le

def tight : Set (Full u X) := {a | dist a 0 = dist (L.projection a) 0}

theorem closed_tight : IsClosed L.tight :=
  isClosed_eq (continuous_id.dist continuous_const)
    (L.lipschitz_projection.continuous.dist continuous_const)

theorem tight_iff (ha : UltraLimit.Represents x a) :
    a ∈ L.tight ↔ L.Strong x (L.projection a) := by
  rw [(L.rep_projection ha).strong_iff]
  have h := full_tendsto_dist ha UltraLimit.represents_zero
  exact ⟨fun he => (show dist a 0 = _ from he) ▸ h, tendsto_nhds_unique h⟩

theorem isometry_projection : Isometry (L.tight.domRestrict L.projection) := by
  apply Isometry.of_dist_eq
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  exact tendsto_nhds_unique
    (((L.tight_iff a.represents_rep).mp ha).tendsto_dist
      ((L.tight_iff b.represents_rep).mp hb))
    (full_tendsto_dist a.represents_rep b.represents_rep)

theorem mem_range_iff (p : Y) :
    p ∈ range (L.tight.domRestrict L.projection) ↔ ∃ x, L.Strong x p := by
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨_, (L.tight_iff a.represents_rep).mp ha⟩
  · rintro ⟨x, hx⟩
    have ha := UltraLimit.represents_mk x (bounded_iff.mp hx.rep.bounded)
    have he := (L.rep_projection ha).unique hx.rep
    exact ⟨⟨_, (L.tight_iff ha).mpr (he.symm ▸ hx)⟩, he⟩

theorem denseRange_projection : DenseRange (L.tight.domRestrict L.projection) := by
  intro p
  obtain ⟨x, hx⟩ := L.surj p
  apply mem_closure_of_tendsto (tendsto_chop 0 p)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (L.mem_range_iff _).mpr ⟨_, (Strong.zero L).chop hx ht⟩

variable [CompleteSpace (Full u X)]

private theorem complete_range : IsComplete (range (L.tight.domRestrict L.projection)) := by
  have := L.closed_tight
  rw [← image_univ]
  exact L.isometry_projection.isUniformInducing.isComplete_iff.mpr isClosed_univ.isComplete

theorem range_eq : range (L.tight.domRestrict L.projection) = univ :=
  L.complete_range.isClosed.closure_eq.symm.trans (Dense.closure_eq L.denseRange_projection)

include L in
theorem completeSpace : CompleteSpace Y := by
  rw [completeSpace_iff_isComplete_univ, ← L.range_eq]
  exact L.complete_range

theorem strong_surj (p : Y) : ∃ x, L.Strong x p := by
  rw [← L.mem_range_iff, L.range_eq]
  trivial

end Limit
end OAI.NumberTheory.Langlands.BT
