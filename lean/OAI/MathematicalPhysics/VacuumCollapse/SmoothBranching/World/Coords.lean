module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Coordinate chambers

Both chambers use Cartesian coordinates, including the disk I. We only use an annulus of E.
The rim is `rad x = rim` in both charts. Thus radius in E increases from I towards
E's stop.

We use the exact rectangles `iCoords` in I and (possibly a subset of) `eCoords` in E. Time in
each is the zeroth coordinate. In particular the bend (rounding of a corner) near the rim is
done wholly outside these rectangles. They meet at the rim by the pointwise
identification `t = -τ`, same spatial `x`. Thus no padding or turns at the cuts are needed in our
coordinate domains. Both times are temporal; the rim viewed as a cut has spacelike tangent
spaces.

`IsBox` puts such a region in a manifold. See Za3.1 for the underlying conventions
and Za5 for cuts/gluing.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

noncomputable section
open Set

def rim : ℝ := 1 / 8
def stop : ℝ := 3 / 16

theorem rim_pos : 0 < rim := by norm_num [rim]
theorem rim_lt_stop : rim < stop := by norm_num [rim, stop]
theorem stop_pos : 0 < stop := rim_pos.trans rim_lt_stop

def disk : Set (V 3) := {x | rad x ≤ rim}
def annulus : Set (V 3) := {x | rim ≤ rad x ∧ rad x ≤ stop}

def iCoords : Set (V 4) := {p | 0 ≤ p 0 ∧ sp p ∈ disk}
def eCoords : Set (V 4) := {p | p 0 ≤ 0 ∧ sp p ∈ annulus}

variable {x : V 3} {t : ℝ} {p : V 4}

theorem mem_disk : x ∈ disk ↔ rad x ≤ rim := .rfl
theorem mem_annulus : x ∈ annulus ↔ rim ≤ rad x ∧ rad x ≤ stop := .rfl
theorem mem_iCoords : p ∈ iCoords ↔ 0 ≤ p 0 ∧ sp p ∈ disk := .rfl
theorem mem_eCoords : p ∈ eCoords ↔ p 0 ≤ 0 ∧ sp p ∈ annulus := .rfl

@[simp] theorem tx_mem_iCoords : tx t x ∈ iCoords ↔ 0 ≤ t ∧ x ∈ disk := by
  rw [mem_iCoords, tx_zero, sp_tx]

@[simp] theorem tx_mem_eCoords : tx t x ∈ eCoords ↔ t ≤ 0 ∧ x ∈ annulus := by
  rw [mem_eCoords, tx_zero, sp_tx]

theorem mem_disk_of_rim (hr : rad x = rim) : x ∈ disk := hr.le
theorem mem_annulus_of_rim (hr : rad x = rim) : x ∈ annulus :=
  ⟨hr.ge, hr.le.trans rim_lt_stop.le⟩

theorem isCompact_disk : IsCompact disk := isCompact_rad_le rim

theorem isCompact_annulus : IsCompact annulus :=
  (isCompact_rad_le stop).inter_left
    (isClosed_le (continuous_const (y := rim)) continuous_rad)

/-! ## Coordinate boxes

A reusable description of the geometry of a region in a smooth manifold with
unbounded time but bounded spatial extent and no accumulation of the infinite end. -/

open scoped ContDiff

structure IsBox {M : Mfd 4} (S : Set M) (C : Set (V 4))
    (e : OpenPartialHomeomorph M (V 4)) : Prop where
  target : C ⊆ e.target
  image : e.symm '' C = S
  chart : IsChart M ∞ e
  closed : IsClosed S
  closed_coords : IsClosed C
  bound : ∀ p ∈ C, rad (sp p) ≤ stop

namespace IsBox

variable {M : Mfd 4} {S : Set M} {C : Set (V 4)} {e : OpenPartialHomeomorph M (V 4)}
    (h : IsBox S C e)
include h

theorem source : S ⊆ e.source := by
  rw [← h.image]
  rintro _ ⟨x, hx, rfl⟩
  exact e.map_target (h.target hx)

theorem mapsTo : MapsTo e S C := by
  rw [← h.image]
  rintro _ ⟨x, hx, rfl⟩
  rwa [e.right_inv (h.target hx)]

theorem mapsTo_symm : MapsTo e.symm C S := by
  rw [← h.image]
  exact mapsTo_image _ _

theorem left_inv {x : M} (hx : x ∈ S) : e.symm (e x) = x :=
  e.left_inv (h.source hx)

theorem right_inv {p : V 4} (hp : p ∈ C) : e (e.symm p) = p :=
  e.right_inv (h.target hp)

theorem continuousOn : ContinuousOn e S :=
  e.continuousOn.mono h.source

theorem continuousOn_symm : ContinuousOn e.symm C :=
  e.symm.continuousOn.mono h.target

theorem isCompact_coords {K : Set ℝ} (hK : IsCompact K) :
    IsCompact {p ∈ C | p 0 ∈ K} := by
  have hc := (hK.prod (isCompact_rad_le (n := 3) stop)).image (txCLE 3).continuous
  refine hc.of_isClosed_subset ?_ ?_
  · exact h.closed_coords.inter (hK.isClosed.preimage (continuous_apply 0))
  · rintro p ⟨hp, hp0⟩
    exact ⟨(p 0, sp p), ⟨hp0, h.bound p hp⟩, tx_sp p⟩

theorem isCompact {K : Set ℝ} (hK : IsCompact K) :
    IsCompact {x ∈ S | e x 0 ∈ K} := by
  have heq : {x ∈ S | e x 0 ∈ K} = e.symm '' {p ∈ C | p 0 ∈ K} := by
    apply Subset.antisymm
    · rintro x ⟨hx, hx'⟩
      exact ⟨e x, ⟨h.mapsTo hx, hx'⟩, h.left_inv hx⟩
    · rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
      exact ⟨h.mapsTo_symm hp, by rwa [h.right_inv hp]⟩
  rw [heq]
  exact (h.isCompact_coords hK).image_of_continuousOn (h.continuousOn_symm.mono (fun _ h => h.1))

end IsBox
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
