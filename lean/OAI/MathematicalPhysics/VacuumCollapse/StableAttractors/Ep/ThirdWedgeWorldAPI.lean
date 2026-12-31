module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldGeom

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedgeDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeReadPatch

-- internal

/-!
# Eulerian wedge geometry

Apply rim geometry at the actual tuned frame. This completes `Ep.Wedges`
for good epochs: `wedges`. Also specialize sensor clearance to these wedges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open scoped Dominance Tactic.Generic

open Wedge Set
open Cyl hiding radial

-- begin internal

section
variable [Epoch] [Cur]

omit [Cur] in
private theorem periodic_shift {f : X 4 → X 4} (h : Periodic (f - id) Δ) (x) :
    f (x+X.cons Δ 0) = f x + X.cons Δ 0 := by
  have p := h x
  simp only [Pi.sub_apply, id] at p
  rw [sub_eq_iff_eq_add.mp p]; abel

private theorem assemble {C} (r : RimAt C) (near : Nearby (fun t => (uframe t).1))
    (l : Function.LeftInverse chartInv chart) (b : Function.RightInverse chartInv chart)
    (pe : Function.Periodic uframe Δ)
    (ech : Periodic (chart - id) Δ) (eci : Periodic (chartInv - id) Δ)
    (small : C * rimDelta ^ (0.7 * cfg.α) + C * rimDelta ^ 3 ≤ rimDelta ^ (0.6 * cfg.α)) :
    WedgesAt C := by
  let D (a) := play chart a
  have fit := r.fits near
  have ic : Continuous chartInv :=
    (LipschitzWith.of_dist_le_mul (K := ⟨C, r.bound_pos.le⟩) fit.inv_lip).continuous
  have mem := image_eq_preimage_of_inverse l b
  have echo (a) : Periodic (D a).r Δ := fun x => by
    simp [D, play, periodic_shift ech, r.periodic (chart x)]
  -- Rewrite wedge and punctured wedge as preimages.
  have w (a) : wedge a = chartInv ⁻¹' (D a).wedge := by rw [wedge_def, mem]
  have p (a) : Wpunct a = chartInv ⁻¹' ((D a).wedge ∩ (D a).punct) := by rw [Wpunct_def, mem]
  have mono {a u} (ha : a ∈ levels) (hu : u ∈ levels) (le : a ≤ u) :
      (D a).wedge ⊆ (D u).wedge :=
    le.eq_or_lt.elim (fun e => by rw [e])
      (fun lt => (r.pair near near _ ha _ hu lt (.inl rfl)).wedge)
  have strict {a u} (ha : a ∈ levels) (hu : u ∈ levels) (lt : a < u) :
      Wpunct a ⊆ interior (Wpunct u) := by
    rw [p, p]
    intro x hx
    refine preimage_interior_subset_interior_preimage ic ?_
    rw [interior_inter, (D u).isOpen_punct.interior_eq]
    exact ⟨(r.pair near near _ ha _ hu lt (.inl rfl)).strict hx, hx.2⟩
  have time (t) : poleAxis t 0 = t := rfl
  refine ⟨r, near, l, b, time, pe, ech, eci, echo, fun a ha => ?_,
    fun ha hu le => by rw [w, w]; exact preimage_mono (mono ha hu le),
    fun ha hu le => by rw [p, p]; exact preimage_mono (inter_subset_inter_left _ (mono ha hu le)),
    strict⟩
  have g : WellPlayed C (fun t => (uframe t).1) a (D a) := r.play near a ha
  have full (x) : x ∈ work a ↔ chartInv x ∈ (D a).full := by
    rw [← show chart '' (D a).full = work a from g.full, mem]; rfl
  have s := g.sturdy.toSound
  have inv_time (x) : chartInv x 0 = x 0 := rfl
  -- Level properties. Cavity bound last.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, full, fun x => by rw [w]; rfl, fun x => by rw [p]; rfl⟩
  · rw [w]; exact s.isClosed_wedge.preimage ic
  · rw [w]; exact fun x hx => (full x).mpr hx.1
  · intro x
    rw [w]
    exact propext (by simp only [mem_preimage, periodic_shift eci, Drum.wedge_echo _ _ (echo a)])
  · intro x
    rw [p]
    exact propext (by simp [periodic_shift eci, Drum.wedge_echo _ _ (echo a), Drum.punct])
  · rw [wedge_def]; exact (g.inward _ near).hCones .wedge
  · intro t; rw [w, mem_preimage, poleAxis, l _]; exact s.axis_mem_wedge t
  · intro x
    rw [p, w, mem_preimage, mem_preimage, mem_inter_iff]
    suffices chartInv x ∈ (D a).punct ↔ x ≠ poleAxis (x 0) from and_congr_right' this
    change X.tail (chartInv x) ≠ focus ↔ x ≠ _
    symm
    rw [← b.injective.ne_iff, poleAxis, l _, ← inv_time x, ← dist_ne_zero, dist_focus]
    simp [sub_eq_zero]
  · intro x hx hw
    have f := (full x).mp hx
    have de := Classical.not_imp.mp (fun h => hw (by rw [w]; exact ⟨f, h⟩))
    have c := (g.cavity _ f de.1.le (lt_of_not_ge de.2).le).2
    have d : dist (chartInv x) (X.cons (x 0) focus) ≤ rimDelta ^ (0.7 * cfg.α) :=
      by rw [← inv_time x, dist_focus]; exact c
    let z := X.cons (x 0) focus
    refine le_trans (dist_triangle _ (chart z) _) (le_trans (add_le_add ?_ ?_) small)
    · have a : dist (chart (chartInv x)) (chart z) ≤ _ := (fit.lip (chartInv x) z).trans
        (mul_le_mul_of_nonneg_left d (zero_le_one.trans r.one_le))
      rwa [b x] at a
    · refine le_trans ?_ (fit.close z)
      exact dist_le_pi_dist (tape 1 chart z) (tape 1 station.orbit.phi z) ⟨[], by simp⟩

end

-- end internal

theorem wedges : Usually Wedges := /-impl-/ by
  generic e =>
    have h := demand% rims
    obtain ⟨C, r⟩ := h.point
    have u := ((demand% uncutBook) tuned (.all tuned_norm)).raw.maps
    have sm : Ev (C * rimDelta ^ (0.7 * cfg.α) + C * rimDelta ^ 3 ≤ rimDelta ^ (0.6 * cfg.α)) := by
      dominance only [h.deltaPos, cv_zero_iff.mp h.deltaCv, cfg.α_pos,
        (demand% rates_good).α_small]
    have small {x y : ℋ (X 4)} (a : K.g.Dom (x-y) (H.val ^ (-0.55 : ℝ))) :
        ¬ K.Lo 0 (dist x y) := by
      simp only [dist_eq_norm]
      dominance only [a]
    refine ⟨h, ⟨C, ?_⟩, fun x => ?_, fun x => ?_⟩
    · evt [r, sm, u.near, u.left, u.right, u.periodic, u.periodic_chart, u.periodic_inv]
        with r sm n l b p q j
      exact assemble r n l b p q j sm
    · exact small (u.close_chart x).val
    · exact small (u.close_inv x).val

/-- Sensor room in Eulerian wedge, even ordinary room. -/
theorem wedge_readPatch :
    Usually (∃ r : ℝ, 0 < r ∧ Ev (∀ a ∈ levels, ∀ x ∈ readPatch,
      Metric.closedBall x r ⊆ Wpunct a)) := /-impl-/ by
  generic e =>
    obtain ⟨r, hr, p⟩ := demand% play_readPatch
    have n := (demand% wedges).near_actual
    refine ⟨r, hr, ?_⟩
    evt [p, n]
    intro a ha x hx
    rw [Wpunct_def]
    exact (p a ha x hx _ n _ n).trans (image_mono sdiff_subset)

/-- Qualitative read patch placement (no ball or margin parameters). -/
structure PatchBase [Epoch] : Prop where
  wedge : Ev (∀ a ∈ levels, readPatch ⊆ wedge a)
  work : Ev (∀ a ∈ levels, readPatch ⊆ work a)
  off (x : ℋ (X 4)) : Ev (x ∈ readPatch) → OffAxis x

theorem patchBase : Usually PatchBase := /-impl-/ by
  generic e =>
    refine ⟨?_, demand% work_readPatch, fun x hx => ?_⟩
    · obtain ⟨r, hr, p⟩ := demand% wedge_readPatch
      exact p.mono fun h a ha x hx =>
        Wpunct_subset a (h a ha x hx (Metric.mem_closedBall_self hr.le))
    · obtain ⟨r, hr, p⟩ := demand% clearance_readPatch
      refine (K.const_mag hr.ne').lo.mono_left ?_
      evt [hx, p]
      simpa [abs_of_pos hr] using (p x hx).2 (x 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
