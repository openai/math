module

public import OAI.Geometry.PlaneColoring.Sixfold.Wheel.SingleSlotFan
import OAI.Geometry.PlaneColoring.Fan.Fuzzy
import OAI.Geometry.PlaneColoring.Cover.BeamHull

/-!
# Generic directions in gaps
-/

open OAI.Tactic

public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Wheel

open FiniteModel Fan Words

namespace Trial

variable {l : Lot} {i : Ix} (T : Trial l i)

open Filter _root_.Topology
open scoped InnerProductSpace

/-- A gap containing the positive perpendicular to the diameter at θ. -/
structure Gap (θ : ℝ) (d : D) : Prop where
  ok : d.ok l
  ray_mem : ∃ u ∈ T.f.bin d.gap, ray u = ray (θ + 3/2)

lemma eventually_gap (θ : ℝ) :
    ∀ᶠ φ in 𝓝[≠] θ, ∃ d, T.Gap φ d := by
  have : Finite D := Finite.of_injective BitVec.toFin (fun ⟨_⟩ ⟨_⟩ e => congrArg _ e)
  filter_upwards [eventually_all.mpr (fun d => eventually_ray_ne θ (ray (T.f.angle d)))]
    with φ h
  obtain ⟨b,hb,u,hu,e⟩ := T.f.exists_bin T.m.valid.1 (φ + 3/2)
  refine ⟨b.dir, hb, u, ?_, e⟩
  cases hg : b.gap
  · have hmem := hu
    rw [Bin.of_not_gap hg, T.f.bin_even] at hmem
    rw [show u = T.f.angle b.dir + 3/2 from hmem] at e
    exact False.elim (h b.dir (by simpa [ray_add, norm_ne_zero_iff.mp (show ‖ray (3/2)‖ ≠ 0 by simp)] using e.symm))
  · rwa [← Bin.of_gap hg]

variable {T : Trial l i} {θ : ℝ} {d : D} {P : ℝ → Prop}

lemma Gap.opp (g : T.Gap θ d) : T.Gap (θ+3) d.opp := by
  obtain ⟨u,hu,e⟩ := g.ray_mem
  refine ⟨g.ok.opp,_,(by rw [← D.gap_opp]; exact T.f.bin_opp g.ok.gap hu),?_⟩
  rw [add_right_comm θ]
  split
  · simp [e]
  · rw [← sub_eq_add_neg, ray_sub_three, e, ray_add_three]

lemma Gap.neg (g : T.Gap θ d) (h : T.f.InInner d.gap P) :
    ∃ u, ⟪ray u, ray θ⟫_ℝ < 0 ∧ P u := by
  obtain ⟨v,hv,e⟩ := g.ray_mem
  obtain ⟨b,hb,hi,u,hu,hp⟩ := h
  have hn := T.f.inner_arc_of_bin g.ok.gap hb hi hv hu
  rw [ray_sub, e, ← ray_sub, add_sub_cancel_right] at hn
  exact ⟨_,hn,hp⟩

lemma Gap.pos (g : T.Gap θ d) (h : T.f.InInner d.gap.opp P) :
    ∃ u, 0 < ⟪ray u, ray θ⟫_ℝ ∧ P u := by
  rw [D.gap_opp] at h
  simpa only [ray_add_three, inner_neg_right, neg_neg_iff_pos] using g.opp.neg h
