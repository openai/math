module

public import OAI.Geometry.PlaneColoring.PaletteCrossing.Core
import OAI.Geometry.PlaneColoring.Pipes.Score.Naturality
import OAI.Geometry.PlaneColoring.Pipes.Standard
import OAI.Geometry.PlaneColoring.Pipes.Interpolation

/-! Frame choice for Kings. -/

noncomputable section
namespace OAI.Geometry.PlaneColoring.PaletteCrossing
open Pipes
open Fan (palette color)

variable {H : Cover}

/-- Choose the sense after naming colors. If we would have A in slot 4
on the right, we can instead have A in slot 2 on the left. -/
private lemma orient (s : Score H) (x : ℂ) (t : ℝ) (π : Equiv.Perm Color) :
    ∃ f : Frame, f.perm = π ∧
      oriented (read (s.turn f) (f.pt x) (f.sgn t) (f.sgn t)) := by
  by_cases h : π.symm (color 0) ∈ s.letter x ((t : Ang) + 4) true
  · let f : Frame := ⟨π, true⟩
    refine ⟨f, rfl, fun _ => ?_⟩
    change color 0 ∈ (s.turn f).letter (f.pt x) (((f.sgn t : ℝ) : Ang) + 2) false
    have hn : (2 : Ang) = f.sgn 4 := by
      change (2 : Ang) = -4
      rw [eq_neg_iff_add_eq_zero, ← six_eq_zero]
      norm_num
    rw [hn, ← Frame.sgn_coe, ← Frame.sgn_add, Score.turn_letter', Frame.mem_pal]
    exact h
  · let f : Frame := ⟨π, false⟩
    refine ⟨f, rfl, fun k => ?_⟩
    change color 0 ∈ (s.turn f).letter (f.pt x) (((f.sgn t : ℝ) : Ang) + 4) true at k
    have hn : (4 : Ang) = f.sgn 4 := rfl
    rw [hn, ← Frame.sgn_coe, ← Frame.sgn_add, Score.turn_letter', Frame.mem_pal] at k
    exact (h k).elim

public theorem residual_off_blockers (verified : Verified) (H : Cover) [H.Good] [H.HasParity] :
    H.ResidualPaletteSeparation := by
  obtain ⟨s⟩ := exists_score H
  constructor
  intro x y p q d hx _ cx cy bx by' eq
  obtain ⟨t, ht⟩ := exists_add_ray_eq d
  obtain ⟨g, gm, gp⟩ := Standard.flag bx.subset
    (by decide : palette 3 ⊆ palette 15)
    (by rw [hx]; decide) (by rw [bx.card]; decide)
  obtain ⟨f, hf, n⟩ := orient s x t g.perm
  have pal : f.pal = g.pal := by unfold Frame.pal; rw [hf]
  rw [← pal] at gm gp
  have fy : f.pt x + ray (f.sgn t) = f.pt y := by rw [← ht, f.pt_add, f.pt_ray]
  have k : palette 12 = f.pal (H.M y \ q) := by
    have : f.pal (H.M x \ p) = f.pal (H.M x) \ f.pal p := by
      ext; simp [Frame.mem_pal]
    rw [← eq, this, gm, gp]; decide
  refine impossible verified ?_ ?_ n
  · unfold Pairing
    rw [fy, Frame.cover_M, Frame.cover_M, Frame.cover_Crown, Frame.cover_Crown, k,
      f.pal_subset_iff, f.pal_subset_iff, ← gp]
    exact ⟨eq ▸ Finset.sdiff_subset, ((f.cover_Blocker ..).mpr bx).letter, cx,
      Finset.sdiff_subset, cy⟩
  · rw [fy]
    refine ⟨_, (f.cover_Blocker ..).mpr by', ?_⟩
    rw [k, f.pal_disjoint_iff]
    exact Finset.disjoint_sdiff

end OAI.Geometry.PlaneColoring.PaletteCrossing
