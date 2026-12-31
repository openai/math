module

public import OAI.Geometry.PlaneColoring.CircleWords
public import OAI.Geometry.PlaneColoring.Cover.BeamDefinitions
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
import OAI.Geometry.PlaneColoring.Cover.BeamPairs

/-!
# Adjacent and opposite letters

A pair of opposite readings at a hard point leaves at least two colors unused. If
exactly two remain, they form a pair in the beam graph.
-/

public section

namespace OAI.Geometry.PlaneColoring.Cover
open Words
open scoped InnerProductSpace

variable {H : Cover} {x : ℂ} {θ : ℝ} {w : Word}

lemma plot_letter (h : H.plot x θ w) (k) : H.Letter x (w k) :=
  (h k).letter

lemma Letter.exists_plot {p} (h : H.Letter x p) :
    ∃ θ w, H.plot x θ w ∧ w 0 = p := by
  obtain ⟨θ, hr⟩ := h
  obtain ⟨s, ⟨w, hw⟩, hs⟩ := ((mem_closure_iff_frequently.mp
    ((H.plot x).dense θ)).and_eventually hr.eventually).exists
  have h0 : H.Reading x s (w 0) := by simpa using hw 0
  exact ⟨s, w, hw, h0.eq.symm.trans hs.eq⟩

lemma plot_adjacent (h : H.plot x θ w) (k) :
    Disjoint (w k) (w (k+1)) := by
  rw [← (h (k+1)).eq]
  apply (h k).disjoint_ray
  rw [show ray (θ + (k+1).val) = _ by simpa using ray_hex_add θ k 1]
  exact dist_ray_add_one _

variable {p q : Palette}

lemma Reading.residual (hp : H.Reading x θ p) (hq : H.Reading x (θ+3) q)
    (hx : H.Hard x) :
    2 ≤ (H.M x \ (p ∪ q)).card ∧
    ∀ a b, H.M x \ (p ∪ q) ⊆ {a,b} → H.R x a b := by
  have clean (c) (t) (ht : H.Tangent x c t) (he : ⟪ray t, ray θ⟫_ℝ = 0) :
      c ∈ H.M x \ (p ∪ q) := by
    refine Finset.mem_sdiff.mpr ⟨ht.mem, fun h => ?_⟩
    rcases Finset.mem_union.mp h with h | h
    · exact hp.dot_ne h ht he
    · exact hq.dot_ne h ht (by rw [ray_add_three, inner_neg_right, he, neg_zero])
  have used (c) (h : H.Tangent x c (θ+3/2) ∨ H.Tangent x c (θ+3/2+3)) :
      c ∈ H.M x \ (p ∪ q) := by
    rcases h with h | h
    · exact clean c _ h (inner_ray_quarter θ)
    · exact clean c _ h (by rw [ray_add_three, inner_neg_left, inner_ray_quarter, neg_zero])
  constructor
  · obtain ⟨a, _, b, _, hab, h⟩ := hx.beams_freq (θ+3/2)
    simp only [mem_M] at h
    simpa [hab] using Finset.card_le_card (fun c hc => used c (h c hc))
  · exact fun _ _ h => hx.r_eq_pair fun c hc => by simpa using h (used c hc)

lemma plot_residual (h : H.plot x θ w) (hx : H.Hard x) (k) :
    2 ≤ (H.M x \ (w k ∪ w (k+3))).card ∧
    ∀ a b, H.M x \ (w k ∪ w (k+3)) ⊆ {a,b} → H.R x a b := by

  apply (h k).residual _ hx
  apply (h (k+3)).congr_ray
  symm
  simpa using ray_hex_add θ k 3

end OAI.Geometry.PlaneColoring.Cover
