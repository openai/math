module

public import OAI.Geometry.PlaneColoring.Cover.Pinwheel

/-!
# Visibility at a crossing

If every possible reading on one circle meets the palette of the other
center, the crossing has a nonquiet tie back to that center (when both
ends are crowns).
-/

public section
noncomputable section
open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ}

private theorem contains_letter (H : Cover) (x : ℂ) (t : ℝ) :
    ∃ p, H.Letter x p ∧ p ⊆ H.M (x + ray t) := by
  have tend : Tendsto (fun s => x + ray s) (𝓝 t) (𝓝 (x + ray t)) :=
    (continuous_const.add continuous_ray).continuousAt
  obtain ⟨_,hr,ss⟩ := ((H.frequently_regular x t).and_eventually
    (tend.eventually (H.eventually_M_subset _))).exists
  exact ⟨_,hr.letter,ss⟩

variable [H.Good] [H.HasParity] [H.TieRules]

theorem visible (ne : x ≠ y) (lt : dist x y < 2) (dx : dist x z = 1)
    (h : ∀ p, H.Letter x p → p ⊆ H.M z → (p ∩ H.M y).Nonempty) :
    ¬ H.QTie y z := by
  intro q
  obtain ⟨t,rfl⟩ := exists_add_ray_eq dx
  let z := x + ray t
  have tend : Tendsto (fun s => x + ray s) (𝓝 t) (𝓝 z) :=
    (continuous_const.add continuous_ray).continuousAt
  obtain ⟨near,far⟩ := ray_straddle ne lt ((dist_comm ..).trans q.dist_eq)

  have lift {P : ℝ → Prop} (f : ∃ᶠ s in 𝓝 t, P s) :
      ∃ a ∈ H.M y ∩ H.M z, ∃ᶠ s in 𝓝 t, P s ∧ a ∈ H.M (x + ray s) := by
    have g : ∃ᶠ s in 𝓝 t, ∃ a ∈ H.M y ∩ H.M z, P s ∧ a ∈ H.M (x + ray s) := by
      apply (f.and_eventually (tend.eventually (H.eventually_M_subset z))).mono
      rintro s ⟨hs,ss⟩
      obtain ⟨_,l,sub⟩ := contains_letter H x s
      obtain ⟨_,ha⟩ := h _ l (sub.trans ss)
      rw [Finset.mem_inter] at ha
      exact ⟨_,Finset.mem_inter.mpr ⟨ha.2,ss (sub ha.1)⟩,hs,sub ha.1⟩
    obtain ⟨_,f⟩ := frequently_exists.mp g
    exact ⟨_,f.exists.choose_spec.left,f.mono fun _ => And.right⟩
  obtain ⟨a,ha,fa⟩ := lift near
  obtain ⟨b,hb,fb⟩ := lift far
  rcases q.leftC.signed ⟨q.dist_eq,Finset.mem_inter.mp ha⟩ with n|f
  · obtain ⟨_,⟨lt,m⟩,e⟩ := (fb.and_eventually
      (tend.eventually ((q.unanimous ha hb).mp n).eventually)).exists
    exact lt.not_ge ((dist_comm ..).trans_le (e m))
  · obtain ⟨_,⟨lt,m⟩,e⟩ := (fa.and_eventually (tend.eventually f.eventually)).exists
    exact lt.not_ge ((e m).trans_eq (dist_comm ..))

end OAI.Geometry.PlaneColoring.Cover
