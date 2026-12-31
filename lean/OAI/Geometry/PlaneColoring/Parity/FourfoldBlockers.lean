module

public import OAI.Geometry.PlaneColoring.Parity.Centers
import OAI.Geometry.PlaneColoring.Parity.Shots
import OAI.Geometry.PlaneColoring.Cover.WordsResidual
import OAI.Geometry.PlaneColoring.Cover.FourfoldDust

/-!
# Fourfold points have blockers

The exit rule and the first test give a blocker by prescribing a single bit at one
position.
-/

public section

namespace OAI.Geometry.PlaneColoring.Parity
open Words

-- Every point admits the data of a change.
private lemma exists_change (H : Cover) (x : ℂ) :
    ∃ p, Valid H x p ∧ Change H x p := by
  obtain ⟨θ,w,hw⟩ := (H.plot x).dense.nonempty
  obtain ⟨c,hc⟩ := (Cover.plot_letter hw 0).nonempty
  have hw' := (H.plot_add_one ..).mpr hw
  have hc' : c ∉ rho 1 w 0 := Finset.disjoint_left.mp (Cover.plot_adjacent hw 0) hc
  obtain ⟨p,hp,_,_,h⟩ :=
    exit_shot (fun u => c ∈ u 0) (show θ < θ + 1 by linarith)
      ((H.plot x).mem_cl hw true) ((H.plot x).mem_cl hw' false) hc hc'
  exact ⟨p,hp,c,h⟩

lemma Tests.hasBlockers (T : Tests) {H : Cover} [H.Good] (hb : Bounded H) : HasBlockers H := by
  intro x hx
  rcases eq_or_lt_of_le hx with eq|lt
  · obtain ⟨σ,hσ⟩ := image_to (eq.symm.trans card_centerFour.symm)
    have h : ∃ p, (H.relabel σ).Blocker x p := by
      by_contra! hn
      obtain ⟨_,hp,hc⟩ := exists_change (H.relabel σ) x
      exact T.four ⟨hb.relabel σ, by rw [Cover.M_relabel,hσ], hn⟩ hp hc
    obtain ⟨p,hp⟩ := h
    have he : (p.image σ.symm).image σ = p := by simp [Finset.image_image]
    exact ⟨_, (H.blocker_relabel σ x (p.image σ.symm)).mp (he.symm ▸ hp)⟩
  · exact H.exists_blocker lt

end OAI.Geometry.PlaneColoring.Parity
