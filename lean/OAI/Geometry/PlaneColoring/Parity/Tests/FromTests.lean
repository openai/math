module

public import OAI.Geometry.PlaneColoring.Parity.Tests
import OAI.Geometry.PlaneColoring.Parity.FourfoldBlockers
import OAI.Geometry.PlaneColoring.Parity.Crossing
import OAI.Geometry.PlaneColoring.Parity.Flip

/-!
# Finishing parity from the tests

The tests exclude the residual obstruction at five-color points. Together with the
classification at four-color points, this proves `HasParity`.
-/

public section

namespace OAI.Geometry.PlaneColoring.Parity

variable {H : Cover} [H.Good] {x : ℂ}

private lemma Tests.not_five (T : Tests) (hf : Five H x) : False := by
  obtain ⟨_,hf',shape⟩ := T.arrange hf
  exact T.no_striped hf' (T.striped hf' shape)

theorem Tests.hasParity (T : Tests) (hb : Bounded H) : H.HasParity where
  card_le := hb
  four_exists x hm := T.hasBlockers hb x hm.ge
  four_pair _ hm _ := four_card hm
  four_matching _ hm _ _ := four_disjoint hm
  five x hm := by
    apply path_suffices hm
    intro bad
    obtain ⟨σ,hσ⟩ := image_to (hm.trans card_centerFive.symm)
    have hf : Five (H.relabel σ) x :=
      ⟨hb.relabel σ, T.hasBlockers (hb.relabel σ),
        by rw [Cover.M_relabel,hσ], bad.relabel σ⟩
    exact T.not_five hf

end OAI.Geometry.PlaneColoring.Parity
