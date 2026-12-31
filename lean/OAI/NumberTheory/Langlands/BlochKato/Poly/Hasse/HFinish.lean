module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse
public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HIndex
import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HDescend
import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HReal
import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HFinite
import OAI.NumberTheory.Langlands.PlacesRational

/-! # Hasse: global models from consistency -/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Hasse

open CFT

theorem conclude [LocalFormation] [BrauerInjection] (lg : LocalGal) : HasseTheorem := by
  intro E G _ _ _ _ _ _ _ _ _ s hs
  let σ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨v⟩ := (inferInstance : Nonempty (FinPlace E))
  obtain ⟨x,-⟩ := View.through v σ.toRingHom
  refine resolve hs x (fun χ ho hc => ?_)
  obtain ⟨S⟩ := seed x.foot ho hc
  by_cases h : s.mult x χ = 0
  · rw [h]
    exact S.zero
  obtain ⟨p⟩ := S.project
  obtain ⟨P,L,_,_,_,_,i,g,j,sq,d,hg,z⟩ :=
    splitting S.gal lg p.ob (Nat.pos_of_ne_zero h) (finite_loc hs x S p)
      (fun odd => real_square hs x S p odd)
  rw [← d]
  exact S.piece_of_split p hg sq z

end Hasse
end OAI.NumberTheory.Langlands.BlochKato.Poly
