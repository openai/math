module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Diptych.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Podium
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WP.WPClosure
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Coda
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.ArithmeticGeometry.Langlands.BranchClosure

/-!
# Packet diptych: input closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Diptych

open ArithmeticGeometry.Langlands

open PF

theorem lyre_exists : LyreExists := by
  obtain ⟨γ,hγ⟩ := WP.complete
  obtain ⟨B,hB⟩ := HaveBase.valid
  have ho := B.ordinary
  obtain ⟨_,⟨ce⟩,_,_,_,_,⟨T⟩⟩ := Podium.equipment B ho
  obtain ⟨s,⟨r⟩⟩ := ho
  obtain ⟨_,g⟩ := Base.Valid.exists_good (B := B)
  have := g.separatesAbove.complete
  let f : Oscillator.Frame s := ⟨1,one_pos⟩
  obtain ⟨Q,k,_⟩ := Podium.prices B B.ordinary ⟨_,B.separating⟩
    (Fin 3) _ (Nat.cast_pos.mpr f.m_pos)
  let X := mkRoster r T f Q k
  obtain ⟨S⟩ := StationTheorem.station X
  obtain ⟨M,h,_⟩ := SourceTheorem.source S
  have := PNT.primeTheorem
  have := boxBranchAPI
  exact Desk.lyre_of_venue
    { N := Fin 3
      tripod := ⟨Function.Embedding.refl _⟩
      ap := ⟨0,1,by decide⟩
      B := S.samples
      M := M
      law := h
      fields := Set.univ }

end Diptych
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
