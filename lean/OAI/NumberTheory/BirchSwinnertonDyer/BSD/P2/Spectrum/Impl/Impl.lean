module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Upgrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Garden
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Adapter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.FromH

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Impl

universe u v
variable {d : Type} [Fintype d] [Nonempty d] {P : Shifts d}

open CategoryTheory

private theorem spectral (h : Realizes.{u,v} P id Set.univ) : Solvable.{v+1} P := by
  obtain ⟨basis⟩ := Press.h_basis d
  refine Edge.solvable.{v} basis Edge.supply ?_
  intro S E he
  obtain ⟨B,K,h⟩ := h S E he
  refine ⟨B,K,fun η hp => (h η hp).mono ?_⟩
  rintro n ⟨r⟩
  have : Nontrivial (End r.F) := by
    refine ⟨𝟙 r.F, 0, ?_⟩
    intro hh
    change 𝟙 r.F = 0 at hh
    apply r.pos.ne'
    rw [hh, ← r.ω.const (.leg 0 Unit)]
    exact r.ω.zero _
  exact ⟨⟨End r.F, Press.ready r.ω r.pos, r.mesh⟩⟩

theorem extension (h : Realizes.{u,v} P id Set.univ) :
    ∃ Q : Probe.{0}, Q.Saturated ∧ Nonempty (ShapeOutput P Q) :=
  (spectral h).output

end Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
