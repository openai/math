module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Strong
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Rich.PacketBound
import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Cash abundance from age
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable {t : Twin}
variable [DayLaw] [CastLaw] [CanvasLaw] [Test.OperatorLaw]

theorem flush (k : Rigged a t) : Flush a t := by
  obtain ⟨_, g⟩ := k
  obtain ⟨_, _, _, h⟩ := g.age
  have p := h.prod
  have v := p.valid
  constructor
  · intro p' u e
    obtain ⟨⟨m, s⟩, w⟩ := p.toStocked.lit ((day_iff p' u).mp e)
    obtain ⟨c, f⟩ := s.hasMass
    rw [← plate_width]
    exact ⟨_, m, c, ⟨⟨s.approaches, s.allowed, s.term⟩, s.regular, s.badge, s.mass⟩, w, f⟩
  · intro D d
    exact v.sightline .direct d
  · intro D d p' _ hz
    exact ((v.look .direct d).shows hz).bounded.trans
      (v.rich.atPacket_bounded _ d.metal.complete (v.inside hz) p')

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
