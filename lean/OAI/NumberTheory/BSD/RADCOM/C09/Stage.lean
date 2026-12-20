module

public import OAI.NumberTheory.BSD.RADCOM.C09.Spine
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Collision
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.LawService
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Service
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PhaseTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceTask
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

namespace OAI.NumberTheory.BSD.RADCOM.C09
open Energy

/-- Equality of costs on lower-semicontinuous profiles suffices:
scaling is only needed there, and packets are lsc. -/
theorem transfer {G : QGroup} {h : Price G} (k : KernelPrice G) [k.Basic] {a : ℕ}
    (he : ∀ w, ∀ {P : Profile G}, P.Lsc → h w P = k.cost w P)
    (pb : ScalingLaw h → PacketBound a h) : PacketBound a k.cost := by
  have hs : ScalingLaw h := by
    constructor
    · intro P hP w _
      rw [he w hP]
      exact KernelPrice.Basic.lower hP w
    · intro P hP w _ z
      rw [he _ (hP.rt z), he w hP]
      exact KernelPrice.Basic.rt hP w z
    · intro P hP w _ r hr
      rw [he _ (hP.scale r), he w hP]
      exact KernelPrice.Basic.scale hP w hr
  obtain ⟨C,hC,hb⟩ := pb hs
  refine ⟨C,hC,?_⟩
  intro p t ht
  rw [← he _ (p.lsc_profile G)]
  exact hb p ht

public theorem stage
    [EvalTheory] [Sheet.UPTheory]
    [C08.PhasePriceTheory] [C08.PriceTheory] [PhaseRF.CollisionThm]
    [AnalyticInput] (energy : Statement.{1})
    [Weaver.Service] [Sky.LawService] [Sky.MatrixService]
    [C10.Room.Service] :
    Spine := by
  constructor
  intro E a ha hord W _ _ _ _ _ _ P G hG R htrace hready
  obtain ⟨F,h⟩ := hready
  have tapes := h.toPrefull.hasTapes
  have law := Rotation.rotor_law h.rotation_haar
  have bound : PacketBound a R.rotor.price.cost :=
    transfer R.rotor.price h.toPrefull.h_eq_price
      (energy (AnalyticInput.ramps hord) hG htrace (PhaseRF.CollisionThm.collision h))
  obtain ⟨L,S,link,masked,basic⟩ := Weaver.Service.exists_link hG R.rotor ha bound
  have laws := Sky.LawService.proveLaws link
  have matrix := Sky.MatrixService.proveMatrix S
  exact ⟨tapes, C10.Room.Service.exists_room hG R.rotor L S link⟩

end OAI.NumberTheory.BSD.RADCOM.C09
