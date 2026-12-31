module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.ScalarGood.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Cargo
import OAI.NumberTheory.Langlands.BlochKato.TP.Cup.Price

/-!
# The scalar estimate on the launch cadre
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Pad

namespace Budget

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [CommRing R] (B : Budget R (Cost (Pole K))) (E : Point) [Module E.R R]
  [B.toSpectrum.Resonates E] [B.FiniteLength E] (w : Widths)

private def plate (hc : B.Closed) : Cup.Plate (B.cadre E w) B.quiet where
  sensor d := B.ear (d, 0)
  quiet d := (Shape.flat_regular hc).quiet_le_sensor ..
  emit m _ := B.includeCadre E w (.of (ZMod m))
  inj m _ := B.includeCadre_injective E w _
  range d m _ := by
    have h := congrArg SetLike.coe (B.includeCadre_image E w (.of (ZMod m)) d)
    refine h.trans (Set.ext fun _ => B.mem_slot hc)

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]

private theorem plate_scalarGood (hc : B.Closed) {r : Rates K}
    (he : (B.cadre E w).Equipped r) :
    (B.cadre E w).ScalarGood (B.resin E w) :=
  (B.plate E w hc).scalarGood he

end Budget

namespace Launch

open ED ED.Code Cap

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {α : Type} [Fintype α]

public theorem cargo_scalarGood [Division] [TorsionData] [Phases]
    (R : Rates K) (χ : Chime K α) :
    Cargo R χ (fun D _ B => D.ScalarGood B.sm) := by
  intro _ _ _ w W B s
  rw [s.sm_eq]
  exact W.B.plate_scalarGood W.E w W.excellent.radial.closed s.timber.equipped

end Launch
end OAI.NumberTheory.Langlands.BlochKato.TP
