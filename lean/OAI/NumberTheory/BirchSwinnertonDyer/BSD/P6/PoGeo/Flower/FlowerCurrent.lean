module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Current
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower.FlowerThread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Shade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Family package for a Flower
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

namespace Flower

variable {L : Latch} {n : ℕ} (F : Flower L (2*n))

private theorem concentrated (z : L.U) : AntiDeg F.deck (L.param z) (2*n) :=
  fun K _ _ _ hx ↦ (F.spec_good z).anti_deg K hx

private theorem spans {X : Type} [TopologicalSpace X] (h : FiniteType X)
    (A : Type) [CommRing A] [Module.Flat ℤ A] : Pins.Spans X A :=
  (h.qbc_ring (algebraMap ℤ A) (RingHom.flat_algebraMap_iff.mpr inferInstance)).bc.span

theorem current (t : Tip L.U) : Nonempty (Current n t F.deck) := by
  have h := F.Y.finiteType_pt (L.probe t)
  have := h.finite_self ℤ
  obtain ⟨ι, _, _, ⟨P⟩⟩ := Pins.nonempty (F.deck.cont (L.probe t))
    (fun x ↦ congrArg (fun g ↦ (g.pt (L.probe t)).hom x) F.deck_squared)
    (fun K _ _ ↦ spans h K)
  exact ⟨{
    proj := F.proj
    dim := F.dim
    woven := F.woven
    square := F.deck_squared
    antiDeg := F.concentrated
    ι := ι
    pins := P
    spans := spans h _
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower
