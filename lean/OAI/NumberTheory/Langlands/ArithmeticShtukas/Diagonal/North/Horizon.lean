module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North.Assembly
public import OAI.NumberTheory.Langlands.LatticeModifications.Airport
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.Low.LanternLabel
import OAI.NumberTheory.Langlands.FunctorStrict

/-! # The active horizon as reference -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
open ArithmeticIntersections Arith LatticeModifications

theorem horizon [OC.PathAPI] [HaveCanSpec] [HaveSys]
    (slope : ∀ R, SlopeTensor R)
    (airport : ∀ [GenericKit.{0}], AirportAPI) :
    RealSky where
  slope _ := slope _
  good A _ _ p := HaveCanSpec.good _
  fly := by
    intro _ _ _ _ _ A _ _ J M hm _ p e
    obtain ⟨c⟩ : Nonempty (A.prime p).Central := OC.PathAPI.central A.ordinary _
    have : AirportAPI := airport
    obtain ⟨a⟩ := AirportAPI.airport A p e
    obtain ⟨L,h⟩ := a.land M J hm
    refine ⟨c, a.C, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, a.s, a.site, ?_⟩
    rw [← h.cast, ← TFun.seq_assoc]
    exact ⟨L.label.lantern⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
