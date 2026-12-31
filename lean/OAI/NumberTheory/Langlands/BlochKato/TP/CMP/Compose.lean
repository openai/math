module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Live
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.MotionProjection
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Localize
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Money
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Receiver
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Echo
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Operates

/-!
# Produce the basic star kernel
-/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio

theorem live {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [StabProjection K] (R : Rates K) [R.Valid] (t : Pixel.ReceiptAPI K) [HaveSpray]
    {S : Stage K} (h : S.Ready)
    (p : ∀ M, StarPower (S.F M) S.b (logCard M)) :
    ∃ J : Spine S, J.Live := by
  have c M := (h.weft M).chord t
  obtain ⟨J⟩ := Spine.exists_of h.loom c (fun M => ⟨_,p M⟩)
    (fun M _ _ => Test.converts (fun _ _ _ xy xz yz _ _ _ a b f =>
      h.triangles M xy xz yz a.1 b.1 f.1 a.2 b.2))
  have r : Radiance S := ⟨h.toPrimed,p⟩
  have m := J.market t h.elite R echo
  have loc := J.localizes t (fun M => (h.weft M).toBasicWeft)
  have b := J.basic (J.silk m.dapper) loc (J.exactL r) (Spine.Dapper.swaps m.dapper)
  have s := J.sky m b (J.onAir h.toPrimed)
  exact ⟨J,r,m,c,J.operates r m b s,s⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
