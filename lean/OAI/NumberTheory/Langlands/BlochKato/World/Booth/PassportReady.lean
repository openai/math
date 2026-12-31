module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ConvoySeason
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ConvoyPermit
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Visa

/-!
# Passport reduction to provider APIs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open Section Fam Descent ArithmeticIntersections Packet

theorem passportReady
    [AxisAPI] [OrdinaryAPI] [RRAPI] [Scope.RoomAPI] [BT.AptAPI.{0}] [Scope.SunAPI]
    [DivisorTheory] [TransverseAPI] [PastureAPI] [LMS.JTheory.{0}] [Mega.HaveCross]
    [Stabilization] [Motif.Pricing] [Convolution.Theory] [Kit.SiteAPI] [Cart.WindowAPI]
    [SweepAPI] [PaintAPI] [SalvageAPI] [StabilizeAPI] [ClusterAPI] [WaterAPI]
    [SparkAPI] [UnfoldAPI] [Scope.ActionAPI] [Kit.EraseAPI] [Kit.LeastAPI] [LampsAPI]
    [Kit.AssemblyAPI] :
    Visa ∧ Passport := by
  constructor
  · intros K _ _ _ C k B E r s W _ _ T _ b h l _
    have v := l.valid
    have := v.sound
    have := v.finite
    let _ := Fintype.ofFinite T.Bad
    have i := (Kit.EraseAPI.result v l.has_convoy.tandem).1
    exact ⟨i,v.assembled i⟩
  constructor
  intros K _ _ _ C k B E r s W _ _ T _ b h l _ ℓ D ρ f d
  have v := l.valid
  have := v.sound
  have := v.finite
  let _ := Fintype.ofFinite T.Bad
  exact l.has_convoy.permit f d

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
