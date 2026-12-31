module

public import OAI.NumberTheory.Langlands.Calibration.DyeAPI
public import OAI.NumberTheory.Langlands.Calibration.Palet
import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.UFrame.NSABasic
import OAI.NumberTheory.Langlands.BUP.SlideAe
import OAI.NumberTheory.Langlands.DG.CalibrationPlay

/-! Casting on the sequence completion. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

open DG Filter

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]

lemma safe {C : DGCat.{0}} [Stable C] {P : Price C.triCat} (e : Performance C A)
    (f : ∀ a, P.Factor P (fun x => e.action x a) (len A a)) :
    (BUP.now UFrame.omega (fun _ => C) (fun _ => P)).Safe (fun _ => e) := by
  constructor
  · intro a X
    have b : (BUP.series UFrame.omega (C := fun _ => C) (fun _ => P)).Bulk X.1 := X.2
    obtain ⟨u,v,t⟩ := b.band
    obtain ⟨k,d⟩ := b.mass
    refine ⟨⟨u,v,t.mono fun i y => ⟨(f a).high y.1, (f a).low y.2⟩⟩, len A a * k,
      d.mono fun i y => ((f a).mass _).trans_le ?_⟩
    exact mul_le_mul_of_nonneg_left y (f a).nonneg
  · intro a X x
    have t := Tendsto.const_mul (len A a) (show Tendsto (fun i => P.mass (X.1 i))
      UFrame.omega.f (nhds 0) from x)
    rw [mul_zero] at t
    exact t.congr (fun i => ((f a).mass _).symm)

public theorem dyeAPI [TensorMeasured A] [AllLengths A]
    [BUP.Law] [Price.Deformation] [Lifting.DeformationAPI] [Law.Calc]
    [Law.EnvelopeAPI] (join : Law.JoinPrinciple A) : DyeAPI A := by
  constructor
  intro C _ e P r f l
  have m := BUP.matches_now UFrame.omega (fun _ => C) (fun _ => P)
  let := m.valid.pre_stable
  obtain ⟨cast⟩ := (safe e f).cast m.valid
  have := wedgeAPI join
  exact Palet.dyed m cast.seriesMove l
    ⟨⟨cast.endgame.actionShift⟩,
      cast.seriesMove.uniform m.valid m.thin (.of_forall fun _ => r.uniform)⟩

end OAI.NumberTheory.Langlands.Calibration
