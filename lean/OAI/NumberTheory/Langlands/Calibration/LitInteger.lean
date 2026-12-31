module

public import OAI.NumberTheory.Langlands.Price.Half
public import OAI.NumberTheory.Langlands.Calibration.API
public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.Law.Calc
public import OAI.NumberTheory.Langlands.ModuleSlide
import OAI.NumberTheory.Langlands.Calibration.Floor
import OAI.NumberTheory.Langlands.Calibration.ProbeOps
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Lit integer prices -/

public section

namespace OAI.NumberTheory.Langlands.Calibration
open Law

lemma lit_integer [Law.Calc] {C : TriCat.{0}} {A : Ac.{0}}
    [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [AllLengths A] [LocalAPI A]
    {P : Price C} {S : ActionA C.ac A} (r : Regular S)
    {E : Ac.{0}} [Abel E] [Measured E] {H : AF C.ac E} (h : P.Zeroth H)
    {T : ActionA E A} (m : S.Slide T H) (t : T.IsRealizable) : Lit S P := by
  have x : Probe S (P.r (-1/2)) := by
    refine ⟨(floor_supported ..).bounded, T.law.pull H, t.compatible.pull H m.some,
      ?_, fun y => by rw [TLaw.pull_mass,T.law_mass,h.central]⟩
    intro _ _ _ _ _ d
    rw [TLaw.pull_rk,TLaw.pull_rk,TLaw.pull_mass,T.law_rk,T.law_rk,T.law_mass]
    exact (len E).rk_add (h.exact d)
  refine LocalAPI.two (b := 0) r (by norm_num) (by norm_num) x ?_
  rw [h.integral.black]
  simpa using x.smul (c := 0) le_rfl

end OAI.NumberTheory.Langlands.Calibration
