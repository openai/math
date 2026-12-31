module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel
public import OAI.NumberTheory.Langlands.EN.HeatTail
public import OAI.NumberTheory.Langlands.Digit.Direct

/-!
# Heating physical digits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN

namespace PhysicalModel.Valid

variable {p : Nat.Primes} {G : Geo finiteKit} {M : PhysicalModel p G} {w : ℝ}
    (m : M.Valid w) (D E : ALab finiteKit)
    [PPower p D] [PPower p E] [ShellAPI]

include m

/-- Split-temperature change on a split tail with a pointwise certificate. -/
lemma heat_snd_of_le {U : DShell p (D × E)} (hU : IsShell U) {t : ℝ}
    (ht : 0 ≤ t) (hle : ∀ s ≥ t, ∀ u ∈ Set.Ioc (-logP p) 0, heated s U u ≤ U u) :
    heat (.snd D.lab E.lab) (M.read (D.prod E) U) t =
      M.read D (left U) ⊗ₑ warm (M.read E (right U)) t := by
  let : PPower p (D.prod E) := (inferInstance : PPower p (D × E))
  apply heat_tail_snd _ _ _ ht
  intro s hs
  have e := dSq_heated_of_le hU (hle s hs)
  erw [← (m.laws E).delta _ hU.right, ← m.direct D E hU.left (hU.right.delta s)]
  exact ((m.laws (D.prod E)).dSq hU (hU.heated s)).trans <|
    (congrArg (w * ·) e).trans (by rw [(m.laws E).rate, mul_left_comm])

lemma heat_snd {U : DShell p (D × E)} (hU : IsShell U) {a b t : ℝ}
    (hb : BetweenOn a b U (-logP p) 0) (ht : 0 ≤ t) (hw : b-a ≤ t) :
    heat (.snd D.lab E.lab) (M.read (D.prod E) U) t =
      M.read D (left U) ⊗ₑ warm (M.read E (right U)) t :=
  m.heat_snd_of_le D E hU ht (fun _ hs => heated_le hb (hw.trans hs))

end PhysicalModel.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
