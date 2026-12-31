module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.OrdinaryRate
public import OAI.NumberTheory.Langlands.EN.HeatTail
public import OAI.NumberTheory.Langlands.Digit.OrdinaryAPI

/-!
# Heating ordinary digits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Filter

namespace OrdinaryModel.Valid

variable {o : OrdFrame} {p : Nat.Primes} {G : Geo o.kit} {M : OrdinaryModel o p G} {w : ℝ}
    (m : M.Valid w) (D E : o.replica)
    [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)] [Digit.API]

include m

/-- Split-temperature change on a split tail with an eventually pointwise certificate. -/
lemma heat_snd_of_le {U : OShell p (fun i => D.seq i × E.seq i)} (hU : o.digitScale.Valid U)
    {t : ℝ} (ht : 0 ≤ t) (hle : ∀ s ≥ t, ∀ᶠ i in o.U.f, ∀ u ∈ slit (p : ℕ),
      o.digitScale.heated s U i u ≤ U i u) :
    heat (.snd D.obj.lab E.obj.lab) (M.read (D.prod E) U) t =
      M.read D U.left ⊗ₑ warm (M.read E U.right) t := by
  let : ∀ i, PPower p ((D.prod E).seq i) :=
    fun i => (inferInstance : PPower p (D.seq i × E.seq i))
  apply heat_tail_snd _ _ _ ht
  intro s hs
  have e := Scale.dSq_heated_of_le hU (hle s hs)
  erw [← (m.laws E).delta _ hU.right, ← m.direct D E hU.left (hU.right.delta s)]
  exact ((m.laws (D.prod E)).dSq hU (hU.heated s)).trans <|
    (congrArg (w * ·) e).trans (by rw [(m.laws E).rate, mul_left_comm]; rfl)

lemma heat_snd {U : OShell p (fun i => D.seq i × E.seq i)} {a b t : ℝ}
    (hb : o.digitScale.Between a b U) (ht : 0 ≤ t) (hw : b-a ≤ t) :
    heat (.snd D.obj.lab E.obj.lab) (M.read (D.prod E) U) t =
      M.read D U.left ⊗ₑ warm (M.read E U.right) t :=
  m.heat_snd_of_le D E hb.valid ht (fun _ hs => Scale.heated_le hb (hw.trans hs))

end OrdinaryModel.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
