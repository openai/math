module

public import OAI.NumberTheory.Langlands.Degree.DegreeRaw
public import OAI.NumberTheory.Langlands.FlagScore
public import OAI.NumberTheory.Langlands.FuelChainDefs
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.FlagChain.FuelReward
import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.FlagSlice
import OAI.NumberTheory.Langlands.PairInd

/-!
On a finite chain the Lovász integral gives the chain readout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] {n : ℕ}
variable (D : Degree L) (C : FlagChain L n)

theorem Degree.lovasz_score (hc : ∀ k, D.rawP (C.cut k)) {s} (hs : Antitone s) :
    D.lovasz (C.score s) = ↑(C.readout D.rawD s) := by
  let d := D.rawD
  let f i := fuelPulse (s i) (d (C.hi i) - d (C.lo i)) 0
  have hl (t) : D.layer (C.score s) t = ↑(∑ i, f i t) := by
    let k := FlagChain.index (fun i => t ≤ s i)
    have hk : ∀ i, t ≤ s i ↔ i.succ ≤ k := fun i =>
      (FlagChain.succ_le_index_iff (p := fun i => t ≤ s i)
        (fun _ _ h h' => h'.trans (hs h)) i).symm
    change D (C.cut k) - (if t ≤ 0 then D ⊤ else 0) = _
    simp only [f, fuelPulse, mul_zero, sub_zero, Finset.sum_sub_distrib, C.sum_cross d hk]
    split
    · rw [C.sum_sub, sub_sub_sub_cancel_right, EReal.coe_sub, D.coe_rawD (hc k),
        D.coe_rawD D.top_ne_bot]
    · simp [d, D.isRaw.zero, D.coe_rawD (hc k)]
  have hf (i) : Integrable (f i) := integrable_fuelPulse ..
  rw [lovasz, funext hl, eIntegral_coe (integrable_finsetSum _ (fun i _ => hf i)),
    integral_finsetSum _ (fun i _ => hf i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f d
  linarith [integral_fuelPulse (s i) (D.rawD (C.hi i) - D.rawD (C.lo i)) 0]

variable [CutOK L]

theorem Degree.lovasz_point (hc : ∀ k, D.rawP (C.cut k)) {s} (hs : Antitone s) :
    D.lovasz (C.point s) = ↑(C.readout D.rawD s) := D.lovasz_score C hc hs

theorem FlagChain.pair_point_ind {s} (hs : Antitone s) (x : L) :
    (C.point s).pair (Score.ind x) = C.bonus s x := by
  rw [bonus_eq_sum]
  simpa using C.pair_point_left (.ind x) hs

theorem FlagChain.pair_point_self {s} (hs : Antitone s) :
    (C.point s).pair (C.point s) = C.normSq s := by
  rw [pair_point _ hs hs]
  simp only [normSq, pow_two, mul_comm (C.mass _)]

end OAI.NumberTheory.Langlands
