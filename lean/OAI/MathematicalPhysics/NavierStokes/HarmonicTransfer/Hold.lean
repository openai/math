module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time
public import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Holding time at the start

To extend through earlier times, when dependence is static in a collar.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

namespace InverseSweeps

/-- Shorter window than `Early`: we can enforce vanishing through
atom approximations using exact internal smooth time cutoffs. -/
def Plain (s : 𝓡) : Prop := s < Time.start + emissionTimescale

theorem plain_start : Plain Time.start :=
  lt_add_of_pos_right _ (cpowN_pos _)

theorem Plain.mono {r s} (h : Plain r) (he : s ≤ r) : Plain s := he.trans_lt h

theorem Plain.early {r} (h : Plain r) : Early r :=
  early_start.shift_le (sub_le_iff_le_add'.mpr (le_of_lt h))

end InverseSweeps

namespace Time

open InverseSweeps

/-- Smooth wait at start, releasing at tile cap scale. -/
def waitTime := ctoe start (start + K⁻¹)

private theorem releases : start < start + K⁻¹ :=
  lt_add_of_pos_right _ (inv_pos.mpr (cpowN_pos _))

lemma regular_waitTime : Regular waitTime := ctoe.reg _ _

lemma jet_waitTime (r : 𝓡) : PositiveOrderJetBound timeTile.cap waitTime r timeTile.cap :=
  (ctoe.offset releases cap_pos (by rw [add_sub_cancel_left, norm_inv])).toMap

lemma wait_left {r : 𝓡} (h : r ≤ start) : waitTime r = start := ctoe.left releases h

lemma wait_mem_of_le {q r : 𝓡} (hq : q ∈ timeTile.dom) (h : r ≤ q) :
    waitTime r ∈ timeTile.dom := by
  rcases le_total r start with hr | hr
  · rw [wait_left hr]
    exact start_mem
  exact Time.ordConnected.out start_mem hq ⟨ctoe.lower releases _,
    (ctoe.upper releases _).trans (max_le (hr.trans h) h)⟩

lemma wait_plain (r : 𝓡) : waitTime r = r ∨ (Plain (waitTime r) ∧ Plain r) := by
  rcases le_total (start + K⁻¹) r with h | h
  · exact .inl (ctoe.right releases h)
  have he : Plain (start + K⁻¹) := add_lt_add_right (by tfast) _
  exact .inr ⟨he.mono (ctoe.early releases h).2, he.mono h⟩

lemma wait_mem {t} (ht : t ∈ timeTile.dom ∨ t < start) : waitTime t ∈ timeTile.dom :=
  ht.elim (fun h => wait_mem_of_le h le_rfl) (fun h => wait_mem_of_le start_mem h.le)

lemma wait_early (t) : waitTime t = t ∨ (Early (waitTime t) ∧ Early t) :=
  (wait_plain t).imp_right (And.imp Plain.early Plain.early)

end Time
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
