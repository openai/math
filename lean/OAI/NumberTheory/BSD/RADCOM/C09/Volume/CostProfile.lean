module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Cost
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Moments

/-!
# Cost of packet graphs
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


variable {ι κ : Type} {G : QGroup} {a : ℕ}

lemma Edges.cost_profile (B : Edges ι Packet) (h : G.Full) : (B.profile G).cost = B.fee := by
  funext
  simp [cost, fee, Packet.mass_profile _ h]

lemma Edges.fee_aug [Fintype ι] (B : Edges ι Packet) (p : ι → Packet) :
    (B.aug p).fee = vaug (B.fee + fun i => (p i).comass) (∑ i, (p i).mass) := by
  funext i
  cases i <;> simp [Edges.fee_aug_inr]

namespace Sky

variable (S : Sky G a) [S.Basic] (B : Edges ι Packet)

lemma raw_profile [Finite ι] (w : ι → ℝ) :
    S.raw (B.profile G) w = S.v B (w - B.fee) := by
  rw [raw, v, B.cost_profile S.full]

lemma v_eq_raw [Finite ι] (k : ι → ℝ) :
    S.v B k = S.raw (B.profile G) (k + B.fee) := by
  rw [raw_profile, add_sub_cancel_right]

lemma v_aug_eq_raw [Fintype ι] (p : ι → Packet) (k : ι → ℝ) (t : ℝ) :
    S.v (B.aug p) (vaug k t) =
      S.raw ((B.profile G).aug (fun i => (p i).profile G))
        (vaug (k + B.fee + fun i => (p i).comass) (t + ∑ i, (p i).mass)) := by
  rw [v_eq_raw, Edges.profile_aug, Edges.fee_aug, ← vaug_add, add_assoc]

lemma v_add_pay_le [Finite ι] (A : Edges ι Packet) (k : ι → ℝ) :
    S.v (B + A) (k - A.fee) ≤ S.v B k := by
  rw [v_eq_raw, Edges.fee_add, add_comm B.fee, ← add_assoc, sub_add_cancel, v_eq_raw]
  apply Basic.raw_le (B.profile_lsc _) ((B+A).profile_lsc _)
  rw [Edges.profile_add]
  intro i j
  rw [Edges.add_apply]
  exact le_self_add

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
