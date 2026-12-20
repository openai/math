module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Planes.Pair
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.TicketAPI

/-!
# Calibration fees
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open Filter
open scoped Topology

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]

namespace Ticket
variable {D : Desk C} (p : Ticket D)

lemma g_at_zero (i a) : p.lot.g i 0 a = 0 := by
  simpa using p.g_smul i 0 0 a

lemma gram_at_zero (i x) :
    p.lot.gram i i 0 x = 0 ∧ p.lot.gram i i x 0 = 0 := by
  simp [Lot.gram,Lot.avg,g_at_zero]

omit [C.Length] [C.Complete] in
lemma e_at_zero : p.e 0 0 = 0 := by
  simpa using p.e_smul 0 0 0

lemma defect_diag (β : Beta) (x) :
    p.defect β false x x = p.e x x - (1-β.val) * p.lot.gram false false x x := by
  simp only [defect,Bool.cond_false,Lot.corr,polar,sub_self,gram_at_zero]
  rw [← two_smul ℝ x, gram_smul]; ring

end Ticket

namespace Pair
variable (b : Pair C)

def feeH (β : Beta) (k x) :=
  (b.v false x + (b.g true false x x - b.g k false x x) -
    (b.p k).defect β false x x) / β.val

def fee (β : Beta) (k i x) :=
  cond i (cond k (b.v true x) 0) (b.feeH β k x)

private lemma polar_lim {f : Filter ℕ} {q : ℕ → Axis → Axis → ℝ} {Q : Axis → Axis → ℝ}
    (h : ∀ x y, Tendsto (fun n => q n x y) f (𝓝 (Q x y))) (x y) :
    Tendsto (fun n => polar (q n) x y) f (𝓝 (polar Q x y)) :=
  ((((h ..).sub (h ..)).sub (h ..)).add (h ..)).div_const _

private lemma moment_polar (α x y) : polar (moment α) x y = moment α x y := by
  simp only [polar,moment,dotProduct_add,dotProduct_sub,add_dotProduct,sub_dotProduct,
    dotProduct_comm y x]
  ring

variable [C.Rectangle] {G : Guard C} {β : Beta}

namespace Valid
variable {b} (h : b.Valid β G)
include h

lemma fee_idle : b.fee β false false 0 = 0 := by
  have hz : (b.p true).vh 0 = 0 := by
    simpa using (h.valid true).vh_smul h.desk 0 0
  rw [h.h_active, EReal.coe_eq_zero] at hz
  simp [fee,feeH,g,hz,Ticket.defect_diag,Ticket.gram_at_zero,Ticket.e_at_zero]

lemma h_bound (k x) : (b.p k).vh x ≤
    ((β.val * b.fee β k false x + (b.p k).e x x - (1-β.val)*b.g k false x x : ℝ) : EReal) := by
  have eq : β.val * b.fee β k false x + (b.p k).e x x - (1-β.val)*b.g k false x x =
      b.v false x + b.g true false x x - b.g k false x x := by
    simp only [fee,Bool.cond_false,feeH,Ticket.defect_diag,g]
    have := β.pos
    field_simp
    ring
  rw [eq]
  cases k
  · exact h.h_safe x
  · rw [add_sub_cancel_right,h.h_active]

lemma d_bound (k x) : (b.p k).vd x ≤ b.fee β k true x := by
  cases k
  · simpa [fee] using h.d_safe x
  · exact (h.d_active x).le

lemma d_safe_zero (x y) : (b.p false).defect β true x y = 0 := by
  simp [Ticket.defect,Lot.corr,polar,Lot.gram,h.quiet,Lot.avg]

lemma defect_h (x y) :
    (b.p true).defect β false x y =
    (b.p false).defect β false x y -
      ((b.g true false x y - b.g false false x y) -
        β.val * polar (fun u v => b.g true false u v - b.g false false u v) x y) := by
  simp only [Ticket.defect,Bool.cond_false,Ticket.e,h.X true false,Lot.corr,g,polar]
  ring

end Valid

namespace Sequence
variable {f : Filter ℕ} {α : ℝ} {p : ℕ → Pair C} (v : Sequence f β G α p)
include v

lemma defect (k i x y) :
    Tendsto (fun n => ((p n).p k).defect β i x y) f (𝓝 0) := by
  cases k <;> cases i
  · exact v.safe x y
  · simp only [fun n => (v.valid n).d_safe_zero]
    exact tendsto_const_nhds
  · simp only [fun n => (v.valid n).defect_h]
    simpa [polar] using (v.safe x y).sub ((v.h x y).sub
      ((polar_lim (q := fun n u w => (p n).g true false u w - (p n).g false false u w)
        (Q := fun _ _ => 0) v.h x y).const_mul β.val))
  · have t := ((v.d x y).sub ((polar_lim v.d x y).const_mul 1)).neg
    rw [moment_polar] at t
    simpa using (show Tendsto (fun n => ((p n).p true).defect β true x y) f
      (𝓝 (-(moment α x y - 1 * moment α x y))) from t)

lemma fee (k i x) : Tendsto (fun n => (p n).fee β k i x) f (𝓝 0) := by
  cases i
  · have drift : Tendsto (fun n => (p n).g true false x x - (p n).g k false x x)
        f (𝓝 0) := by
      cases k
      · exact v.h x x
      · simp only [sub_self]; exact tendsto_const_nhds
    simpa only [add_zero,sub_zero,zero_div] using!
      (((v.v false x).add drift).sub (v.defect k false x x)).div_const β.val
  · cases k
    · exact tendsto_const_nhds
    · exact v.v true x

end Sequence
end Pair
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
