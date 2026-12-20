module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateRight
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Realize
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Cost
import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale

/-!
# Rigidity after binary grading
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

private theorem strict_combo {I : Type} {S : Set (I → ℝ)} {x y z} {a b : ℝ}
    (ext : Optimization.Extreme S x) (hy : y ∈ S) (hz : z ∈ S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (le : a • y + b • z ≤ (a+b) • x) :
    a • y = a • x := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  congr 1
  rcases hb.eq_or_lt with e | p
  · have m : a • y ≤ a • x := by simpa [← e] using le
    have m' : y ≤ x := fun i => le_of_mul_le_mul_left (m i) h
    have q : (0 : ℝ) < 1/2 := by norm_num
    exact ext.test hy hy q q (by norm_num) (by rw [← add_smul, add_halves,one_smul]; exact m')
  · let r := (a+b)⁻¹
    have hr : 0 < r := inv_pos.mpr (add_pos h p)
    have e : r * (a+b) = 1 := inv_mul_cancel₀ (add_pos h p).ne'
    refine ext.test hy hz (mul_pos hr h) (mul_pos hr p)
      (by rw [← mul_add,e]) ?_
    rw [mul_smul,mul_smul,← smul_add]
    have q : r • (a • y + b • z) ≤ r • ((a+b) • x) :=
      fun i => mul_le_mul_of_nonneg_left (le i) hr.le
    rwa [← mul_smul r (a+b),e,one_smul] at q

variable [PacketRF.Pricing] {M : Meter W} {cash : Cash E M.Q}
  {d d' : State W P E} {a b : ℝ}

theorem State.Valid.cash_zero (h : d.Valid 0) (M : Meter W) : d.cash M = 0 := by
  funext j
  cases j with
  | dummy => rfl
  | price s r v => exact (h.basic s).price_zero v
  | pp t =>
    refine (d.play M).cost_zero (h.play M) ?_ t
    intro l
    rw [State.play_rk]
    obtain ⟨s,X,v,e⟩ := (Lane.valid l.1).occurs.exists
    rw [e,h.rk v,zero_mul,zero_mul]

variable [PacketRF.Transport] [W.Scaled]

theorem State.Valid.normalized (h : d.Valid a) (hc : cash ∈ attainable W P E M) :
    ∃ x ∈ attainable W P E M, d.cash M = a • x := by
  rcases h.nonneg.eq_or_lt with e | p
  · subst a
    exact ⟨cash,hc,by rw [h.cash_zero,zero_smul]⟩
  obtain ⟨Y,rk⟩ := W.N.exists_rk_eq (inv_pos.mpr p).le
  have v := h.right Y
  rw [rk,mul_inv_cancel₀ p.ne'] at v
  refine ⟨_,⟨_,v,rfl⟩,?_⟩
  rw [h.cash_right,rk, ← mul_smul,mul_inv_cancel₀ p.ne',one_smul]

theorem cash_split (ext : Optimization.Extreme (attainable W P E M) cash)
    (h : d.Valid a) (h' : d'.Valid b)
    (le : d.cash M + d'.cash M ≤ (a+b) • cash) :
    d.cash M = a • cash ∧ d'.cash M = b • cash := by
  obtain ⟨_,y,e⟩ := h.normalized ext.mem
  obtain ⟨_,z,f⟩ := h'.normalized ext.mem
  rw [e,f] at le ⊢
  exact ⟨strict_combo ext y z h.nonneg h'.nonneg le,
    strict_combo ext z y h'.nonneg h.nonneg
      (by rw [add_comm, add_comm b]; exact le)⟩

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
