module
public import OAI.NumberTheory.BSD.C11.B.BonusEI
import OAI.NumberTheory.BSD.C11.B.Rinse

/-! # A combined convexity and EI move -/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.QDegree

open HeckeWeil.AR QHerm Paints
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] {β : Set.Ioc (0:ℝ) 1} {L : Type*} [RankLat L]
  {D : QDegree ι L} {e : BSD.Biform ι}
  {I : Type} [Fintype I] {u : I → L} {r : I → ℝ}

variable (D β u) in
lemma energy_bid {X : QHerm ι} (hx : 0 ≤ X) (hr : 0 ≤ r) :
    (D.real β).energy (bid (rinse β X) u r) = ((D.scalar X hx).fee u r).energy := by
  rw [MatrixDegree.energy]
  congr 1
  refine Degree.ext _ _ (fun _ => Iff.rfl) fun a ha => ?_
  rw [MatrixDegree.d_channel_bid _ (rinse_nonneg β hx) u hr ha, d_real,
    ← wash_inner, wash_rinse, real_inner_comm, Degree.d_fee (D.scalar X hx) u hr ha, d_scalar]

/-- Add a test orthogonal to charged cuts to put the tested matrix
on a controlled segment. -/
public lemma BonusEI.safety (h : D.BonusEI β e)
    {X Y A B : QHerm ι} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hseg : X + Y = (1-t) • A + t • B)
    (hu : ∀ i, D.reg (u i)) (hr : 0 ≤ r)
    (orth : ∀ i, ⟪Y, D.d (u i)⟫ = 0) :
    ((D.scalar X hx).fee u r).energy + e X Y ≤
      (1-t) * ((D.scalar A ha).fee u r).energy +
      t * ((D.scalar B hb).fee u r).energy := by
  rw [← energy_bid β D _ _ hr, ← energy_bid β D _ _ hr, ← energy_bid β D _ _ hr]
  have k := h.ei.dec hu (rinse_nonneg β hx) (rinse_nonneg β hy) hr le_rfl
  rw [MatrixDegree.pay_bid, Biform.asEuler_apply] at k
  simp only [d_real, ← wash_inner, wash_rinse, orth, mul_zero, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero] at k
  apply le_trans k
  rw [← bid_add, add_zero, ← map_add, hseg, map_add, map_smul, map_smul]
  have a := h.ei.finite.ok (bid_nonneg u (rinse_nonneg β ha) hr)
  have b := h.ei.finite.ok (bid_nonneg u (rinse_nonneg β hb) hr)
  have c := a.energy_convex b ht ht'
  rw [← bid_smul, ← bid_smul, ← bid_add, ← add_smul _ _ r, sub_add_cancel, one_smul] at c
  exact c

end OAI.NumberTheory.BSD.QDegree
