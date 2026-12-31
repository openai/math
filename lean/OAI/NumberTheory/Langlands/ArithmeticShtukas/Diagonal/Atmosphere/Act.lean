module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Calibrate

/-!
# Dilate a scalar calibration to a square of any size
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}

namespace Desk

def act (P : Desk t) (X : K) (s : P.arr (tUnit K) (tUnit K)) : P.arr X X :=
  (P.ob.iso (tRUnit X)).symm.hom ≫ₐ P.A.wl X s ≫ₐ (P.ob.iso (tRUnit X)).hom

theorem act_of_commute (f : P.arr X Y) (s : P.arr (tUnit K) (tUnit K))
    (h : P.A.Commute f s) : f ≫ₐ P.act Y s = P.act X s ≫ₐ f := by
  have h₁ : (P.ob.iso (tRUnit X)).hom ≫ₐ f =
      P.A.wr f (tUnit K) ≫ₐ (P.ob.iso (tRUnit Y)).hom :=
    (P.A.wr_unit f).symm
  have h₂ : f ≫ₐ (P.ob.iso (tRUnit Y)).inv =
      (P.ob.iso (tRUnit X)).inv ≫ₐ P.A.wr f (tUnit K) := by
    rw [← IsoA.hom_seq_eq_iff, ← Mor.seq_assoc, h₁, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  unfold Active.Commute at h
  rw [act, act, IsoA.symm_hom, IsoA.symm_hom, ← Mor.seq_assoc, h₂]
  simp only [Mor.seq_assoc, h₁]
  rw [← Mor.seq_assoc (P.A.wr ..), h, Mor.seq_assoc]

end Desk

theorem tune (G : Stock K S) (X : K) {ε : ℝ} (h : 0 < ε) :
    ∃ δ > 0, δ * G.rank X ≤ ε := by
  rcases (G.rank_nonneg X).eq_or_lt with e|e
  · exact ⟨ε, h, by rw [← e, mul_zero]; exact h.le⟩
  · exact ⟨_, div_pos h e, (div_mul_cancel₀ _ e.ne').le⟩

namespace Performance

variable [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F} {π : Performance P w}
  {s : P.arr (tUnit K) (tUnit K)} {a h b δ ε : ℝ}

theorem cost_act (π : Performance P w) (X : K) (s : P.arr (tUnit K) (tUnit K)) (d) :
    π.cost (P.act X s) d = π.cost s d * G.rank X := by
  rw [Desk.act, cost_iso_seq, cost_seq_iso, cost_wl]

theorem Calibrated.delay (hs : π.Calibrated s a b δ) (X : K) :
    B.W.Delay (π.play (P.act X s)) a := by
  rw [← cost_zero, cost_act, hs.1, zero_mul]

theorem Calibrated.large (hs : π.Calibrated s a (a+h) δ) (he : δ * G.rank X ≤ ε) :
    h * G.rank X - ε ≤ π.cost (P.act X s) (a+h) := by
  rw [cost_act]
  have e := hs.2
  rw [add_sub_cancel_left] at e
  refine (sub_le_sub_left he _).trans ?_
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right e (G.rank_nonneg X)

end Performance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
