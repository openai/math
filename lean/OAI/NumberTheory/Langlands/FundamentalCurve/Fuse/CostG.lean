module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.CanvasG
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Epis
import OAI.NumberTheory.Langlands.Sb.GradeCyl
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Generic premium
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p q : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

section
variable (C S : R.Bundle)

local notation:max "row" => AF.sub (tLeft C.gen)
local notation:max "col" => AF.sub (tRight S.gen)

private lemma margin {X Y : S.Cut} (le : X ≤ Y) (H : C.Cut) :
    gap (row Y) (row X ⊔ col H) = (C.rank - rk H) * (rk Y - rk X) := by
  rw [mul_comm (C.rank - rk H), ← show gap (⊤ : C.Cut) H = C.rank - rk H by
    rw [gap, top_inf_eq, Sb.rk_top]; rfl]
  rw [← Sb.gap_grCol _ _ le]
  have e : (⊤ : C.Cut).grCol X Y = row Y := by
    rw [Sb.grCol, AF.sub_top, grCut, top_inf_eq,
      sup_eq_left.mpr ((tLeft C.gen).sub_mono le)]
  rw [e, H.grCol_eq le, gap, gap, Sb.boxPlus, sup_comm, inf_comm (col H ⊔ row X),
    ← inf_assoc, inf_idem]

private lemma chargeG {m r : ℝ} (H V : C.Cut)
    (hm : C.rank - rk H = m) (hr : r ≤ gap V H) :
    (scaleG C S).Charge (fun X => row X ⊓ col V) m (m-r) (col H) where
  full X Y le := by
    change m * (rk Y - rk X) ≤ gap (row Y) (row X ⊔ col H)
    rw [margin C S le,hm]
  after X Y le := by
    change gap (row Y) _ ≤ _ * (rk Y - rk X)
    have cap : C.rank - rk (H ⊔ V) ≤ m-r := by
      rw [gap_eq,sup_comm] at hr
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr (rk_mono le)))
    rw [← margin C S le]
    have h : (H ⊔ V).grCol X Y ≤ row X ⊔ col H ⊔ (row Y ⊓ col V) := by
      rw [Sb.grCol_sup, Sb.grCol, Sb.grCol, grCut, grCut, inf_comm (col V)]
      exact sup_le
        ((sup_le (inf_le_left.trans le_sup_right) le_sup_left).trans le_sup_left)
        (sup_le le_sup_right (le_sup_left.trans le_sup_left))
    rw [(H ⊔ V).grCol_eq le, Sb.boxPlus, sup_comm, inf_comm] at h
    exact sub_le_sub le_rfl (rk_mono (le_inf inf_le_left h))

end

lemma Pad.premiumG [Ambient R] (ha : Pad A) (hb : Pad B) (X u) (hv : D.mass < v)
    {r V} (h : ∀ z, X.band.lo ≤ z → z ≤ X.band.hi → r ≤ rk ((B.evG (D.shift z) v).push V)) :
    Premium (Ranked.subrank _) (Ranked.subrank _) (m B D) r
      (F A B D X u v) (rear A B D X u v V) := by
  refine (ha.canvasG hb D X u (D.mass_pos.trans hv).le).premium _
    (qG A B D X u v).push (Mor.push_sup _) ?_ ((tRight (A.S X u).gen).sub V) _ _ ?_
  · intro U
    rw [← (ha.proj hb X u hv).ker]
    exact rk_push _ _
  · intro z hz
    obtain ⟨lo,hi⟩ := model_support hz
    refine chargeG _ _ _ _ ?_ ((h _ lo hi).trans_eq (rk_push _ _))
    have hw : (D.shift z.1.toAdd).mass < v := by rwa [mass_shift]
    rw [← (hb.ev_projection hw).rank, hb.valid.rankS, mass_shift]

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
