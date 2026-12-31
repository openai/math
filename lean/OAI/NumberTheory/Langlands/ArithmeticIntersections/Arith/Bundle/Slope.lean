module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ScoreProd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Degree.HNScale
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Functoriality and additivity of slopes
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac
open MeasureTheory

variable {R : Arith} [Coherent R] {A B : R.Bundle} {f : Mor A.gen B.gen}

theorem Integral.net_exchange (hf : A.Integral B f) (t : ℝ) (X : A.Cut) (Y : B.Cut) :
    A.degree.net t X + B.degree.net t Y ≤
    B.degree.net t (f.push X ⊔ Y) + A.degree.net t (X ⊓ f.pull Y) := by
  simp only [Degree.net, sub_eq_add_neg, ← EReal.coe_neg]
  rw [add_add_add_comm]
  conv_rhs => rw [add_add_add_comm]
  apply add_le_add (hf.exchange X Y)
  have e : rk (f.push X ⊔ Y) + rk (X ⊓ f.pull Y) = rk X + rk Y :=
    R.rank_exchange f X Y
  rw [← EReal.coe_add, ← EReal.coe_add, ← neg_add, ← neg_add, ← mul_add, ← mul_add, e]

/-- Integral arrows preserve slope filtrations. -/
theorem Integral.hn (hf : A.Integral B f) (t : ℝ) :
    f.push (A.hn.ge t) ≤ B.hn.ge t := by
  have h := (hf.net_exchange t (A.hn.ge t) (B.hn.ge t)).trans
    (add_le_add le_rfl (A.degree.net_le_profit ..))
  rw [Degree.net_hn_ge, Degree.net_hn_ge, add_comm] at h
  exact le_sup_left.trans (Degree.IsOpt.le_hn_ge ((B.degree.net_le_profit ..).antisymm
    ((EReal.addLECancellable_coe _).add_le_add_iff_right.mp h)))

variable (A B)

theorem map_hn (f : Mor A.obj B.obj) (t : ℝ) :
    (A.map B f).push (A.hn.ge t) ≤ B.hn.ge t :=
  (A.integral_map B f).hn t

theorem map_hn_iso (e : IsoA A.obj B.obj) (t : ℝ) :
    (A.map B e.hom).push (A.hn.ge t) = B.hn.ge t := by
  refine (A.map_hn B e.hom t).antisymm ?_
  have := (A.map B e.hom).push_mono (B.map_hn A e.inv t)
  rwa [← Mor.seq_push, map_seq_map, e.inv_hom, map_aid, Mor.aid_push] at this

theorem hn_bip : (A.bip B).hn = A.hn.prod B.hn := by
  refine Score.ext (funext fun t => ?_)
  rw [Score.ge_prod]
  refine le_antisymm ?_ (Sb.prod_le.mpr ⟨Mor.push_le_iff.mp ?_, Mor.push_le_iff.mp ?_⟩)
  · apply le_inf <;> apply Mor.push_le_iff.mp
    · rw [← A.map_fst B]
      exact map_hn ..
    · rw [← A.map_snd B]
      exact map_hn ..
  · rw [← A.map_inl B]
    exact map_hn ..
  · rw [← A.map_inr B]
    exact map_hn ..

theorem slope_iso (e : IsoA A.obj B.obj) : A.slope = B.slope := by
  apply Score.law_unique
  refine ⟨inferInstance, fun t => ?_⟩
  rw [Score.law_real_Ici, ← A.map_hn_iso B e]
  exact (len R.G).sb_push_monic (A.mapIso B e).hom_monic _

theorem slope_bip : (A.bip B).slope = A.slope + B.slope := by
  apply Score.law_unique
  refine ⟨inferInstance, fun t => ?_⟩
  rw [measureReal_add_apply, Score.law_real_Ici, Score.law_real_Ici,
    hn_bip, Score.ge_prod, Sb.rk_prod]

/-- Scaling isomorphism between cuts transports the slope law. -/
theorem slope_scale {S : Arith} [Coherent S] (B : S.Bundle)
    (e : A.Cut ≃o B.Cut)
    {c : ℝ} (hc : 0 < c)
    (hr : ∀ X, rk (e X) = c * rk X)
    (hd : ∀ X, B.d (e X) = c * A.d X) :
    B.slope = c.toNNReal • A.slope :=
  A.degree.scale_hn_law B.degree e hc hr hd

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
