module

import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
public import OAI.NumberTheory.BSD.C02.Rot.Prices
public import OAI.NumberTheory.BSD.C02.Rot.BoundNA
public import OAI.NumberTheory.BSD.C02.Rot.Core.Rate

/-! Consequences of the invariant-price product formula. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot

open RankCircuits Transcendence.Tensor HeckeWeil.T
open scoped Classical

variable {X : Type} [Finite X]

lemma General.bounded {E K : Type} [Field K] {d : E → E → ℝ} {C : Tariff K}
    {I : Type*} {p : I → Book E K} (h : ∀ i, General d C (p i))
    (o : E) (L : Layout E X) (T) :
    Mean.Bounded (fun i => (p i).real L T) := by
  by_cases ht : T = 0
  · exact ⟨0, fun i => by simp [ht, (h i).real_zero]⟩
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (mt funext ht)
  obtain ⟨l,hl⟩ := WithBot.ne_bot_iff_exists.mp (mt C.scalar_eq_bot.mp hx)
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (mt C.mass_eq_bot.mp ht)
  refine (Mean.Bounded.const l).sandwich (.const (u + freightD d L.view (fun _ => o) id))
    (fun i => ?_) (fun i => ?_)
  · rw [← WithBot.coe_le_coe, (h i).coe_real _ ht, hl]
    exact (h i).entry L T x
  · rw [← WithBot.coe_le_coe, (h i).coe_real _ ht, WithBot.coe_add, hu]
    exact (h i).upper _ L T

variable {t : ℕ+}

namespace Warm

lemma general (p : Warm t) : General rho (tariff t) p.toBook :=
  p.perfect.toGeneral

lemma bounded (t) (L : Layout Site X) (T) :
    Mean.Bounded (fun p : Warm t => p.real L T) :=
  General.bounded general 0 L T

lemma bounded_rate (t) {s : Finset Site} (hs : s.Nonempty) :
    Mean.Bounded (fun p : Warm t => p.rate s) :=
  (Mean.Bounded.const 0).sandwich (.const _)
    (fun p => p.general.rate_nonneg hs) (fun p => p.general.rate_le 0 hs)

def defect (p : Warm t) (x y : Site) :=
  rho x y + (tariff t).c - p.rate {x, y}

lemma defect_nonneg (p : Warm t) (x y) : 0 ≤ p.defect x y :=
  sub_nonneg.mpr (p.general.rate_pair_le ..)

lemma defect_loc (p : Warm t) (x y) : p.defect (loc x) (loc y) = 0 := by
  simp [defect, p.pair]

lemma bounded_defect (t) (x y : Site) :
    Mean.Bounded (fun p : Warm t => p.defect x y) :=
  (Mean.Bounded.const _).sub (bounded_rate t (by simp))

end Warm

namespace PF
variable {F : NF} (P : PF F)

lemma bounded_hot (t : ℕ+) (v : F.Pl) (L : Layout Site X) (T) :
    Mean.Bounded (fun i => (P.hot t v i).price.real L T) :=
  (NA.bounded _ L T).comp (P.hot t v)

lemma bounded_warm (t : ℕ+) (σ : Arch F) (L : Layout Site X) (T) :
    Mean.Bounded (fun i => (P.warm t σ i).real L T) :=
  (Warm.bounded _ L T).comp (P.warm t σ)

lemma avg_defect_le (t : ℕ+) (σ : Arch F) (x y : Site) :
    (P.arch t σ).avg (fun i => (P.warm t σ i).defect x y) ≤
      Fintype.card (Arch F) * (tariff t).c := by
  apply le_trans (Finset.single_le_sum
    (f := fun σ => (P.arch t σ).avg (fun i => (P.warm t σ i).defect x y))
    (fun σ _ => (P.arch t σ).ge_const
      ((Warm.bounded_defect t x y).comp _) (fun _ => Warm.defect_nonneg ..))
    (Finset.mem_univ σ))
  have hp := P.pf (Layout.wire x y Bool) (wire Bool F) (by
    intro z; unfold wire; split
    · exact isIntegral_one
    · exact isIntegral_zero) t ∅
  have ew (σ : Arch F) (p : Warm t) :
      p.real (Layout.wire x y Bool) (σ ∘ wire Bool F) =
        p.rate {x, y} * Real.log (Nat.card Bool) := by
    have e : σ ∘ wire Bool F = wire Bool ℂ := by
      funext z; simp [wire, apply_ite]
    rw [e, Book.real, p.general.val_wire, WithBot.unbotD_coe]
  simp only [Finset.sum_empty, ew, ExtendedRiemannHypothesis.FlexPrice.real, ExtendedRiemannHypothesis.Price.val_wire, NA.pair,
    WithBot.unbotD_coe, Mean.mul_const, ← sub_mul, ← Finset.sum_mul] at hp
  replace hp := nonneg_of_mul_nonneg_left hp (Real.log_pos (by norm_num))
  simp only [Warm.defect, Mean.sub, Mean.const, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hp ⊢
  linarith

end PF
end OAI.NumberTheory.BSD.C02.Rot
