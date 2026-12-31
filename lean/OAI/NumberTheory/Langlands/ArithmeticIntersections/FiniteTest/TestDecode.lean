module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest.TestPressure
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Extract a least optimizer from test placements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest

open scoped Ac


open TimeGroup Arith Filter
open scoped NNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  {k : KernelSource R G} {A : R.Bundle} {w : ℝ}

open Topology

private theorem dist_join {L : Type} [Lattice L] [Ranked L] [MetricSpace L] [RankMetric L]
    (B : L) {C Z : L} (h : C ≤ Z) :
    dist (B ⊔ C) Z =
      rk B + (rk Z - rk C) + rk (B ⊓ C) - 2 * rk (B ⊓ Z) := by
  have h' := rk_sup_add_rk_inf (B ⊔ C) Z
  rw [sup_assoc, sup_eq_right.mpr h] at h'
  rw [dist_eq_rdist, rdist_eq, sup_assoc,sup_eq_right.mpr h]
  linarith [rk_sup_add_rk_inf B C, rk_sup_add_rk_inf B Z]

variable [R.Ambient] [T2Space G] [SecondCountableTopology G] [KernelAPI] [FiniteTestAPI]

theorem decode (hk : k.Good s m) (ha : A.Neutral) (hw : 0 < w)
    {J : CutTilt A.Cut} (hJ : J.Uses (s.Core A))
    (hx : s.Core A ((A.degree + J.charges).hn.gt (-w))) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Profile G, 0 < f.mass ∧ f.mass ≤ w ∧
      ∃ p : Placement G A, p.trial.Splits J ∧
        dist (p.cut k s w ⊔ Sb.boxPlus ⊥ (k.ker w f))
          (((A.degree + J.charges).hn.gt (-w)).boxPlus (k.ker w f)) < ε * (k.mult * f.mass) := by
  let D := A.degree + J.charges
  let x := D.hn.gt (-w)
  let η := ε / 20
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨e, he, h⟩ := FiniteTestAPI.estimates hk.sample ha
  obtain ⟨u,hu,h₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (D.marginal_right (-w) hη)
  obtain ⟨U,t,n,_,_,hn,hm,h₂⟩ := Profile.Cell.exists_repeat_layer
    ((he.small hx).eventually (gt_mem_nhds hη))
    (lt_min (sub_pos.mpr hu) hw) (b := 1) zero_le_one
  let f := U.layer t
  have h₀ : 0 < f.mass := by
    by_contra! h
    exact not_le_of_gt zero_lt_one (hn ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)
  have hkf : f.mass ≤ w := (le_min_iff.mp hm).2
  have dm : D.profit (-w + f.mass) ≤ D.profit (-w) - f.mass * (rk x - η) := by
    have := h₁ (show -w + f.mass ∈ Set.Ioc (-w) u from
      ⟨lt_add_of_pos_right _ h₀, by linarith only [show f.mass ≤ _ from (le_min_iff.mp hm).1]⟩)
    simpa only [Set.mem_ofPred_eq, add_sub_cancel_left] using this
  obtain ⟨p,hp,b,c,l⟩ := probe hk ha hw.le (h hk) he hJ hx (D.opt_hn_gt _) f (mul_pos hη h₀)
  have hc := lt_of_lt_of_le c (add_le_add_left dm _)
  refine ⟨f,h₀,hkf,p,hp,?_⟩
  rw [KernelSource.test, hx.act_one, Profile.right_one] at l
  rw [KernelSource.test, hk.sample.action.act_bot ha, Profile.right_one] at hc
  have low : D.profit (-w) - η * f.mass - f.mass * η ≤ _ := le_trans
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h₂.le h₀.le)) l
  have delta : rk (Sb.boxPlus x (k.ker w f)) -
      rk (Sb.boxPlus (⊥ : A.Cut) (k.ker w f)) = rk x * (k.mult * f.mass) := by
    rw [Sb.rk_boxPlus, Sb.rk_boxPlus, hk.rk_ker hw.le,
      max_eq_left (by linarith only [hkf]), Sb.rk_bot]
    have : len _ (k.T w).gen = k.mult * w := hk.source.rank hw.le
    rw [this]
    ring
  have hpos := hk.source.mult_pos
  rw [dist_join _ (Sb.boxPlus_mono bot_le le_rfl), delta]
  have strict : (20 * η - 11 * η) * (k.mult * f.mass) > 0 :=
    mul_pos (by linarith only [hη]) (mul_pos hpos h₀)
  rw [show ε = 20 * η by unfold η; ring]
  linarith only [(div_lt_iff₀ hpos).mp b, (div_lt_iff₀ hpos).mp hc,
    (le_div_iff₀ hpos).mp low, strict]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest
