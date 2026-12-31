module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Optimization, including simultaneous flag tilts

`transfer:optimization` as consequence of `OptimizerLaws`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped NNReal

namespace Sample

variable {R : Arith} {P : PrimePlaces R} {G : Type} (s : Sample P G)

/-- Input for a flag tilt (`amb:tiltdef`), levels indexed by threshold,
scores in `[lo, hi]`. Only finite range and monotonicity needed below. -/
structure CoreTilt [Group G] [TopologicalSpace G] (A : R.Bundle) where
  level : ℝ → A.Cut
  lo : ℝ
  hi : ℝ
  core (t) : s.Core A (level t)
  finite : (Set.range level).Finite
  antitone : Antitone level

variable [Group G] [TopologicalSpace G]

def CoreTilt.pair {s : Sample P G} {A : R.Bundle} (F : s.CoreTilt A)
    (z : TimeGroup G) (X : A.Cut) : ℝ :=
  F.lo * rk X + ∫ t in Set.Ioc F.lo F.hi, rk (X ⊓ s.act A z (F.level t))

/-- The objective with the data translated by `z` and with ordinary degree divided by
`scale z`. For the untranslated objective take `z=1` (action on core cuts is identity). -/
def objective (A : R.Bundle) (v : ℝ) (J : CutTilt A.Cut) (F : List (s.CoreTilt A))
    (z : TimeGroup G) (X : A.Cut) : EReal :=
  (↑((scale z)⁻¹) : EReal) * A.d X +
    ↑(v * rk X - (J.refMap (s.act A z)).charge X + (F.map (·.pair z X)).sum)

/-- Value at the bottom of the interval, maximum, least and greatest maximizing cuts. -/
structure Maxima (A : R.Bundle) (f : A.Cut → EReal) (a b : A.Cut)
    (base best : ℝ) (least greatest : A.Cut) : Prop where
  lower : f a = base
  upper (X) : X ∈ Set.Icc a b → f X ≤ best
  isLeast : IsLeast {X ∈ Set.Icc a b | f X = best} least
  isGreatest : IsGreatest {X ∈ Set.Icc a b | f X = best} greatest

/-- The two values invariant; both extremal cuts are core and translate.
Thus this also handles the problem with the value at the lower endpoint
subtracted. -/
def Optimization : Prop :=
  ∀ {A : R.Bundle} {a b : A.Cut} {J : CutTilt A.Cut},
    s.Code A a → s.Core A b → a ≤ b → J.Uses (s.Core A) →
    ∀ (F : List (s.CoreTilt A)) (v : ℝ),
      ∃ base best least greatest, ∀ z,
        s.Core A (s.act A z least) ∧ s.Core A (s.act A z greatest) ∧
        s.Core A least ∧ s.Core A greatest ∧
        Maxima A (s.objective A v J F z) (s.act A z a) (s.act A z b)
          base best (s.act A z least) (s.act A z greatest)

variable {s} {A : R.Bundle}

/-- Integrability in pair formula. -/
theorem CoreTilt.integrable (F : s.CoreTilt A) (hs : s.Action) (z : TimeGroup G) (X : A.Cut) :
    IntegrableOn (fun t => rk (X ⊓ s.act A z (F.level t))) (Set.Ioc F.lo F.hi) := by
  refine (AntitoneOn.integrableOn_isCompact isCompact_Icc ?_).mono_set Set.Ioc_subset_Icc_self
  exact fun _ _ _ _ h => rk_mono (inf_le_inf_left _
    ((hs.act_le_act (F.core _) (F.core _) z).mpr (F.antitone h)))

private theorem CoreTilt.written (F : s.CoreTilt A) :
    ∃ (c : ℝ) (J : CutTilt A.Cut), J.Uses (s.Core A) ∧
      ∀ z X, F.pair z X = c * rk X - (J.refMap (s.act A z)).charge X := by
  classical
  let S := F.finite.toFinset
  let T (Y) := F.level ⁻¹' {Y}
  have hT (Y) : MeasurableSet (T Y) := by
    refine Set.OrdConnected.measurableSet (Set.ordConnected_iff.mpr ?_)
    rintro a (ha : F.level a = Y) b (hb : F.level b = Y) _ t ⟨h, h'⟩
    exact le_antisymm ((F.antitone h).trans_eq ha) (hb.symm.trans_le (F.antitone h'))
  let μ := volume.restrict (Set.Ioc F.lo F.hi)
  let J : CutTilt A.Cut :=
    S.toList.map fun Y => (⟨μ.real (T Y), measureReal_nonneg⟩, Y)
  refine ⟨F.lo + J.weightSum, J, ?_, fun z X => ?_⟩
  · intro p hp
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hp
    simp only [S, Finset.mem_toList, Set.Finite.mem_toFinset] at hY
    obtain ⟨t, rfl⟩ := hY
    exact F.core t
  let g (Y) := rk (X ⊓ s.act A z Y)
  rw [CutTilt.charge_eq, CutTilt.weightSum_refMap, add_mul, sub_sub_eq_add_sub]
  rw [add_right_comm, add_sub_cancel_right]
  unfold pair
  congr 1
  have e (t) : g (F.level t) = ∑ Y ∈ S, (T Y).indicator (fun _ => g Y) t := by
    rw [Finset.sum_eq_single_of_mem (F.level t) (F.finite.mem_toFinset.mpr ⟨t, rfl⟩)]
    · rw [Set.indicator_of_mem (show t ∈ T (F.level t) from rfl)]
    · exact fun _ _ h => Set.indicator_of_notMem (Ne.symm h) _
  change ∫ t, g (F.level t) ∂μ = _
  simp_rw [e]
  rw [integral_finsetSum]
  · simp only [integral_indicator (hT _), setIntegral_const, smul_eq_mul, CutTilt.bonus,
      CutTilt.refMap, J, List.map_map, Finset.sum_map_toList]
    rfl
  · exact fun Y _ => (integrable_const _).indicator (hT Y)

private theorem written (F : List (s.CoreTilt A)) :
    ∃ (c : ℝ) (J : CutTilt A.Cut), J.Uses (s.Core A) ∧
      ∀ z X, (F.map (·.pair z X)).sum = c * rk X - (J.refMap (s.act A z)).charge X := by
  induction F with
  | nil => exact ⟨0, [], by simp⟩
  | cons f F ih =>
    obtain ⟨c, J, h, e⟩ := f.written
    obtain ⟨d, K, h', e'⟩ := ih
    refine ⟨c + d, J ++ K, (J.uses_append _ _).mpr ⟨h, h'⟩, fun z X => ?_⟩
    rw [List.map_cons, List.sum_cons, e, e', CutTilt.refMap_append, CutTilt.charge_append,
      add_mul, add_sub_add_comm]

variable [Arith.Coherent R]

private theorem specialize {f : A.Cut → EReal} {D : Degree A.Cut} {v : ℝ}
    {a b : A.Cut} (hab : a ≤ b) {base best q : ℝ} (hq : 0 < q)
    (h₁ : ↑q * (base : EReal) = D.reward v a)
    (h₂ : ↑q * (best : EReal) = D.optVal a b v)
    (h : ∀ X, ↑q * f X = D.reward v X) :
    Maxima A f a b base best (D.botOpt a b v) (D.topOpt a b v) := by
  have mono {a b : EReal} (h : ↑q * a ≤ ↑q * b) : a ≤ b := by
    have hh := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hq.le))
    rwa [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hq.ne', EReal.coe_one,
      one_mul, one_mul] at hh
  have inj {a b : EReal} (h : ↑q * a = ↑q * b) : a = b :=
    le_antisymm (mono h.le) (mono h.ge)
  have e : {X ∈ Set.Icc a b | f X = best} = D.opts a b v := by
    ext X
    simp only [Degree.opts, Set.mem_ofPred_eq, ← h, ← h₂]
    exact and_congr Iff.rfl ⟨fun h => by rw [h], inj⟩
  refine ⟨inj ((h a).trans h₁.symm), ?_, ?_, ?_⟩
  · exact fun X hX => mono (by rw [h, h₂]; exact D.reward_le_optVal hX _)
  · rw [e]; exact ⟨D.botOpt_mem hab v, fun _ => D.botOpt_le⟩
  · rw [e]; exact ⟨D.topOpt_mem hab v, fun _ => D.le_topOpt⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem OptimizerLaws.optimization [IsTopologicalGroup G] (hs : s.OptimizerLaws) :
    s.Optimization := by
  intro A a b J ha hb hab hJ F v
  obtain ⟨c, K, hK, hc⟩ := written F
  have h : s.Problem A a b (J ++ K) :=
    ⟨ha.core, hb, hab, Arith.Bundle.d_ne_bot.mpr ha.rational,
      (J.uses_append _ _).mpr ⟨hJ, hK⟩⟩
  let D := A.degree + CutTilt.charges (J ++ K)
  have hd : D a ≠ ⊥ := by
    unfold D
    rw [Degree.add_apply, CutTilt.charges_apply]
    exact EReal.add_ne_bot_iff.mpr ⟨h.finite, EReal.coe_ne_bot _⟩
  have hr : D.reward (v + c) a ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hd, EReal.coe_ne_bot _⟩
  obtain ⟨hl, hu⟩ := (hs.extreme h (v + c)).symm
  refine ⟨(D.reward (v + c) a).toReal, (D.optVal a b (v + c)).toReal, _, _, fun z =>
    ⟨hl.act_core z, hu.act_core z, hl, hu, ?_⟩⟩
  rw [← hs.botOpt_act h, ← hs.topOpt_act h]
  apply specialize (hs.act_problem h z).le (scale_pos z)
  · rw [EReal.coe_toReal (D.reward_ne_top _ _) hr, hs.reward_act ha.core h.uses]
  · rw [EReal.coe_toReal (D.optVal_ne_top _ _ _)
      (D.optVal_ne_bot ⟨le_rfl, hab⟩ hd _), hs.optVal_act h]
  intro X
  rw [objective, hc, Degree.add_charges_reward, Degree.reward, Arith.Bundle.degree_apply,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (scale_pos z).le)
      (EReal.coe_ne_top _),
    ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ (scale_pos z).ne',
    EReal.coe_one, one_mul, ← EReal.coe_mul, add_assoc, ← EReal.coe_add,
    actTilt, CutTilt.charge_rescale, CutTilt.refMap_append, CutTilt.charge_append]
  change _ = A.d X + ↑(scale z * (v + c) * rk X + -(scale z *
    ((J.refMap _).charge X + (K.refMap _).charge X)))
  congr 2
  ring

end Sample
end OAI.NumberTheory.Langlands.ArithmeticIntersections
