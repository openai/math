module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Last drop on a lifted path

Some one-dimensional arguments useful for testing crossings of
exposure scores along pencil segments. In particular, we may not
get a literal last or first time of equality, but we can relax
a little in height.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

variable [Zoom] [IntegrationTheory]
variable {f : K → K} {a b l r : K}

private theorem compact (hab : a ≤ b) : CompactZ (Set.Icc a b) := by
  rw [← Set.uIcc_of_le hab, ← boxZ_set_k]
  exact (boxZ a b).compact_set

variable [GenericTheory]

/-- If we cross downward through `[l,r]`, find a crossing level in
there synthesized at a point of strict final descent. -/
theorem lastLeap (hab : a ≤ b) (hf : LiftsOn f (Set.Icc a b)) (hlr : l < r)
    (fa : r ≤ f a) (fb : f b ≤ l) :
    ∃ t ∈ Set.Ico a b, f t ∈ Set.Ioc l r ∧ ∀ u ∈ Set.Ioc t b, f u < f t := by
  have ab : a < b := hab.lt_of_ne fun h => hlr.not_ge <| fa.trans (h.symm ▸ fb)
  obtain ⟨e, he, he'⟩ := exists_between
    (div_pos (sub_pos.mpr hlr) (sub_pos.mpr ab))
  -- Truncate at `r` and perturb a little towards later times.
  let g u := min (f u) r - e * (b - u)
  have hg : LiftsOn g (Set.Icc a b) :=
    (hf.min (.const _)).sub (.mul (.const _) (.sub (.const _) .id))
  obtain ⟨t, ht, hm⟩ := (compact hab).exists_isMaxOn (Set.nonempty_Icc.mpr hab) hg
  have low : l < f t := calc
    l < g a := by
      change l < min (f a) r - _
      rw [min_eq_right fa, lt_sub_comm]
      exact (lt_div_iff₀ (sub_pos.mpr ab)).mp he'
    _ ≤ g t := hm ⟨le_rfl,hab⟩
    _ ≤ min (f t) r := sub_le_self _ (mul_nonneg he.le (sub_nonneg.mpr ht.2))
    _ ≤ f t := min_le_left ..

  have strict (u) (hu : u ∈ Set.Ioc t b) : f u < min (f t) r := by
    by_contra! h
    have h' : g t < g u := calc
      _ ≤ min (f u) r - e * (b - t) := sub_le_sub (le_min h (min_le_right ..)) le_rfl
      _ < _ := sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_left hu.1 _) he) _
    exact h'.not_ge <| hm ⟨ht.1.trans hu.1.le, hu.2⟩
  have ht' : t < b :=
    ht.2.lt_of_ne (ne_of_apply_ne f (fb.trans_lt low).ne')
  refine ⟨t, ⟨ht.1,ht'⟩, ⟨low,?_⟩, fun u hu => (strict u hu).trans_le (min_le_left ..)⟩
  -- Can't be strictly above truncation: would meet it again.
  by_contra! hi
  have hr : r ∈ Set.uIcc (f t) (f b) :=
    Set.mem_uIcc.mpr (Or.inr ⟨fb.trans hlr.le,hi.le⟩)
  have sub : Set.uIcc t b ⊆ Set.Icc a b := by
    rw [Set.uIcc_of_le ht.2]
    exact Set.Icc_subset_Icc ht.1 le_rfl
  obtain ⟨u,hu,heq⟩ := intermediate_valueZ (hf.mono sub) hr
  rw [Set.uIcc_of_le ht.2] at hu
  have htu : t < u :=
    hu.1.lt_of_ne (ne_of_apply_ne f (heq.trans_lt hi).ne')
  exact ((strict u ⟨htu,hu.2⟩).trans_le (min_le_right ..)).ne heq

/-- Lower derivative bound while above a danger level. If even the
line bound avoids the danger level, then we obtain the bound. -/
theorem barrierLower {c : K} (hab : a ≤ b) (hf : LiftsOn f (Set.Icc a b))
    (ha : l < f a) (hb : l < f a + c * (b-a))
    (h : ∀ t ∈ Set.Ioo a b, l ≤ f t → ∃ z, c ≤ z ∧ HasDifZ f t 1 z) :
    f a + c * (b-a) ≤ f b := by
  have bound (t) (ht : t ∈ Set.Icc a b) (ok : ∀ u ∈ Set.Ioo a t, l ≤ f u) :
      f a + c * (t-a) ≤ f t := by
    rcases ht.1.eq_or_lt with rfl | hat
    · simp
    have h' u (hu : u ∈ Set.Ioo a t) :
        c ≤ difZ f u 1 ∧ HasDifZ f u 1 (difZ f u 1) := by
      obtain ⟨z,hz,d⟩ := h u ⟨hu.1,hu.2.trans_le ht.2⟩ (ok u hu)
      rw [d.difZ]
      exact ⟨hz,d⟩
    obtain ⟨u,hu,e⟩ := mean_valueZ hat
      (hf.mono (Set.Icc_subset_Icc le_rfl ht.2)) (fun u hu => (h' u hu).2)
    rw [← le_sub_iff_add_le', e]
    exact mul_le_mul_of_nonneg_right (h' u hu).1 (sub_nonneg.mpr ht.1)
  apply bound b ⟨hab,le_rfl⟩

  intro u hu
  by_contra! bad
  -- The weak and strict sublevel sets sandwich a set with
  -- a first point. We can pay for the test up to that point.
  obtain ⟨S,hS,mem,sub⟩ := (compact hab).sandwich hf l
  obtain ⟨t,ht,hmin⟩ := hS.exists_isMinOn ⟨u, mem ⟨⟨hu.1.le,hu.2.le⟩,bad⟩⟩ .id
  obtain ⟨ht,hlt⟩ := sub ht
  have line : l < f a + c * (t-a) := by
    rcases le_total 0 c with hc|hc
    · exact ha.trans_le (le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.mpr ht.1)))
    · apply hb.trans_le
      exact add_le_add le_rfl (mul_le_mul_of_nonpos_left (sub_le_sub ht.2 le_rfl) hc)
  refine line.not_ge ((bound t ht ?_).trans hlt)
  intro v hv
  by_contra! hbad
  exact hv.2.not_ge (hmin (mem ⟨⟨hv.1.le,hv.2.le.trans ht.2⟩,hbad⟩))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc
