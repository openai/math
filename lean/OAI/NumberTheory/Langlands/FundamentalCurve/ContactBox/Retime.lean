module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Menu

/-! Rescale active price to 1. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open MeasureTheory

theorem Glued.retime {s s' : Set ℝ} {M d : ℝ} {l r j L R J : ℝ → ℝ → ℝ}
    (c : ℝ) (hc : 0 < c)
    (h : Glued s M d l r j)
    (hs : ∀ t ∈ s', t/c ∈ s)
    (hl : ∀ t u, L t u = l (t/c) (u/c))
    (hr : ∀ t u, R t u = r (t/c) (u/c))
    (hj : ∀ t u, J t u = j (t/c) (u/c)) :
    Glued s' (c*M) (d/c) L R J := by
  let f := (Homeomorph.mulLeft₀ c hc.ne')
  have E : MeasurableEmbedding f := f.measurableEmbedding
  have maxe t u x : max (t-u-f x) 0 = c * max (t/c-u/c-x) 0 := by
    rw [mul_max_of_nonneg _ _ hc.le,mul_zero,mul_sub,mul_sub,mul_div_cancel₀ _ hc.ne',
        mul_div_cancel₀ _ hc.ne']
    rfl
  have aux {l L : ℝ → ℝ → ℝ} {μ} (a : HasCalls s M d l μ)
      (hl : ∀ t u, L t u = l (t/c) (u/c)) :
      HasCalls s' (c*M) (d/c) L (μ.map f) := by
    have := a.prob
    refine ⟨(Measure.isProbabilityMeasure_map_iff
        E.measurable.aemeasurable).mpr inferInstance, ?_, ?_⟩
    · refine (ae_map_iff E.measurable.aemeasurable measurableSet_Icc).mpr ?_
      exact a.ae.mono fun _ h => ⟨mul_nonneg hc.le h.1, mul_le_mul_of_nonneg_left h.2 hc.le⟩
    · intro t ht u hu
      rw [hl,a.call _ (hs _ ht) _ (hs _ hu), E.integral_map]
      simp_rw [maxe]
      rw [integral_const_mul, ← mul_assoc,div_mul_cancel₀ _ hc.ne']
  obtain ⟨μ,ν,a,b,k⟩ := h
  refine ⟨_,_,aux a hl,aux b hr,?_⟩
  intro t ht u hu
  rw [hj,k _ (hs _ ht) _ (hs _ hu), E.integral_map]
  have fsub x y : f x - f y = f (x-y) := (mul_sub ..).symm
  simp_rw [E.integral_map,fsub,maxe,integral_const_mul]
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']

namespace Menu

variable {I : Type*} [Fintype I] (m : Menu I)

def normed : Menu I :=
  { m with z := fun j => m.z j / m.z m.i
           prices := fun j => div_pos (m.prices j) (m.prices _) }

omit [Fintype I] in
theorem normed_unit : m.normed.z m.normed.i = 1 := div_self (m.prices _).ne'

private theorem normed_cost (b : m.Bid) :
    m.normed.cost b = m.cost b / m.z m.i := by
  erw [cost,cost,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div ..

variable {L : Type*} [Lattice L] [BoundedOrder L] (axis : I → ℝ → L)

private theorem normed_base (t : ℝ) :
    m.normed.base axis (t / m.z m.i) = m.base axis t := by
  rw [base,base]
  refine Finset.sup_congr rfl fun b _ => ?_
  erw [normed_unit,div_one,normed_cost,← sub_div]
  rfl

private theorem normed_clip M p t :
    m.normed.clip axis (M/m.z m.i) p (t/m.z m.i) = m.clip axis M p t := by
  rw [clip,clip,← sub_div,normed_base,normed_base]

theorem glue_of_normed [Ranked L] {M p q}
    (h : m.normed.Glue axis (M/m.z m.i) p q) :
    m.Glue axis M p q := by
  have hc := m.prices m.i
  have he : m.normed.H = m.H / m.z m.i := div_mul_eq_mul_div ..
  have hm : m.normed.margin = m.margin / m.z m.i := by
    rw [margin,margin,Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div ..
  unfold Glue at *
  conv => arg 2; rw [← mul_div_cancel₀ M hc.ne']
  conv =>
    arg 3
    rw [← show m.normed.H * m.z m.i = m.H by rw [he,div_mul_cancel₀ _ hc.ne'],← div_div]
  apply Glued.retime _ hc h
  · intro t ht
    rw [inside,he,hm, ← add_div]
    exact ⟨div_lt_div_of_pos_right ht.1 hc, div_lt_div_of_pos_right ht.2 hc⟩
  · intro t u
    rw [normed_clip,normed_base]
  · intro t u
    rw [normed_clip,normed_base]
  · intro t u
    rw [normed_clip,normed_clip]

end Menu
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
