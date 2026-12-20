module

public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Separate from open negative orthant by probability weights on coordinates. -/
theorem frequencies (s : Set (ι → ℝ)) (cs : Convex ℝ s)
    (no : ∀ x ∈ s, ¬∀ i, x i < 0) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ x ∈ s, 0 ≤ ∑ i, p i * x i := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨Pi.single (Classical.ofNonempty : ι) 1,
      fun i => by rw [Pi.single_apply]; split <;> simp,by simp [Pi.single_apply],by simp⟩
  let t := Set.univ.pi (fun _ : ι => Set.Iio (0:ℝ))
  have ot : IsOpen t := isOpen_set_pi (Set.finite_univ) fun _ _ => isOpen_Iio
  have ct : Convex ℝ t := convex_pi (fun _ _ => convex_Iio _)
  obtain ⟨f,u,lo,hi⟩ := geometric_hahn_banach_open ct ot cs
    (Set.disjoint_left.mpr (fun y h hy => no y hy (fun i => h i (Set.mem_univ i))))
  -- All nonpositive vectors are in the closure.

  have up (y : ι → ℝ) (hy : y ≤ 0) : f y ≤ u := by
    have hy' : y ∈ closure t := by
      simp only [t,closure_pi_set,closure_Iio]
      exact fun i _ => hy i
    exact closure_minimal (t := {y | f y ≤ u}) (fun z hz => (lo z hz).le)
      (isClosed_le f.continuous continuous_const) hy'
  have nn : 0 ≤ u := by simpa using up 0 le_rfl
  let e (i : ι) : ι → ℝ := Pi.single i 1
  let g i := f (e i)
  have ng i : 0 ≤ g i := by
    by_contra! h
    let a := (u+1)/g i
    have ha : a < 0 := div_neg_of_pos_of_neg (by linarith) h
    have k := up (a • e i) (fun j => mul_nonpos_of_nonpos_of_nonneg ha.le
      (show 0 ≤ e i j by simp only [e,Pi.single_apply]; split <;> simp))
    rw [map_smul,smul_eq_mul] at k
    change (u+1)/g i * g i ≤ u at k
    rw [div_mul_cancel₀ _ h.ne] at k
    linarith
  have rep (y) : f y = ∑ i, g i * y i := by
    conv => lhs; rw [← Finset.univ_sum_single y,map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have r : Pi.single i (y i) = y i • e i := by
      ext
      simp [Pi.single_apply,e]
    rw [r,map_smul,smul_eq_mul,mul_comm]
  have pos : 0 < ∑ i, g i := by
    by_contra! h
    have ge i : g i = 0 := le_antisymm
      ((Finset.single_le_sum (f := g) (fun i _ => ng i) (Finset.mem_univ i)).trans h)
      (ng i)
    have k := (lo (fun _ => -1) (fun _ _ => show (-1:ℝ) < 0 by norm_num)).trans_le (hi x hx)
    rw [rep,rep] at k
    simp [ge] at k
  refine ⟨fun i => (∑ j, g j)⁻¹ * g i,fun i => mul_nonneg (by positivity) (ng i),?_,?_⟩
  · rw [← Finset.mul_sum,inv_mul_cancel₀ pos.ne']
  · intro y hy
    simp only [mul_assoc,← Finset.mul_sum,← rep]
    exact mul_nonneg (by positivity) (nn.trans (hi y hy))

end OAI.NumberTheory.EllipticRank.Inv.Palette
