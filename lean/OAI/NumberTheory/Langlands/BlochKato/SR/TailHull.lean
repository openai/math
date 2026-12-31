module

public import OAI.Analysis.Langlands.Age.Score.Atom
public import OAI.NumberTheory.Langlands.BlochKato.SR.Swatch

/-! # Averaging along high slides -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Filter Set
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

def Spectrum.slideMap (R : Spectrum ι) (t : ℝ) : Age R.G →ₗ[ℝ] Age R.G where
  toFun f := f.slide t
  map_add' f g := by ext; simp [slide_apply, mul_add]
  map_smul' a f := by ext; simp [slide_apply, mul_left_comm]

private lemma slide_extension (R : Spectrum ι) (t : ℝ) :
    ∃ S : R.M.Space →ₗᵢ[ℝ] R.M.Space, ∀ f, S (R.M.vec f) = R.M.vec (f.slide t) := by
  let V := R.M.vec.comp (R.slideMap t)
  have hv (f) : ‖V f‖ ≤ 1 * ‖R.M.vec f‖ := by
    rw [one_mul]; exact (slide_norm f t).le
  let D := V.extendOfNorm R.M.vec
  have e (f) : D (R.M.vec f) = R.M.vec (f.slide t) :=
    LinearMap.extendOfNorm_eq R.valid.dense ⟨_,hv⟩ f
  have hn (x) : ‖D x‖ = ‖x‖ := by
    refine R.valid.dense.induction_on x (isClosed_eq D.continuous.norm continuous_norm) fun f => ?_
    rw [e, slide_norm]
  exact ⟨⟨D.toLinearMap, hn⟩, e⟩

lemma fixedProjection_tail {K : Set R.M.Space} (cv : Convex ℝ K) (cl : IsClosed K)
    {f : Age R.G} (hf : ∀ᶠ t in atTop, R.M.vec (f.slide t) ∈ K) :
    R.M.fixed.starProjection (R.M.vec f) ∈ K := by
  obtain ⟨T,h⟩ := eventually_atTop.mp hf
  let X := (fun t => R.M.vec (f.slide t)) '' Ici T
  let C := closedConvexHull ℝ X
  have sub : X ⊆ C := subset_closedConvexHull ..
  have cc : Convex ℝ C := convex_closedConvexHull ..
  have clc : IsClosed C := isClosed_closedConvexHull
  have ne : C.Nonempty := ((nonempty_Ici.image _).mono sub)
  obtain ⟨x,hx,hmin⟩ := exists_norm_eq_iInf_of_complete_convex ne clc.isComplete cc 0
  have pos (g : Age R.G) (s : ℝ) (hs : 0 ≤ s) :
      ⟪x, R.M.vec (g.slide s)⟫ = ⟪x, R.M.vec g⟫ := by
    obtain ⟨S, hS⟩ := slide_extension R s
    have mem : S x ∈ C := by
      have h0 : X ⊆ S ⁻¹' C := by
        rintro _ ⟨r, hr, rfl⟩
        simp only [mem_preimage, hS, slide_add]
        apply sub
        exact ⟨_, le_add_of_le_of_nonneg hr hs, rfl⟩
      exact closedConvexHull_min h0 (cc.linear_preimage S.toLinearMap)
        (clc.preimage S.continuous) hx
    have p := (norm_eq_iInf_iff_real_inner_le_zero cc hx).mp hmin _ mem
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at p
    have e : x = S x := by
      have w := norm_sub_sq_real x (S x)
      rw [S.norm_map] at w
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      nlinarith
    rw [← hS]
    exact (congrArg (fun y => ⟪y, S (R.M.vec g)⟫) e).trans (S.inner_map_map ..)
  have fixed : x ∈ R.M.fixed := by
    intro g s
    obtain hs | hs := le_total 0 s
    · exact pos _ _ hs
    simpa [slide_add, slide_zero] using (pos (g.slide s) (-s) (by linarith)).symm
  have orth (y) (hy : y ∈ R.M.fixed) : ⟪R.M.vec f - x, y⟫ = 0 := by
    let H := {z | ⟪y,z⟫ = ⟪y,R.M.vec f⟫}
    have c : Convex ℝ H := by
      intro z hz w hw a b _ _ e
      simp only [H,mem_ofPred] at *
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hz, hw, ← add_mul, e,
        one_mul]
    have eq : x ∈ H := by
      refine closedConvexHull_min ?_ c (isClosed_eq (by fun_prop) continuous_const) hx
      rintro _ ⟨t, -, rfl⟩
      exact hy _ _
    rw [real_inner_comm, inner_sub_right]
    exact sub_eq_zero.mpr (Eq.symm eq)
  rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero fixed orth]
  refine closedConvexHull_min ?_ cv cl hx
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

end OAI.NumberTheory.Langlands.BlochKato.SR
