module

public import OAI.AlgebraicGeometry.Langlands.Berk.Levels

/-! # Radial comparison with right-collar endpoint bounds -/

public section
namespace OAI.AlgebraicGeometry.Langlands.Berk.WPSHOn

open NumberTheory.Langlands

open Set Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K]

private lemma strict (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsAlgClosed K] (h : ℝ) (d : ℝ) :
    ∃ᶠ t in 𝓝[>] h, ∃ x : K, ‖x‖ = Real.exp (d-t) := by
  apply frequently_iff.2
  intro s hs
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨x,hx,hx'⟩ := BLine.exists_norm_between K
    (Real.exp_pos (d-b)).le (Real.exp_lt_exp.2 (sub_lt_sub_left hb d))
  have hp := (Real.exp_pos _).trans hx
  rw [← Real.lt_log_iff_exp_lt hp] at hx
  rw [← Real.log_lt_iff_lt_exp hp] at hx'
  refine ⟨d - Real.log ‖x‖, h ⟨by linarith,by linarith⟩,x,?_⟩
  rw [sub_sub_cancel,Real.exp_log hp]


variable {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

/-- Superharmonic function bounded on right collars at `a`, `b`, measured
in coordinate `d-log|X|`. Then chord inequality at any depth strictly between. -/
theorem radial {u : (A →ₐ[K] K) → ℝ} {X : A} {a b L H d m t : ℝ}
    (hu : WPSHOn {x | x X ∈ Icc (Real.exp (d-m)) (Real.exp (d-a))} (fun z => -u z))
    (hab : a < b) (hm : b < m)
    (hL : ∀ᶠ a' in 𝓝[>] a, ∀ z : A →ₐ[K] K, ‖z X‖ = Real.exp (d-a') → L ≤ u z)
    (hH : ∀ᶠ b' in 𝓝[>] b, ∀ z : A →ₐ[K] K, ‖z X‖ = Real.exp (d-b') → H ≤ u z)
    (ht : t ∈ Ioo 0 1)
    (z : A →ₐ[K] K) (hz : ‖z X‖ = Real.exp (d - ((1-t)*a+t*b))) :
    (1-t)*L+t*H ≤ u z := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let p := (1-t)*a+t*b
  have ap : a < p := by unfold p; nlinarith [ht.1]
  have pb : p < b := by unfold p; nlinarith [ht.2]
  let q := (H-L)/(b-a)
  have eq : q*(b-a) = H-L := div_mul_cancel₀ _ (by linarith)
  let g (x : ℝ) := L + q*(x-a) - ε
  have get (x y M : ℝ) (e : g x < M) (h : x < y)
      (ev : ∀ᶠ a in 𝓝[>] x, ∀ z : A →ₐ[K] K, ‖z X‖ = Real.exp (d-a) → M ≤ u z) :
      ∃ a, x < a ∧ a < y ∧ (∃ c : K, ‖c‖ = Real.exp (d-a)) ∧
        ∀ z : A →ₐ[K] K, ‖z X‖ = Real.exp (d-a) → -u z ≤ -g d + q*Real.log ‖z X‖ := by
    have good : ∀ᶠ a in 𝓝[>] x, g a < M :=
      nhdsWithin_le_nhds ((show Continuous g by unfold g; fun_prop).tendsto x (gt_mem_nhds e))
    obtain ⟨a,vg,⟨ho,hi⟩,ha,ha'⟩ :=
      ((strict K x d).and_eventually ((eventually_mem_set.mpr
        (Ioo_mem_nhdsGT h)).and (good.and ev))).exists
    refine ⟨a,ho,hi,vg,fun z hz => ?_⟩
    rw [hz,Real.log_exp]
    unfold g at ha ⊢
    linarith [ha' z hz]
  obtain ⟨l,al,lp,vl,hl⟩ := get a p L (by simpa [g]) ap hL
  obtain ⟨r,br,rm,vr,hr⟩ := get b m H (by simp only [g, eq]; linarith) hm hH
  have w : WPSHOn {x | x X ∈ Icc (Real.exp (d-r)) (Real.exp (d-l))} (fun z => -u z) :=
    hu.mono fun _ h => Icc_subset_Icc (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_le_exp.mpr (by linarith)) h

  have h := w.annulus (Real.exp_pos _) vr vl
    (fun z hz => hz.elim (hr z) (hl z)) z (by
      rw [hz]
      exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩)
  rw [hz,Real.log_exp] at h
  unfold g at h
  linarith only [h,congrArg (t * ·) eq]

end OAI.AlgebraicGeometry.Langlands.Berk.WPSHOn
