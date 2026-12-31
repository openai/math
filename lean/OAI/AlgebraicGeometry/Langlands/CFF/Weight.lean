module

public import OAI.AlgebraicGeometry.Langlands.CFF.View
public import OAI.AlgebraicGeometry.Langlands.CFF.Pic

/-! # Weights via orders -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

open NumberTheory.Langlands.BLine

namespace Fan

open NumberTheory.Langlands

variable (D : Fan K (Place k F))

-- Weight of the principal divisor, even for zero argument (trivial weight).
def wt (f : F) (x : BLine K) : ℝ :=
  ∏ w ∈ (principal k f).support, D.r w x ^ w.ord f

theorem wt_nonneg (f x) : 0 ≤ D.wt f x :=
  Finset.prod_nonneg fun _ _ => zpow_nonneg (D.r_nonneg ..) _

theorem continuousAt_wt {f x} (h : ∀ w, w.ord f < 0 → 0 < D.r w x) :
    ContinuousAt (D.wt f) x := by
  refine tendsto_finsetProd _ (fun w _ => (D.continuous_r w).continuousAt.zpow₀ _ ?_)
  exact or_iff_not_imp_right.mpr fun hn => (h w (not_le.mp hn)).ne'

theorem Cap.continuous_wt {D : Fan K (Place k F)} (c : D.Cap)
    {f} (hf : f ∈ affine (c.S : Set (Place k F))) :
    ContinuousOn (D.wt f) c.box.set := by
  intro x hx
  refine (D.continuousAt_wt (fun w hw => ?_)).continuousWithinAt
  have h : w ∈ c.S := by_contra fun hn => hw.not_ge (w.mem.mp (mem_affine.mp hf _ hn))
  exact (c.pos _ h).trans_le (c.mem_box.mp hx w h)

theorem wt_of_lt (f : F) {w : Place k F} {x} (h : D.r w x < 1) :
    D.wt f x = D.r w x ^ w.ord f := by
  unfold wt
  refine Finset.prod_eq_single w (fun v _ hv => ?_) (fun hw => ?_)
  · rw [D.r_other h hv, one_zpow]
  · simp at hw
    rw [hw, zpow_zero]

theorem wt_div (f : F) (x) :
    D.wt f x = ∏ w ∈ (principal k f).support,
      (D.r w x / D.r D.pole x) ^ w.ord f := by
  have : ∏ w ∈ (principal k f).support, D.r D.pole x ^ w.ord f = 1 := by
    have key (s : Finset (Place k F)) :
        (∏ w ∈ s, D.r D.pole x ^ w.ord f) = D.r D.pole x ^ (∑ w ∈ s, w.ord f) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (D.r_pole_pos x).ne']
    rw [key]
    change D.r D.pole x ^ deg (principal k f) = 1
    simp
  simp_rw [div_zpow]
  rw [Finset.prod_div_distrib, this, div_one]
  rfl


theorem Cap.witness {D : Fan K (Place k F)} (c : D.Cap)
    (p : ℕ) [Fact p.Prime] [CharP k p] (h : LocalFinite p k)
    {w} (hw : w ≠ D.pole) :
    ∃ n : ℕ, 0 < n ∧ ∃ f ∈ affine (c.S : Set (Place k F)), f ≠ 0 ∧
      ∀ x : BLine K, D.wt f x = x (D.c w) ^ n := by
  classical
  obtain ⟨n, hn, f, hf, hdiv⟩ := pic_pair p h w D.pole
  have ew : w.ord f = n := by
    rw [← principal_apply, hdiv]
    simp [Ne.symm hw]
  have ev v (hv : v ≠ w) (hp : v ≠ D.pole) : v.ord f = 0 := by
    rw [← principal_apply, hdiv]
    simp [Ne.symm hv, Ne.symm hp]
  refine ⟨n, hn, f, mem_affine.mpr fun v hv => v.mem.mpr ?_, hf, fun x => ?_⟩
  · by_cases e : v = w
    · subst v; rw [ew]; simp
    · rw [ev v e (fun e => hv (e ▸ c.pole_mem))]
  rw [D.wt_div, Finset.prod_eq_single w, D.ratio hw, ew, zpow_natCast]
  · intro v _ hv
    by_cases hp : v = D.pole
    · rw [hp, div_self (D.r_pole_pos _).ne', one_zpow]
    · rw [ev v hv hp, zpow_zero]
  · intro h
    simp at h
    rw [h, zpow_zero]

variable [IsUltrametricDist K]

theorem wt_center (f) : D.wt f (gauss 0 1) = 1 := by simp [wt]

theorem norm_eval [Algebra k K] [CompleteSpace K] (h : Stability.Represents k K) (z : K)
    {f} (hf : f ≠ 0) :
    ‖(D.branch h z).eval f‖ = D.wt f (pt z) := by
  rw [D.wt_of_lt _ (D.r_dir z), Branch.norm_eval _ hf,
    D.param_branch, D.w_branch]

end Fan

variable [Algebra k K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]

theorem View.norm_point_eval {Γ : Frame K S A} (V : View Γ R)
    {x : K} (hx : pt x ∈ V.c.box.set)
    {f : affine (S : Set (Place k F))} (hf : f ≠ 0) :
    ‖V.point x (Γ.eval f)‖ = V.D.wt f (pt x) := by
  rw [Γ.eval_branch, V.branch_point hx, V.D.norm_eval]
  exact fun he => hf (Subtype.ext he)

end OAI.AlgebraicGeometry.Langlands.CFF
