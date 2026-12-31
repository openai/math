module

public import OAI.AlgebraicGeometry.Langlands.CFF.View.Project

/-! # Plane equation on a shell -/

@[expose] public section

noncomputable section
open Topology Set Filter OAI.NumberTheory.Langlands.BLine

namespace OAI.AlgebraicGeometry.Langlands.CFF.View

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}
  {Γ : Frame K S A} (V : View Γ R) (P : Plane S)

open Polynomial

def reading (x : K) : affine (S : Set (Place k F)) →ₐ[k] K where
  __ := (V.point x).toRingHom.comp Γ.eval
  commutes' a := by
    change V.point x (Γ.eval _) = _
    rw [Γ.commutes, AlgHom.commutes]
    rfl

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
theorem reading_eqn (x) : aevalAeval (V.reading x P.t) (V.reading x P.u) P.eqn = 0 := by
  rw [plane_nat, P.root, map_zero]

variable [IsAlgClosed K]

theorem proj_pt {x} (hx : pt x ∈ V.c.box.set) : V.proj P (pt x) = pt (V.reading x P.t) := by
  rw [proj, V.draw_pt hx, Berk.line_pt]
  rfl

namespace Shell

variable {V P} (c : V.Shell P)

omit [IsAlgClosed K] in
theorem denom {t} (ht : pt t ∈ c.b.box.set) : IsUnit (aeval t P.denom) :=
  isUnit_iff_ne_zero.mpr fun h => c.avoids _ ((mem_rootSet_of_ne P.ne_zero).mpr h) ht

theorem inj {x y} (hx : pt x ∈ c.d.box.set) (hy : pt y ∈ c.d.box.set)
    (ht : V.reading x P.t = V.reading y P.t) (hu : V.reading x P.u = V.reading y P.u) :
    x = y := by
  have h₁ := interior_subset (c.region hx)
  have he := P.unique (c.denom ((V.proj_pt P h₁) ▸ c.maps hx)) ht hu
  have e : V.point x = V.point y := by
    apply V.m.branch_injective
    apply Branch.eq_of_evalAffine _ _ P.nonempty.to_set (hb := Γ.valid _) (hc := Γ.valid _)
    ext f
    simp only [Branch.evalAffine_apply]
    exact (Γ.eval_branch _ f).symm.trans ((DFunLike.congr_fun he f).trans (Γ.eval_branch _ f))
  rw [← V.coord_point h₁, e, V.coord_point (interior_subset (c.region hy))]

theorem surj {t u} (ht : pt t ∈ c.b.box.set) (he : aevalAeval t u P.eqn = 0) :
    ∃ x, pt x ∈ c.d.box.set ∧ V.reading x P.t = t ∧ V.reading x P.u = u := by
  obtain ⟨g,rfl,rfl⟩ := P.lift he (c.denom ht)
  obtain ⟨b,hb,rfl⟩ := Branch.exists_evalAffine V.m.rep P.nonempty.to_set g
  have hfit : V.c.Fits b := by
    intro hw
    refine (c.floor_lt _ hw).le.trans ?_
    apply (inv_le_inv₀ (hb hw) (c.b.pos _ c.b.pole_mem)).mp
    have h := ht.1
    rw [Branch.evalAffine_apply] at h
    change dist (b.eval P.t) 0 ≤ (c.b.r _)⁻¹ at h
    have hm := (P.poles b.w).mp hw
    rw [dist_zero_right, b.norm_eval (x := (P.t:F)) (fun h => hm (h ▸ zero_mem _))] at h
    refine le_trans ?_ h
    have hn := not_le.mp (b.w.mem.not.mp hm)
    rw [← zpow_neg_one]
    exact zpow_le_zpow_right_of_le_one₀ (hb hw) b.paramNorm_lt_one.le (by omega)
  obtain ⟨z,rfl⟩ := V.m.lift_branch _ ((V.fits _).mp hfit)
  have heq : V.reading (V.coord z) = (Γ.branch z).evalAffine hb := by
    ext f
    simp only [Branch.evalAffine_apply]
    change V.point (V.coord z) (Γ.eval f) = _
    rw [V.point_coord]; exact Γ.eval_branch _ _
  rw [← heq] at ht ⊢
  exact ⟨_, (c.mem (V.coord_mem z)).mpr ((V.proj_pt P (V.coord_mem z)) ▸ ht), rfl,rfl⟩

end Shell

end OAI.AlgebraicGeometry.Langlands.CFF.View
