module

public import OAI.AlgebraicGeometry.Langlands.Berk.Relative
public import OAI.AlgebraicGeometry.Langlands.CFF.Plane
public import OAI.AlgebraicGeometry.Langlands.CFF.Leading

/-! # Relative density using a lifted function field -/

@[expose] public section

noncomputable section
open Set Filter Topology Polynomial OAI.AlgebraicGeometry.Langlands.Berk

namespace OAI.AlgebraicGeometry.Langlands.CFF

open ArithmeticGeometry.Langlands

variable {K L : Type} [NormedField K] [NormedField L] [NormedAlgebra K L]
  [IsUltrametricDist L] {k F : Type} [Field k] [Field F] [Algebra k F]
  [Algebra k K] [Algebra k L] [IsScalarTower k K L] {S : Finset (Place k F)}

variable (P : Plane S)

theorem Plane.denom_ne : aeval (P.t : F) P.denom ≠ 0 :=
  fun h => P.tr ⟨_,P.ne_zero,h⟩

theorem Plane.gen [Curve k F] [IsAlgClosed k] (M : IntermediateField k F)
    (ht : (P.t : F) ∈ M) (hu : (P.u : F) ∈ M) (x : F) : x ∈ M := by
  let A := affine (S : Set (Place k F))
  let t : M := ⟨_,ht⟩
  let u : M := ⟨_,hu⟩
  have ha (a : A) : A.val a ∈ M := by
    obtain ⟨q,hq⟩ := P.rep a
    have he : aeval (P.t : F) P.denom * A.val a =
        aevalAeval (P.t:F) (P.u:F) q := by
      change aeval (A.val P.t) _ * _ = aevalAeval (A.val _) (A.val _) _
      rw [aeval_algHom_apply, ← _root_.map_mul,hq,plane_nat]
    rw [← mul_div_cancel_left₀ (A.val a) P.denom_ne,he]
    change aevalAeval (M.val t) (M.val u) _ / aeval (M.val t) _ ∈ M
    rw [plane_nat,aeval_algHom_apply,← map_div₀]
    exact (aevalAeval t u q / aeval t P.denom).property
  have : IsFractionRing A F := fraction_affine P.nonempty
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A x
  exact M.div_mem (ha a) (ha b)

private theorem half_gen [Curve k F] [IsAlgClosed k] (J : IntermediateField K L)
    (φ : F →ₐ[k] L) (hφ : ∀ x, x ≠ 0 → ‖φ x‖ = 1)
    (ht : Half J (φ P.t)) (hu : Half J (φ P.u)) (a : F) : Half J (φ a) := by
  have hle x : ‖φ x‖ ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    exact (hφ x h).le
  let M : IntermediateField k F := {
    carrier := {x | Half J (φ x)}
    algebraMap_mem' := by
      intro c
      change Half J _
      rw [φ.commutes, IsScalarTower.algebraMap_apply k K L]
      exact half_of_mem (J.algebraMap_mem _)
    add_mem' := by
      intro x y hx hy
      change Half J _
      rw [_root_.map_add]
      refine Half.add hx hy ?_
      rw [← _root_.map_add]
      intro hn
      rw [hφ (x+y) (by intro e; simp [e] at hn)]
      exact max_le (hle _) (hle _)
    mul_mem' := by
      intro x y hx hy
      change Half J _
      rw [_root_.map_mul]
      exact Half.mul hx hy
    inv_mem' := by
      intro x hx
      change Half J _
      rw [map_inv₀]
      exact Half.inv hx }
  exact P.gen M ht hu a

theorem Plane.all_mem [Curve k F] [IsAlgClosed k] (hr : Stability.Represents k K)
    (φ : F →ₐ[k] L) (hφ : ∀ x, x ≠ 0 → ‖φ x‖ = 1)
    (hd : Dense (Submodule.span K (range φ) : Set L))
    (J : IntermediateField K L) (hc : IsClosed (J : Set L))
    (ht : Half J (φ P.t)) (hu : Half J (φ P.u)) : ∀ z : L, z ∈ J := by
  refine all_mem_of_half hc (Dense.mono ?_ hd)
  intro a ha
  by_cases hn : a = 0
  · subst a; exact half_of_mem J.zero_mem
  have hmem : Submodule.span K (range φ) ≤ (Algebra.adjoin K (range φ)).toSubmodule :=
    Submodule.span_le.mpr Algebra.subset_adjoin
  obtain ⟨d,f,ι,s,c,g,hd',hf,hc',he⟩ := leading hr φ.toRingHom
    (fun x => (φ.commutes x).trans (IsScalarTower.algebraMap_apply k K L x)) (hmem ha) hn
  let v (s : Finset ι) := φ f + ∑ i ∈ s, c i • φ (g i)
  have hg := half_gen P J φ hφ ht hu
  have hv (s : Finset ι) (hs : ∀ i ∈ s, ‖c i‖ < 1) : Half J (v s) ∧ ‖v s‖ = 1 := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa [v] using And.intro (hg f) (hφ f hf)
    | @insert i s hi ih =>
      obtain ⟨h₁,h₂⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
      rw [show v (insert i s) = c i • φ (g i) + v s by
        unfold v; rw [Finset.sum_insert hi,add_left_comm]]
      have h₃ : ‖c i • φ (g i)‖ < ‖v s‖ := by
        by_cases hz : g i = 0
        · simp [hz,h₂]
        simpa [norm_smul,hφ _ hz,h₂] using hs i (Finset.mem_insert_self ..)
      refine ⟨Half.add ?_ h₁ (by rw [NA.add_eq_right h₃,max_eq_right h₃.le]; simp),
        (NA.add_eq_right h₃).trans h₂⟩
      rw [Algebra.smul_def]
      exact (half_of_mem (J.algebraMap_mem _)).mul (hg _)
  change Half J a
  rw [← inv_smul_smul₀ hd' a, he, Algebra.smul_def]
  exact (half_of_mem (J.algebraMap_mem _)).mul (hv s hc').1

end OAI.AlgebraicGeometry.Langlands.CFF
