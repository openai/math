module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
## Rigid approximation of linear observations

Consider the extended-real compactification of a finite-dimensional real vector space
obtained by observing some family of linear coordinates. Every point has a **rigid**
approximating net: each coordinate *finite* at the point can be imposed exactly. Indeed
the projection onto the finite-valued coordinates of a given point takes values in a
finite-dimensional space, so we can correct an approximating net into such a net via
a continuous linear section.

This will allow direct transfer of polyhedral predicates (including rules on sums of
momenta) from finite to compactified momentum space.
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.RigidApprox

/-- Extended reals approaching `t`; exactly equal to `t` if finite. -/
noncomputable def atValue (t : EReal) : Filter EReal :=
  𝓝 t ⊓ principal {u | t ≠ ⊥ → t ≠ ⊤ → u = t}

theorem atValue_le (t : EReal) : atValue t ≤ 𝓝 t :=
  inf_le_left

theorem eventually_eq (x : ℝ) : ∀ᶠ u in atValue x, u = ↑x := by
  have h : ∀ᶠ u in atValue x, (x : EReal) ≠ ⊥ → (x : EReal) ≠ ⊤ → u = ↑x :=
    (inf_le_right : atValue x ≤ _)
      (mem_principal_self _)
  exact h.mono fun _ hu ↦ hu (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

/-- Both comparisons against an ordinary real eventually agree with the limit ones. -/
theorem eventually_cmp (t : EReal) (x : ℝ) :
    ∀ᶠ u in atValue t, (u ≤ ↑x ↔ t ≤ ↑x) ∧ (↑x ≤ u ↔ ↑x ≤ t) := by
  rcases lt_trichotomy t (x : EReal) with h|h|h
  · have h' : ∀ᶠ u in atValue t, u < ↑x :=
      atValue_le t (gt_mem_nhds h)
    exact h'.mono fun _ hu ↦ ⟨iff_of_true hu.le h.le, iff_of_false hu.not_ge h.not_ge⟩
  · subst t
    exact (eventually_eq x).mono fun _ hu ↦ by subst_vars; exact ⟨.rfl, .rfl⟩
  · have h' : ∀ᶠ u in atValue t, ↑x < u :=
      atValue_le t (lt_mem_nhds h)
    exact h'.mono fun _ hu ↦ ⟨iff_of_false hu.not_ge h.not_ge, iff_of_true hu.le h.le⟩

variable {E I α : Type*}

/-- Rigid approximation to a tuple `t` of extended-real values of observations. -/
noncomputable def approx (obs : I → E → EReal) (t : I → EReal) : Filter E :=
  ⨅ i, comap (obs i) (atValue (t i))

theorem tendsto_approx {f : α → E} {l : Filter α}
    {obs : I → E → EReal} {t : I → EReal} :
    Tendsto f l (approx obs t) ↔ ∀ i, Tendsto (fun x ↦ obs i (f x)) l (atValue (t i)) := by
  simp only [approx, tendsto_iInf, tendsto_comap_iff]
  rfl

theorem tendsto_obs (obs : I → E → EReal) (t : I → EReal) (i : I) :
    Tendsto (obs i) (approx obs t) (atValue (t i)) :=
  tendsto_approx.mp tendsto_id i

variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Rigid approximation is possible as soon as topological approximation is. -/
theorem approx_neBot (obs : I → E →ₗ[ℝ] ℝ) {x : α → E} {l : Filter α} [l.NeBot]
    {t : I → EReal} (h : ∀ i, Tendsto (fun j ↦ ↑(obs i (x j))) l (𝓝 (t i))) :
    (approx (fun i x ↦ ↑(obs i x)) t).NeBot := by
  -- Project onto those coordinates finite at t.
  let F := {i // t i ≠ ⊥ ∧ t i ≠ ⊤}
  let y : F → ℝ := fun i ↦ (t i.val).toReal
  have hy (i) : (↑(y i) : EReal) = t i.val := EReal.coe_toReal i.property.2 i.property.1
  let p : E →ₗ[ℝ] F → ℝ := LinearMap.pi fun i ↦ obs i.val
  have hp : Tendsto (fun j ↦ p (x j)) l (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i ↦ EReal.tendsto_coe.mp ?_
    rw [hy]
    exact h i.val
  let z : p.range :=
    ⟨y, p.range.closed_of_finiteDimensional.mem_of_tendsto hp
        (.of_forall fun j ↦ ⟨x j, rfl⟩)⟩
  let δ (j : α) := z - p.rangeRestrict (x j)
  have hδ : Tendsto δ l (𝓝 0) := by
    have hp' : Tendsto (fun j ↦ p.rangeRestrict (x j)) l (𝓝 z) :=
      tendsto_subtype_rng.mpr hp
    simpa only [sub_self] using (tendsto_const_nhds (x := z)).sub hp'
  obtain ⟨s, hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  -- Correct the approximating net using the linear section.
  refine Tendsto.neBot (f := fun j ↦ x j + s (δ j)) (x := l)
    (tendsto_approx.mpr fun i ↦ tendsto_inf.mpr ⟨?_, tendsto_principal.mpr (.of_forall ?_)⟩)
  · have hc : Tendsto (fun j ↦ (obs i (s (δ j)) : EReal)) l (𝓝 (0 : ℝ)) := by
      apply EReal.tendsto_coe.mpr
      simpa only [map_zero, Function.comp_def, LinearMap.comp_apply] using
        (((obs i).comp s).continuous_of_finiteDimensional.tendsto 0).comp hδ
    have hc' : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (t i, (0 : ℝ)) :=
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0)) (.inr (EReal.coe_ne_top 0))
    simpa only [Function.comp_def, map_add, EReal.coe_add, EReal.coe_zero, add_zero] using
      hc'.tendsto.comp ((h i).prodMk_nhds hc)
  · intro j hb ht
    have he : p.rangeRestrict (s (δ j)) = δ j :=
      LinearMap.ext_iff.mp hs (δ j)
    have he' : p.rangeRestrict (x j + s (δ j)) = z := by
      rw [map_add, he]
      exact add_sub_cancel _ _
    let k : F := ⟨i, hb, ht⟩
    change ((p.rangeRestrict (x j + s (δ j))).val k : EReal) = t i
    rw [he']
    exact hy k

end OAI.NumberTheory.ExtendedRiemannHypothesis.RigidApprox
