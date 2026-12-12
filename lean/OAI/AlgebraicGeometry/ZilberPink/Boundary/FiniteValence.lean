/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.Analysis.Calculus.Deriv.Polynomial
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Eric Wieser
-/

module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Shared.Liouville
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHPV
import OAI.NumberTheory.Transcendence.Curves.Cover.Tame

/-!
# Finite-valence implies generically rational

An analytic function on a cofinite subset of ℂ with finite fibers is
rational there (we ask only for agreement generically). Use a value whose
nearby fibers stay in a compact set (Baire and openness). So after linear
fractional transformation of values we have moderate growth at every finite
point and boundedness at infinity. End via clearing poles and Liouville,
in the style of OAI.NumberTheory.Transcendence.Curves.Cover.Tame (using pole_extend).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary
open Set Filter Topology Polynomial Asymptotics
open Bornology hiding cofinite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.M.RH

variable {U : Set ℂ} {f : ℂ → ℂ}

private lemma pocket (hu : IsOpen U) (ha : AnalyticOnNhd ℂ f U)
    (hf : ∀ y, {x ∈ U | f x = y}.Finite) :
    ∃ K ⊆ U, IsCompact K ∧ ∃ c R, ∀ x ∈ U \ K, ‖(f x - c)⁻¹‖ ≤ R := by
  have := hu.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K n := Subtype.val '' E n
  have hk (n) : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
  let C n := (f '' (U \ K n))ᶜ
  have hc (n) : IsClosed (C n) := by
    apply IsOpen.isClosed_compl
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    rcases (ha x hx.1).eventually_constant_or_nhds_le_map_nhds with h|h
    · exact (infinite_of_mem_nhds x ((hu.eventually_mem hx.1).and h) (hf _)).elim
    exact h (image_mem_map ((hu.sdiff (hk n).isClosed).mem_nhds hx))
  have cover : ⋃ n, C n = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨n,h⟩ := E.exists_superset_of_isCompact
      ((hf y).preimage (Subtype.val_injective (p := fun x => x ∈ U)).injOn).isCompact
    refine mem_iUnion.mpr ⟨n,?_⟩
    rintro ⟨x,⟨hx,hx'⟩,e⟩
    exact hx' ⟨⟨x,hx⟩, h ⟨hx,e⟩, rfl⟩
  obtain ⟨n,c,h⟩ := nonempty_interior_of_iUnion_of_closed hc cover
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  refine ⟨K n,image_subset_iff.mpr (fun z _ => z.property),hk n,c,r⁻¹,fun x hx => ?_⟩
  rw [norm_inv,← dist_eq_norm]
  exact inv_anti₀ hr (le_of_not_gt (fun e => hs e ⟨_,hx,rfl⟩))

lemma finite_valence (hu : U ∈ cofinite) (ha : AnalyticOnNhd ℂ f U)
    (hf : ∀ y, {x ∈ U | f x = y}.Finite) :
    ∃ p q : ℂ[X], ∀ᶠ x in cofinite, q.eval x ≠ 0 ∧ f x * q.eval x = p.eval x := by
  classical
  have huf : Uᶜ.Finite := hu
  obtain ⟨K,hku,hk,c,R,h⟩ := pocket (isClosed_compl_iff.mp huf.isClosed) ha hf
  let g x := (f x - c)⁻¹
  have hg (x) : Moderate g x := by
    by_cases hx : x ∈ U
    · exact .of_meromorphicAt (((ha x hx).sub analyticAt_const).meromorphicAt.inv)
    refine (Moderate.const (1:ℂ)).of_isBigO (isBigO_iff.mpr ⟨R, ?_⟩)
    filter_upwards [nhdsNE_le_cofinite x hu, nhdsWithin_le_nhds
      (hk.isClosed.isOpen_compl.mem_nhds (show x ∉ K from fun hxk => hx (hku hxk)))]
      with z hz hz'
    rw [norm_one,mul_one]
    exact h z ⟨hz,hz'⟩
  let A := Uᶜ ∪ {x ∈ U | f x = c}
  have hA : A.Finite := huf.union (hf c)
  have good (x) (hx : x ∉ A) : x ∈ U ∧ f x - c ≠ 0 :=
    let hu' := not_not.mp fun e => hx (Or.inl e)
    ⟨hu', sub_ne_zero.mpr fun e => hx (Or.inr ⟨hu',e⟩)⟩
  let d : ℂ[X] := ∏ a ∈ hA.toFinset, (X - C a)
  have dz (x) : d.eval x = 0 ↔ x ∈ A := by
    simp [d,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]
  have dd (x) : DifferentiableAt ℂ (fun y => d.eval y) x :=
    (d.hasDerivAt x).differentiableAt
  have he : ∀ᶠ n : ℕ in atTop, ∀ x ∈ A, DifferentiableAt ℂ
      (fun z => d.eval z ^ n * g z) x :=
    (eventually_all_finite hA).mpr fun x hx =>
      Moderate.pole_extend (dd x) ((dz x).mpr hx) (hg x)
  obtain ⟨n,hn⟩ := he.exists
  let F x := d.eval x ^ n * g x
  have ent : Differentiable ℂ F := by
    intro x
    by_cases hx : x ∈ A
    · exact hn x hx
    obtain ⟨hu',hne⟩ := good x hx
    exact ((dd x).pow n).mul (((ha x hu').differentiableAt.sub_const c).inv hne)
  let p := d^n
  have hp : F =O[cobounded ℂ] (fun x => p.eval x) := by
    refine isBigO_iff.mpr ⟨R, ?_⟩
    have hn : (Uᶜ ∪ K)ᶜ ∈ cobounded ℂ := huf.isBounded.union hk.isBounded
    rw [compl_union,compl_compl] at hn
    filter_upwards [hn] with z hz
    dsimp only [F,p]
    rw [norm_mul,eval_pow,mul_comm R]
    exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)
  have hb : F =O[cobounded ℂ] (· ^ p.natDegree) := by
    simpa using hp.trans (isBigO_cobounded_of_degree_le (Q := X ^ p.natDegree) (by
      rw [degree_X_pow]; exact degree_le_natDegree))
  obtain ⟨q,-,hq⟩ := ent.exists_polynomial_of_isBigO hb
  refine ⟨p + C c * q,q,?_⟩
  filter_upwards [hA.eventually_cofinite_notMem] with x hx
  have hpx : p.eval x ≠ 0 := by
    rw [show p = d ^ n by rfl,eval_pow]
    exact pow_ne_zero _ (mt (dz x).mp hx)
  have eq : (f x - c) * q.eval x = p.eval x := by
    rw [← hq]
    dsimp only [F,p,g]
    rw [eval_pow,mul_left_comm,mul_inv_cancel₀ (good x hx).2,mul_one]
  exact ⟨right_ne_zero_of_mul (eq.symm ▸ hpx),by
    rwa [eval_add,eval_mul,eval_C,← sub_eq_iff_eq_add,← sub_mul]⟩

end OAI.AlgebraicGeometry.ZilberPink.Boundary
