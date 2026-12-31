module

public import OAI.NumberTheory.Langlands.CompactBasic
public import Mathlib.Topology.Maps.Proper.Basic
import OAI.NumberTheory.Langlands.IsLie.NSSExtension
import OAI.NumberTheory.Langlands.LieCompact
import OAI.NumberTheory.Langlands.LieAlg.LieProd

/-!
# Splitting off a real parameter

Supports P2 `fc:C:connections`, last part. A compact Lie extension of ℝ splits.

We don't even need a central extension: by taking small increments and compactness,
we can restrict to a subgroup with a central lift of 1. Then the proof is as in the
manuscript: quotient by its powers to get a compact Lie group, giving a matrix group
embedding, then lift the unit tangent vector and exponentiate.
-/

namespace OAI.GroupTheory.Langlands

open NumberTheory.Langlands
open Filter Topology Set Function

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
local notation "R" => Multiplicative ℝ

namespace LiftLine
variable (p : E →ₜ* R)

section
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlg in
omit [IsTopologicalGroup E] in
lemma matrix [IsMatrixLie E] (hp : Surjective p) :
    ∃ s : R →ₜ* E, RightInverse s p := by
  obtain ⟨X, hX⟩ := (isOpen_range_iff p).mp (by rw [hp.range_eq]; exact isOpen_univ)
    (equivReal.symm 1)
  let s : R →ₜ* E :=
    { toFun t := exp (t.toAdd • X)
      map_one' := by simp
      map_mul' x y := exp_add_smul ..
      continuous_toFun := continuous_exp.comp
        ((show Continuous (fun t : R ↦ t.toAdd) from continuous_id).smul continuous_const) }
  refine ⟨s, fun t ↦ ?_⟩
  change p (exp (t.toAdd • X)) = t
  rw [← exp_map, map_smul, hX, exp_real, map_smul, LieEquiv.apply_symm_apply,
    smul_eq_mul, mul_one]; rfl

end

section quotient
variable (z : E) (hz : (p z).toAdd = 1)
include hz

omit [IsTopologicalGroup E] in
lemma quotient_inj {x y : E} (hx : |(p x).toAdd - (p y).toAdd| < 1)
    (h : (x : E ⧸ Subgroup.zpowers z) = y) : x = y := by
  obtain ⟨n, hn⟩ := QuotientGroup.eq.mp h
  change z ^ n = _ at hn
  have hn' := congrArg (fun t ↦ (p t).toAdd) hn
  simp only [map_zpow, toAdd_zpow, hz, zsmul_eq_mul, mul_one,
    map_mul, map_inv, toAdd_mul, toAdd_inv] at hn'
  have : |n| < 1 := by
    have : |(n : ℝ)| < 1 := by rw [hn', neg_add_eq_sub, abs_sub_comm]; exact hx
    exact_mod_cast this
  have : n = 0 := by rw [abs_lt] at this; omega
  rw [this, zpow_zero] at hn
  exact inv_mul_eq_one.mp hn.symm

omit [IsTopologicalGroup E] in
lemma quotient_compact (hp : IsProperMap p) :
    CompactSpace (E ⧸ Subgroup.zpowers z) := by
  let K := p ⁻¹' Icc 1 (.ofAdd 1)
  have hk : IsCompact K := hp.isCompact_preimage
    (show IsCompact (Icc (0 : ℝ) 1) from isCompact_Icc)
  rw [← isCompact_univ_iff]
  refine (hk.image QuotientGroup.continuous_mk).of_isClosed_subset isClosed_univ ?_
  rintro x _
  induction x using QuotientGroup.induction_on with
  | H x =>
    let n := ⌊(p x).toAdd⌋
    refine ⟨x * (z ^ n)⁻¹, ?_, QuotientGroup.eq.mpr ?_⟩
    · change (p _).toAdd ∈ Icc 0 1
      rw [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow,
        hz, zsmul_eq_mul, mul_one, ← sub_eq_add_neg]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
      exact ⟨_, rfl⟩

lemma matrix_of_central [IsLie E] (hp : IsProperMap p) (hc : ∀ x, Commute x z) :
    IsMatrixLie E := by
  let N := Subgroup.zpowers z
  have : N.Normal := by
    constructor
    rintro _ ⟨n, rfl⟩ g
    rw [(hc g).zpow_right n |>.eq, mul_inv_cancel_right]
    exact ⟨n, rfl⟩
  let q := QuotientGroup.mk' N
  have : CompactSpace (E ⧸ N) := quotient_compact p z hz hp
  have : IsLie (E ⧸ N) := by
    let U := {x | |(p x).toAdd| < 1/2}
    refine IsLie.codomain_of_open_injOn q QuotientGroup.isOpenMap_coe
      (show U ∈ 𝓝 1 from ?_) ?_
    · have h : Continuous (fun x ↦ (p x).toAdd) := p.continuous
      exact (isOpen_lt h.abs continuous_const).mem_nhds (by simp)
    · intro x hx y hy
      refine quotient_inj p z hz ((abs_sub _ _).trans_lt ?_)
      exact (add_lt_add hx hy).trans_eq (add_halves _)
  have := IsLie.isCompactLie (E ⧸ N)
  let f := p.toMonoidHom.prod q
  have hf : Continuous f := p.continuous.prodMk QuotientGroup.continuous_mk
  have hf' : IsProperMap f := isProperMap_of_comp_of_t2 hf continuous_fst hp
  apply IsMatrixLie.of_isClosedEmbedding f
  refine .of_continuous_injective_isClosedMap hf ?_ hf'.isClosedMap
  intro x y h
  change (p x, q x) = (p y, q y) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact quotient_inj p z hz (by simp [h₁]) h₂

end quotient

lemma time_approx (t : ℝ) : Tendsto (fun ε : ℝ ↦ ⌊t/ε⌋ • ε) (𝓝[>] 0) (𝓝 t) := by
  have h : Tendsto (fun ε : ℝ ↦ t - ε) (𝓝[>] 0) (𝓝 t) := by
    simpa using tendsto_const_nhds (x := t) |>.sub
      (show Tendsto id (𝓝[>] 0) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  simp only [zsmul_eq_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [self_mem_nhdsWithin] with ε hε
  · have := (div_lt_iff₀ (show 0 < ε from hε)).mp (Int.lt_floor_add_one (t/ε))
    linarith
  · exact (le_div_iff₀ hε).mp (Int.floor_le _)

/-- Simultaneous commuting (not necessarily continuous) lifts. -/
lemma commuting_lifts [T2Space E] (hp : IsProperMap p) (hs : Surjective p) :
    ∃ f : R → E, RightInverse f p ∧ ∀ x y, Commute (f x) (f y) := by
  choose g hg using fun ε : ℝ ↦ hs (.ofAdd ε)
  let u := Ultrafilter.of (𝓝[>] (0 : ℝ))
  let a (x : R) (ε : ℝ) := g ε ^ ⌊x.toAdd / ε⌋
  have h (x : R) : ∃ y, p y = x ∧ Tendsto (a x) u (𝓝 y) := by
    apply (isProperMap_iff_ultrafilter.mp hp).2 (𝒰 := u.map (a x))
    change Tendsto p (Filter.map (a x) u) _
    rw [tendsto_map'_iff]
    simp only [Function.comp_def, a, map_zpow, hg]
    exact (time_approx x.toAdd).mono_left (Ultrafilter.of_le _)
  choose f hf hf' using h
  refine ⟨f, hf, fun x y ↦ tendsto_nhds_unique_of_eventuallyEq
    ((hf' x).mul (hf' y)) ((hf' y).mul (hf' x)) ?_⟩
  exact Eventually.of_forall fun ε ↦ (((Commute.refl (g ε)).zpow_right _).zpow_left _).eq

end LiftLine

/-- A compact Lie extension of ℝ splits. -/
public theorem liftLine (p : E →ₜ* R) (hp : IsProperMap p) (hs : Surjective p)
    [IsLie p.ker] : ∃ s : R →ₜ* E, RightInverse s p := by
  have : IsLie E := IsLie.extension p.toMonoidHom p.continuous
  have := IsLie.t2Space E
  obtain ⟨f, hf, hc⟩ := LiftLine.commuting_lifts p hp hs
  let t : R := .ofAdd 1
  let H := Subgroup.centralizer {f t}
  have hH : IsClosed (H : Set E) := isClosed_centralizer _
  have hmem (x) : f x ∈ H := by rintro _ rfl; exact (hc _ _).eq
  let i : H →ₜ* E := ⟨H.subtype, continuous_subtype_val⟩
  let q := p.comp i
  have hq : IsProperMap q := hp.comp hH.isProperMap_subtypeVal
  have : IsMatrixLie H := LiftLine.matrix_of_central q ⟨_, hmem t⟩
    (congrArg Multiplicative.toAdd (hf t)) hq
    (fun x ↦ Subtype.ext (x.2 (f t) rfl).symm)
  obtain ⟨s, hs⟩ := LiftLine.matrix q (fun x ↦ ⟨⟨_, hmem x⟩, hf x⟩)
  exact ⟨i.comp s, hs⟩

end OAI.GroupTheory.Langlands
