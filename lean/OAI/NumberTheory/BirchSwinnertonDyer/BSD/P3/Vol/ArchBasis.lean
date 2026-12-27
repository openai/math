module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.LatRat

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Limit
import Mathlib.Algebra.Module.ZLattice.Basic


public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology Function

namespace BSD.P3.Vol

private lemma discrete_dyadic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (H : Submodule ℤ E) (cl : IsClosed (H : Set E))
    (h : ∀ x : E, (∀ n : ℕ, (2 : ℝ)⁻¹ ^ n • x ∈ H) → x = 0) :
    DiscreteTopology H := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  let K := Metric.closedBall (0:E) 2 \ Metric.ball 0 1
  have hK : IsCompact K := (isCompact_closedBall ..).diff Metric.isOpen_ball
  let U := fun n : ℕ => {x : E | (2 : ℝ)⁻¹ ^ n • x ∉ H}
  have c : K ⊆ ⋃ n, U n := by
    intro x hx
    rw [mem_iUnion]
    by_contra! bad
    simp [U,-inv_pow] at bad
    exact hx.2 (by simp [h x bad])
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U
    (fun _ => cl.isOpen_compl.preimage (continuous_const.smul continuous_id)) c
  rw [discreteTopology_iff_isOpen_singleton_zero,Metric.isOpen_singleton_iff]
  let N := s.sup id
  refine ⟨1 / 2^N, by positivity, fun x hx => ?_⟩
  by_contra ne
  have hp : 0 < ‖(x:E)‖ := norm_pos_iff.mpr (fun e => ne (Subtype.ext e))
  have ht : (2:ℝ)^N < 1 / ‖(x:E)‖ := by
    rw [lt_div_iff₀ hp,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp (by simpa using hx)
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := N)).trans ht.le)
    (by norm_num : (1:ℝ) < 2)
  have yK : (2:ℝ)^(n+1) • (x:E) ∈ K := by
    rw [le_div_iff₀ hp] at lo
    rw [div_lt_iff₀ hp] at hi
    simp [K,norm_smul,hi.le]
    rw [pow_succ']
    linarith
  obtain ⟨m,hm,bad⟩ := mem_iUnion₂.mp (hs yK)
  have mn : m ≤ n+1 := le_trans (Finset.le_sup (f := id) hm : m ≤ N)
    ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (ht.trans hi)).le
  apply bad
  rw [inv_pow,smul_smul,mul_comm, ← pow_sub₀ _ (by norm_num) mn]
  rw [show (2:ℝ)^(n+1-m) = ((2^(n+1-m) : ℤ) : ℝ) by simp, Int.cast_smul_eq_zsmul]
  exact H.smul_mem _ x.prop

private lemma dyadic_basis {B : Type*} [AddCommGroup B] [Module ℝ B]
    [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousSMul ℝ B]
    (H : Submodule ℤ B) (cl : IsClosed (H : Set B))
    (h : ∀ x : B, (∀ n : ℕ, (2 : ℝ)⁻¹ ^ n • x ∈ H) → x = 0)
    {I : Type*} [Finite I] (f : I → B) (hf : ∀ i, f i ∈ H) :
    ∃ n : ℕ, ∃ g : Fin n → B, (∀ j, g j ∈ H ∧ g j ∈ Submodule.span ℝ (range f)) ∧
      LinearIndependent ℝ g ∧
      ∀ x ∈ H, x ∈ Submodule.span ℝ (range f) →
        ∃ a : Fin n → ℤ, ∑ j, a j • g j = x := by
  let V := Submodule.span ℝ (range f)
  let n := Module.finrank ℝ V
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (finite_range _)
  let e : (Fin n → ℝ) ≃ₗ[ℝ] V := (Module.finBasis ℝ V).equivFun.symm
  let φ := V.subtype.comp e.toLinearMap
  have r : φ.range = V := by simp [φ]
  have inj : Injective φ := Subtype.val_injective.comp e.injective
  let L := H.comap (φ.restrictScalars ℤ)
  have : DiscreteTopology L := by
    refine discrete_dyadic L (cl.preimage φ.continuous_of_finiteDimensional) ?_
    intro x hx
    apply inj
    rw [map_zero]
    exact h _ (fun n => by rw [← map_smul]; exact hx n)
  have : IsZLattice ℝ L := by
    constructor
    apply Submodule.map_injective_of_injective inj
    refine le_antisymm (Submodule.map_mono le_top) ?_
    rw [Submodule.map_top,r]
    rw [show V = Submodule.span ℝ (range f) from rfl,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    have : f i ∈ φ.range := r.symm ▸ Submodule.subset_span (mem_range_self i)
    obtain ⟨x,hx⟩ := this
    exact ⟨x,Submodule.subset_span (show φ x ∈ H by rw [hx]; exact hf i),hx⟩
  let b := IsZLattice.basis L
  refine ⟨n,fun j => φ (b j),fun j => ⟨(b j).property,(e _).property⟩, ?_,?_⟩
  · simpa [Function.comp_def] using (b.ofZLatticeBasis ℝ).linearIndependent.map' φ
      (LinearMap.ker_eq_bot.mpr inj)
  · intro x hx hx'
    obtain ⟨y,rfl⟩ := show x ∈ φ.range from r.symm ▸ hx'
    let z : L := ⟨y,hx⟩
    exact ⟨b.repr z, by simpa [-zsmul_eq_mul,-Module.Basis.sum_repr] using congrArg (fun w : L => φ w) (b.sum_repr z)⟩

open _root_.CategoryTheory CategoryTheory Limits

open Probe Probe.RAb

namespace Lat

variable {P : Probe.{u}} (X Y : Lat P)

private def H : Submodule ℤ (X.arch ⟶ Y.arch) where
  carrier := {g | X.L ≤ Y.L.preimage g.hom}
  zero_mem' := by intro _ x _; simp
  add_mem' := by
    intro g h hg hh U x hx
    exact L_add (hg hx) (hh hx)
  smul_mem' := by
    intro z g hg U x hx
    obtain ⟨y,hy⟩ := (mem_L_iff _).mp (hg hx)
    simpa [hy] using incl_mem (z • y)

variable [P.Saturated]

private lemma closed_H : IsClosed (H X Y : Set (X.arch ⟶ Y.arch)) := by
  rw [isClosed_iff_frequently]
  intro g hg U x hx
  let l := 𝓝[H X Y] g
  have : l.NeBot := frequently_mem_iff_neBot.mp hg
  exact mem_of_tendsto (show Tendsto id l (𝓝 g) from nhdsWithin_le_nhds) Y.closed_L x
    (mem_of_superset self_mem_nhdsWithin (fun _ hf => hf hx))

variable {X Y}

omit [P.Saturated] in
private lemma rational_H {g : X.arch ⟶ Y.arch} (hg : g ∈ H X Y) : Rational X Y g :=
  ⟨by rw [D,h_eq_zero.mpr hg]; simp,
    fun _ _ hx => Y.L_le_QL (hg hx)⟩

private lemma dyadic_H (g : X.arch ⟶ Y.arch)
    (hg : ∀ n : ℕ, (2:ℝ)⁻¹ ^ n • g ∈ H X Y) : g = 0 := by
  have z : X.L.image g.hom ≤ 0 := by
    apply Y.le_zero_of_shrink (fun n => (2:ℝ)⁻¹ ^ n) (fun _ => by positivity)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    intro n
    rw [← Part.image_comp,← Ban.smul_hom,Part.image_le_iff_le_preimage]
    exact hg n
  have e : X.incl ≫ g.hom = 0 := by
    ext U x
    exact z (Part.mem_image _ (incl_mem x))
  let f : X.form ⟶ Y.form := Form.homMk 0 g.hom (by simpa using e)
  have e' : f = 0 := Form.srcMap_injective (by simp [f])
  exact Ban.hom_ext (by simpa [f] using congrArg Form.tgtMap e')

variable {I : Type*} [Finite I] {J : Type*} [Fintype J]

/-- A finite system of integral arrows, real-linearly independent, also a
ℤ-basis for the integral elements of their real span. -/
structure ArchBasis (g : J → (X ⟶ Y)) : Prop where
  integral : ∀ j, (g j).Integral
  linearIndependent : LinearIndependent ℝ (fun j => (g j).arch)
  generate : ∀ x : X ⟶ Y, x.Integral →
    x.arch ∈ Submodule.span ℝ (range (fun j => (g j).arch)) →
      ∃ a : J → ℤ, ∑ j, a j • g j = x

/-- The group H of the real span of a finite set of integral arrows
has a basis compatible with that span. -/
lemma arch_basis (f : I → (X ⟶ Y)) (hf : ∀ i, (f i).Integral) :
    ∃ (n : ℕ) (g : Fin n → (X ⟶ Y)), ArchBasis g ∧
      (∀ j, (g j).arch ∈ Submodule.span ℝ (range (fun i => (f i).arch))) ∧
      (∀ i, ∃ a : Fin n → ℤ, ∑ j, a j • g j = f i) := by
  obtain ⟨n,u,m,l,gen⟩ := dyadic_basis (H X Y) (closed_H ..) dyadic_H
    (fun i => (f i).arch) (fun i => (hf i).maps)
  let g : Fin n → (X ⟶ Y) := fun j => ⟨u j,rational_H (m j).1⟩
  have G (x : X ⟶ Y) (hx : x.Integral)
      (hx' : x.arch ∈ Submodule.span ℝ (range (fun i => (f i).arch))) :
      ∃ a : Fin n → ℤ, ∑ j, a j • g j = x := by
    obtain ⟨a,e⟩ := gen x.arch hx.maps hx'
    exact ⟨a,hom_ext (by simpa [g] using e)⟩
  refine ⟨n,g,⟨fun j => (g j).integral_iff_le.mpr (m j).1,l,?_⟩,fun j => (m j).2,
    fun i => G (f i) (hf i) (Submodule.subset_span (mem_range_self i))⟩
  intro x hx hx'
  apply G x hx
  exact (Submodule.span_le.mpr (range_subset_iff.mpr (fun j => (m j).2))) hx'

omit [P.Saturated] in
lemma ArchBasis.pure {g : J → (X ⟶ Y)} (hg : ArchBasis g)
    (x : X ⟶ Y) (hx : x.Integral)
    (p : ℕ) (hp : 0 < p) (a : J → ℤ) (he : p • x = ∑ j, a j • g j) (j : J) :
    (p:ℤ) ∣ a j := by
  let V := Submodule.span ℝ (range (fun j => (g j).arch))
  have hv : x.arch ∈ V := by
    rw [← V.smul_mem_iff (show (p:ℝ) ≠ 0 by positivity),Nat.cast_smul_eq_nsmul,
      ← nsmul_arch,he,sum_arch]
    refine V.sum_mem (fun i _ => ?_)
    rw [zsmul_arch, ← Int.cast_smul_eq_zsmul ℝ]
    exact V.smul_mem _ (Submodule.subset_span (mem_range_self i))
  obtain ⟨b,rfl⟩ := hg.generate x hx hv
  refine ⟨b j, ?_⟩
  have r : ∑ i, ((a i :ℝ) - p * b i) • (g i).arch = 0 := by
    simpa [sub_smul,Finset.sum_sub_distrib,mul_smul,Nat.cast_smul_eq_nsmul,
      Int.cast_smul_eq_zsmul,sub_eq_zero,Finset.smul_sum] using congrArg Hom.arch he.symm
  exact_mod_cast sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp hg.linearIndependent _ r j)

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
