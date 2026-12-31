module

public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Generates
public import Mathlib.RingTheory.Finiteness.Defs

import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients
import OAI.AlgebraicGeometry.Langlands.Banach.ClosedModule
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Finite algebras are affinoid

Equip a finite module with a quotient norm, then rescale to ensure submultiplicativity.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands

lemma ultra_pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, PseudoMetricSpace (E i)]
    [∀ i, IsUltrametricDist (E i)] : IsUltrametricDist (∀ i, E i) where
  dist_triangle_max _ y _ := (dist_pi_le_iff (le_max_of_le_left dist_nonneg)).mpr fun i =>
    (IsUltrametricDist.dist_triangle_max _ (y i) _).trans
      (max_le_max (dist_le_pi_dist ..) (dist_le_pi_dist ..))

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

variable (K) in
/-- A witness that the algebra admits a compatible affinoid norm. -/
structure AffinoidModel (B : Type) [CommRing B] [Algebra K B] where
  target : AffinoidAlg K
  equiv : B ≃ₐ[K] target

namespace AffinoidModel

variable {B : Type} [CommRing B] [Algebra K B] (M : AffinoidModel K B)

abbrev normed : NormedCommRing B :=
  NormedCommRing.induced _ _ M.equiv M.equiv.injective

abbrev alg : letI := M.normed; NormedAlgebra K B :=
  NormedAlgebra.induced _ _ _ M.equiv

lemma ultra : letI := M.normed; IsUltrametricDist B := by
  let := M.normed
  exact ⟨fun a b c => IsUltrametricDist.dist_triangle_max (M.equiv a) (M.equiv b) (M.equiv c)⟩

private def isom : letI := M.normed; B ≃ᵢ M.target := by
  letI := M.normed
  exact ⟨M.equiv.toEquiv, fun _ _ => rfl⟩

lemma complete : letI := M.normed; CompleteSpace B := by
  let := M.normed
  exact M.isom.completeSpace_iff.mpr inferInstance

lemma aff :
    letI := M.normed; letI := M.alg; haveI := M.ultra; haveI := M.complete; Affinoid K B := by
  let := M.normed
  let := M.alg
  have := M.ultra
  have := M.complete
  exact Affinoid.of_surjective M.equiv.symm.toAlgHom M.isom.symm.continuous M.equiv.symm.surjective

end AffinoidModel

namespace Affinoid

open Langlands

open Langlands.TateAlg

variable {A : Type} [NormedCommRing A] [NormedAlgebra K A]
  [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]

section

variable {B : Type} [NormedCommRing B] [NormedAlgebra K B]
  [IsUltrametricDist B] [CompleteSpace B]


omit [IsUltrametricDist K] [CompleteSpace K] [CompleteSpace A] [Affinoid K A] in
private lemma exists_small_pres (f : A →ₐ[K] B) (hc : Continuous f) (hf : f.Finite) :
    ∃ (n : ℕ) (q : TateAlg (Fin n) A →ₐ[K] B),
      Continuous q ∧ Function.Surjective q ∧
      (∀ a, q (algebraMap A _ a) = f a) ∧ (∀ i, ‖q (X i)‖ < 1) := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' A B
  let y (i) := g (Pi.single i 1)
  choose d hd using fun i => NormedField.exists_lt_norm K ‖y i‖
  have hp i := lt_of_le_of_lt (norm_nonneg _) (hd i)
  let x i := (d i)⁻¹ • y i
  have hx (i) : ‖x i‖ < 1 := by
    rw [show x i = _ from rfl, norm_smul, norm_inv, inv_mul_lt_iff₀ (hp i), mul_one]
    exact hd i
  refine ⟨_,aeval f x (f.bound_of_continuous hc) (fun i => .of_norm_le_one (hx i).le),
    continuous_aeval .., ?_, by simp, by simpa using hx⟩
  intro b
  obtain ⟨a,rfl⟩ := hg b
  refine ⟨∑ i, algebraMap A _ (a i) * (d i • X i), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← Finset.univ_sum_single a, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have he : (Pi.single i (a i) : Fin n → A) = a i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [map_mul, aeval_algebraMap, map_smul, aeval_X, he, map_smul]
  unfold x
  rw [smul_inv_smul₀ (norm_pos_iff.mp (hp i))]
  exact (Algebra.smul_def (a i) (y i)).symm

lemma of_finite (f : A →ₐ[K] B) (hc : Continuous f) (hf : f.Finite) : Affinoid K B := by
  obtain ⟨_,q,qc,qs,-⟩ := exists_small_pres f hc hf
  exact of_surjective q qc qs


lemma finite_small_gen [Affinoid K B] (f : A →ₐ[K] B) (hf : f.Finite) :
    ∃ (n : ℕ) (x : Fin n → B), Generates f x ∧ ∀ i, ‖x i‖ < 1 := by
  obtain ⟨_,q,-,qs,qc,h⟩ := exists_small_pres f (continuous f) hf
  exact ⟨_,_,⟨q,qs,qc,fun _ => rfl⟩,h⟩

end

section

variable {B : Type} [CommRing B] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
  [Module.Finite A B]
  {E : Type} [NormedAddCommGroup E] [NormedSpace K E] [Module A E] [IsScalarTower K A E]
  [IsUltrametricDist E] [CompleteSpace E] [ContinuousSMul A E]

private lemma of_contract (e : B ≃ₗ[A] E)
    (he : ∀ x y, ‖e (x*y)‖ ≤ ‖e x‖ * ‖e y‖) :
    Nonempty (AffinoidModel K B) := by
  let := NormedAddCommGroup.induced B E e e.injective
  let : NormedCommRing B :=
    { (inferInstance : CommRing B), (inferInstance : NormedAddCommGroup B) with
      norm_mul_le := he }
  let : NormedAlgebra K B :=
    ⟨fun c b => by
      change ‖e.restrictScalars K (c • b)‖ ≤ _
      rw [map_smul, norm_smul]; exact le_rfl⟩
  let g : B ≃ᵢ E := ⟨e.toEquiv, fun _ _ => rfl⟩
  have : IsUltrametricDist B :=
    ⟨fun x y z => IsUltrametricDist.dist_triangle_max (e x) (e y) (e z)⟩
  have : CompleteSpace B := g.completeSpace_iff.mpr inferInstance
  let f := IsScalarTower.toAlgHom K A B
  have hc : Continuous f := by
    apply g.isometry.isEmbedding.isInducing.continuous_iff.mpr
    convert ((continuous_id (X := A)).smul (continuous_const (y := e 1))) using 1
    ext a
    change e (algebraMap A B a) = a • e 1
    rw [← map_smul, Algebra.smul_def, mul_one]
  have := of_finite f hc (RingHom.finite_algebraMap.mpr inferInstance)
  exact ⟨⟨.of K B, .refl⟩⟩

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist A] [Affinoid K A]
  [IsUltrametricDist E] in
include K in
private lemma bilin_bound [Module.Finite A E] (m : E →ₗ[A] E →ₗ[A] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖m x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  have : IsModuleTopology A E := Banach.isModuleTopology K
  let l : E →ₗ[K] E →L[K] E :=
    { toFun x := ⟨(m x).restrictScalars K, IsModuleTopology.continuous_of_linearMap (m x)⟩
      map_add' := by
        intro x y
        ext z
        change m (x+y) z = m x z + m y z
        rw [map_add]
        rfl
      map_smul' := by
        intro c x
        ext y
        change m.flip y (c • x) = c • m.flip y x
        exact ((m.flip y).restrictScalars K).map_smul c x }
  have hc : Continuous l := by
    apply l.continuous_of_seq_closed_graph
    intro u x y hx hy
    ext z
    have hz : Continuous (fun l : E →L[K] E => l z) := by fun_prop
    exact tendsto_nhds_unique ((hz.tendsto y).comp hy)
      (((IsModuleTopology.continuous_of_linearMap (m.flip z)).tendsto x).comp hx)
  let l' : E →L[K] E →L[K] E := ⟨l,hc⟩
  exact ⟨_,norm_nonneg l', l'.le_opNorm₂⟩

private lemma of_equiv (e : B ≃ₗ[A] E) : Nonempty (AffinoidModel K B) := by
  have : Module.Finite A E := Module.Finite.equiv e
  let m := ((LinearMap.mul A B).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap
  obtain ⟨C,hC,hm⟩ := bilin_bound (K := K) m
  obtain ⟨c,hc⟩ := NormedField.exists_lt_norm K C
  have hu := (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (hC.trans_lt hc))).map (algebraMap K A)
  let g := e.trans (LinearEquiv.smulOfUnit hu.unit)
  have eq x : g x = c • e x := by
    change (hu.unit : A) • e x = _
    rw [IsUnit.unit_spec, algebraMap_smul]
  apply of_contract g
  intro x y
  have h : ‖e (e.symm (e x) * e.symm (e y))‖ ≤ C * ‖e x‖ * ‖e y‖ := hm (e x) (e y)
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at h
  simp only [eq,norm_smul]
  calc
    _ ≤ ‖c‖ * (‖c‖ * ‖e x‖ * ‖e y‖) := by
      apply mul_le_mul_of_nonneg_left (h.trans ?_) (norm_nonneg _)
      gcongr
    _ = _ := by ac_rfl

include A in
private lemma model : Nonempty (AffinoidModel K B) := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' A B
  have := isNoetherianRing K A
  have := Banach.isClosed_submodule K (LinearMap.ker p)
  have : IsUltrametricDist (Fin n → A) := ultra_pi
  exact of_equiv (p.quotKerEquivOfSurjective hp).symm

end

variable {B : Type} [CommRing B] [Algebra K B]

lemma model_finite (f : A →ₐ[K] B) (hf : f.Finite) : Nonempty (AffinoidModel K B) := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  have : IsScalarTower K A B := .of_algebraMap_eq (fun c => (f.commutes c).symm)
  exact model (A := A)

def _root_.OAI.AlgebraicGeometry.Langlands.AffinoidModel.ofFinite (f : A →ₐ[K] B) (hf : f.Finite) : AffinoidModel K B :=
  Classical.choice (model_finite f hf)

end Affinoid
end OAI.AlgebraicGeometry.Langlands
