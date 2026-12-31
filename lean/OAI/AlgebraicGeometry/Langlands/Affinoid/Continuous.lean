module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Defs
import OAI.AlgebraicGeometry.Langlands.AffinoidNullstellensatz
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Filtration

/-!
# Automatic continuity of maps of strict affinoid algebras

Test the graph on finite jets at maximal ideals of the target.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Filter Topology

private lemma zero_of_mem_max_pow {R : Type*} [CommRing R] [IsNoetherianRing R] (x : R)
    (h : ∀ I : Ideal R, I.IsMaximal → ∀ n : ℕ, x ∈ I ^ n) : x = 0 := by
  let J : Ideal R := LinearMap.ker (LinearMap.mulRight R x)
  have : J = ⊤ := by
    by_contra hj
    obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal J hj
    obtain ⟨r,hr⟩ := (I.mem_iInf_smul_pow_eq_bot_iff x).mp
      (by rw [Submodule.mem_iInf]; intro n; simpa using h I hI n)
    have he : 1 - r.val ∈ J := by
      change r.val * x = x at hr
      change (1 - r.val) * x = 0
      rw [sub_mul, hr, one_mul, sub_self]
    apply hI.ne_top
    rw [Ideal.eq_top_iff_one]
    simpa using I.add_mem (hle he) r.property
  have : 1 ∈ J := by simp [this]
  exact (one_mul x).symm.trans this

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid K A]
    {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
      [CompleteSpace B] [Affinoid K B]

private lemma continuous_of_finite {C : Type*} [NormedCommRing C] [NormedAlgebra K C]
    [Module.Finite K C] (f : A →ₐ[K] C) : Continuous f := by
  have := isClosed K (RingHom.ker f)
  have : Module.Finite K (A ⧸ RingHom.ker f) :=
    Module.Finite.of_injective (Ideal.kerLiftAlg f).toLinearMap (Ideal.kerLiftAlg_injective f)
  exact (Ideal.kerLiftAlg f).toLinearMap.continuous_of_finiteDimensional.comp continuous_quot_mk

lemma continuous (f : A →ₐ[K] B) : Continuous f := by
  apply f.toLinearMap.continuous_of_seq_closed_graph
  intro u x y hx hy
  have := isNoetherianRing K B
  apply sub_eq_zero.mp
  refine zero_of_mem_max_pow _ fun I hI n => ?_
  have := finite_quotient_pow K I hI n
  have := isClosed K (I ^ n)
  let q := Ideal.Quotient.mkₐ K (I ^ n)
  have hc : Continuous q := continuous_quot_mk
  have hf := continuous_of_finite (q.comp f)
  have he : q y = q (f x) :=
    tendsto_nhds_unique ((hc.tendsto y).comp hy) ((hf.tendsto x).comp hx)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, sub_eq_zero]; exact he

lemma bound (f : A →ₐ[K] B) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖x‖ := by
  let g : A →L[K] B := ⟨f.toLinearMap, continuous f⟩
  exact ⟨‖g‖, g.le_opNorm⟩

end OAI.AlgebraicGeometry.Langlands.Affinoid
