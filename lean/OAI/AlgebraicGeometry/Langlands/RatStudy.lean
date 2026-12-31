module

public import OAI.AlgebraicGeometry.Langlands.Berk.ChartStudy
public import OAI.AlgebraicGeometry.Langlands.Berk.RatDense
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints

/-! # Study germs under rational restrictions -/

@[expose] public section

noncomputable section
open Topology Filter Set

namespace OAI.AlgebraicGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A]

namespace Berk

open NumberTheory.Langlands.Study

variable {R : Type} [CommRing R] [Algebra K R]
  {X : Type*} {σ : R →ₐ[K] A} {S : Subalgebra K (X → K)}
  {ρ : X → (A →ₐ[K] K)} {E : Set X}

theorem RatDense.approxOn (h : RatDense σ)
    (ha : ∀ a : R, ∃ g ∈ S, E.EqOn g (fun x => ρ x (σ a))) (a : A) :
    ApproxOn S E (fun x => ρ x a) := by
  intro ε hε
  obtain ⟨b, ⟨p, q, hq, hp⟩, hb⟩ := Metric.mem_closure_iff.mp (h a) ε hε
  refine ⟨fun x => ρ x b, ⟨0, ?_⟩, fun x _ => ?_⟩
  · rw [pow_zero, pow_one]
    obtain ⟨P, hP, hP'⟩ := ha p
    obtain ⟨Q, hQ, hQ'⟩ := ha q
    obtain ⟨u, hu⟩ := hq.exists_right_inv
    refine ⟨P, hP, Q, hQ, (‖u‖ + 1)⁻¹, by positivity, fun x hx => ?_⟩
    change ρ x b * _ = _ ∧ _
    have e₁ : P x = ρ x (σ p) := hP' hx
    have e₂ : Q x = ρ x (σ q) := hQ' hx
    rw [e₁, e₂, hp, map_mul]
    refine ⟨rfl, ?_⟩
    rw [← one_div, div_le_iff₀ (by positivity)]
    calc
      1 = ‖ρ x (σ q)‖ * ‖ρ x u‖ := by simp [← norm_mul, ← map_mul, hu]
      _ ≤ _ := mul_le_mul_of_nonneg_left (((pt _).le_norm _).trans (by linarith))
        (norm_nonneg _)
  · rw [dist_eq_norm, ← map_sub]
    rw [dist_eq_norm] at hb
    exact ((pt _).le_norm _).trans hb.le

/-- Perfected germs pull back to functions approximable using any rationally dense
algebra of coordinates. -/
theorem RatDense.approxAt [IsAlgClosed K] (h : RatDense σ)
    {x : Berk A} {l : Filter X} (ht : Tendsto ρ l (x.cn K)) (he : E ∈ l)
    (ha : ∀ a : R, ∃ g ∈ S, E.EqOn g (fun z => ρ z (σ a)))
    {f : (A →ₐ[K] K) → K} (hf : RegAt x f) :
    ApproxAt S l (f ∘ ρ) :=
  (show ApproxAt .. from hf).transport ht he
    (by rintro _ ⟨a, rfl⟩; exact h.approxOn ha a)
    (by rintro _ ⟨a, rfl⟩; exact ⟨‖a‖, fun _ _ => (pt _).le_norm _⟩)

end Berk

namespace Affinoid.IsDom

open NumberTheory.Langlands

open Berk
variable [IsAlgClosed K]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid K B] {U : Set (Berk A)} {σ : A →ₐ[K] B}
  {x : Berk B} {f : (A →ₐ[K] K) → K}

private theorem regAt_back (h : IsDom U σ) (hr : RatDense σ)
    (hu : U ∈ 𝓝 (Berk.map σ x)) (hf : RegAt x (fun z => f (z.comp σ))) :
    RegAt (Berk.map σ x) f := by
  have : Nonempty (Berk B) := ⟨x⟩
  have : Nonempty (B →ₐ[K] K) :=
    (Berk.denseRange_pt (K := K)).nonempty
  choose! y hy using (fun z hz => h.surj_pt (x := z) hz)
  have hu' : pt ⁻¹' U ∈ (Berk.map σ x).cn K := preimage_mem_comap hu
  have ht : Tendsto y ((Berk.map σ x).cn K) (x.cn K) := by
    apply tendsto_comap_iff.mpr
    apply h.isClosedEmbedding.isInducing.tendsto_nhds_iff.mpr
    refine (tendsto_pt_cn K _).congr' ?_
    filter_upwards [hu'] with z hz
    exact congrArg pt (hy z hz).symm
  refine Study.ApproxAt.congr (hr.approxAt ht hu' ?_ hf) ?_
  · intro a
    exact ⟨fun z => z a, ⟨a, rfl⟩, fun z hz => DFunLike.congr_fun (hy z hz).symm a⟩
  · filter_upwards [hu'] with z hz
    exact congrArg f (hy z hz)

theorem regAt_iff (h : IsDom U σ) (hu : U ∈ 𝓝 (Berk.map σ x)) :
    RegAt (Berk.map σ x) f ↔ RegAt x (fun z => f (z.comp σ)) := by
  refine ⟨fun hf => hf.comp σ, fun hf => ?_⟩
  obtain ⟨s,t,hx,hst⟩ := exists_laurent K hu
  have hl := laurent_mem_nhds _ _ hx
  obtain ⟨C, j, hj⟩ := isRegion_laurent K s t
  obtain ⟨k, rfl⟩ := h.exists_lift j (fun x => hst (hj.mem x))
  obtain ⟨y, hy⟩ := hj.surj (mem_of_mem_nhds hl)
  obtain rfl : Berk.map k y = x := h.injective hy
  exact hj.regAt_back (.of_laurent hj) hl (hf.comp k)

end Affinoid.IsDom
end OAI.AlgebraicGeometry.Langlands
