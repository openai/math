module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.Axis
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.Betti.An.Topology
import Mathlib.RingTheory.Nakayama

/-!
# Center axes at a point
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.An

open NumberTheory.Langlands

open EtaleTheory _root_.CategoryTheory AG Space
open Topology Filter

variable {X Y : Over (spec ℂ)}

open MvPolynomial

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {n : ℕ} {z : Fin n → A}

public lemma etale_sp {B D : Type} [CommRing B] [CommRing D] (φ : B →+* D) :
    Etale (sp φ) ↔ φ.Etale :=
  locally_spec

public lemma ring_axis : Axis z ↔ (aeval (R := ℂ) z).toRingHom.Etale :=
  etale_sp _

public lemma Axis.translate (h : Axis z) (c : Fin n → ℂ) :
    Axis (fun i ↦ z i - algebraMap ℂ A (c i)) := by
  let f : Box n →ₐ[ℂ] Box n :=
    aeval fun i ↦ MvPolynomial.X i - algebraMap ℂ _ (c i)
  let g : Box n →ₐ[ℂ] Box n :=
    aeval fun i ↦ MvPolynomial.X i + algebraMap ℂ _ (c i)
  have a : f.comp g = .id .. := by ext; simp [f, g]
  have b : g.comp f = .id .. := by ext; simp [f, g]
  have e : aeval (fun i ↦ z i - algebraMap ℂ A (c i)) = (aeval z).comp f := by
    ext; simp [f]
  rw [Axis, project, e, spAlg_comp, Over.comp_left]
  refine (show Etale _ from h).comp ((etale_sp _).mpr (.of_bijective ?_))
  exact Function.bijective_iff_has_inverse.mpr ⟨g, DFunLike.congr_fun b, DFunLike.congr_fun a⟩

variable (h : Axis z) (x : A →ₐ[ℂ] ℂ)

include h in
lemma nak (e : ∀ i, x (z i) = 0) :
    RingHom.ker x ≤ Ideal.span (Set.range z) ⊔ (RingHom.ker x)^2 := by
  let m := RingHom.ker x
  let I := Ideal.span (Set.range z) ⊔ m^2
  let r := Ideal.Quotient.mkₐ ℂ I
  let s := r.comp ((Algebra.ofId ℂ A).comp x)
  have agree : s.comp (aeval z) = r.comp (aeval z) := by
    ext i
    simp only [s, AlgHom.comp_apply, aeval_X, e, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (show z i ∈ I from
      (show Ideal.span (Set.range z) ≤ I from le_sup_left) (Ideal.subset_span ⟨i, rfl⟩))).symm
  let := (aeval (R := ℂ) z).toRingHom.toAlgebra
  have : Algebra.Etale (Box n) A := ring_axis.mp h
  let S : A →ₐ[Box n] (A ⧸ I) :=
    ⟨s.toRingHom, DFunLike.congr_fun agree⟩
  let R := Ideal.Quotient.mkₐ (Box n) I
  have nil : IsNilpotent (m.map r) := by
    refine ⟨2, ?_⟩
    rw [← Ideal.map_pow]
    refine bot_unique (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show m^2 ≤ I from le_sup_right) ha)
  have eq : R = S := by
    refine Algebra.FormallyUnramified.ext _ nil (fun a ↦ Ideal.Quotient.eq.mpr ?_)
    change r a - r (algebraMap ℂ A (x a)) ∈ _
    rw [← map_sub]
    apply Ideal.mem_map_of_mem
    change x _ = 0
    rw [map_sub, x.commutes]
    exact sub_self _
  intro a ha
  change x a = 0 at ha
  refine Ideal.Quotient.eq_zero_iff_mem.mp (show R a = 0 from ?_)
  rw [eq]
  change r (algebraMap ℂ A (x a)) = 0
  rw [ha, map_zero, map_zero]

include h in
lemma center [Algebra.FiniteType ℂ A] (x : An (ofAlg A))
    (e : ∀ i, x.value (z i) = 0) :
    ∃ (a : A) (y : An (ofAlg (Away a))), map (shrink a) y = x ∧
      Ideal.span (Set.range (aw a ∘ z)) = RingHom.ker y.value := by
  have := Algebra.FiniteType.isNoetherianRing ℂ A
  have hn := nak h x.value e
  rw [sq] at hn
  obtain ⟨a, ha, H⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := RingHom.ker x.value) (isNoetherian_def.mp inferInstance _) le_rfl hn
  change x.value (a-1) = 0 at ha
  rw [map_sub, map_one, sub_eq_zero] at ha
  obtain ⟨y, rfl⟩ := (shrink_iff x a).mpr (by rw [ha]; exact one_ne_zero)
  refine ⟨a, y, rfl, le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩; exact e i
  · rw [← IsLocalization.map_under (Submonoid.powers a) _ (RingHom.ker y.value)]
    refine Ideal.map_le_iff_le_comap.mpr (fun b hb ↦ ?_)
    have le : Ideal.span (Set.range z) ≤
        Ideal.comap (aw a) (Ideal.span (Set.range (aw a ∘ z))) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨i, rfl⟩
    have u : IsUnit (aw a a) := IsLocalization.Away.algebraMap_isUnit a
    change aw a b ∈ Ideal.span _
    apply (Ideal.unit_mul_mem_iff_mem _ u).mp
    exact map_mul (aw a) a b ▸ le (H ⟨b, hb, rfl⟩)

public lemma centered_axis (s : Smooth X.hom) (d : AG.PureDim X.left n) (t : An X) :
    ∃ (A : CommAlgCat.{0} ℂ) (f : ofAlg A ⟶ X) (x : An (ofAlg A)) (z : Fin n → A),
      OpenImm f.left ∧ map f x = t ∧ Axis z ∧
      Ideal.span (Set.range z) = RingHom.ker x.value := by
  obtain ⟨n', A, f, z, o, m, h⟩ := exists_axis s t.pt
  obtain ⟨x, rfl⟩ : t ∈ Set.range (map f) := by rw [range_map_open o]; exact m
  obtain rfl := h.dimension o s d x.pt
  have := chart_ft s.locallyFinitePresentation.locallyFiniteType o
  have hz := h.translate (x.value ∘ z)
  obtain ⟨a, y, rfl, H⟩ := center hz x (fun i ↦ by rw [map_sub, x.value.commutes]; exact sub_self _)
  exact ⟨.of ℂ (Away a), shrink a ≫ f, y, _, (shrink_open a).comp o, rfl,
    hz.restrict (φ := aw a) (shrink_open a).etale, H⟩

end OAI.AlgebraicGeometry.Langlands.Betti.An
