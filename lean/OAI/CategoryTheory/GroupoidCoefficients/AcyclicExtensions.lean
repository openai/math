import OAI.CategoryTheory.GroupoidCoefficients.FreeFactors

/-!
A criterion for acyclicity of a quotient using the filtration by free factors and intermediate
subspaces.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory

variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N}
variable {X Y Z T : PresentedGroupoid}

section

variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
  [Module ℂ U] [Module ℂ V]

/-- Any cycle in B modulo K can be moved to K by a boundary. -/
structure AcyclicQuotient (D : Complex ℂ V) (K B : Submodule ℂ V) : Prop where
  le : K ≤ B
  adjust ⦃x⦄ : x ∈ B → D.d x ∈ K → ∃ y, x - D.d y ∈ K

variable {C : Complex ℂ U} {D : Complex ℂ V} {K J B : Submodule ℂ V}

lemma AcyclicQuotient.refl (D : Complex ℂ V) (K) : AcyclicQuotient D K K :=
  ⟨le_rfl, fun _ h _ => ⟨0, by simpa⟩⟩

lemma AcyclicQuotient.trans (a : AcyclicQuotient D K J) (b : AcyclicQuotient D J B) :
    AcyclicQuotient D K B where
  le := a.le.trans b.le
  adjust x hx dx := by
    obtain ⟨y, hy⟩ := b.adjust hx (a.le dx)
    obtain ⟨z, hz⟩ := a.adjust hy (by rwa [map_sub, D.d_sq, sub_zero])
    exact ⟨y+z, by rwa [map_add, ← sub_sub]⟩

lemma IntermediateSubspace.acyclicQuotient {H} (p : IntermediateSubspace K J B D.d H) :
    AcyclicQuotient D K B where
  le := p.lower.trans p.upper
  adjust x hx dx := by
    have q := p.homotopy_d_mem (p.back hx)
    rw [map_add, D.d_sq, zero_add, p.vanishes (p.lower dx), zero_add] at q
    exact ⟨-H x, by rwa [map_neg, sub_neg_eq_add, add_comm]⟩

lemma AcyclicQuotient.crossing {f} (l : ChainCompatible C D f) (inj : Injective f)
    (s : AcyclicQuotient D f.range ⊤) :
    QuasiIso C D f := by
  refine QuasiIso.of_coneExact l ?_
  intro i x y _ _ _ e
  obtain ⟨b, a, h⟩ := s.adjust (Submodule.mem_top (x := y)) ⟨x, e⟩
  exact ⟨a, b, inj (by rw [l.d, h, map_sub, D.d_sq, sub_zero, e]), by rw [h, sub_add_cancel]⟩

end

namespace GradedEquivariantDGA

variable {G : Type} [Group G] {O : CoordinateRing G}
variable {D E : GradedEquivariantDGA S} (B : SemidirectProduct S R O)

def coefficientSpan (D : GradedEquivariantDGA S) (B : SemidirectProduct S R O)
    (K : Submodule ℂ D.A) :
    Submodule ℂ (D.ceAlgebra B).A :=
  Submodule.span ℂ {x | ∃ f, ∃ k ∈ K, x = D.formTensor B f k}

variable {K J L : Submodule ℂ D.A} {a : D.A}

lemma reach_formTensor (f) (ha : a ∈ K) :
    D.formTensor B f a ∈ D.coefficientSpan B K :=
  Submodule.subset_span ⟨f, a, ha, rfl⟩

lemma reach_le {U : Submodule ℂ (D.ceAlgebra B).A}
    (h : ∀ f, ∀ a ∈ K, D.formTensor B f a ∈ U) :
    D.coefficientSpan B K ≤ U :=
  Submodule.span_le.mpr (by rintro _ ⟨f, a, ha, rfl⟩; exact h f a ha)

lemma reach_mono (h : K ≤ J) : D.coefficientSpan B K ≤ D.coefficientSpan B J :=
  reach_le B (fun _ _ ha => reach_formTensor B _ (h ha))

lemma d_mod (g : D.ρ.Stable J) (f) (ha : a ∈ J) :
    (D.ceAlgebra B).dg.d (D.formTensor B f a) -
      D.formTensor B (flipSign (R.formGrading True) f) (D.dg.d a) ∈ D.coefficientSpan B J := by
  have s : (B.onN D.ρ).Stable J := fun n => g (B.inc n)
  obtain ⟨ι, _, c, w, row⟩ := ((B.onN D.ρ).sub J s).orbitExpansion ⟨a, ha⟩
  let f' := flipSign (R.formGrading True) f
  have h : (D.ceAlgebra B).dg.d (D.formTensor B f a) =
      D.formTensor B ((R.form True).d f) a + D.formTensor B f' (D.dg.d a) +
        ∑ i, D.formTensor B (f' * R.tau True (c i)) (w i).val :=
    (R.twistingCochain_tau True).d_tmul (B.equivariantAlgebra D.compatibleAction).compatibleAction f
      (row.push ((B.onN D.ρ).maps_sub J s))
  rw [h, add_right_comm, add_sub_cancel_right]
  exact Submodule.add_mem _ (reach_formTensor B _ ha)
    (Submodule.sum_mem _ fun i _ => reach_formTensor B _ (w i).property)

/-- Signed operation on coefficients. -/
def formParity (D : GradedEquivariantDGA S) (B : SemidirectProduct S R O) (H : D.A →ₗ[ℂ] D.A) :
    (D.ceAlgebra B).A →ₗ[ℂ] (D.ceAlgebra B).A :=
  TensorProduct.map (flipSign (R.formGrading True)) H

lemma formParity_formTensor (H : D.A →ₗ[ℂ] D.A) (f a) :
    D.formParity B H (D.formTensor B f a) =
      D.formTensor B (flipSign (R.formGrading True) f) (H a) := rfl

lemma intermediateSubspace {H} (g : D.ρ.Stable J) (p : IntermediateSubspace K J L D.dg.d H) :
    IntermediateSubspace (D.coefficientSpan B K) (D.coefficientSpan B J) (D.coefficientSpan B L)
      (D.ceAlgebra B).dg.d (D.formParity B H) := by
  have van : D.coefficientSpan B J ≤ LinearMap.ker (D.formParity B H) := by
    refine reach_le B ?_
    intro f a ha
    rw [LinearMap.mem_ker, formParity_formTensor, p.vanishes ha, map_zero]
  let S := D.formParity B H
  let d := (D.ceAlgebra B).dg.d
  refine ⟨reach_mono B p.lower, reach_mono B p.upper, ?_, fun _ hx => van hx, ?_, ?_⟩
  · refine reach_le B (U := (D.coefficientSpan B J).comap S) ?_
    intro f a ha
    change D.formParity B H _ ∈ D.coefficientSpan B J
    rw [formParity_formTensor]
    exact reach_formTensor B _ (p.image ha)
  · refine reach_le B (U := (D.coefficientSpan B J).comap (d ∘ₗ S + LinearMap.id)) ?_
    intro f a ha
    change d (D.formParity B H _) + _ ∈ D.coefficientSpan B J
    have x := d_mod B g (flipSign (R.formGrading True) f) (p.image ha)
    rw [flipSign_flipSign] at x
    have y := (D.coefficientSpan B J).add_mem x (reach_formTensor B f (p.back ha))
    rw [map_add, ← add_assoc, sub_add_cancel] at y
    rw [formParity_formTensor]
    exact y
  · refine reach_le B (U := (D.coefficientSpan B K).comap (S ∘ₗ d + LinearMap.id)) ?_
    intro f a ha
    change D.formParity B H ((D.ceAlgebra B).dg.d _) + _ ∈ D.coefficientSpan B K
    have x := LinearMap.mem_ker.mp (van (d_mod B g f ha))
    rw [map_sub, sub_eq_zero, formParity_formTensor, flipSign_flipSign] at x
    rw [x, LinearMap.id_apply, ← map_add]
    exact reach_formTensor B f (p.homotopy_d_mem ha)

lemma acyclicQuotient_top_of_directedCover {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {W : I → Submodule ℂ D.A} (mon : Monotone W)
    (cover : ∀ a, ∃ i, a ∈ W i)
    (s : ∀ i, AcyclicQuotient (D.ceAlgebra B).dg.toComplex (D.coefficientSpan B K)
        (D.coefficientSpan B (W i))) :
    AcyclicQuotient (D.ceAlgebra B).dg.toComplex (D.coefficientSpan B K) ⊤ := by
  refine ⟨le_top, fun x hx dx => ?_⟩
  have cov : ∃ i, x ∈ D.coefficientSpan B (W i) := by
    clear hx dx
    induction x using ceAlgebra_induction with
    | zero => exact ⟨Classical.ofNonempty,Submodule.zero_mem _⟩
    | grain f a =>
      obtain ⟨i, hi⟩ := cover a
      exact ⟨i, reach_formTensor B _ hi⟩
    | add _ _ hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      obtain ⟨k, p, q⟩ := exists_ge_ge i j
      exact ⟨k, Submodule.add_mem _ (reach_mono B (mon p) hi) (reach_mono B (mon q) hj)⟩
  obtain ⟨i, h⟩ := cov
  exact (s i).adjust h dx

lemma Map.cross_injective (m : E.Hom D) (inj : Injective m.h) :
    Injective (m.cross (.id B)).h := by
  obtain ⟨f, h⟩ := m.h.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  let g : (D.ceAlgebra B).A →ₗ[ℂ] (E.ceAlgebra B).A :=
    TensorProduct.map LinearMap.id f
  refine LeftInverse.injective (g := g) ?_
  intro z
  induction z using ceAlgebra_induction with
  | zero => simp
  | add => simp [*]
  | grain t a =>
    rw [Map.cross_formTensor, SemidirectProduct.Map.forms_id]
    change E.formTensor B t (f (m.h a)) = _
    rw [show f (m.h a) = a from DFunLike.congr_fun h a]

lemma Map.cross_range (m : E.Hom D) :
    (m.cross (.id B)).h.toLinearMap.range = D.coefficientSpan B m.h.toLinearMap.range := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using ceAlgebra_induction with
    | zero => simp
    | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | grain =>
      rw [AlgHom.toLinearMap_apply, Map.cross_formTensor]
      exact reach_formTensor B _ ⟨_, rfl⟩
  · refine reach_le B ?_
    rintro f _ ⟨x, rfl⟩
    exact ⟨E.formTensor B f x, by
      rw [AlgHom.toLinearMap_apply, Map.cross_formTensor, SemidirectProduct.Map.forms_id]; rfl⟩

lemma Map.crossing (m : E.Hom D) (inj : Injective m.h) (e : m.h.toLinearMap.range = K)
    (s : AcyclicQuotient (D.ceAlgebra B).dg.toComplex (D.coefficientSpan B K) ⊤) :
    QuasiIso (E.ceAlgebra B).dg.toComplex (D.ceAlgebra B).dg.toComplex
      (m.cross (.id B)).h.toLinearMap := by
  refine AcyclicQuotient.crossing (m.cross (.id B)).dmap.chainCompatible
    (m.cross_injective B inj) ?_
  rw [m.cross_range, e]
  exact s

end GradedEquivariantDGA

end

end OAI.CategoryTheory.GroupoidCoefficients
