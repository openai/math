module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Normal
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import all OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpreadExistence
import OAI.NumberTheory.Transcendence.Deep.Frob.LocalizedStalk
import OAI.NumberTheory.Transcendence.Groups.Affine.Incidence

/-!
# Normality under algebraically closed base change

Uses internal `extend_smooth` as in `OAI.NumberTheory.Transcendence.GeometricPeriods.Ground.Roots`
(modified finite witness step `fieldBase`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open scoped TensorProduct
open Function

variable {K A L : Type} [Field K] [CommRing A] [Field L]

open Polynomial in
private lemma normal_of_union [IsDomain A]
    (h : ∀ s : Set A, s.Finite → ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B)
      (_ : IsIntegrallyClosed B) (f : B →+* A), Injective f ∧ s ⊆ range f) :
    IsIntegrallyClosed A := by
  classical
  rw [isIntegrallyClosed_iff (FractionRing A)]
  rintro x ⟨p,m,e⟩
  obtain ⟨r,s,-,hdiv⟩ := IsFractionRing.div_surjective A x
  obtain ⟨B,_,_,_,f,hf,hsub⟩ := h _ ((p.coeffs.finite_toSet.insert s).insert r)
  obtain ⟨a,rfl⟩ := hsub (mem_insert r _)
  obtain ⟨b,rfl⟩ := hsub (mem_insert_of_mem _ (mem_insert s _))
  obtain ⟨q,rfl⟩ := (mem_lifts (f := f) p).mp ((lifts_iff_coeffs_subset_range p).mpr
    (fun _ h0 => hsub (.inr (.inr h0))))
  let i := (algebraMap A (FractionRing A)).comp f
  have hi : Injective i := (IsFractionRing.injective ..).comp hf
  let g : FractionRing B →+* FractionRing A := IsFractionRing.lift hi
  let y := algebraMap B (FractionRing B) a / algebraMap B (FractionRing B) b
  have gx : g y = x := by
    unfold y g
    rwa [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
  have e' : _root_.IsIntegral B y := by
    refine ⟨q, hf.monic_map_iff.mpr m, g.injective ?_⟩
    rw [hom_eval₂, map_zero, gx, show g.comp (algebraMap B (FractionRing B)) = i from RingHom.ext
      (IsFractionRing.lift_algebraMap (K := FractionRing B) hi)]
    rwa [eval₂_map] at e
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp e'
  refine ⟨f b, ?_⟩
  rw [← gx, ← hb]
  exact (IsFractionRing.lift_algebraMap (K := FractionRing B) hi b).symm

section Tensor

variable [Algebra K A] [Algebra K L]

private lemma tensor_inj {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {f : A →ₐ[K] R} {g : S →ₐ[K] L} (hf : Injective f) (hg : Injective g) :
    Injective (Algebra.TensorProduct.map f g) :=
  TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap hf hg

private lemma uses (x : A ⊗[K] L) :
    ∃ s : Set L, s.Finite ∧ ∀ B : Subalgebra K L, s ⊆ B →
      x ∈ range (Algebra.TensorProduct.map (AlgHom.id K A) B.val) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ i j =>
    obtain ⟨s,hs,h⟩ := i
    obtain ⟨t,ht,h'⟩ := j
    refine ⟨_,hs.union ht,fun B hb => ?_⟩
    obtain ⟨_,rfl⟩ := h B (subset_union_left.trans hb)
    obtain ⟨_,rfl⟩ := h' B (subset_union_right.trans hb)
    exact ⟨_,map_add ..⟩
  | tmul a b =>
    exact ⟨{b},finite_singleton _,fun B h => ⟨a ⊗ₜ ⟨b,h rfl⟩,
      by rw [Algebra.TensorProduct.map_tmul]; rfl⟩⟩

variable [IsAlgClosed K] [CharZero K] [IsDomain A]

private lemma tensor_domain : IsDomain (A ⊗[K] L) := by
  have := charZero_of_injective_algebraMap (algebraMap K (FractionRing A)).injective
  have : IsDomain (FractionRing A ⊗[K] L) :=
    Groups.tensor_domain_of_regular fun x h => by
      have := mem_algebraicClosure_iff.mpr h
      rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K _)] at this
      exact this
  exact (tensor_inj (f := IsScalarTower.toAlgHom K A (FractionRing A))
    (g := AlgHom.id K L) (IsFractionRing.injective ..) injective_id).isDomain _

private lemma tensor_normal [IsIntegrallyClosed A] :
    IsIntegrallyClosed (A ⊗[K] L) := by
  have : IsDomain (A ⊗[K] L) := tensor_domain
  apply normal_of_union
  intro s hs
  choose t ht h using uses (K := K) (A := A) (L := L)
  let B := Algebra.adjoin K (⋃ x ∈ s, t x)
  have : Algebra.FiniteType K B := B.fg_iff_finiteType.mp
    (Subalgebra.fg_def.mpr ⟨_,hs.biUnion (fun x _ => ht x),rfl⟩)
  obtain ⟨D,i,-,_⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread.exists_standardSmooth_extension (B := B) (K := ⊤) le_top
  have inj := tensor_inj (f := AlgHom.id K A) (g := D.val) injective_id Subtype.val_injective
  refine ⟨_,_,inj.isDomain _,Shared.isIntegrallyClosed_of_smooth A _,
    (Algebra.TensorProduct.map _ _).toRingHom, inj, fun x hx =>
      h x D (fun _ hy => i (Algebra.subset_adjoin (mem_iUnion₂.mpr ⟨_,hx,hy⟩)))⟩

end Tensor

private lemma normal_ring [CharZero K] [IsAlgClosed K]
    {C : Type} [CommRing C] [Nontrivial C]
    {f : K →+* A} {g : K →+* L} {i : A →+* C} {j : L →+* C}
    (h : RingHom.LocalizedPushout f g i j)
    (ha : IsDomain A ∧ IsIntegrallyClosed A) :
    IsDomain C ∧ IsIntegrallyClosed C := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (RingHom.tensorDesc (R := K) i j h.comm).toAlgebra
  obtain ⟨_,_⟩ := ha
  obtain ⟨M,_⟩ := h.localization
  have : IsDomain (A ⊗[K] L) := tensor_domain
  have : IsIntegrallyClosed (A ⊗[K] L) := tensor_normal
  have nz : M ≤ nonZeroDivisors _ := by
    intro x hx
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    rintro rfl
    exact (IsLocalization.map_units C (⟨_,hx⟩ : M)).ne_zero (map_zero _)
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors _ nz,
    isIntegrallyClosed_of_isLocalization _ _ nz⟩

private lemma os_e (x : Sp K) : Nonempty ((Sp K).Os x ≃+* K) := by
  rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
  exact ⟨(stalkClosedPointIso (.of K)).commRingCatIsoToRingEquiv⟩

lemma normal_bc [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{0}} {i : Y ⟶ X} {j : Y ⟶ Sp L}
    {f : X ⟶ Sp K} {g : Sp L ⟶ Sp K}
    (h : IsPullback i j f g) (p : Y)
    (ha : IsDomain (X.Os (i p)) ∧ IsIntegrallyClosed (X.Os (i p))) :
    IsDomain (Y.Os p) ∧ IsIntegrallyClosed (Y.Os p) := by
  obtain ⟨e⟩ := os_e (f (i p))
  obtain ⟨r⟩ := os_e (j p)
  let := (e.isField (Field.toIsField _)).toField
  let := (r.isField (Field.toIsField _)).toField
  have := e.toRingHom.charZero
  have := IsAlgClosed.of_ringEquiv _ _ e.symm
  exact normal_ring (h.localizedPushout_mapOs p) ha

lemma normalVar_of_qform {X : Type} [Var X] [QForm X]
    (h : ∀ x, IsDomain ((qmodel X).X.Os x) ∧ IsIntegrallyClosed ((qmodel X).X.Os x)) :
    NormalVar X :=
  fun p => normal_bc (qcart X).pb p (h _)

end OAI.AlgebraicGeometry.ZilberPink.AG
