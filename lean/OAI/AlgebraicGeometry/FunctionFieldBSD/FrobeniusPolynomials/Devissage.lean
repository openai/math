module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Compactify

/-!
# Dévissage of smooth varieties

Given an open–closed criterion and knowledge on projectives, obtain a property of
all smooth varieties of pure dimension. Uses resolution over perfect fields of
positive characteristic.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k]

local notation "D" => SmoothOfRelativeDimension

structure Devissage (P : SchFT k → ℕ → Prop) : Prop where
  projective {X d} (hd : D d X.π) [IsProjective X.π] : P X d
  step {X Y U : SchFT k} {d e} (hd : D d X.π) (he : D e Y.π) (hu : D d U.π) (le : e ≤ d)
      (t : Y ⟶ X) [IsClosedImmersion t.hom] (j : U ⟶ X) [IsOpenImmersion j.hom]
      (w : Set.range j.hom = (Set.range t.hom)ᶜ) : P Y e → (P X d ↔ P U d)

namespace Devissage

variable {P : SchFT k → ℕ → Prop} (h : Devissage P)
variable {X U : SchFT k} {d : ℕ}

private lemma dim (hd : D d X.π) (j : U ⟶ X) [IsOpenImmersion j.hom] : D d U.π := by
  rw [← j.over, ← zero_add d]
  infer_instance

include h in
private lemma empty (hd : D d X.π) [IsEmpty X.X] : P X d :=
  have := IsProjective.of_isClosedImmersion X.π
  h.projective hd

variable [PerfectField k]

open Scheme.Hom

private lemma patch (Z : SchFT k) [IsReduced Z.X] {z : Z.X} (hz : IsMax z) :
    ∃ W : Z.X.Opens, z ∈ W ∧ D (Z.π.rdim z) (Z.openSub W).π ∧
      IsIntegral (Z.openSub W).X ∧ IsAffine (Z.openSub W).X := by
  have hs := Z.π.smoothAt_of_isMax hz
  have hnh : closure {z} ∈ nhds z := mem_interior_iff_mem_nhds.mp <|
    (Scheme.mem_interior_closed_iff isClosed_closure).mpr fun _ h =>
      specializes_iff_mem_closure.mp (hz h)
  obtain ⟨V, sub, o, vz⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hnh (hs.eventually.and hs.eventually_rdim))
  obtain ⟨W, aff, wz, hW⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V, o⟩) vz
  refine ⟨W, wz, smoothOfRelativeDimension_iff_rdim.mpr ⟨smooth_iff_forall_smoothAt.mpr
    (fun y => (W.ι.smoothAt y).comp (sub (hW y.2)).2.1), fun y => ?_⟩, ?_, aff⟩
  · exact ((W.ι.smoothAt y).rdim_comp (sub (hW y.2)).2.1).trans <| by
      rw [rdim_of_etale, zero_add]
      exact (sub (hW y.2)).2.2
  · have e : closure (W : Set Z.X) = closure {z} :=
      (closure_minimal (fun _ h => (sub (hW h)).1) isClosed_closure).antisymm
        (closure_mono (Set.singleton_subset_iff.mpr wz))
    have : IrreducibleSpace ↥(W : Scheme) :=
      isIrreducible_iff_irreducibleSpace.mp (isIrreducible_iff_closure.mp
        (by rw [e]; exact isIrreducible_singleton.closure))
    exact isIntegral_of_irreducibleSpace_of_isReduced W

-- cf. OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
lemma range_pullback {A B C T : Scheme.{0}} {a : T ⟶ A} {b : T ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (pb : IsPullback a b f g) :
    Set.range a = f ⁻¹' Set.range g := by
  rw [← Scheme.Pullback.range_fst, ← pb.isoPullback_inv_fst]
  exact (pb.isoPullback.inv.surjective.range_comp a).symm

include h
open Scheme.IdealSheafData

private lemma exchange (hd : D d X.π) (O : X.X.Opens)
    (good : ∀ x ∉ O, ∀ (Y : SchFT k) (e : ℕ), e ≤ d → (e = d → IsMax x) →
      D e Y.π → IsIntegral Y.X → IsAffine Y.X → P Y e)
    (j : U ⟶ X) [IsOpenImmersion j.hom] (r : Set.range j.hom = O) :
    P X d ↔ P U d := by
  induction O using (wellFounded_gt (α := X.X.Opens)).induction generalizing U with
  | h O ih =>
    let I := vanishingIdeal (TopologicalSpace.Closeds.mk _ O.isOpen.isClosed_compl)
    let Z := X.closedSub I
    let i : Z ⟶ X := X.closedImm I
    have w : Set.range i.hom = (O : Set X.X)ᶜ := I.range_subschemeι.trans
      (coe_support_vanishingIdeal _)
    rcases isEmpty_or_nonempty Z.X with _|⟨⟨z0⟩⟩
    · have hz : D d Z.π := ⟨isEmptyElim⟩
      exact h.step hd hz (dim hd j) le_rfl i j (by rw [r,w,compl_compl]) (h.empty hz)
    obtain ⟨z, hz, -⟩ := Scheme.component_iff.mp
      (irreducibleComponent_mem_irreducibleComponents z0)
    have : IsReduced Z.X := inferInstanceAs (IsReduced I.subscheme)
    let e := Z.π.rdim z
    have dim_eq : (d : ℕ∞) = e + Order.coheight (i.hom z) := by
      obtain ⟨sm, he⟩ := smoothOfRelativeDimension_iff_rdim.mp hd
      rw [← he (i.hom z), rdim_eq, height_of_isClosedImmersion,
        ← (Z.π.smoothAt_of_isMax hz).rdim_eq_of_isMax hz]
    have le : e ≤ d := by
      rw [← Nat.cast_le (α := ℕ∞), dim_eq]
      exact le_self_add
    have mx (eq : e = d) : IsMax (i.hom z) := by
      rw [eq] at dim_eq
      rw [← Order.coheight_eq_zero]
      simpa using dim_eq.symm
    obtain ⟨W, wz, dimW, int, aff⟩ := patch Z hz
    obtain ⟨s, os, hs⟩ := i.hom.isEmbedding.isInducing.isOpen_iff.mp W.isOpen
    let V := O ⊔ (⟨s, os⟩ : X.X.Opens)
    have no (y) : i.hom y ∉ O := w.le ⟨y, rfl⟩
    have ew : i.hom ⁻¹ᵁ V = W := by
      ext y
      exact ⟨fun h => hs.le (h.resolve_left (no y)), fun h => Or.inr (hs.ge h)⟩
    subst W
    have lt : O < V := ⟨le_sup_left, fun le => no z (le wz)⟩
    apply (ih V lt (fun x hx => good x (fun h => hx (lt.le h)))
      (X.openImm V) V.range_ι).trans
    let t := i.openSub _ V le_rfl
    have pb := i.isPullback_openSub V
    have : IsClosedImmersion t.hom := MorphismProperty.of_isPullback pb.flip inferInstance
    let j' := j.openLift V fun y _ => lt.le (r.le ⟨y,rfl⟩)
    have fac : j'.hom ≫ V.ι = j.hom := congrArg SFT.Hom.hom (j.openLift_imm _ _)
    have : IsOpenImmersion (j'.hom ≫ V.ι) := by rw [fac]; infer_instance
    have := IsOpenImmersion.of_comp j'.hom V.ι
    refine h.step (dim hd (X.openImm V)) dimW (dim hd j) le t j' ?_
      (good (i.hom z) (no z) _ e le mx dimW int aff)
    rw [range_pullback pb, w, Set.preimage_compl, compl_compl, ← r, ← fac]
    change _ = V.ι ⁻¹' Set.range (V.ι ∘ j'.hom)
    rw [Set.range_comp, Set.preimage_image_eq _ V.ι.isOpenEmbedding.injective]

variable [Resolution.Available]

private lemma affine (pos : 0 < ringChar k) (hd : D d X.π)
    [IsIntegral X.X] [IsAffine X.X] : P X d := by
  induction d using Nat.strong_induction_on generalizing X with
  | h d ih =>
    obtain ⟨sm, r⟩ := smoothOfRelativeDimension_iff_rdim.mp hd
    have := IsQuasiProjective.of_affine X.π
    obtain ⟨Y, i, p, _, _, hp, _, _, w⟩ := Resolution.smooth_compactify pos X.π
    let x := Classical.ofNonempty (α := X.X)
    have := IsProjective.isProper p
    have : IsSFT p := {}
    let T : SchFT k := ⟨Y, p⟩
    let j : X ⟶ T := ⟨i,w⟩
    have : IsProjective T.π := hp
    have : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion i)
    have hT : D d T.π := by
      change D d p
      apply smoothOfRelativeDimension_iff_rdim.mpr
      refine ⟨inferInstance, fun y => ?_⟩
      rw [p.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace y (i x),
        ← r x, ← w, rdim_comp, rdim_of_etale i, zero_add]
    refine (h.exchange hT i.opensRange ?_ j rfl).mp (h.projective hT)
    intro y hy Z e le mx he _ _
    have lt := le.lt_of_ne (fun eq => hy <| Specializes.mem_open
      (Specializes.trans (mx eq (genericPoint_specializes (y : Y))) (genericPoint_specializes (i x)))
      i.opensRange.isOpen ⟨x,rfl⟩)
    exact ih _ lt he

theorem smooth (pos : 0 < ringChar k) (hd : D d X.π) : P X d :=
  have : IsEmpty (X.openSub ⊥).X := ⟨fun x => x.2⟩
  (h.exchange hd ⊥ (fun _ _ _ _ _ _ he _ _ => h.affine pos he) (X.openImm ⊥)
    (Scheme.Opens.range_ι _)).mpr (h.empty (dim hd (X.openImm ⊥)))

end Devissage
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
