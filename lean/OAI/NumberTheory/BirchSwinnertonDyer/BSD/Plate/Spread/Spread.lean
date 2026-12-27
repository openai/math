module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Classify
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryBoundary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadEmbedding

/-!
# Descending projective families and boundaries
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

open Filter

variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}

variable {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]

namespace Spread

open QP RingNet
variable {D : RingNet I S} {c : R →+* S} (d : D.Base c)


lemma fp (X : QP R) : X.space.FP := ⟨inferInstance,inferInstance,inferInstance⟩

lemma proj (D : RingNet I S) (B : QP S) (p : B.Proj) :
    ∀ᶠ i in atTop, ∃ X : QP (D.obj i), X.Proj ∧ Nonempty (X.bc (D.ι i) ≅ B) := by
  obtain ⟨i,A,f,⟨g⟩⟩ := D.descend_obj B.space (fp _)
  obtain ⟨J,_,z,hz⟩ := p.exists_closed
  have := (Sch.isIso_scheme_iff g.hom).mpr inferInstance
  have sm : Smooth (A.bc (D.ι i)).scheme.hom := by rw [← Over.w g.hom.scheme]; infer_instance
  have emb : IsClosedImmersion (g.hom ≫ z.hom).scheme.left := by
    rw [Sch.scheme_comp, Over.comp_left]; infer_instance
  apply Base.eventually_tail (i := i)
  filter_upwards [spreadable_smooth.obj (D.tailBase i) f sm,
    spreadable_isClosedImmersion.eventually_hom (D.tailBase i) f
      (fp (ps _ J)) _ emb] with j hj ej
  obtain ⟨u,hu,-⟩ := ej
  let X := (ps _ J).ofClosed u hj
  have h : Nonempty ((X.bc (D.ι j.val)).space ≅ B.space) := by
    change Nonempty (A.bc ((D.ι _).comp (D.map j.le)) ≅ B.space)
    rw [D.ι_map]
    exact ⟨g⟩
  refine ⟨X,?_,⟨isoMk h.some⟩⟩
  let v : X ⟶ ps _ J := ⟨u⟩
  have : IsClosedImmersion v.hom.scheme.left := hu
  exact (ps_proj _ _).of_proper v

variable {J : Type} [Finite J]

lemma cross_iff (C : J → Cut X.space) (a : R →+* S) :
    Cross (fun j => (C j).bc a) ↔
      X.space.bcProj a ⁻¹ᵁ ⊤ ≤ X.space.bcProj a ⁻¹ᵁ Cut.crossLocus C := by
  constructor
  · intro h p _
    obtain ⟨_,_,_,x,rfl⟩ := Sch.exists_support_field p
    rw [Scheme.Hom.mem_preimage, Sch.support_bc, Cut.mem_crossLocus]
    exact h.atPt x
  · refine fun h => ⟨?_⟩
    intro _ _ _ x
    have hx := h (show (X.space.bc a).support x ∈ _ from True.intro)
    rw [Scheme.Hom.mem_preimage, Sch.support_bc, Cut.mem_crossLocus] at hx
    exact hx

lemma cross (C : J → Cut X.space) (h : Cross (fun j => (C j).bc c)) :
    ∀ᶠ i in atTop, Cross (fun j => (C j).bc (d.of i)) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.space.scheme.hom
  exact (d.eventually_le_open _ _ isCompact_univ ((cross_iff C _).mp h)).mono
    fun i => (cross_iff _ _).mpr


omit [Finite J] in
def Matches (X : QP R) (C : J → Cut X.space) (Y : QP R) (C' : J → Cut Y.space) : Prop :=
  ∃ g : Y ≅ X, ∀ j, Nonempty ((C' j).Iso ((C j).pull g.hom.hom))

omit [Finite J] in
lemma Matches.cross {C : J → Cut X.space} {C' : J → Cut Y.space}
    (h : Matches X C Y C') (s : Cross C) : Cross C' := by
  obtain ⟨g,hg⟩ := h
  exact (s.pull g.hom.hom).iso fun j => (hg j).some.symm

variable {B : QP S}

omit [Finite J] in
lemma matches_bc {Z : J → QP R} (c₀ : ∀ j, Cut (Z j).space)
    (C : J → Cut B.space) (i : T →+* S) (e : i.comp b = c)
    (v : ∀ j, X.space.bc b ⟶ (Z j).space.bc b)
    (h : Matches B C (X.bc c) (fun j => ((c₀ j).bc c).pull ((v j).bcMap i e))) :
    Matches B C ((X.bc b).bc i) (fun j => (((c₀ j).bc b).pull (v j)).bc i) := by
  subst c
  exact h


lemma eventually_matches (g : X.bc c ≅ B) (C : J → Cut B.space) :
    ∀ᶠ i in atTop, ∃ C' : J → Cut (X.bc (d.of i)).space,
      Matches B C ((X.bc (d.of i)).bc (D.ι i)) (fun j => (C' j).bc (D.ι i)) := by
  choose Z c₀ u hu using fun j => classify_cut c ((C j).pull g.hom.hom)
  filter_upwards [eventually_all.mpr (fun j =>
    d.eventually_hom (X := X.space) (Y := (Z j).space) (u j).hom)] with i hi
  choose v hv using hi
  exact ⟨_,matches_bc c₀ C _ (d.ι_of i) v ⟨g,fun j => by dsimp only; rw [hv]; exact hu j⟩⟩

lemma pair_pre (D : RingNet I S) (p : B.Proj) (C : J → Cut B.space) :
    ∀ᶠ i in atTop, ∃ (X : QP (D.obj i)) (C' : J → Cut X.space), X.Proj ∧
      Matches B C (X.bc (D.ι i)) (fun j => (C' j).bc (D.ι i)) := by
  obtain ⟨i,X,h,⟨g⟩⟩ := (proj D _ p).exists
  apply Base.eventually_tail (i := i)
  filter_upwards [eventually_matches (D.tailBase i) g C] with k hk
  obtain ⟨C',h'⟩ := hk
  exact ⟨_,C',h.bc _,h'⟩


lemma pair (D : RingNet I S) (p : B.Proj) (C : J → Cut B.space) (s : Cross C) :
    ∀ᶠ i in atTop, ∃ (X : QP (D.obj i)) (C' : J → Cut X.space), X.Proj ∧ Cross C' ∧
      Matches B C (X.bc (D.ι i)) (fun j => (C' j).bc (D.ι i)) := by
  obtain ⟨i,X,C',h,h'⟩ := (pair_pre D p C).exists
  apply Base.eventually_tail (i := i)
  filter_upwards [cross (D.tailBase i) C' (h'.cross s)] with k hk
  refine ⟨_,_,h.bc _,hk,?_⟩
  change Matches B C (X.bc ((D.ι _).comp (D.map k.le)))
    (fun j => (C' j).bc ((D.ι _).comp (D.map k.le)))
  rwa [D.ι_map]

end Spread
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
