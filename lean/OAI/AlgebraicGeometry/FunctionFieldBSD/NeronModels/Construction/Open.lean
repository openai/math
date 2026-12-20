module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Model
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-! Smooth open part of a model. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {A : AGp (Sp B.K)} {X : SFT B.X}

abbrev sm (X : SFT B.X) : SFT B.X := X.openSub X.π.smoothLocus
abbrev inc (X : SFT B.X) : sm X ⟶ X := X.openImm X.π.smoothLocus

lemma smooth_sm : Smooth (sm X).π := by
  change Smooth (X.π.smoothLocus.ι ≫ X.π)
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,
    ← Scheme.Hom.preimage_smoothLocus_eq]
  simp

lemma lift_inc {R : Type} [CommRing R] [IsLocalRing R] {s : B.X.pt R}
    (x : X.pt s) (hx : X.π.SmoothAt (loc x)) :
    ∃ y, (inc X).pt y = x := by
  obtain ⟨z,e⟩ := (x.val.mem_range_pt_iff (inc X).hom).mpr
    ⟨⟨_,hx.formal⟩,rfl⟩
  exact ⟨⟨z,by rw [← (inc X).over, Scheme.pt.pt_comp,e,x.property]⟩, Subtype.ext e⟩

namespace Model

variable [Smooth A.alg.π]

lemma smooth (m : Model A X) (a : A.alg.X) : X.π.SmoothAt (m.hom a) := by
  have : SurjectiveOnStalks B.η.hom := inferInstanceAs (SurjectiveOnStalks
    (B.X.fromSpecStalk (genericPoint B.X)))
  exact (A.alg.π.smoothAt a).of_baseChange_bijective m.pb
    (B.η.hom.bijective_mapOs_flat _) (X.π.fpAt _)

lemma smooth_horizontal (m : Model A X) {x : X.X}
    (h : X.π x = genericPoint B.X) : X.π.SmoothAt x := by
  obtain ⟨a,rfl,_⟩ := Scheme.exists_preimage_of_isPullback m.pb x default
    (by rw [B.η_apply,h])
  exact m.smooth a

lemma exists_sm (m : Model A X) :
    ∃ n : Model A (sm X), n.hom ≫ (inc X).hom = m.hom := by
  let j := IsOpenImmersion.lift (inc X).hom m.hom
    (Set.range_subset_iff.mpr fun a => ⟨⟨_,(m.smooth a).formal⟩,rfl⟩)
  have e : j ≫ (inc X).hom = m.hom := IsOpenImmersion.lift_fac ..
  refine ⟨⟨⟨j,?_⟩⟩, e⟩
  rw [← (inc X).over]
  have : IsPullback j (𝟙 _) (inc X).hom m.hom :=
    .of_vert_isIso_mono ⟨by rw [e,Category.id_comp]⟩
  simpa using this.paste_vert m.pb

end Model
end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
