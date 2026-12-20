module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Jac

/-! # Factorization of morphisms constant on closed fibers. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open Scheme Hom

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Scheme.{0}}

lemma affine_of_closed (π : X ⟶ Sp R) [UniversallyClosed π]
    (h : ∀ s : Sp R, IsClosed {s} → ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x, π x = s → x ∈ U) :
    IsAffine X := by
  suffices IsAffineHom π from isAffine_of_isAffineHom π
  apply isAffineHom_of_forall_exists_isAffineOpen
  let U : Set (Sp R) := {s | ∃ V, s ∈ V ∧ IsAffineOpen V ∧ IsAffineOpen (π ⁻¹ᵁ V)}
  refine Jac.open_test (𝟙 (Sp R)) (U := U) (isOpen_iff_forall_mem_open.mpr ?_) ?_
  · rintro s ⟨V,hV,ha,hb⟩
    exact ⟨V,fun _ ht => ⟨V,ht,ha,hb⟩, V.2,hV⟩
  · intro s hs
    obtain ⟨W,ha,hW⟩ := h s (by simpa using hs)
    let V : (Sp R).Opens := ⟨_, (π.isClosedMap _ W.2.isClosed_compl).isOpen_compl⟩
    have hs : s ∈ V := fun ⟨x,hx,ex⟩ => hx (hW x ex)
    obtain ⟨f,hf,h'⟩ := (isAffineOpen_top (Sp R)).exists_basicOpen_le
      (V := V) ⟨s,hs⟩ trivial
    refine ⟨_, h', (isAffineOpen_top _).basicOpen f, ?_⟩
    have hw : π ⁻¹ᵁ (Sp R).basicOpen f ≤ W := fun x hx => by
      by_contra h
      exact hf (show π x ∈ _ from hx) ⟨x,h,rfl⟩
    rw [← inf_eq_right.mpr hw, π.preimage_basicOpen, ← basicOpen_res _ _ (homOfLE (show W ≤ π ⁻¹ᵁ ⊤ from le_top)).op]
    exact ha.basicOpen _

lemma rigidity (f : X ⟶ Y) (π : Y ⟶ Sp R) [IsProper (f ≫ π)] [IsProper π]
    (b : Bijective (f ≫ π).appTop)
    (h : ∀ s : Sp R, IsClosed {s} → ∃ y : Y, ∀ x, π (f x) = s → f x = y) :
    ∃ e : Sp R ⟶ Y, e ≫ π = 𝟙 _ ∧ (f ≫ π) ≫ e = f := by
  have := IsProper.of_comp f π
  let q := f.imageι ≫ π
  have : AlgebraicGeometry.Surjective f.toImage := by infer_instance
  have : IsAffine f.image := affine_of_closed q (by
    intro s hs
    obtain ⟨y,hy⟩ := h s hs
    obtain ⟨U,hU,hUy,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      Y.isBasis_affineOpens (show y ∈ (⊤ : Y.Opens) from trivial)
    refine ⟨_, (show IsAffineOpen U from hU).preimage f.imageι, ?_⟩
    intro z hz
    obtain ⟨x,rfl⟩ := f.toImage.surjective z
    change f.imageι (f.toImage x) ∈ U
    rw [← Hom.comp_apply, toImage_imageι, hy x (by simpa only [q, ← Hom.comp_apply,toImage_imageι_assoc] using hz)]
    exact hUy)
  have : IsIso (f ≫ π).appTop := (ConcreteCategory.isIso_iff_bijective _).mpr b
  let p' := Spec.map (f ≫ π).appTop
  let i := Spec.map f.toImage.appTop
  refine ⟨(Sp R).toSpecΓ ≫ inv p' ≫ i ≫ f.image.isoSpec.inv ≫ f.imageι, ?_, ?_⟩
  · subst i p'
    simp only [Category.assoc]
    rw [← isoSpec_inv_naturality, ← Category.assoc (Spec.map _) (Spec.map _),
      ← Spec.map_comp, ← comp_appTop, toImage_imageι_assoc, IsIso.inv_hom_id_assoc]
    exact (Sp R).isoSpec.hom_inv_id
  · subst i p'
    rw [toSpecΓ_naturality_assoc, IsIso.hom_inv_id_assoc, ← toSpecΓ_naturality_assoc,
      show f.image.toSpecΓ = f.image.isoSpec.hom from rfl, Iso.hom_inv_id_assoc,
      toImage_imageι]

lemma Jac.constant {p : R →+* S} (h : Jac p)
    {V W : SchFT R} [IsProper V.π] [IsProper W.π] (b : Bijective V.π.appTop)
    (f : V ⟶ W) (z : Sp S ⟶ W.X)
    (e : ∀ {T : Type} [CommRing T] (s : (Sp S).pt T) (x : V.pt ((Sp.map p).pt s)),
      (f.pt x).val = z.pt s) :
    ∃ c : SFT.base _ ⟶ W, f = V.toBase ≫ c := by
  have : IsProper (f.hom ≫ W.π) := by rw [f.over]; infer_instance
  obtain ⟨i,hi,he⟩ := rigidity f.hom W.π (by rw [f.over]; exact b) (by
    intro s hs
    obtain ⟨t,et⟩ := h.factorPt ((Sp R).ptRes s) (by simpa)
    refine ⟨z t.support, fun x hx => ?_⟩
    let r := V.π.pt (V.X.ptRes x)
    have hr : r.support = s := by simpa [r, ← Hom.comp_apply, f.over] using hx
    obtain ⟨t',et'⟩ := h.factorPt r (hr ▸ hs)
    have : t'.support = t.support := by
      have := h.closed
      apply (Sp.map p).isClosedEmbedding.injective
      simpa [← pt.support_pt, ← et, ← et']
    simpa [this] using congrArg pt.support (show f.hom.pt (V.X.ptRes x) = _ from e t' ⟨V.X.ptRes x,et'⟩))
  exact ⟨⟨i,hi⟩, SFT.Hom.ext (by rw [f.over] at he; exact he.symm)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
