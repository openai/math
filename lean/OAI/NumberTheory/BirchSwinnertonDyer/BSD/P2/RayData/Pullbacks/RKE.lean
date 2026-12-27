module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Descent on a high region

Sections on charts extend from a high region by right Kan extension.
Indeed for any diagram with the ray pullback property we can, at d,
use the finite limit description bumping by sufficiently large w that
each vertex is high. For compatibility with d' ≥ d high, use another
finite bumped chart at d', with w' ≥ w, and compare there.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut

namespace RayData.Pullbacks

variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {p : T → Prop} {r : RayData I W T} {F G : T ⥤ C}

variable (h : r.Pullbacks F) (hp : ∀ᶠ d in r.high, p d)
include h hp

theorem glue {M : C} (d : T)
    (a : ∀ x, p x → d ≤ x → (M ⟶ F.obj x))
    (ha : ∀ ⦃x y⦄ hx hy g (k : x ⟶ y), a x hx g ≫ F.map k = a y hy (g.trans k.le)) :
    ∃! m : M ⟶ F.obj d, ∀ x hx (k : d ⟶ x), m ≫ F.map k = a x hx k.le := by
  obtain ⟨w,hw⟩ := (r.bump_eventually hp d).exists
  let s : Cone (r.bumpDia d w ⋙ F) :=
    { pt := M, π := {
      app := fun c => a _ (hw c) (r.bumpLeg d w c).le
      naturality := fun c e k =>
        (Category.id_comp _).trans (ha (hw c) (hw e) _ ((r.bumpDia d w).map k)).symm } }

  let m : M ⟶ F.obj d := (h.isLimit_bump d w).lift s
  have hm (c) : m ≫ F.map (r.bumpLeg d w c) = a _ (hw c) (r.bumpLeg d w c).le :=
    (h.isLimit_bump d w).fac s c
  refine ⟨m,fun x hx k => ?_, fun m' hm' => h.bump_ext w ?_⟩
  · obtain ⟨v,hv,hle⟩ := ((r.bump_eventually hp x).and (eventually_ge_atTop w)).exists
    refine h.bump_ext v (fun c => ?_)
    let u : d + r.bump c w.val ⟶ x + r.bump c v.val :=
      homOfLE (add_le_add k.le ((r.bump c).monotone' hle))
    rw [ha hx (hv c), Category.assoc, ← F.map_comp,
      show k ≫ _ = r.bumpLeg d w c ≫ u from Subsingleton.elim .., F.map_comp,
      ← Category.assoc,hm,ha (hw c) (hv c)]
  · intro c
    rw [hm,hm' _ (hw c)]

open Functor

noncomputable def isPointwiseRightKanExtension :
    (RightExtension.mk F (𝟙 (includePred p ⋙ F))).IsPointwiseRightKanExtension := by
  intro d
  let j (x) (hx : p x) (g : d ≤ x) : StructuredArrow d (includePred p) :=
    StructuredArrow.mk (homOfLE g : d ⟶ (includePred p).obj ⟨x,hx⟩)
  have lift (t : Cone (StructuredArrow.proj d (includePred p) ⋙ includePred p ⋙ F)) :=
    h.glue hp d (fun x hx g => t.π.app (j x hx g)) (by
      intro x y hx hy g k
      let f : j x hx g ⟶ j y hy (g.trans k.le) := StructuredArrow.homMk (homOfLE k.le)
      rw [show k = (includePred p).map f.right from Subsingleton.elim ..]
      exact t.w f)
  refine { lift := fun t => (lift t).choose, fac := ?_, uniq := ?_ }
  · intro t b
    change _ ≫ F.map b.hom ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact (lift t).choose_spec.1 b.right.val b.right.property b.hom
  · intro t m hm
    apply (lift t).choose_spec.2
    intro x hx f
    let b := j x hx f.le
    rw [show f = b.hom from Subsingleton.elim .., ← Category.comp_id (F.map _)]
    exact hm b

theorem isRightKanExtension : F.IsRightKanExtension (𝟙 (includePred p ⋙ F)) :=
  (h.isPointwiseRightKanExtension hp).isRightKanExtension

theorem hom_ext {a b : G ⟶ F} (e : ∀ ⦃d⦄, p d → a.app d = b.app d) :
    a = b :=
  h.nat_ext (hp.mono (fun _ hd => e hd))

noncomputable def desc (a : includePred p ⋙ G ⟶ includePred p ⋙ F) : G ⟶ F :=
  have := h.isRightKanExtension hp
  F.liftOfIsRightKanExtension (𝟙 (includePred p ⋙ F)) G a

lemma whisker_desc (a : includePred p ⋙ G ⟶ includePred p ⋙ F) :
    whiskerLeft (includePred p) (h.desc hp a) = a := by
  have := h.isRightKanExtension hp
  simpa [desc] using F.liftOfIsRightKanExtension_fac (𝟙 (includePred p ⋙ F)) G a

lemma desc_app (a : includePred p ⋙ G ⟶ includePred p ⋙ F)
    {d} (hd : p d) :
    (h.desc hp a).app d = a.app ⟨d,hd⟩ :=
  NatTrans.congr_app (h.whisker_desc hp a) ⟨d,hd⟩

lemma desc_whisker (a : G ⟶ F) :
    h.desc hp (whiskerLeft (includePred p) a) = a :=
  h.hom_ext hp (fun _ hd => h.desc_app hp _ hd)

noncomputable def descIso (k : r.Pullbacks G)
    (e : includePred p ⋙ G ≅ includePred p ⋙ F) : G ≅ F where
  hom := h.desc hp e.hom
  inv := k.desc hp e.inv
  hom_inv_id := k.hom_ext hp (fun d hd => by
    rw [NatTrans.comp_app,h.desc_app hp _ hd,k.desc_app hp _ hd]
    exact e.hom_inv_id_app _)

  inv_hom_id := h.hom_ext hp (fun d hd => by
    rw [NatTrans.comp_app,h.desc_app hp _ hd,k.desc_app hp _ hd]
    exact e.inv_hom_id_app _)

lemma descIso_app (k : r.Pullbacks G)
    (e : includePred p ⋙ G ≅ includePred p ⋙ F)
    {d} (hd : p d) :
    (h.descIso hp k e).app d = e.app ⟨d,hd⟩ :=
  Iso.ext (h.desc_app hp _ hd)

lemma extends_high (a : ∀ d, p d → (G.obj d ⟶ F.obj d))
    (ha : ∀ ⦃x y⦄ hx hy (k : x ⟶ y), G.map k ≫ a y hy = a x hx ≫ F.map k) :
    ∃! f : G ⟶ F, ∀ d hd, f.app d = a d hd := by
  let b : includePred p ⋙ G ⟶ includePred p ⋙ F :=
    { app := fun d => a d.1 d.2
      naturality := fun _ _ k => ha _ _ ((includePred p).map k) }
  exact ⟨h.desc hp b,fun _ => h.desc_app hp b,fun _ hf =>
    h.hom_ext hp (fun _ hd => (hf _ hd).trans (h.desc_app hp b hd).symm)⟩

lemma iso_high (k : r.Pullbacks G)
    (a : ∀ d, p d → (G.obj d ≅ F.obj d))
    (ha : ∀ ⦃x y⦄ hx hy (k : x ⟶ y), G.map k ≫ (a y hy).hom = (a x hx).hom ≫ F.map k) :
    ∃! e : G ≅ F, ∀ d hd, e.app d = a d hd := by
  let b : includePred p ⋙ G ≅ includePred p ⋙ F :=
    NatIso.ofComponents (fun d => a d.1 d.2) (fun k => ha _ _ ((includePred p).map k))
  exact ⟨h.descIso hp k b,fun _ => h.descIso_app hp k b,fun _ he =>
    Iso.ext (h.hom_ext hp (fun _ hd =>
      congrArg Iso.hom ((he _ hd).trans (h.descIso_app hp k b hd).symm)))⟩

omit hp in
lemma isIso_of_high (k : r.Pullbacks G) {f : G ⟶ F}
    (hi : ∀ᶠ d in r.high, IsIso (f.app d)) : IsIso f := by
  obtain ⟨e,he,_⟩ := h.iso_high hi k (fun d hd => asIso (f.app d))
    (fun _ _ _ _ u => f.naturality u)
  rw [show f = e.hom from h.hom_ext hi (fun _ hd => congrArg Iso.hom (he _ hd).symm)]
  infer_instance

end RayData.Pullbacks
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
