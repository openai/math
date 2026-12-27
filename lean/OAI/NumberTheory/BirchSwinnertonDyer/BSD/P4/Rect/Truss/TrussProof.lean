module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.TrussDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Span.SpanExtend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Proof.ExactProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.WideFace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Epic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.ExactPairMore
import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Hoist by extension along trims
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Stars

universe v

namespace Truss

variable {p : Cfg} {C : Type*} [Category.{v} C]
variable {D : Type*} [Category* D] [Abelian D]
variable {s t : Scene} {F G H : p.Crew s ⥤ C}

lemma span (p : Cfg) (s : Scene) :
    Span base (p.crew s).locus (Trim s) p.span where
  pos := p.span_pos
  small := {
    valid := fun _ _ => base_valid _
    down h _ hi _ k le := ⟨p.stage.domain.habitat.down h.1 hi k le, h.2.trans (.setWind le)⟩
  }
  large := {
    valid := fun _ _ => base_valid _
    down h _ _ _ _ le := h.trans (.setWind le)
  }
  incl _ h := h.2
  cover h k := ⟨k,h⟩

abbrev first (s : Scene) : Subtype (Trim s) := ⟨_,.refl s⟩
abbrev Ship (F : p.Crew s ⥤ C) := Extension F (span p s).incl

namespace Ship

variable (E : Ship F)

def legs := (receiving E.wide (span p s).incl (first s)).map E.iso.hom

lemma represents : (legs E).Represents :=
  ((span p s).receivingUP E.subdiv (first s)).transport E.iso

def cone : Cone F where
  pt := E.wide.obj (first s)
  π := {
    app := fun i => (legs E).proj i i.property.2.le
    naturality := fun i j f =>
      (Category.id_comp _).trans ((legs E).w f i.property.2.le j.property.2.le).symm
  }

def restr (c : Cone F) : Section F (fun i => s ≤ i.val) c.pt where
  proj i _ := c.π.app i
  w f _ _ := c.w f

def isLimit : IsLimit (cone E) where
  lift c := (represents E).lift (restr c)
  fac c i := (represents E).lift_proj (restr c) i i.property.2.le
  uniq c _ k := (represents E).hom_ext (fun i _ =>
    (k i).trans ((represents E).lift_proj (restr c) i i.property.2.le).symm)

include E in
lemma preserves [Abelian C] (φ : C ⥤ D) [φ.Additive] [PreservesFiniteLimits φ] :
    PreservesLimit F φ := by
  refine preservesLimit_of_preserves_limit_cone (isLimit E) ?_
  refine (isLimit (E.post φ)).ofIsoLimit (Cone.ext (Iso.refl _) (fun i => ?_))
  erw [Iso.refl_hom, Category.id_comp]
  exact (φ.map_comp _ _).symm

section

variable [HasLimitsOfSize.{0,0} C]

def comparison : E.wide.obj (first s) ≅ limit F :=
  (isLimit E).conePointUniqueUpToIso (limit.isLimit F)

abbrev inc (i : p.Crew s) := widen (span p s).incl i

@[reassoc]
lemma comparison_π (i) :
    (comparison E).hom ≫ limit.π F i =
      E.wide.map (homOfLE i.property.2.le : first s ⟶ inc i) ≫ E.iso.hom.app i :=
  (isLimit E).conePointUniqueUpToIso_hom_comp (limit.isLimit F) i


lemma naturality (K : Ship G) (f : E.wide ⟶ K.wide) :
    (comparison E).hom ≫ limMap (E.descend K f) =
      f.app (first s) ≫ (comparison K).hom := by
  apply limit.hom_ext
  intro i
  have h : E.iso.hom.app i ≫ (E.descend K f).app i =
      f.app (inc i) ≫ K.iso.hom.app i :=
    NatTrans.congr_app (E.map_descend K f).symm i
  erw [Category.assoc, limMap_π, comparison_π_assoc, h, f.naturality_assoc,
    Category.assoc, comparison_π]

end

variable (k : Trim s t)

def trimmed : Ship (trim k ⋙ F) where
  wide := (restrict (show Trim t ≤ Trim s from fun _ h => k.trans h)).obj E.wide
  subdiv := E.subdiv.restrict _
  iso := Functor.isoWhiskerLeft (trim k) E.iso

lemma comparison_trim [HasLimitsOfSize.{0,0} C] :
    (comparison E).hom ≫ limit.pre F (trim k) =
      E.wide.map (homOfLE k.le : first s ⟶ ⟨_,k⟩) ≫ (comparison (trimmed E k)).hom := by
  apply limit.hom_ext
  intro i
  erw [Category.assoc, limit.pre_π, comparison_π, Category.assoc, comparison_π]
  exact E.wide.map_comp_assoc _ _ _


end Ship

variable [Abelian C]

lemma Rich.preserves_impl (h : Rich F)
    (φ : C ⥤ D) [φ.Additive] [PreservesFiniteLimits φ] :
    PreservesLimit F φ :=
  ((span p s).extension h.toSubdivision).elim fun E => Ship.preserves E φ

section

variable [HasLimitsOfSize.{0,0} C]

lemma Rich.trim_epi_impl (h : Rich F) (k : Trim s t) : Epi (limit.pre F (trim k)) := by
  obtain ⟨E⟩ := (span p s).extension h.toSubdivision
  have epi := ((span p s).shrink h.shrink E).2
    (homOfLE k.le : first s ⟶ ⟨_,k⟩) k.face k.root
  have : Epi ((Ship.comparison E).hom ≫ limit.pre F (trim k)) := by
    rw [Ship.comparison_trim]
    exact epi_comp _ _
  exact epi_of_epi ((Ship.comparison E).hom) _

lemma Rich.ses_impl (hF : Rich F) (hG : Subdivision G) (hH : Subdivision H)
    (f : F ⟶ G) (g : G ⟶ H) (ses : ∀ i, IsSES (f.app i) (g.app i)) :
    IsSES (limMap f) (limMap g) := by
  have h := span p s
  obtain ⟨E⟩ := h.extension hF.toSubdivision
  obtain ⟨K⟩ := h.extension hG
  obtain ⟨L⟩ := h.extension hH
  obtain ⟨f,rfl⟩ := (E.descend_bijective K (h.morphismUP K.subdiv)).2 f
  obtain ⟨g,rfl⟩ := (K.descend_bijective L (h.morphismUP L.subdiv)).2 g
  exact (Proof.widen_exact h E K L (h.shrink hF.shrink E).2 _ _ ses (first s)).of_iso
    _ _ _ (Ship.naturality E K f) (Ship.naturality K L g)

section AllRoot

variable {X : p.Plays ⥤ C} (F : FaceLimit X) {i : Finset ℝ}

omit [Abelian C] [HasLimitsOfSize.{0,0} C] in
/-- Truncate the all-root extension to trims of `s`. -/
private def allRoot (E : Extension X p.stage.valid) (s) : Ship (test X s) where
  wide := (restrict (fun _ _ => base_valid _)).obj E.wide
  subdiv := E.subdiv.restrict _
  iso := (restrict (p.crew s).ok).mapIso E.iso

private lemma project_eq (E : Extension X p.stage.valid) (s) (h : i ⊆ s.face) :
    project F s h =
      (F.wide p.stage.domain E).proj ⟨s,base_valid _⟩ h ≫ (allRoot E s).comparison.hom := by
  apply limit.hom_ext
  intro j
  erw [project_π, Category.assoc, Ship.comparison_π]
  have k := h.trans j.property.2.face.le
  exact (F.wide_proj_hom p.stage.domain E (p.hand j) k).symm.trans
    ((F.wide p.stage.domain E).proj_map_assoc
      (A := ⟨s,base_valid _⟩) (homOfLE j.property.2.le) h _).symm


lemma project_epi_impl [AB5StarOfSize.{0,0} C] (r : Regular X base)
    (s) (h : i = s.face) : Epi (project F s h.le) := by
  obtain ⟨E,epi⟩ := r.exists_epic
  rw [project_eq F E]
  have := (F.wide p.stage.domain E).epi_proj (.long E.subdiv epi) i ⟨s,base_valid _⟩ h.symm
  exact @epi_comp _ _ _ _ _ _ this (allRoot E s).comparison.hom inferInstance

lemma project_refine_impl (r : Regular X base) (h : i ⊆ s.face) (st : s ≤ t) :
    ∃ k, project F s h ≫ k = project F t (h.trans st.1) := by
  obtain ⟨E,-⟩ := r.exists_epic
  rw [project_eq F E, project_eq F E]
  refine ⟨(allRoot E s).comparison.inv ≫ E.wide.map
    (homOfLE st : (⟨s,base_valid _⟩ : Subtype base.Valid) ⟶ ⟨t,base_valid _⟩) ≫
    (allRoot E t).comparison.hom, ?_⟩
  erw [Category.assoc, Iso.hom_inv_id_assoc, FaceLimit.proj_map_assoc]

end AllRoot
end

/-! ## Essential image -/

section

variable {I : Type} [SmallCategory I] {X Y Z : I ⥤ C}
    {P L R M : I} {l : P ⟶ L} {r : P ⟶ R} {a : L ⟶ M} {b : R ⟶ M}

private lemma mv
    (pb : IsPullback (X.map l) (X.map r) (X.map a) (X.map b)) (epi : Epi (X.map a)) :
    IsSES (biprod.lift (X.map l) (X.map r)) (biprod.desc (X.map a) (-X.map b)) := by
  have h : pb.shortComplex'.ShortExact := {
    exact := pb.exact_shortComplex'
    mono_f := pb.mono_shortComplex'_f
    epi_g := show Epi (biprod.desc (X.map a) (-X.map b)) from
      epi_of_epi_fac (biprod.inl_desc (X.map a) (-X.map b))
  }
  exact h.ses

private lemma third (f : X ⟶ Y) (g : Y ⟶ Z) (ses : ∀ i, IsSES (f.app i) (g.app i))
    (sq : CommSq l r a b)
    (px : IsPullback (X.map l) (X.map r) (X.map a) (X.map b)) (ex : Epi (X.map a))
    (py : IsPullback (Y.map l) (Y.map r) (Y.map a) (Y.map b)) (ey : Epi (Y.map a)) :
    IsPullback (Z.map l) (Z.map r) (Z.map a) (Z.map b) := by
  have : IsSES (biprod.lift (Z.map l) (Z.map r)) (biprod.desc (Z.map a) (-Z.map b)) := by
    refine (ses P).nine_right ((ses _).biprod_map (ses _)) (ses _) (mv px ex) (mv py ey)
      ?_ ?_ ?_ ?_ <;> ext <;> simp
  exact ⟨sq.map Z, ⟨(sq.map Z).isLimitEquivIsLimitKernelFork.symm this.isKernel⟩⟩

end

private lemma descends (hF : Rich F) (hG : Rich G)
    (f : F ⟶ G) (g : G ⟶ H) (ses : ∀ i, IsSES (f.app i) (g.app i)) :
    Subdivision H where
  empty i e :=
    have := (ses i).epi
    (hG.empty i e).of_epi (g.app i)
  pullback c k :=
    third f g ses ⟨Subsingleton.elim _ _⟩ (hF.pullback c k)
      (hF.shrink.epic (span p s).small hF.empty _ rfl rfl)
      (hG.pullback c k) (hG.shrink.epic (span p s).small hG.empty _ rfl rfl)

variable [HasLimitsOfSize.{0,0} C]
variable (φ : D ⥤ C) [PreservesFiniteLimits φ] [φ.Full] [φ.Faithful]

lemma ess_impl (h : Subdivision F) (hh : ∀ i, φ.essImage (F.obj i)) :
    φ.essImage (limit F) := by
  obtain ⟨E⟩ := (span p s).extension h
  suffices ∀ i, φ.essImage (E.wide.obj i) from
    φ.essImage.prop_of_iso (Ship.comparison E) (this _)
  apply (span p s).induction
  · intro i
    exact φ.essImage.prop_of_iso (E.iso.app i).symm (hh i)
  · intro c k hl hr hm
    refine φ.essImage.prop_of_isLimit (E.subdiv.pullback c k).isLimit ?_
    rintro (_|(_|_))
    · exact hm
    · exact hl
    · exact hr

lemma cok_ess_impl (hF : Rich F) (hG : Rich G)
    (f : F ⟶ G) (mono : ∀ i, Mono (f.app i)) (hh : ∀ i, φ.essImage (cokernel (f.app i))) :
    φ.essImage (cokernel (limMap f)) := by
  have := NatTrans.mono_of_mono_app f
  have ses := (IsSES.cokernel f).app
  have hH := descends hF hG f (cokernel.π f) ses
  have hoist := hF.ses_impl hG.toSubdivision hH f (cokernel.π f) ses
  exact φ.essImage.prop_of_iso
    (hoist.isCokernel.coconePointUniqueUpToIso (colimit.isColimit _))
    (ess_impl φ hH (fun i => φ.essImage.prop_of_iso
      ((colimit.isColimit _).coconePointUniqueUpToIso (ses i).isCokernel) (hh i)))

end Truss
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
