module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.ConeLES
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Edge


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Socket

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex SharedCat

variable {A : Type*} [Category* A] [Abelian A]
  {X Y Z : CochainComplex A ℤ}

/-- A model up to quasi-isomorphism for the positive-shift cone. -/
structure Cofib (f : X ⟶ Y) (Z : CochainComplex A ℤ) where
  comparison : mappingCone f ⟶ Z
  qi : QuasiIso comparison

namespace Cofib
variable {f : X ⟶ Y} (c : Cofib f Z)

def arrow : Y ⟶ Z := mappingCone.inr f ≫ c.comparison

def les : ComplexLES f c.arrow :=
  have := c.qi
  (mappingCone.les f).ofIso (fun _ => Iso.refl _) (fun _ => Iso.refl _)
    (fun i => asIso (homologyMap c.comparison i))
    (by simp) (by simp [arrow, homologyMap_comp])

open mappingCone

/-- When H already sees an SES. -/
def ofShort (g : Y ⟶ Z) (h : f ≫ g = 0)
    (e : ∀ i, IsSES (homologyMap f i) (homologyMap g i)) : Cofib f Z where
  comparison := descShortComplex (ShortComplex.mk _ _ h)
  qi := by
    let a : mappingCone f ⟶ Z := descShortComplex (ShortComplex.mk _ _ h)
    refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap a i).mpr ?_⟩
    have w : homologyMap (inr f) i ≫ homologyMap a i = homologyMap g i := by
      have : inr f ≫ a = g := inr_descShortComplex (ShortComplex.mk _ _ h)
      rw [← homologyMap_comp, this]
    have := (e i).epi
    let l := mappingCone.les f
    have : Epi (homologyMap (inr f) i) := (l.exact₃ i).epi_iff.mpr
      ((l.exact₁ i).mono_iff.mp (e _).mono)
    refine ⟨(e i).desc _ (l.exact₂ i).zero, ?_, ?_⟩
    · rw [← cancel_epi (homologyMap (inr f) i), ← Category.assoc, w,
        IsSES.g_desc, Category.comp_id]
    · rw [← cancel_epi (homologyMap g i), ← Category.assoc, IsSES.g_desc,
        w, Category.comp_id]

/-- Standard cone of a truncation inclusion. -/
def truncation (X : CochainComplex A ℤ) (n : ℤ) :
    Cofib (X.ιTruncLE n) (X.truncGE (n+1)) := by
  let s := X.shortComplexTruncLE n
  have : QuasiIso (descShortComplex s) :=
    quasiIso_descShortComplex (X.shortComplexTruncLE_shortExact _)
  let w := X.shortComplexTruncLEX₃ToTruncGE n (n+1) rfl
  change Cofib s.f (X.truncGE (n+1))
  exact ⟨descShortComplex s ≫ w, inferInstance⟩

/-- When the source and target terminate at n, and cohomology in
lower degrees is unchanged: the cokernel on top cohomology. -/
def top (n : ℤ) [X.IsStrictlyLE n] [Y.IsStrictlyLE n]
    {N : A} {u : Y.homology n ⟶ N} (hu : IsSES (homologyMap f n) u)
    (hf : ∀ i < n, IsIso (homologyMap f i)) :
    Cofib f ((single A _ n).obj N) := by
  refine ofShort (Y.upperEdge n ≫ (single A _ n).map u) ?_ ?_
  · rw [← Category.assoc, upperEdge_naturality, Category.assoc, ← Functor.map_comp,
      hu.zero, Functor.map_zero, comp_zero]
  intro i
  obtain rfl | hi := eq_or_ne i n
  · refine hu.of_iso (Iso.refl _) (Iso.refl _) (singleObjHomologySelfIso ..).symm (by simp) ?_
    rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, homologyMap_comp, homologyMap_upperEdge,
      ← cancel_mono (singleObjHomologySelfIso ..).hom, Category.assoc, Category.assoc,
      singleObjHomologySelfIso_hom_naturality, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  · have : IsIso (homologyMap f i) := hi.lt_or_gt.elim (hf i) fun _ =>
      (X.isZero_of_isLE n i).isIso (Y.isZero_of_isLE n i) _
    have h := (exactAt_single_obj (.up ℤ) n N i hi).isZero_homology
    exact (IsSES.id_zero _).of_iso (Iso.refl _) (asIso (homologyMap f i)) h.isoZero.symm
      (by simp) (h.eq_of_tgt ..)

end Cofib

section
open mappingCone

variable {X' Y' Z' : CochainComplex A ℤ}

private def split (f : X ⟶ X') (i : ℤ) :
    X.X (i+1) ⊞ X'.X i ≅ (mappingCone f).X i :=
  (homotopyCofiber.XIsoBiprod f _ _ rfl).symm

@[reassoc]
private lemma inl_split (f : X ⟶ X') (i : ℤ) :
    biprod.inl ≫ (split f i).hom = inlX f i :=
  homotopyCofiber.inl_XIsoBiprod_inv f _ _ rfl

@[reassoc]
private lemma inr_split (f : X ⟶ X') (i : ℤ) :
    biprod.inr ≫ (split f i).hom = (inr f).f i :=
  homotopyCofiber.inr_XIsoBiprod_inv f _ _ rfl

private lemma split_natural (f : X ⟶ X') (g : Y ⟶ Y')
    {a : X ⟶ Y} {b : X' ⟶ Y'} (ha : f ≫ b = a ≫ g) (i : ℤ) :
    (split f i).hom ≫ (map f g a b ha).f i =
      biprod.map (a.f (i+1)) (b.f i) ≫ (split g i).hom := by
  apply biprod.hom_ext'
  · rw [inl_split_assoc, biprod.inl_map_assoc, inl_split, inlX_map]
  · rw [inr_split_assoc, biprod.inr_map_assoc, inr_split, inr_f_map]

lemma ses_cones (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'}
    (ha : f ≫ a' = a ≫ g) (hb : g ≫ b' = b ≫ h) (hx : IsSES a b) (hx' : IsSES a' b') :
    IsSES (map f g _ _ ha) (map g h _ _ hb) :=
  .of_f fun i =>
    ((hx.f (i+1)).biprod_map (hx'.f i)).of_iso _ _ _ (split_natural ..) (split_natural ..)

end

namespace Hom
variable {S T : Socket A} (a : Hom S T)

/-- The cone on K is the cone on F, via projection. -/
lemma qi_cone (hc : QuasiIso a.C) :
    QuasiIso (mappingCone.map _ _ _ _ a.kf) :=
  (ses_cones _ _ _ a.ck a.kf S.ses T.ses).les.quasiIso_g_iff.mpr
    ((mappingCone.les a.C).quasiIso_f_iff.mp hc)

def project (hc : QuasiIso a.C) (c : Cofib a.F Z) : Cofib a.K Z where
  comparison := mappingCone.map _ _ _ _ a.kf ≫ c.comparison
  qi := by
    have := a.qi_cone hc
    have := c.qi
    infer_instance

end Hom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Socket
