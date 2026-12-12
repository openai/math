import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.CategoryTheory.DGCat.ConeTriangle

/-!
Suspension and distinguished triangles in the homotopy category. Rotation preserves distinguished
triangles.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

noncomputable section

open _root_.CategoryTheory Limits
open OAI.Algebra.BigradedComplex BigradedDG
open DGCat.TwistedComplex DGCat.TwistedComplex.CountableHull
open DGCat.HomotopyCategory DGCat.HomotopyCategory.Triangles

variable (S : BundledCategory)

/-- Homotopy 00-category. -/
def HomotopyCategory : Type := Objects S.dgCategory

def ob (x : S) : S.HomotopyCategory := x

instance : SmallCategory S.HomotopyCategory :=
  inferInstanceAs (SmallCategory (Objects S.dgCategory))

instance : Preadditive S.HomotopyCategory :=
  inferInstanceAs (_root_.CategoryTheory.Preadditive (Objects S.dgCategory))

variable {S}

namespace HomotopyCategory
variable {x y z : S.HomotopyCategory}

def obj (x : S.HomotopyCategory) : S := x

def val (f : x ⟶ y) : S.cohomology x.obj y.obj := Triangles.toTotal f

def mk (f : S.cohomology x.obj y.obj) (hf : Homogeneous 0 f) : x ⟶ y := ⟨f, hf⟩

lemma gr (f : x ⟶ y) : Homogeneous 0 (val f) := f.2

lemma ext {f g : x ⟶ y} (h : val f = val g) : f = g := Subtype.ext h

lemma val_comp (f : x ⟶ y) (g : y ⟶ z) : val (f ≫ g) = val g ⋄ val f := rfl

def iso (p : S.Iso x.obj y.obj) : x ≅ y :=
  ⟨mk p.val p.degree, mk p.inv p.inv_degree, ext p.inverse_laws.2, ext p.inverse_laws.1⟩

def ofIso (p : x ≅ y) : S.Iso x.obj y.obj :=
  ⟨_, gr p.hom, _, gr p.inv,
    congrArg val p.inv_hom_id,
    congrArg val p.hom_inv_id⟩

end HomotopyCategory

variable {T : BundledCategory}

def QuasiFunctor.coh (F : S ⥤ₕ T) : S.HomotopyCategory ⥤ T.HomotopyCategory where
  obj x := T.ob (F.obj x.obj)
  map f := HomotopyCategory.mk _ (F.mapCohomology.map_degree (HomotopyCategory.gr f))
  map_id x := HomotopyCategory.ext (F.underlying.mapCohomology_one x.obj)
  map_comp f g := HomotopyCategory.ext (F.underlying.mapCohomology_mul (HomotopyCategory.val g) (HomotopyCategory.val f))

instance (F : S ⥤ₕ T) : F.coh.Additive where
  map_add {_ _ f g} := by apply HomotopyCategory.ext; exact map_add F.mapCohomology (HomotopyCategory.val f) (HomotopyCategory.val g)

open DGCat

def stepOfConeDiagram {R : DG.DGCat} {x y z : Objects R}
    {f : ChainLevel.homComplex x y} {g : ChainLevel.homComplex y z} {h : ChainLevel.homComplex z x}
    (b : GradedTriangles.ConeData (R := R) f g h) : ConeData R x y z f where
  second := g; third := h
  first_cycle := ⟨b.first_degree, b.first_closed⟩; second_cycle := ⟨b.second_degree, b.second_closed⟩; third_cycle := ⟨b.third_degree, b.third_closed⟩
  snd := b.snd; inl := b.inl; snd_degree := b.snd_degree; inl_degree := b.inl_degree
  d_snd := b.d_snd; d_inl := b.d_inl

  inl_fst := b.inl_fst; inr_snd := b.inr_snd; inr_fst := b.inr_fst; inl_snd := b.inl_snd; total := b.total

def perfectShiftData (A : DG.DGCat) : ChainShift (perfectHull A) where
  shiftObj n x := perfectHull.shift x (-n, 0)
  hom n x := (perfectHull.shiftIso x (-n, 0)).hom
  inv n x := (perfectHull.shiftIso x (-n, 0)).inv
  hom_cycle n x := ⟨(perfectHull.shiftIso x (-n, 0)).hom_degree, (perfectHull.shiftIso x (-n, 0)).hom_closed⟩
  inv_cycle n x := by
    exact (show -(-n, (0 : ℤ)) = (n, 0) by simp) ▸
      ((perfectHull A).homComplex _ _).cx.mem_cycles.mpr ⟨(perfectHull.shiftIso x (-n, 0)).inv_degree, (perfectHull.shiftIso x (-n, 0)).inv_closed⟩
  hom_inv n x := (perfectHull.shiftIso x (-n, 0)).hom_inv
  inv_hom n x := (perfectHull.shiftIso x (-n, 0)).inv_hom

def perfectConeAndShiftData (A : DG.DGCat) : HasCones (perfectHull A) where
  toChainShift := perfectShiftData A
  cone f hf := by
    obtain ⟨z, g, h, ⟨b⟩⟩ := (perfectHull.pretriangulated A).cone f hf.1 hf.2
    exact ⟨z, ⟨stepOfConeDiagram b⟩⟩
  zero := ⟨_, perfectHull.unit_zero⟩

variable (S)

class HasConesAndShifts where
  coneAndShiftData : HasCones S.dgCategory

instance : S.perf.HasConesAndShifts := ⟨perfectConeAndShiftData S.dgCategory⟩

variable [L : S.HasConesAndShifts]

instance : HasZeroObject S.HomotopyCategory :=
  ConeData.Triangulation.hasZeroObject L.coneAndShiftData

instance : HasShift S.HomotopyCategory ℤ := ConeData.hasShift L.coneAndShiftData.toCohomologyShift

instance (n : ℤ) : (shiftFunctor S.HomotopyCategory n).Additive :=
  ConeData.Triangulation.shift_additive L.coneAndShiftData n

instance : Pretriangulated S.HomotopyCategory :=
  @ConeData.Triangulation.pretriangulated _ L.coneAndShiftData
    (ConeData.Triangulation.hasZeroObject L.coneAndShiftData)

instance : IsTriangulated S.HomotopyCategory :=
  ConeData.Triangulation.triangulated L.coneAndShiftData

def suspend (n : ℤ) (x : S.HomotopyCategory) : S.ShiftedIso x.obj (x⟦n⟧).obj (-n, 0) where
  val := (L.coneAndShiftData.toCohomologyShift.hom n x).val
  inv := (L.coneAndShiftData.toCohomologyShift.inv n x).val
  gr := (L.coneAndShiftData.toCohomologyShift.hom n x).property
  grInv := by
    rw [show -(-n, (0 : ℤ)) = (n, 0) by simp]
    exact (L.coneAndShiftData.toCohomologyShift.inv n x).property
  cancel := ⟨L.coneAndShiftData.toCohomologyShift.inv_hom .., L.coneAndShiftData.toCohomologyShift.hom_inv ..⟩

lemma val_shift {x y : S.HomotopyCategory} (f : x ⟶ y) (n : ℤ) :
    HomotopyCategory.val (f⟦n⟧') = ((S.suspend n y).val ⋄ HomotopyCategory.val f ⋄
        (S.suspend n x).inv) := rfl

end

end OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

/-! Triangles on a DG category equipped with an actual `HasConesAndShifts` structure. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory Limits Pretriangulated
open OAI.Algebra.BigradedComplex BigradedDG
open DGCat

variable (S : BundledCategory) [L : S.HasConesAndShifts]
variable {x y z x' y' z' : S}

abbrev BundledCategory.suspensionIso (x : S) : S.ShiftedIso x ((S.ob x)⟦(1 : ℤ)⟧).obj (-step) :=
  S.suspend 1 (S.ob x)

def BundledCategory.tail {h : S.cohomology z x} (hh : Homogeneous step h) :
    S.ob z ⟶ (S.ob x)⟦(1 : ℤ)⟧ :=
  BundledCategory.HomotopyCategory.mk ((S.suspensionIso x).val ⋄ h)
    (neg_add_cancel step ▸ (S.suspensionIso x).gr.mul hh)

lemma BundledCategory.tail_val {h : S.cohomology z x} (hh : Homogeneous step h) :
    BundledCategory.HomotopyCategory.val (S.tail hh) = (S.suspensionIso x).val ⋄ h := rfl

def BundledCategory.triangleOfGraded {f : S.cohomology x y} {g : S.cohomology y z}
    {h : S.cohomology z x}
    (hf : Homogeneous 0 f) (hg : Homogeneous 0 g) (hh : Homogeneous step h) :
    Triangle S.HomotopyCategory :=
  Triangle.mk (X := S.ob x) (Y := S.ob y) (Z := S.ob z) (BundledCategory.HomotopyCategory.mk _ hf)
    (BundledCategory.HomotopyCategory.mk _ hg) (S.tail hh)

structure BundledCategory.Distinguished (f : S.cohomology x y) (g : S.cohomology y z)
    (h : S.cohomology z x) :
    Prop where
  gr₁ : Homogeneous 0 f
  gr₂ : Homogeneous 0 g
  gr₃ : Homogeneous step h
  dist : S.triangleOfGraded gr₁ gr₂ gr₃ ∈ distTriang S.HomotopyCategory

private lemma BundledCategory.sq {I : Type} {A : IndexedCategory I} {x y z x' y' z' : I}
    (p : A.bundled.ShiftedIso x y (-step)) (q : A.bundled.ShiftedIso x' y' (-step))
    (h : A.cohomHom z x) (h' : A.cohomHom z' x') (a : A.cohomHom x x') (c : A.cohomHom z z') :
    (q.val ⋄ a ⋄ p.inv) ⋄ p.val ⋄ h = (q.val ⋄ h') ⋄ c ↔
      a ⋄ h = h' ⋄ c := by
  rw [cohomComp_assoc, cohomComp_assoc a, ← cohomComp_assoc p.inv, p.cancel.2, id_cohomComp,
      cohomComp_assoc _ h']
  constructor
  · intro e
    have e' := congrArg (q.inv ⋄ ·) e
    dsimp only at e'
    rw [← cohomComp_assoc, ← cohomComp_assoc q.inv, q.cancel.2, id_cohomComp, id_cohomComp] at e'
    exact e'
  · intro e
    rw [e]

lemma BundledCategory.tail_sq {h : S.cohomology z x} {h' : S.cohomology z' x'}
    (hh : Homogeneous step h) (hh' : Homogeneous step h')
    (a : S.ob x ⟶ S.ob x') (c : S.ob z ⟶ S.ob z') :
    S.tail hh ≫ a⟦(1 : ℤ)⟧' = c ≫ S.tail hh' ↔
      BundledCategory.HomotopyCategory.val a ⋄ h = h' ⋄ BundledCategory.HomotopyCategory.val c := by
  rw [← (show Function.Injective BundledCategory.HomotopyCategory.val from fun _ _
        e => BundledCategory.HomotopyCategory.ext e).eq_iff]
  rw [BundledCategory.HomotopyCategory.val_comp, BundledCategory.HomotopyCategory.val_comp,
      tail_val, tail_val]
  rw [val_shift]
  exact sq (A := S.underlying) (S.suspensionIso x) (S.suspensionIso x') h h'
    (BundledCategory.HomotopyCategory.val a) (BundledCategory.HomotopyCategory.val c)

namespace BundledCategory.Distinguished
variable {S} {f : S.cohomology x y} {g : S.cohomology y z} {h : S.cohomology z x}
variable {f' : S.cohomology x' y'} {g' : S.cohomology y' z'} {h' : S.cohomology z' x'}

abbrev triangle (w : S.Distinguished f g h) := S.triangleOfGraded w.gr₁ w.gr₂ w.gr₃

lemma completeIso (w : S.Distinguished f g h) (w' : S.Distinguished f' g' h')
    (a : S.Iso x x') (b : S.Iso y y')
    (comm : b.val ⋄ f = f' ⋄ a.val) :
    ∃ c : S.Iso z z', c.val ⋄ g = g' ⋄ b.val ∧ a.val ⋄ h = h' ⋄ c.val := by
  let e :=
    isoTriangleOfIso₁₂ _ _ w.dist w'.dist (HomotopyCategory.iso a) (HomotopyCategory.iso b)
      (HomotopyCategory.ext comm)
  let c : S.ob z ≅ S.ob z' := Triangle.π₃.mapIso e
  exact ⟨HomotopyCategory.ofIso c,
    congrArg HomotopyCategory.val e.hom.comm₂,
    (S.tail_sq w.gr₃ w'.gr₃ (HomotopyCategory.iso a).hom c.hom).mp e.hom.comm₃⟩

lemma completeMorphism (w : S.Distinguished f g h) (w' : S.Distinguished f' g' h')
    (a : S.cohomology x x') (b : S.cohomology y y') (ha : Homogeneous 0 a) (hb : Homogeneous 0 b)
    (comm : b ⋄ f = f' ⋄ a) :
    ∃ c : S.cohomology z z', Homogeneous 0 c ∧ c ⋄ g = g' ⋄ b ∧ a ⋄ h = h' ⋄ c := by
  obtain ⟨c, c₂, c₃⟩ := complete_distinguished_triangle_morphism _ _
    w.dist w'.dist (HomotopyCategory.mk a ha) (HomotopyCategory.mk b hb) (HomotopyCategory.ext comm)
  exact ⟨HomotopyCategory.val c, HomotopyCategory.gr c, congrArg HomotopyCategory.val c₂,
    (S.tail_sq w.gr₃ w'.gr₃ (HomotopyCategory.mk _ ha) c).mp c₃⟩

end BundledCategory.Distinguished

variable {S}

omit L in
lemma Homogeneous.iso_square
    {f : S.cohomology x y} {f' : S.cohomology x' y'} {d} (hf : Homogeneous d f)
    (a : S.Iso x x') (b : S.Iso y y')
    (comm : b.val ⋄ f = f' ⋄ a.val) : Homogeneous d f' := by
  have g := (b.degree.mul hf).mul a.inv_degree
  rw [zero_add, add_zero, comm, cohomComp_assoc, a.inverse_laws.1, cohomComp_id] at g
  exact g

namespace BundledCategory.Distinguished
variable {f : S.cohomology x y} {g : S.cohomology y z} {h : S.cohomology z x}
variable {f' : S.cohomology x' y'} {g' : S.cohomology y' z'} {h' : S.cohomology z' x'}

lemma iso (w : S.Distinguished f g h)
    (a : S.Iso x x') (b : S.Iso y y') (c : S.Iso z z')

    (hf : b.val ⋄ f = f' ⋄ a.val)
    (hg : c.val ⋄ g = g' ⋄ b.val)
    (hh : a.val ⋄ h = h' ⋄ c.val) :
    S.Distinguished f' g' h' := by
  have H := w.gr₃.iso_square c a hh
  refine ⟨w.gr₁.iso_square a b hf, w.gr₂.iso_square b c hg, H, ?_⟩
  exact (distinguished_iff_of_iso (Triangle.isoMk w.triangle
    (S.triangleOfGraded (w.gr₁.iso_square a b hf) (w.gr₂.iso_square b c hg) H)
    (HomotopyCategory.iso a) (HomotopyCategory.iso b) (HomotopyCategory.iso c)
    (HomotopyCategory.ext hf)
    (HomotopyCategory.ext hg)
    ((S.tail_sq w.gr₃ H (HomotopyCategory.iso a).hom (HomotopyCategory.iso c).hom).mpr hh))).mp w.dist

lemma unique {g' : S.cohomology y z'} {h' : S.cohomology z' x}
    (w : S.Distinguished f g h) (w' : S.Distinguished f g' h') :
    ∃ c : S.Iso z z', c.val ⋄ g = g' ∧ h = h' ⋄ c.val := by
  obtain ⟨c, u, v⟩ := w.completeIso w' (CohomologyIso.refl ..) (CohomologyIso.refl ..)
    ((id_cohomComp f).trans (cohomComp_id f).symm)
  exact ⟨c, u.trans (cohomComp_id _), (id_cohomComp _).symm.trans v⟩

lemma isoLast {g' : S.cohomology y z'} {h' : S.cohomology z' x}
    (w : S.Distinguished f g h) (c : S.Iso z z')
    (hg : c.val ⋄ g = g') (hh : h = h' ⋄ c.val) :
    S.Distinguished f g' h' :=
  w.iso (CohomologyIso.refl ..) (CohomologyIso.refl ..) c
    ((id_cohomComp _).trans (cohomComp_id _).symm)
    (hg.trans (cohomComp_id _).symm)
    ((id_cohomComp _).trans hh)

lemma isoLastIff {g' : S.cohomology y z'} {h' : S.cohomology z' x}
    (c : S.Iso z z')
    (hg : c.val ⋄ g = g') (hh : h = h' ⋄ c.val) :
    S.Distinguished f g h ↔ S.Distinguished f g' h' := by
  refine ⟨fun w => w.isoLast c hg hh, fun w => w.isoLast c.symm ?_ ?_⟩
  · change c.inv ⋄ g' = g
    rw [←hg, ←cohomComp_assoc, c.inverse_laws.2, id_cohomComp]
  · change h' = h ⋄ c.inv
    rw [hh, cohomComp_assoc, c.inverse_laws.1, cohomComp_id]

private lemma distIff (hf : Homogeneous 0 f) (hg : Homogeneous 0 g) (hh : Homogeneous step h) :
    S.Distinguished f g h ↔ S.triangleOfGraded hf hg hh ∈ distTriang S.HomotopyCategory :=
  ⟨fun w => w.dist, fun w => ⟨hf, hg, hh, w⟩⟩

private lemma tailTurn (hf : Homogeneous 0 f)
    (e : Homogeneous step (-(f ⋄ (S.suspensionIso x).inv))) :
    S.tail e = - (HomotopyCategory.mk f hf : S.ob x ⟶ S.ob y)⟦(1 : ℤ)⟧' := by
  apply HomotopyCategory.ext

  exact map_neg (S.underlying.mul (S.suspensionIso y).val) (f ⋄ (S.suspensionIso x).inv) |>.trans
    (congrArg Neg.neg (S.val_shift (HomotopyCategory.mk f hf : S.ob x ⟶ S.ob y) 1).symm)

private lemma turnIff (hf : Homogeneous 0 f) (hg : Homogeneous 0 g) (hh : Homogeneous step h) :
    S.Distinguished f g h ↔ S.Distinguished g ((S.suspensionIso x).val ⋄ h)
      (-(f ⋄ (S.suspensionIso x).inv)) := by
  have e : Homogeneous step (-(f ⋄ (S.suspensionIso x).inv)) := by
    have r := hf.mul (S.suspensionIso x).grInv
    rw [zero_add, neg_neg] at r
    exact Submodule.neg_mem _ r
  have k : Homogeneous 0 ((S.suspensionIso x).val ⋄ h) :=
    neg_add_cancel step ▸ (S.suspensionIso x).gr.mul hh
  have eq : S.triangleOfGraded hg k e = (S.triangleOfGraded hf hg hh).rotate :=
    congrArg (fun (f : _ ⟶ (S.ob y)⟦(1 : ℤ)⟧) =>
      Triangle.mk (X := S.ob y) (HomotopyCategory.mk _ hg) (S.tail hh) f)
      (tailTurn hf e)
  rw [distIff hf hg hh, distIff hg k e, eq]
  exact rotate_distinguished_triangle _

lemma rotateIff (p : S.ShiftedIso x x' (-step))
    (hf : Homogeneous 0 f) (hg : Homogeneous 0 g) (hh : Homogeneous step h) :
    S.Distinguished f g h ↔ S.Distinguished g (p.val ⋄ h) (-(f ⋄ p.inv)) := by
  refine (turnIff hf hg hh).trans (isoLastIff ((S.suspensionIso x).compare p) ?_ ?_)
  · change (p.val ⋄ (S.suspensionIso x).inv) ⋄ _ = _
    rw [cohomComp_assoc, ←cohomComp_assoc (S.suspensionIso x).inv, (S.suspensionIso x).cancel.2,
        id_cohomComp]
  · change _ = (-(f ⋄ p.inv)) ⋄ p.val ⋄ (S.suspensionIso x).inv
    rw [map_neg, LinearMap.neg_apply, cohomComp_assoc, ←cohomComp_assoc p.inv, p.cancel.2,
        id_cohomComp]

end BundledCategory.Distinguished

open DGCat.HomotopyCategory.Triangles

lemma BundledCategory.distinguishedConeDiagram {f : S.homComplex x y} {g : S.homComplex y z}
    {h : S.homComplex z x}
    (b : GradedTriangles.ConeData (R := S.dgCategory) f g h) :
    S.Distinguished ((S.homComplex ..).cl f b.first_closed) ((S.homComplex ..).cl g b.second_closed)
      ((S.homComplex ..).cl h b.third_closed) := by
  refine ⟨(S.homComplex ..).cl_G _ b.first_degree, (S.homComplex ..).cl_G _ b.second_degree,
      (S.homComplex ..).cl_G _ b.third_degree, ?_⟩
  exact @ConeData.Triangulation.distinguished_cone _ (ConeData.Triangulation.hasZeroObject
      L.coneAndShiftData) L.coneAndShiftData _ _ _ _ (stepOfConeDiagram b)

lemma BundledCategory.exists_coneDiagram (S : BundledCategory) [L : S.HasConesAndShifts] (x y : S)
    (f : S.homComplex x y) (df : f ∈ (S.homComplex x y).G 0) (cf : (S.homComplex x y).d f = 0) :
    ∃ z, ∃ g : S.homComplex y z, ∃ h : S.homComplex z x,
      Nonempty (GradedTriangles.ConeData (R := S.dgCategory) f g h) := by
  obtain ⟨z, ⟨s⟩⟩ := L.coneAndShiftData.cone f ⟨df, cf⟩
  exact ⟨z, s.second, s.third, ⟨{
    first_degree := s.first_cycle.1, second_degree := s.second_cycle.1, third_degree := s.third_cycle.1
    first_closed := s.first_cycle.2, second_closed := s.second_cycle.2, third_closed := s.third_cycle.2
    inl := s.inl, snd := s.snd, inl_degree := s.inl_degree, snd_degree := s.snd_degree
    d_snd := s.d_snd, d_inl := s.d_inl, inr_fst := s.inr_fst, inl_fst := s.inl_fst
    inr_snd := s.inr_snd, inl_snd := s.inl_snd, total := s.total
  }⟩⟩

variable {T : BundledCategory} [T.HasConesAndShifts]

omit L in
private lemma BundledCategory.coneDiagramStrictFunctor (F : S ⥤₀ T)
    {f : S.homComplex x y} {g : S.homComplex y z} {h : S.homComplex z x}
      (b : GradedTriangles.ConeData (R := S.dgCategory) f g h) :
    T.Distinguished ((toQuasiFunctor F).mapCohomology ((S.homComplex ..).cl f b.first_closed))
      ((toQuasiFunctor F).mapCohomology ((S.homComplex ..).cl g b.second_closed))
      ((toQuasiFunctor F).mapCohomology ((S.homComplex ..).cl h b.third_closed)) := by
  rw [toQuasiFunctor_cohomology, toQuasiFunctor_cohomology, toQuasiFunctor_cohomology]
  exact distinguishedConeDiagram (GradedTriangles.mapConeData F b)

private lemma BundledCategory.exists_pair (F : S ⥤₀ T) {f : S.cohomology x y}
    (hf : Homogeneous 0 f) :
    ∃ z, ∃ g : S.cohomology y z, ∃ h : S.cohomology z x,
      S.Distinguished f g h ∧ T.Distinguished ((toQuasiFunctor F).mapCohomology f)
        ((toQuasiFunctor F).mapCohomology g) ((toQuasiFunctor F).mapCohomology h) := by
  rw [← hf.representative.class_eq]
  obtain ⟨z, g, h, ⟨b⟩⟩ :=
    S.exists_coneDiagram x y _ hf.representative.degree hf.representative.closed
  exact ⟨z, _, _, distinguishedConeDiagram b, coneDiagramStrictFunctor F b⟩

variable {f : S.cohomology x y} {g : S.cohomology y z} {h : S.cohomology z x}

lemma BundledCategory.Distinguished.strictFunctor (F : S ⥤₀ T) (w : S.Distinguished f g h) :
    T.Distinguished ((toQuasiFunctor F).mapCohomology f) ((toQuasiFunctor F).mapCohomology g)
      ((toQuasiFunctor F).mapCohomology h) := by
  obtain ⟨z', g', h', u, v⟩ := exists_pair F w.gr₁
  obtain ⟨c, hg, hh⟩ := u.unique w
  exact v.isoLast (c.map (toQuasiFunctor F))
    (((toQuasiFunctor F).mapCohomology_mul ..).symm.trans (congrArg (toQuasiFunctor F).mapCohomology hg))
    ((congrArg (toQuasiFunctor F).mapCohomology hh).trans ((toQuasiFunctor F).mapCohomology_mul ..))

lemma BundledCategory.Distinguished.strictFunctor_iff (F : S ⥤₀ T)
    (ff : (toQuasiFunctor F).FullyFaithful) :
    T.Distinguished ((toQuasiFunctor F).mapCohomology f) ((toQuasiFunctor F).mapCohomology g)
      ((toQuasiFunctor F).mapCohomology h) ↔
      S.Distinguished f g h := by
  refine ⟨fun w => ?_, fun w => w.strictFunctor F⟩
  obtain ⟨z', g', h', u, v⟩ :=
    exists_pair F ((toQuasiFunctor F).mapCohomology.reflects_degree (ff x y).1 w.gr₁)

  obtain ⟨c, hg, hh⟩ := v.unique w
  have eq : (toQuasiFunctor F).mapCohomology (c.lift ff).val = c.val :=
    (toQuasiFunctor F).mapCohomology.apply_inv (ff z' z) c.val
  refine u.isoLast (c.lift ff) ((ff ..).1 ?_) ((ff ..).1 ?_)
  · rw [QuasiFunctor.mapCohomology_mul, eq, hg]
  · rw [QuasiFunctor.mapCohomology_mul, eq, hh]

end

end OAI.CategoryTheory.BigradedDG.Morita
