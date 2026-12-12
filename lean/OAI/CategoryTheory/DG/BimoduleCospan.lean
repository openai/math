import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.LiftComparison.Connectedness
import OAI.CategoryTheory.DG.MatchingAcyclicity
import OAI.CategoryTheory.DG.ModuleLocalization
import OAI.CategoryTheory.DG.PresheafModels
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.CategoryTheory.DG.SimplicialHomotopy.LocalSystems
import OAI.CategoryTheory.DG.StrictSpan
import OAI.CategoryTheory.DG.TotalKernel.Collage

/-!
Localizing the collage of a representing bimodule gives a strict right roof. Coherence of derived
endomorphisms implies connectivity of the category of such roofs.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open Limits

variable {C : Type*} [Category* C] [Relative C]

structure DerivedRepresentatives (x : C) where
  y : C
  e : Ho.of x ≅ Ho.of y

namespace DerivedRepresentatives

variable {x : C}

@[ext]
structure Hom (a b : DerivedRepresentatives x) where
  f : a.y ⟶ b.y
  comm : a.e.hom ≫ ho f = b.e.hom

instance : Category (DerivedRepresentatives x) where
  Hom := Hom
  id _ := ⟨𝟙 _, by rw [ho_id, comp_id]⟩
  comp f g := ⟨f.f ≫ g.f, by rw [ho_comp, ← assoc, f.comm, g.comm]⟩
  id_comp f := Hom.ext (id_comp f.f)
  comp_id f := Hom.ext (comp_id f.f)
  assoc f g h := Hom.ext (assoc f.f g.f h.f)

def forget (x : C) : DerivedRepresentatives x ⥤ C where
  obj := y
  map f := f.f

def center (x : C) : DerivedRepresentatives x := ⟨x, .refl _⟩

variable (x) (I : Type) [SmallCategory I]

def spread :
    DerivedRepresentatives ((const I).obj x) ⥤ (I ⥤ DerivedRepresentatives x) where
  obj a := {
    obj i := ⟨a.y.obj i, (hoEval i).functor.mapIso a.e⟩
    map f := ⟨a.y.map f, by
      have k := hoEval_natural f a.e.hom
      erw [const_obj_map, ho_id x, id_comp] at k
      exact k⟩
    map_id i := Hom.ext (a.y.map_id i)
    map_comp f g := Hom.ext (a.y.map_comp f g)
  }
  map {a b} f := {
    app i := ⟨f.f.app i, by
      have k := congrArg (hoEval i).map f.comm
      rw [HoAction.comp, hoEval_ho] at k
      exact k⟩
    naturality i j g := Hom.ext (f.f.naturality g)
  }
  map_id _ := NatTrans.ext (funext fun _ => Hom.ext rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => Hom.ext rfl)

variable {x} {I}
variable [HasCofFactorization C] [CofCategory C] [HasColimitsOfSize.{0, 0} C]

lemma centered (a : DerivedRepresentatives x) : Zigzag (center x) a := by
  obtain ⟨A, p, B, g, q, wp, wq, h⟩ := cofibrationAxioms.zig a.e.hom
  let b : DerivedRepresentatives x := ⟨A, wp.isoHo.symm⟩
  let c : DerivedRepresentatives x := ⟨B, a.e ≪≫ wq.isoHo⟩
  have hb : Zigzag (center x) b := .of_inv ⟨p, wp.isoHo.inv_hom_id⟩
  have hc : Zigzag c a := .of_inv ⟨q, rfl⟩
  refine hb.trans ((show Zigzag b c from .of_hom ⟨g, ?_⟩).trans hc)
  rw [← h, ← wp.isoHo_hom]
  exact Iso.inv_hom_id_assoc ..

theorem diagramConnected (h : LiftsCones x x) : DiagramConnected (DerivedRepresentatives x) := by
  refine ⟨⟨center x⟩, ?_⟩
  intro I _
  have conn (Y : I ⥤ DerivedRepresentatives x) :
      Zigzag ((spread x I).obj (center _)) Y := by
    obtain ⟨e, he⟩ := h (Y ⋙ forget x) (fun i => ⟨(Y.obj i).e.symm⟩)
      (fun i => (Y.obj i).e.hom) (fun _ _ f => (Y.map f).comm)
    have : IsIso e := PointwiseConservative.pointwise _ (fun i => by rw [he]; infer_instance)
    let a : DerivedRepresentatives ((const I).obj x) := ⟨_, asIso e⟩
    refine (zigzag_obj_of_zigzag _ (centered a)).trans (.of_hom ?_)
    exact {
      app i := ⟨𝟙 _, by rw [ho_id, comp_id]; exact he i⟩
      naturality i j f := Hom.ext ((comp_id _).trans (id_comp _).symm)
    }
  exact fun Y Z => (conn Y).symm.trans (conn Z)

end DerivedRepresentatives

end

/-! ## Working with cospans and their crossed homs -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.Algebra.BigradedComplex BigradedDG MarkedDG

variable {X Y : MarkedDG}

structure DGCospan (X Y : MarkedDG) where
  apex : DG.DGCat
  left : X.dgCat ⟶ apex
  right : Y.dgCat ⟶ apex

namespace DGCospan

variable {L M N : DGCospan X Y}

@[ext]
structure Hom (M N : DGCospan X Y) where
  map : M.apex ⟶ N.apex
  left_comm : M.left ≫ map = N.left
  right_comm : M.right ≫ map = N.right

instance : Category (DGCospan X Y) where
  Hom := DGCospan.Hom
  id M := ⟨𝟙 _, rfl, rfl⟩
  comp f g := ⟨f.map ≫ g.map, by rw [← assoc, f.left_comm, g.left_comm], by rw [← assoc, f.right_comm, g.right_comm]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

section
variable (M) {D : DG.DGCat} (u : M.apex ⟶ D)

def post : DGCospan X Y := ⟨D, M.left ≫ u, M.right ≫ u⟩

def send : M ⟶ M.post u := ⟨u, rfl, rfl⟩

end

@[elab_as_elim]
def induction {motive : (N : DGCospan X Y) → (M ⟶ N) → Sort*}
    (f : M ⟶ N)
    (send : ∀ (D : DG.DGCat) (u : M.apex ⟶ D), motive _ (M.send u)) :
    motive N f := by
  rcases N with ⟨D, g, j⟩
  rcases f with ⟨u, h, k⟩
  change M.apex ⟶ D at u
  change M.left ≫ u = g at h
  change M.right ≫ u = j at k
  subst g j
  exact send D u

abbrev cross (M : DGCospan X Y) : Morita.Bimodule X.dg Y.dg :=
  (Morita.toQuasiFunctor (toFun M.left)).bimodule.resR (toFun M.right)

def crossMap (f : M ⟶ N) : M.cross ⟶ N.cross :=
  DGCospan.induction f (fun _ u => ⟨{
    f _ _ := u.map _ _
    left_natural _ _ _ _ _ := u.map_comp _ _
    right_natural _ _ _ _ _ := u.map_comp _ _
  }⟩)

lemma crossMap_id (M : DGCospan X Y) : crossMap (𝟙 M) = 𝟙 _ := rfl

lemma crossMap_comp (f : L ⟶ M) (g : M ⟶ N) :
    crossMap (f ≫ g) = crossMap f ≫ crossMap g := by
  induction f using DGCospan.induction
  induction g using DGCospan.induction
  rfl

open BigradedDG.Morita.Bimodule.Collage

def collage (P : Morita.Bimodule X.dg Y.dg) : DGCospan X Y :=
  ⟨category P, sourceInclusion P, targetInclusion P⟩

variable {P : Morita.Bimodule X.dg Y.dg}

def liftCollage (f : P ⟶ M.cross) : collage P ⟶ M :=
  ⟨lift P M.left M.right f.app (fun _ _ => f.underlying.left_natural ..)
    (fun _ _ => f.underlying.right_natural ..), rfl, rfl⟩

lemma liftCollage_crossMap (f : collage P ⟶ M) : liftCollage (P := P) (crossMap f) = f := by
  induction f using DGCospan.induction
  exact Hom.ext (ext P rfl rfl (fun _ _ => HEq.rfl))

/-- Read a cross-hom as a cohomology class in the center. -/
abbrev read (M : DGCospan X Y) {x y} (t : M.cross.cohomology x y) :
    M.apex.marked.dg.cohomHom (M.right.obj y) (M.left.obj x) := t

lemma monoidMap_crossMap (f : M ⟶ N) {x y} (t : M.cross.cohomology x y) :
    (strict f.map).monoidMap (ArrowMonoid.tag (M.read t)) =
      ArrowMonoid.tag (N.read (DerivedHom.fiberH (ho (crossMap f)) t)) := by
  induction f using DGCospan.induction
  rw [MarkedDG.Hom.monoidMap_tag, strict_map, DerivedHom.fiberH_ho]
  rfl

lemma read_ract (M : DGCospan X Y) {x y z} (t : M.cross.cohomology x y) (r : Y.dg.cohomHom z y) :
    M.read (t ◁ r) = M.read t ⋄ (strict M.right).map r := by
  obtain ⟨_, _, rfl⟩ := (M.cross.c ..).surj t
  obtain ⟨_, _, rfl⟩ := (Y.dg.homComplex ..).surj r
  rw [strict_map]
  rfl

end DGCospan

end

/-! ## Frames in a cospan -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.Algebra.BigradedComplex BigradedDG MarkedDG

variable {X Y : MarkedDG}

open DGCospan ArrowUnit

structure BimoduleCospan (a : X ⟶ Y) extends DGCospan X Y where
  bimoduleIso : Ho.of a.rep.bimodule ≅ Ho.of toDGCospan.cross
  qff : QuasiFullyFaithful (strict right)
  cover (c : apex.Obj) :
    (∃ x, left.obj x = c) ∨ (∃ y, ∃ p : ArrowUnit apex.marked.dg, RepresentsIso c (right.obj y) p)

namespace BimoduleCospan

variable {a : X ⟶ Y}

@[ext]
structure Hom (M N : BimoduleCospan a) where
  move : M.toDGCospan ⟶ N.toDGCospan
  comm : M.bimoduleIso.hom ≫ ho (crossMap move) = N.bimoduleIso.hom

instance : Category (BimoduleCospan a) where
  Hom := BimoduleCospan.Hom
  id M := ⟨𝟙 _, by rw [crossMap_id, ho_id, comp_id]⟩
  comp f g := ⟨f.move ≫ g.move, by rw [crossMap_comp, ho_comp, ← assoc, f.comm, g.comm]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable (a)

def forget : BimoduleCospan a ⥤ DerivedRepresentatives a.rep.bimodule where
  obj M := ⟨M.cross, M.bimoduleIso⟩
  map f := ⟨crossMap f.move, f.comm⟩
  map_id _ := DerivedRepresentatives.Hom.ext (crossMap_id _)
  map_comp _ _ := DerivedRepresentatives.Hom.ext (crossMap_comp ..)

lemma collage_qff (P : Morita.Bimodule X.dg Y.dg) :
    QuasiFullyFaithful (strict (DGCospan.collage P).right) := by
  intro y z
  rw [funext (strict_map _), ← quasi_iff_total]
  exact show WeakEq (𝟙 (Y.dg.homComplex y z)) from WeakEq.id _

def collage (b : DerivedRepresentatives a.rep.bimodule) : BimoduleCospan a where
  toDGCospan := DGCospan.collage b.y
  bimoduleIso := b.e
  qff := collage_qff _
  cover
  | .inl y => Or.inr ⟨y,1,representsIso_one.mpr rfl⟩
  | .inr x => Or.inl ⟨x,rfl⟩

def homEquiv (b : DerivedRepresentatives a.rep.bimodule) (M : BimoduleCospan a) :
    (BimoduleCospan.collage a b ⟶ M) ≃ (b ⟶ (forget a).obj M) where
  toFun f := (forget a).map f
  invFun f := ⟨liftCollage (M := M.toDGCospan) f.f, f.comm⟩
  right_inv _ := DerivedRepresentatives.Hom.ext rfl
  left_inv f := Hom.ext (liftCollage_crossMap f.move)

lemma diagramConnected (h : CoherentEnd a) : DiagramConnected (BimoduleCospan a) :=
  let adj := Adjunction.adjunctionOfEquivLeft (homEquiv a)
    (fun _ _ _ _ _ => (forget a).map_comp _ _)
  have w : ZigzagEquivalence (forget a) :=
    ⟨_, .of_hom adj.counit, .of_inv adj.unit⟩
  w.diagramConnected_of (DerivedRepresentatives.diagramConnected h.liftsCones)

end BimoduleCospan

end

/-! ## Extracting the frame from a roof -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.Algebra.BigradedComplex BigradedDG MarkedDG

variable {X Y : MarkedDG}

variable {a : X ⟶ Y}

attribute [local irreducible] Cochain.coh
open Function (Bijective)
open DGCospan ArrowUnit ArrowMonoid

namespace DGCospan

variable (M : DGCospan X Y)
    {f : X.Obj → Y.Obj} (F : Morita.QuasiFunctor X.dg Y.dg f)
    (p : ∀ x, Morita.CohomologyIso M.apex.marked.dg (M.right.obj (f x)) (M.left.obj x))

lemma via_monoidMap
    (d : DerivedHom F.bimodule M.cross)
    (mark : ∀ x, M.read (d.fiberH (F.mark x)) = (p x).val) :
    MarkedDG.Comparison (F.markedMap ≫ strict M.right) (strict M.left) (fun x => ofIso (p x)) :=
  comparison_post F (toFun M.right) (Morita.toQuasiFunctor (toFun M.left)) d.zigzag p fun x => by
    rw [DerivedHom.zigzag_h]
    exact (mark x).trans (Morita.id_cohomComp _).symm

def markedArrow (ff : QuasiFullyFaithful (strict M.right)) : Morita.QuasiFunctor X.dg Y.dg f where
  bimodule := M.cross
  mark x := (p x).val
  degree_mark x := (p x).degree
  universal x y := by
    change Bijective (fun r => M.read (_ ◁ r))
    simp only [read_ract]
    have k : Bijective (fun r : M.apex.marked.dg.cohomHom (M.right.obj y) _ => (p x).val ⋄ r) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨fun r => (p x).inv ⋄ r, (p x).inv_val_mul, (p x).val_inv_mul⟩
    exact k.comp (ff y (f x))

lemma aligned (ff : QuasiFullyFaithful (strict M.right))
    (h : MarkedDG.Comparison (F.markedMap ≫ strict M.right) (strict M.left)
        (fun x => ofIso (p x))) :
    ∃ e : Ho.of F.bimodule ≅ Ho.of M.cross, ∀ x, M.read (DerivedHom.fiberH e.hom (F.mark x)) =
      (p x).val := by
  let G := M.markedArrow p ff
  have k := M.via_monoidMap G p (𝟙 _) (fun x => DerivedHom.fiberH_id (G.mark x))
  have l : F.markedMap = G.markedMap := ff.cancel (fun _ => rfl) (h.symm.eq k.symm)
  obtain ⟨z⟩ := marked_eq.mp l
  refine ⟨z.eqv.derivedIso, fun x => ?_⟩
  change M.read (DerivedHom.fiberH z.eqv.derivedHom _) = _
  rw [Morita.Zigzag.derivedHom_cohomology, z.mark]
  rfl

end DGCospan

namespace MarkedDG.StrictRightRoof

def cospan (R : StrictRightRoof a) : DGCospan X Y := ⟨R.apex, R.sourceLeg, R.targetLeg⟩

lemma exists_bimoduleIso (R : StrictRightRoof a) :
    ∃ e : Ho.of a.rep.bimodule ≅ Ho.of R.cospan.cross,
      ∀ x, tag (R.cospan.read (DerivedHom.fiberH e.hom (a.rep.mark x))) =
        ((R.component x)⁻¹).val := by
  let w :
      MarkedDG.Comparison (a.rep.markedMap ≫ strict R.targetLeg) (strict R.sourceLeg)
        (R.component)⁻¹ :=
    by rw [rep_marked]; exact R.comparison.symm
  obtain ⟨e, k⟩ := R.cospan.aligned a.rep (fun x => (w.representsIso x).iso) R.dk.qff
    (w.congr fun x => (w.representsIso x).arrowUnit_iso.symm)
  refine ⟨e, fun x => ?_⟩
  rw [k]
  exact congrArg Units.val (w.representsIso x).arrowUnit_iso

def bimoduleCospan (R : StrictRightRoof a) : BimoduleCospan a where
  toDGCospan := R.cospan
  bimoduleIso := R.exists_bimoduleIso.choose
  qff := R.dk.qff
  cover c := .inr (R.dk.cover c)

end MarkedDG.StrictRightRoof

namespace BimoduleCospan

variable {M N : BimoduleCospan a}

def generator (M : BimoduleCospan a) (x : X.Obj) :
    M.apex.marked.dg.cohomHom (M.right.obj (a.obj x)) (M.left.obj x) :=
  M.toDGCospan.read (DerivedHom.fiberH M.bimoduleIso.hom (a.rep.mark x))

lemma gr_generator (M : BimoduleCospan a) (x : X.Obj) : Morita.Homogeneous 0 (M.generator x) :=
  Morita.CohomologyMap.graded _ (a.rep.degree_mark x)

lemma generator_move (f : M ⟶ N) (x) :
    (strict f.move.map).monoidMap (tag (M.generator x)) = tag (N.generator x) := by
  unfold generator
  rw [monoidMap_crossMap, ← DerivedHom.fiberH_comp, f.comm]

lemma comm_of_generators (h : CoherentEnd a) (f : M.toDGCospan ⟶ N.toDGCospan)
    (p : ∀ x, (strict f.map).monoidMap (tag (M.generator x)) = tag (N.generator x)) :
    M.bimoduleIso.hom ≫ ho (crossMap f) = N.bimoduleIso.hom := by
  refine h.detectedOnCohomology.iso (.refl _) N.bimoduleIso ?_
  intro x y u
  obtain ⟨r, rfl⟩ := (a.rep.universal x y).surjective u
  rw [DerivedHom.fiberH_rightAct, DerivedHom.fiberH_rightAct]
  apply congrArg (fun z => z ◁ r)
  specialize p x
  unfold generator at p
  rw [monoidMap_crossMap, ← DerivedHom.fiberH_comp] at p
  exact tag_inj p

end BimoduleCospan

namespace MarkedDG.StrictRightRoof

lemma monoidMap_bimoduleCospan (R : StrictRightRoof a) (x) :
    tag (R.bimoduleCospan.generator x) = ((R.component x)⁻¹).val :=
  R.exists_bimoduleIso.choose_spec _

def toBimoduleCospan (h : CoherentEnd a) : StrictRightRoof a ⥤ BimoduleCospan a where
  obj := bimoduleCospan
  map f := {
    move := ⟨f.map, f.source_comm, f.target_comm⟩
    comm := BimoduleCospan.comm_of_generators h _ (fun x => by
      erw [monoidMap_bimoduleCospan, monoidMap_bimoduleCospan, ← MarkedDG.Hom.val_arrowUnit, _root_.map_inv, f.component_comm])
  }
  map_id _ := rfl
  map_comp _ _ := rfl

end MarkedDG.StrictRightRoof

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.Algebra.BigradedComplex BigradedDG MarkedDG

variable {X Y : MarkedDG}

variable {a : X ⟶ Y}

attribute [local irreducible] Cochain.coh
open Function (Bijective)
attribute [local irreducible] MarkedDG.Hom.monoidMap
open DGCospan ArrowUnit ArrowMonoid

namespace BimoduleCospan

variable (M : BimoduleCospan a)

lemma generator_universal (x : X.Obj) (y : Y.Obj) :
    Bijective (fun r : M.apex.marked.dg.cohomHom (M.right.obj y) _ => M.generator x ⋄ r) := by
  apply (Function.Bijective.of_comp_iff _ (M.qff y (a.obj x))).mp
  have h (r : Y.dg.cohomHom y (a.obj x)) :
      M.generator x ⋄ (strict M.right).map r =
        M.toDGCospan.read (DerivedHom.fiberH M.bimoduleIso.hom (a.rep.mark x ◁ r)) := by
    rw [DerivedHom.fiberH_rightAct, read_ract, generator]
  erw [Function.comp_def, funext h]
  exact (DerivedHom.fiberH_bijective M.bimoduleIso.hom x y).comp (a.rep.universal x y)

def denominator (x : X.Obj) : HomogeneousClass M.apex := ⟨_, _, 0, M.generator x, M.gr_generator x⟩

def denominators : Denominators M.apex := Set.range M.denominator

abbrev localized := M.denominators.localizedCat.toCategory

def localize : M.apex ⟶ M.localized := M.denominators.localizationMap

lemma localizes_denominators : LocalizingCell M.denominators M.localize :=
  M.denominators.localizingCell_localizationMap

lemma localize_bijective (y : Y.Obj) (c : M.apex.Obj) :
    Bijective ((strict M.localize).map (i := M.right.obj y) (j := c)) := by
  rw [funext (strict_map _), ← quasi_iff_total]
  refine (M.localizes_denominators.localizesModules.representable_iff _).mpr ?_ _
  rintro _ ⟨x, rfl⟩
  exact M.generator_universal x y

lemma rightLeg_qff : QuasiFullyFaithful (strict (M.right ≫ M.localize)) := by
  intro y y'
  rw [strict_comp, funext (comp_map _ _)]
  exact (M.localize_bijective y _).comp (M.qff y y')

def generatorIso (x : X.Obj) :
    Morita.CohomologyIso M.localized.marked.dg
      (M.localize.obj (M.right.obj (a.obj x))) (M.localize.obj (M.left.obj x)) :=
  let r := (M.denominator x).map M.localize
  have h : Morita.IsInvertible r.cls := M.localizes_denominators.inverts _ ⟨x, rfl⟩
  ⟨r.cls, r.gr, h.choose, Morita.DegreeZeroEnd.inverse_gr h.choose_spec r.gr, h.choose_spec⟩

lemma generatorIso_val (x : X.Obj) :
    (M.generatorIso x).val = (strict M.localize).map (M.generator x) :=
  (strict_map ..).symm

lemma rightLeg_dk : DKEquivalence (strict (M.right ≫ M.localize)) where
  qff := M.rightLeg_qff
  cover t := by
    obtain ⟨c, rfl⟩ := M.localizes_denominators.bijective.surjective t
    rcases M.cover c with ⟨x,rfl⟩|⟨y,t,h⟩
    · exact ⟨a.obj x, _, (representsIso_ofIso (M.generatorIso x)).inv⟩
    · exact ⟨y, _, (strict M.localize).representsIso h⟩

def rightRoof : StrictRightRoof a where
  apex := M.localized
  sourceLeg := M.left ≫ M.localize
  targetLeg := M.right ≫ M.localize
  dk := M.rightLeg_dk
  component x := (ofIso (M.generatorIso x))⁻¹
  comparison := by
    have k := (M.post M.localize).via_monoidMap a.rep M.generatorIso
      (M.bimoduleIso.hom ≫ ho (crossMap (M.send M.localize))) (fun x => by
        rw [DerivedHom.fiberH_comp]
        apply tag_inj
        rw [← monoidMap_crossMap, MarkedDG.Hom.monoidMap_tag, generatorIso_val]
        rfl)
    rw [rep_marked] at k
    exact k.symm

lemma component_inv (x : X.Obj) :
    ((M.rightRoof.component x)⁻¹).val = (strict M.localize).monoidMap (tag (M.generator x)) := by
  rw [MarkedDG.Hom.monoidMap_tag, ← generatorIso_val]
  exact congrArg Units.val (inv_inv _)

private lemma denominator_ext {A : DG.DGCat} {s t : HomogeneousClass A}
    (h : s.src = t.src) (k : s.tgt = t.tgt)
    (d : s.deg = t.deg) (e : tag s.cls = tag t.cls) : s = t := by
  rcases s with ⟨_, _, _, _, _⟩
  rcases t with ⟨_, _, _, _, _⟩
  cases h; cases k; cases d
  exact HomogeneousClass.ext rfl rfl rfl (heq_of_eq (tag_inj e))

variable {M} {N : BimoduleCospan a} (f : M ⟶ N)

lemma maps : Set.MapsTo (HomogeneousClass.map f.move.map) M.denominators N.denominators := by
  rintro _ ⟨x, rfl⟩
  refine ⟨x, Eq.symm (denominator_ext
    (congrArg (fun k => k.obj (a.obj x)) f.move.right_comm)
    (congrArg (fun k => k.obj x) f.move.left_comm)
    rfl ?_)⟩
  have h := generator_move f x
  rw [MarkedDG.Hom.monoidMap_tag, strict_map] at h
  exact h

def shift : M.localized ⟶ N.localized :=
  M.denominators.mapLocalization N.denominators f.move.map (maps f)

lemma lift_shift : M.localize ≫ BimoduleCospan.shift f = f.move.map ≫ N.localize :=
  M.denominators.localizationMap_natural ..

def localizedRoof (a : X ⟶ Y) : BimoduleCospan a ⥤ StrictRightRoof a where
  obj := rightRoof
  map {M N} f := {
    map := BimoduleCospan.shift f
    source_comm := show (M.left ≫ _) ≫ _ = N.left ≫ _ by
      rw [assoc, lift_shift, ← assoc, f.move.left_comm]
    target_comm := show (M.right ≫ _) ≫ _ = N.right ≫ _ by
      rw [assoc, lift_shift, ← assoc, f.move.right_comm]
    component_comm x := by
      apply inv_injective
      rw [← _root_.map_inv]
      apply Units.ext
      rw [MarkedDG.Hom.val_arrowUnit, component_inv, component_inv]
      suffices (strict (BimoduleCospan.shift f)).monoidMap
          ((strict M.localize).monoidMap (tag (M.generator x))) =
        (strict N.localize).monoidMap (tag (N.generator x)) from this
      rw [← comp_monoidMap, ← strict_comp, lift_shift, strict_comp, comp_monoidMap, generator_move]
  }
  map_id M := StrictRightRoof.hom_ext (M.denominators.mapLocalization_id (maps (𝟙 M)))
  map_comp {M N P} f g := StrictRightRoof.hom_ext
    (M.denominators.mapLocalization_comp N.denominators P.denominators _ _ (maps f) (maps g) (maps (f ≫ g)))

end BimoduleCospan

namespace MarkedDG.StrictRightRoof

def toLocalizedRoof (h : CoherentEnd a) :
    𝟭 _ ⟶ toBimoduleCospan h ⋙ BimoduleCospan.localizedRoof a where
  app R := {
    map := R.bimoduleCospan.localize
    source_comm := rfl
    target_comm := rfl
    component_comm x := by
      change (strict R.bimoduleCospan.localize).arrowUnit (R.component x) =
        R.bimoduleCospan.rightRoof.component x
      apply inv_injective
      rw [← _root_.map_inv]
      apply Units.ext
      rw [MarkedDG.Hom.val_arrowUnit, BimoduleCospan.component_inv, monoidMap_bimoduleCospan]
  }
  naturality _ _ f := StrictRightRoof.hom_ext (BimoduleCospan.lift_shift ((toBimoduleCospan h).map f)).symm

end MarkedDG.StrictRightRoof

private lemma diagramConnected_of_retract {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (h : DiagramConnected D)
    (p : 𝟭 C ⟶ F ⋙ G) : DiagramConnected C where
  nonempty := h.nonempty.map G.obj
  zigzag x y := (zigzag_whiskerLeft x (.of_hom p)).trans
    ((zigzag_whiskerRight (h.zigzag (x ⋙ F) (y ⋙ F)) G).trans (zigzag_whiskerLeft y (.of_inv p)))

lemma MarkedDG.CoherentEnd.diagramConnected_rightRoofs (h : CoherentEnd a) :
    DiagramConnected (StrictRightRoof a) :=
  diagramConnected_of_retract (BimoduleCospan.diagramConnected _ h)
    (StrictRightRoof.toLocalizedRoof h)

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits Functor Category

attribute [local instance] DGCat.relativeDK

local instance : LocallySmall.{0} MarkedDG :=
  MarkedDG.hasCofFactorization_locallySmall fun p => by
    rw [DGCat.trivialFib_iff, MarkedDG.SurjectiveQuasiIso]
    simp only [Chains.trivialFib_iff, Chains.epi_iff]
    rfl

private lemma aspheric {I : Type} [SmallCategory I] (m : FiniteDiagramConnected I) :
    Aspheric I := by
  have := m.nonempty
  exact Aspheric.of_finite (fun _ _ _ => m.zigzag)

local instance : RoofContractibility where
  strictRoofs := MarkedDG.CoherentEnd.diagramConnected_rightRoofs
  finiteDiagramConnected := aspheric

  theorem connectedIntervalLifts : MarkedLiftContractibility := LiftComparison.connectedInterval

  theorem connectedLifts : StrictLiftContractibility := LiftComparison.diagramConnected

end

end OAI.CategoryTheory.DG
