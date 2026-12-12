import OAI.CategoryTheory.DGCat.TabuadaModel
import OAI.CategoryTheory.FilteredDG.ComplexLimits
import OAI.CategoryTheory.FilteredDG.Reflection

/-!
A limiting cone is constructed from a limit of object sets and limits of the filtered Hom complexes.
-/

/-! Limit criterion on objects and fibers. -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}
variable {J : Type} [SmallCategory J]

namespace FilteredCat

variable {c : GradingBounds} {A B C : FilteredCat c}

abbrev filteredComplex (A : FilteredCat c) (a b : A.Obj) : FilteredComplex :=
  ⟨_, A.filtration a b⟩

def homMap (f : A ⟶ B) {a b x y}
    (ha : f.underlying.obj a = x) (hb : f.underlying.obj b = y) :
    A.filteredComplex a b ⟶ B.filteredComplex x y :=
  ⟨_, filteredMap_on f ha hb⟩

lemma homMap_comp (f : A ⟶ B) (g : B ⟶ C) {a b x y u v}
    (ha : f.underlying.obj a = x) (hb : f.underlying.obj b = y)
    (hx : g.underlying.obj x = u) (hy : g.underlying.obj y = v) :
    homMap f ha hb ≫ homMap g hx hy =
      homMap (f ≫ g) ((congrArg g.underlying.obj ha).trans hx)
        ((congrArg g.underlying.obj hb).trans hy) :=
  FilteredComplex.hom_ext (DGCat.on_comp ..)

lemma homMap_congr {f g : A ⟶ B} (e : f = g) {a b x y}
    (ha : f.underlying.obj a = x) (hb : f.underlying.obj b = y)
    (ha' : g.underlying.obj a = x) (hb' : g.underlying.obj b = y) :
    homMap f ha hb = homMap g ha' hb' := by
  cases e; rfl

lemma underlyingObj_congr {f g : A ⟶ B} (e : f = g) (a : A.Obj) :
    f.underlying.obj a = g.underlying.obj a := by cases e; rfl

lemma homMap_ext {f g : A ⟶ B}
    (e : ∀ a, f.underlying.obj a = g.underlying.obj a)
    (h : ∀ a b, homMap f (e a) (e b) = homMap g rfl rfl) : f = g :=
  hom_ext (DGCat.hom_ext e fun a b => congrArg FilteredComplex.Map.underlying (h a b))

instance homMap_iso (f : A ⟶ B) [IsIso f] {a b x y}
    (ha : f.underlying.obj a = x) (hb : f.underlying.obj b = y) : IsIso (homMap f ha hb) := by
  cases ha; cases hb
  refine ⟨homMap (inv f) (underlyingObj_congr (IsIso.hom_inv_id f) a)
    (underlyingObj_congr (IsIso.hom_inv_id f) b), ?_, ?_⟩
  · rw [homMap_comp]
    exact homMap_congr (IsIso.hom_inv_id f) _ _ rfl rfl
  · rw [homMap_comp]
    exact homMap_congr (IsIso.inv_hom_id f) _ _ rfl rfl

variable {F : J ⥤ FilteredCat c}

abbrev ObjSection (F : J ⥤ FilteredCat c) := DGCat.Section (F ⋙ total c)

abbrev homDiagram (x y : ObjSection F) : J ⥤ FilteredComplex where
  obj j := (F.obj j).filteredComplex (x.obj j) (y.obj j)
  map p := homMap (F.map p) (x.map p) (y.map p)
  map_id j := homMap_congr (F.map_id j) _ _ rfl rfl
  map_comp p q := ((homMap_comp ..).trans (homMap_congr (F.map_comp p q).symm ..)).symm

abbrev homCone (s : Cone F) (x y : ObjSection F) {a b : s.pt.Obj}
    (ha : ∀ j, (s.π.app j).underlying.obj a = x.obj j)
    (hb : ∀ j, (s.π.app j).underlying.obj b = y.obj j) :
    Cone (homDiagram x y) where
  pt := s.pt.filteredComplex a b
  π := {
    app := fun j => homMap (s.π.app j) (ha j) (hb j)
    naturality := fun _ _ p => by
      change 𝟙 _ ≫ _ = homMap _ _ _ ≫ homMap _ _ _
      rw [Category.id_comp, homMap_comp]
      exact homMap_congr (s.w p).symm ..
  }

abbrev coneObjSection (s : Cone F) (a : s.pt.Obj) : ObjSection F :=
  DGCat.coneSection ((total c).mapCone s) a

abbrev inducedHomCone (s : Cone F) (a b : s.pt.Obj) :=
  homCone s (coneObjSection s a) (coneObjSection s b)
    (a := a) (b := b) (fun _ => rfl) (fun _ => rfl)

abbrev IsHomLimit (s : Cone F) := ∀ a b, IsLimit (inducedHomCone s a b)

def IsHomLimit.any {s : Cone F} (h : IsHomLimit s)
    (x y : ObjSection F) {a b : s.pt.Obj}
    (ha : ∀ j, (s.π.app j).underlying.obj a = x.obj j)
    (hb : ∀ j, (s.π.app j).underlying.obj b = y.obj j) :
    IsLimit (homCone s x y ha hb) := by
  obtain ⟨x, -⟩ := x
  obtain ⟨y, -⟩ := y
  cases show _ = x from funext ha
  cases show _ = y from funext hb
  exact h a b

/-- Transport fiber computation along isomorphism. -/
def IsHomLimit.transport {s t : Cone F} (r : IsHomLimit s)
    (e : t.pt ≅ s.pt) (w : ∀ j, e.hom ≫ s.π.app j = t.π.app j) :
    IsHomLimit t := fun a b => by
  let h := r.any (coneObjSection t a) (coneObjSection t b)
    (a := e.hom.underlying.obj a) (b := e.hom.underlying.obj b)
    (fun j => underlyingObj_congr (w j) a) (fun j => underlyingObj_congr (w j) b)
  refine h.ofIsoLimit (Cone.ext (asIso
    (homMap e.hom (a := a) (b := b) rfl rfl)) ?_).symm
  intro j; symm
  change homMap _ _ _ ≫ homMap _ _ _ = homMap _ _ _
  rw [homMap_comp]
  exact homMap_congr (w j) ..

namespace LimitLift

variable {s : Cone F} (ho : IsLimit ((objs c).mapCone s))
  (h : IsHomLimit s) (t : Cone F)

def obj (a : t.pt.Obj) : s.pt.Obj :=
  ho.lift ((objs c).mapCone t) a

lemma obj_fac (a : t.pt.Obj) (j) :
    (s.π.app j).underlying.obj (obj ho t a) = (t.π.app j).underlying.obj a :=
  ConcreteCategory.congr_hom (ho.fac ((objs c).mapCone t) j) a

abbrev homLimit (a b : t.pt.Obj) :=
  h.any (coneObjSection t a) (coneObjSection t b) (obj_fac ho t a) (obj_fac ho t b)

abbrev liftHom (a b : t.pt.Obj) :
    t.pt.filteredComplex a b ⟶ s.pt.filteredComplex (obj ho t a) (obj ho t b) :=
  (homLimit ho h t a b).lift (inducedHomCone t a b)

lemma proj_apply (a b : t.pt.Obj) (j x) :
    (DGCat.on (s.π.app j).underlying (obj_fac ho t a j) (obj_fac ho t b j)).map
      ((liftHom ho h t a b).underlying.map x) = ((t.π.app j).underlying.map a b).map x :=
  FilteredComplex.congr_val ((homLimit ho h t a b).fac (inducedHomCone t a b) j) x

abbrev lift : t.pt ⟶ s.pt where
  underlying := {
    obj := obj ho t
    map := fun a b => (liftHom ho h t a b).underlying
    map_comp := by
      intro a b d x y
      refine FilteredComplex.joint (homLimit ho h t a d) fun j => ?_
      exact (proj_apply ..).trans ((t.π.app j).underlying.map_comp x y |>.trans
        (((DGCat.on_mul (s.π.app j).underlying (obj_fac ho t a j)
          (obj_fac ho t b j) (obj_fac ho t d j) _ _).trans
          (congrArg₂ (fun x y => ((F.obj j).underlying.comp _ _ _).e x y)
            (proj_apply ho h t b d j x) (proj_apply ho h t a b j y))).symm))
    map_unit := fun a => FilteredComplex.joint (homLimit ho h t a a) fun j =>
      (proj_apply ..).trans (((t.π.app j).underlying.map_unit a).trans (DGCat.on_unit ..).symm)
  }
  filteredMap a b := (liftHom ho h t a b).filteredMap

lemma fac (j) : lift ho h t ≫ s.π.app j = t.π.app j :=
  homMap_ext (fun a => obj_fac ho t a j) fun a b =>
    (homMap_comp _ _ rfl rfl (obj_fac ho t a j) (obj_fac ho t b j)).symm.trans
      ((homLimit ho h t a b).fac (inducedHomCone t a b) j)

lemma uniq (m : t.pt ⟶ s.pt) (hm : ∀ j, m ≫ s.π.app j = t.π.app j) :
    m = lift ho h t := by
  have e (a) : m.underlying.obj a = (lift ho h t).underlying.obj a :=
    ConcreteCategory.congr_hom
      (ho.uniq ((objs c).mapCone t) ((objs c).map m) (fun j =>
        congrArg (objs c).map (hm j))) a
  refine homMap_ext e fun a b => ?_
  refine (homLimit ho h t a b).uniq (inducedHomCone t a b) (homMap m (e a) (e b)) fun j => ?_
  change homMap _ _ _ ≫ homMap _ _ _ = homMap _ _ _
  rw [homMap_comp]
  exact homMap_congr (hm j) ..

end LimitLift

def limitOfHomLimits (s : Cone F) (ho : IsLimit ((objs c).mapCone s))
    (h : ∀ a b, IsLimit (inducedHomCone s a b)) : IsLimit s :=
  ⟨LimitLift.lift ho h, LimitLift.fac ho h, LimitLift.uniq ho h⟩

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

/-!
## `FilteredCat` limits

As a slice of the dg categorical limit.
-/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}
variable {J : Type} [SmallCategory J]

namespace FilteredCat

variable {c : GradingBounds} {F : J ⥤ FilteredCat c}

namespace LimitModel

open FilteredComplex.LimitModel

variable (s : Cone (F ⋙ total c))

abbrev homCone (a b : s.pt.Obj) :
    Cone (homDiagram (F := F) (DGCat.coneSection s a) (DGCat.coneSection s b)
      ⋙ FilteredComplex.total) :=
  DGCat.diagonalCone s a b

abbrev boundedAt (a b : s.pt.Obj) := BoundedAt (LimitModel.homCone s a b)

abbrev hasWeight (a b : s.pt.Obj) := HasWeight (LimitModel.homCone s a b)

lemma boundedAt_unit (a : s.pt.Obj) :
    boundedAt s a a 0 (s.pt.unit a) := by
  intro j
  exact ((s.π.app j).map_unit a).symm ▸ (F.obj j).unit_mem _

lemma boundedAt_comp {a b d : s.pt.Obj} {m n x y}
    (hx : boundedAt s b d m x) (hy : boundedAt s a b n y) :
    boundedAt s a d (m+n) ((s.pt.comp a b d).e x y) := by
  intro j
  exact ((s.π.app j).map_comp x y).symm ▸ (F.obj j).comp_mem (hx j) (hy j)

lemma hasWeight_unit (a : s.pt.Obj) :
    hasWeight s a a 0 (s.pt.unit a) := by
  intro j
  exact ((s.π.app j).map_unit a).symm ▸ (F.obj j).unit_eigenspace _

lemma hasWeight_comp {a b d : s.pt.Obj} {m n x y}
    (hx : hasWeight s b d m x) (hy : hasWeight s a b n y) :
    hasWeight s a d (m+n) ((s.pt.comp a b d).e x y) := by
  intro j
  exact ((s.π.app j).map_comp x y).symm ▸ (F.obj j).comp_eigenspace (hx j) (hy j)

abbrev boundedSlice : DGCat.Slice s.pt s.pt.Obj where
  obj a := a
  part a b := hullPart (LimitModel.homCone s a b)
  unit a := BoundedAt.mem (boundedAt_unit s a) (hasWeight_unit s a)
  mul a b d x y hx hy := by
    refine induction hx ?_ ?_ ?_
    · rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
    · intro u v hu hv
      rw [map_add, LinearMap.add_apply]
      exact add_mem hu hv
    · intro m u z fm wu
      refine induction hy ?_ ?_ ?_
      · rw [map_zero]; exact zero_mem _
      · intro k l hk hl; rw [map_add]; exact add_mem hk hl
      · intro n v t fn wv
        exact BoundedAt.mem (boundedAt_comp s fm fn) (hasWeight_comp s wu wv)

variable {s} (hs : IsLimit s)

abbrev homLimit (a b : s.pt.Obj) : IsLimit (LimitModel.homCone s a b) :=
  DGCat.fiberLimit hs (DGCat.coneSection s a) (DGCat.coneSection s b)
    (a := a) (b := b) (fun _ => rfl) (fun _ => rfl)

lemma weightOperator_unit (a : s.pt.Obj) :
    act (homLimit hs a a) gradingEndomorphism (s.pt.unit a) = s.pt.unit a := by
  rw [on_hasWeight _ (hasWeight_unit s a), eigenvalue_zero, one_smul]

lemma weightOperator_proj (a b : s.pt.Obj) (x : s.pt.homComplex a b) (j) :
    (s.π.app j).map a b (act (homLimit hs a b) gradingEndomorphism x) =
      ((F.obj j).filtration _ _).weightOperator ((s.π.app j).map a b x) :=
  act_proj (homLimit hs a b) gradingEndomorphism j x

lemma mul_proj {a b d : s.pt.Obj} (x : s.pt.homComplex b d) (y : s.pt.homComplex a b) (j) :
    (s.π.app j).map a d ((s.pt.comp a b d).e x y) =
      ((F.obj j).underlying.comp _ _ _).e ((s.π.app j).map b d x) ((s.π.app j).map a b y) :=
  (s.π.app j).map_comp x y

lemma weightOperator_comp {a b d : s.pt.Obj} (x : s.pt.homComplex b d) (y : s.pt.homComplex a b) :
    act (homLimit hs a d) gradingEndomorphism ((s.pt.comp a b d).e x y) =
      (s.pt.comp a b d).e (act (homLimit hs b d) gradingEndomorphism x)
        (act (homLimit hs a b) gradingEndomorphism y) := by
  refine Chains.limit_ext (homLimit hs a d) fun j => ?_
  change (s.π.app j).map a d _ = (s.π.app j).map a d _
  rw [weightOperator_proj, mul_proj, mul_proj, weightOperator_proj, weightOperator_proj]
  exact (F.obj j).weightOperator_comp _ _

abbrev limitCat : FilteredCat c where
  underlying := (boundedSlice s).cat
  filtration a b := FilteredComplex.LimitModel.filtration (homLimit hs a b)
  weightOperator_unit a := Subtype.ext (weightOperator_unit hs a)
  weightOperator_comp _ _ _ x y := Subtype.ext (weightOperator_comp hs x.val y.val)
  unit_mem a := boundedAt_unit s a
  comp_mem := by
    intro a b d m n x y hx hy
    exact boundedAt_comp s hx hy
  fits a b := FilteredComplex.limit_fits (FilteredComplex.LimitModel.isLimit (homLimit hs a b)) c
    (fun j => (F.obj j).fits _ _)

abbrev cone : Cone F where
  pt := limitCat hs
  π := {
    app := fun j => {
      underlying := (boundedSlice s).inclusion ≫ s.π.app j
      filteredMap := fun a b => ((FilteredComplex.LimitModel.cone (homLimit hs a b)).π.app j).filteredMap
    }
    naturality := fun _ _ p => hom_ext
      (congrArg (fun f => (boundedSlice s).inclusion ≫ f) (s.w p).symm)
  }

def isHomLimit : IsHomLimit (LimitModel.cone hs) :=
  fun a b => FilteredComplex.LimitModel.isLimit (homLimit hs a b)

def isLimit : IsLimit (LimitModel.cone hs) :=
  limitOfHomLimits _ (isLimitOfPreserves DGCat.objs hs) (LimitModel.isHomLimit hs)

end LimitModel

instance : HasLimitsOfSize.{0, 0} (FilteredCat c) :=
  ⟨fun {_} _ => ⟨fun {F} => ⟨⟨⟨_, LimitModel.isLimit (limit.isLimit (F ⋙ total c))⟩⟩⟩⟩⟩

def isHomLimit {s : Cone F} (hs : IsLimit s) : IsHomLimit s :=
  let h := limit.isLimit (F ⋙ total c)
  IsHomLimit.transport (LimitModel.isHomLimit h) (hs.conePointUniqueUpToIso (LimitModel.isLimit h))
    (hs.conePointUniqueUpToIso_hom_comp _)

instance : PreservesFiniteLimits (total c) :=
  ⟨fun _ _ _ => ⟨fun {_} => ⟨fun {_} hs =>
    ⟨DGCat.limitOfFiber _ (isLimitOfPreserves (objs c) hs)
      (fun a b => isLimitOfPreserves FilteredComplex.total (isHomLimit hs a b))⟩⟩⟩⟩

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG

/-! ## `GradingBounds` changes on limits -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open DG OAI.Algebra.BigradedComplex BigradedDG DGCat
open _root_.CategoryTheory Limits BigradedDG.Subquotient

variable {U V X Y Z : Cochain}
variable {J : Type} [SmallCategory J]

variable {c d : GradingBounds}

namespace FilteredComplex

variable {F G : J ⥤ FilteredComplex} {s : Cone F}

def ofTotal (h : IsLimit (total.mapCone s))
    (m : ∀ n x, (∀ j, (s.π.app j).underlying x ∈ (F.obj j).filtration.F n) →
      x ∈ s.pt.filtration.F n) :
    IsLimit s := by
  let g (t : Cone F) : t.pt.underlying ⟶ s.pt.underlying := h.lift (total.mapCone t)
  have e (t j x) : (s.π.app j).underlying (g t x) = (t.π.app j).underlying x :=
    DFunLike.congr_fun (h.fac (total.mapCone t) j) x
  refine ⟨fun t => ⟨g t, ?_⟩, fun t j => val_ext (e t j),
    fun t p k => hom_ext (h.uniq (total.mapCone t) p.underlying (fun j => congrArg Map.underlying (k j)))⟩
  constructor
  · intro x
    refine Chains.limit_ext h fun j => ?_
    exact (e _ _ _).trans (((t.π.app j).filteredMap.weightOperator x).trans
      ((congrArg _ (e t j x).symm).trans ((s.π.app j).filteredMap.weightOperator _).symm))
  · intro n x hx
    exact m n _ (fun j => (e t j x) ▸ (t.π.app j).filteredMap.mem hx)

/-- `GradingBounds` quotient across a diagram and cone. -/
structure ConeTruncation (d : GradingBounds) (s : Cone F) (t : Cone G) where
  component (j) : SplitTruncation d (F.obj j).filtration (G.obj j).filtration
  vertex : SplitTruncation d s.pt.filtration t.pt.filtration
  square : ∀ ⦃i j⦄ (f : i ⟶ j),
    (component i).proj ≫ (G.map f).underlying = (F.map f).underlying ≫ (component j).proj
  proj_comm (j) : vertex.proj ≫ (t.π.app j).underlying = (s.π.app j).underlying ≫ (component j).proj
  fits (j) : (G.obj j).filtration.Fits d
  fit : t.pt.filtration.Fits d

namespace ConeTruncation
variable {t : Cone G} (M : ConeTruncation d s t)

abbrev back : G ⋙ total ⟶ F ⋙ total where
  app j := (M.component j).sectionMap
  naturality i _ f := ((M.component i).section_square _ (M.square f) (F.map f).filteredMap (M.fits i)).symm

lemma section_proj (j) :
    M.vertex.sectionMap ≫ (s.π.app j).underlying = (t.π.app j).underlying ≫
      (M.component j).sectionMap :=
  M.vertex.section_square _ (M.proj_comm j) (s.π.app j).filteredMap M.fit

def totalLimit (h : IsLimit (total.mapCone s)) : IsLimit (total.mapCone t) := by
  let b := Cone.postcompose M.back
  refine ⟨fun v => h.lift (b.obj v) ≫ M.vertex.proj, ?_, ?_⟩

  · intro v j
    exact (congrArg (fun g => h.lift (b.obj v) ≫ g) (M.proj_comm j)).trans
      ((congrArg (fun g => g ≫ (M.component j).proj) (h.fac (b.obj v) j)).trans
      (congrArg (fun g => v.π.app j ≫ g) (M.component j).section_comp))
  · intro v m k
    have e : m ≫ M.vertex.sectionMap = h.lift (b.obj v) :=
      h.uniq (b.obj v) (m ≫ M.vertex.sectionMap) fun j =>
        (congrArg (fun g => m ≫ g) (M.section_proj j)).trans
        (congrArg (fun g => g ≫ (M.component j).sectionMap) (k j))
    exact (congrArg (fun g => m ≫ g) M.vertex.section_comp).symm.trans
      (congrArg (fun g => g ≫ M.vertex.proj) e)

def isLimit [FinCategory J] (hs : IsLimit s) : IsLimit t := by
  refine ofTotal (M.totalLimit (isLimitOfPreserves total hs)) ?_
  intro n x hx
  by_cases hn : d.AtCutoff n
  · rw [M.fit.top hn]
    trivial
  rw [← M.vertex.split x]
  refine M.vertex.filteredMap.mem ((limit_mem hs).mpr fun j => ?_)
  have e :
      (s.π.app j).underlying (M.vertex.sectionMap x) = (M.component j).sectionMap
        ((t.π.app j).underlying x) :=
    DFunLike.congr_fun (M.section_proj j) x
  rw [e]
  exact (M.component j).section_mem hn (hx j)

end ConeTruncation

variable (d) {A B C : FilteredComplex}

abbrev truncateObj (A : FilteredComplex) : FilteredComplex :=
  ⟨_, A.filtration.trim d⟩

abbrev truncateMap (f : A ⟶ B) : truncateObj d A ⟶ truncateObj d B :=
  ⟨_, (A.filtration.splitTruncation d).filteredMap_desc
    (f.filteredMap.comp (B.filtration.splitTruncation d).filteredMap) (B.filtration.trim_fits d)⟩

lemma truncateMap_proj (f : A ⟶ B) (x) :
    (truncateMap d f).underlying ((A.filtration.splitTruncation d).proj x) =
      (B.filtration.splitTruncation d).proj (f.underlying x) :=
  (A.filtration.splitTruncation d).desc_proj (f.filteredMap.comp
      (B.filtration.splitTruncation d).filteredMap)
    (B.filtration.trim_fits d) x

def reflect : FilteredComplex ⥤ FilteredComplex where
  obj := truncateObj d
  map := truncateMap d
  map_id A := val_ext (fun _ => (A.filtration.splitTruncation d).split _)
  map_comp {A B C} f g := val_ext fun x => by
    obtain ⟨y, rfl⟩ := (A.filtration.splitTruncation d).onto x
    change (truncateMap d _).underlying _ = (truncateMap d g).underlying
      ((truncateMap d f).underlying _)
    rw [truncateMap_proj, truncateMap_proj, truncateMap_proj]
    rfl

abbrev reflectConeTruncation (s : Cone F) : ConeTruncation d s ((reflect d).mapCone s) where
  component i := (F.obj i).filtration.splitTruncation d
  vertex := s.pt.filtration.splitTruncation d
  square _ _ f := DFunLike.ext _ _ (truncateMap_proj d (F.map f))
  proj_comm j := DFunLike.ext _ _ (truncateMap_proj d (s.π.app j))
  fits i := (F.obj i).filtration.trim_fits d
  fit := s.pt.filtration.trim_fits d

instance : PreservesFiniteLimits (reflect d) :=
  ⟨fun _ _ _ => ⟨fun {_} => ⟨fun {s} h => ⟨(reflectConeTruncation d s).isLimit h⟩⟩⟩⟩

end FilteredComplex

namespace ChangeBounds.TruncationFamily

open FilteredCat
variable (E : TruncationFamily c d)

lemma homMap_square {A B : FilteredCat c} (f : A ⟶ B) {a b x y}
    (ha : f.underlying.obj a = x) (hb : f.underlying.obj b = y) :
    (E.fiber A a b).proj ≫ (homMap (E.cast.map f) ha hb).underlying =
      (homMap f ha hb).underlying ≫ (E.fiber B x y).proj := by
  cases ha; cases hb; exact E.square f a b

abbrev coneTruncation {F : J ⥤ FilteredCat c} (s : Cone F) (a b : s.pt.Obj) :
    FilteredComplex.ConeTruncation d (inducedHomCone s a b)
      (inducedHomCone (E.cast.mapCone s) a b) where
  component j := E.fiber (F.obj j) _ _
  vertex := E.fiber s.pt a b
  square _ _ f := E.homMap_square (F.map f)
    ((coneObjSection s a).map f) ((coneObjSection s b).map f)
  proj_comm j := E.square (s.π.app j) a b
  fits j := (E.obj (F.obj j)).fits _ _
  fit := (E.obj s.pt).fits _ _

theorem preservesFiniteLimits : PreservesFiniteLimits E.cast :=
  ⟨fun _ _ _ => ⟨fun {_} => ⟨fun {s} hs =>
    ⟨limitOfHomLimits _ (isLimitOfPreserves (objs c) hs)
      (fun a b => (E.coneTruncation s a b).isLimit (isHomLimit hs a b))⟩⟩⟩⟩

end ChangeBounds.TruncationFamily

namespace FilteredCat

open ChangeBounds

instance : PreservesFiniteLimits (reflect c d) :=
  (TruncationFamily.reflect c d).preservesFiniteLimits

instance (h : c.weights ⊆ d.weights) : PreservesFiniteLimits (cut c d h) :=
  (TruncationFamily.cut h).preservesFiniteLimits

instance (h : d.Tighter c) : (loosen h).IsRightAdjoint :=
  (reflectAdj h).isRightAdjoint

end FilteredCat

end

end OAI.CategoryTheory.FilteredDG
