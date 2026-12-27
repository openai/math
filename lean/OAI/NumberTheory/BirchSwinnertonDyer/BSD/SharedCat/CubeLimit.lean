module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cube
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Algebra.Homology.QuasiIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Embedding.ClosedMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TotalSingle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology

/-!
# Infinite cube by restriction to all finite subcubes

Over an abelian category with exact inverse limits:

* Even for an unbounded complex and an infinite cube, products used for
  totalization give invariance under quasi-isomorphisms.
* Acyclicity by working along one direction.

As in `FaceBigLimit` (which treats positive simplices), take the limit
of finite restrictions also on cohomology. For directional slicing start
at finite subsets containing the vertex in question.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite _root_.HomologicalComplex HomologicalComplex
universe w

namespace BSD.SharedCat

variable {C : Type*} [Category* C] [Abelian C]

namespace HomologyLimit

variable {J : Type*} [Category* J] [HasLimitsOfShape J C] [HasExactLimitsOfShape J C]
  {X Y : J ⥤ CochainComplex C ℤ} {x : Cone X} {y : Cone Y}

public lemma quasiIso (hx : IsLimit x) (hy : IsLimit y) (f : X ⟶ Y) (g : x.pt ⟶ y.pt)
    (w : ∀ j, g ≫ y.π.app j = x.π.app j ≫ f.app j) (hf : ∀ j, QuasiIso (f.app j)) :
    QuasiIso g := by
  refine (quasiIso_iff g).mpr fun i => ?_
  let H := homologyFunctor C (ComplexShape.up ℤ) i
  let a := Functor.whiskerRight f H
  have : IsIso a := (NatTrans.isIso_iff_isIso_app _).mpr fun j =>
    inferInstanceAs (IsIso (homologyMap (f.app j) i))
  have : PreservesLimitsOfShape J H := preserves_of_exact i
  let p := isLimitOfPreserves H hx
  let q := isLimitOfPreserves H hy
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (H.map g)
  have : H.map g = (p.conePointsIsoOfNatIso q (asIso a)).hom := q.hom_ext fun j => by
    refine Eq.trans ?_ (p.conePointsIsoOfNatIso_hom_comp q _ j).symm
    change _ ≫ H.map _ = H.map _ ≫ H.map _
    rw [← Functor.map_comp, w]
    exact H.map_comp _ _
  exact this.symm ▸ inferInstance

lemma acyclic' (hx : IsLimit x)
    (h : ∀ j, ∃ (k : J) (_ : k ⟶ j), (X.obj k).Acyclic) : x.pt.Acyclic := by
  intro i
  let H := homologyFunctor C (ComplexShape.up ℤ) i
  have : PreservesLimitsOfShape J H := preserves_of_exact i
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  refine (isLimitOfPreserves H hx).hom_ext fun j => ?_
  obtain ⟨k, f, hk⟩ := h j
  erw [← (H.mapCone x).w f, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (((exactAt_iff_isZero_homology _ _).mp (hk i)).eq_of_tgt _ _)

public lemma acyclic (hx : IsLimit x) (h : ∀ j, (X.obj j).Acyclic) : x.pt.Acyclic :=
  acyclic' hx fun j => ⟨_, 𝟙 _, h j⟩

end HomologyLimit

variable {I : Type w} [LinearOrder I]

namespace CubeLimit

def inc (s : Finset I) : Cell.Embedding (cubeFr s) (cube I) where
  e := .subtype _
  deg _ := rfl
  inc _ _ := rfl

lemma inc_lower (s : Finset I) : (inc s).Lower := (inc s).lower <| by
  rintro _ a h ⟨b, rfl⟩
  exact ⟨⟨a, h.trans b.property⟩, rfl⟩

def sub {s t : Finset I} (h : s ≤ t) : Cell.Embedding (cubeFr s) (cubeFr t) where
  e :=
    { toFun := fun a => ⟨a.val, le_trans a.property h⟩
      inj' := fun _ _ he => Subtype.ext (congrArg (fun a : Subsets t => a.val) he)
      map_rel_iff' := Iff.rfl }
  deg _ := rfl
  inc _ _ := rfl

lemma sub_lower {s t : Finset I} (h : s ≤ t) : (sub h).Lower := (sub h).lower <| by
  rintro _ a k ⟨b, rfl⟩
  exact ⟨⟨a.val, le_trans (show a.val ≤ b.val from k) b.property⟩, rfl⟩

variable (X : ChDiagram (Finset I) C)

abbrev part (s : Finset I) := (cubeFr s).total ((inc s).pull X)

def res {s t : Finset I} (h : s ≤ t) : part X t ⟶ part X s :=
  (sub h).totalRes _ (sub_lower h)

abbrev proj (s : Finset I) := (cubeFr s).totalπ ((inc s).pull X)

lemma res_proj {s t : Finset I} (h : s ≤ t) (n q) (i) :
    (res X h).f n ≫ proj X s n q i = proj X t n q (sub h i) :=
  (sub h).totalRes_totalπ ..

def sys : (Finset I)ᵒᵖ ⥤ CochainComplex C ℤ where
  obj s := part X s.unop
  map f := res X f.unop.le
  map_id s := by
    ext n
    refine Cell.totalπ_ext _ _ fun q i _ => ?_
    rw [id_f, Category.id_comp]
    exact res_proj ..
  map_comp f g := Cell.Embedding.totalRes_trans _ _ ((inc _).pull X)
    (sub_lower g.unop.le) (sub_lower f.unop.le)

variable {X} in
def map {Y : ChDiagram (Finset I) C} (f : X ⟶ Y) : sys X ⟶ sys Y where
  app s := (cubeFr s.unop).totalMap ((inc _).pullMap f)
  naturality _ _ g := ((sub _).totalRes_naturality (sub_lower g.unop.le) ((inc _).pullMap f)).symm

variable [HasProducts.{w} C]

def cut (s : Finset I) : (cube I).total X ⟶ part X s := (inc s).totalRes _ (inc_lower s)

lemma cut_proj (s : Finset I) (n q) (i) :
    (cut X s).f n ≫ proj X s n q i = (cube I).totalπ X n q i.val :=
  (inc s).totalRes_totalπ ..

def cone : Cone (sys X) where
  pt := (cube I).total X
  π :=
    { app := fun s => cut X s.unop
      naturality := fun s _ f => by
        erw [Functor.const_obj_map, Category.id_comp]
        exact Cell.Embedding.totalRes_trans _ _ X (sub_lower f.unop.le) (inc_lower s.unop) }

lemma jointly (n : ℤ) {A : C} {f g : A ⟶ ((cube I).total X).X n}
    (h : ∀ s, f ≫ (cut X s).f n = g ≫ (cut X s).f n) : f = g := by
  refine (cube I).totalπ_ext _ fun q i _ => ?_
  have hp := cut_proj X i n q ⟨i, le_rfl⟩
  erw [← hp, ← Category.assoc, h, Category.assoc]

lemma exists_lift (n : ℤ) {A : C}
    (p : ∀ s, A ⟶ (part X s).X n)
    (hp : ∀ {s t} (h : s ≤ t), p t ≫ (res X h).f n = p s) :
    ∃ f, ∀ s, f ≫ (cut X s).f n = p s := by
  refine ⟨(cube I).totalLift X n (fun q i _ => p i ≫ proj X i n q ⟨i, le_rfl⟩), fun s =>
    (cubeFr s).totalπ_ext _ fun q i hi => ?_⟩
  erw [Category.assoc, cut_proj, (cube I).totalLift_totalπ _ _ _ i.val hi, ← hp i.property,
    Category.assoc, res_proj]
  rfl

def isLimit : IsLimit (cone X) := by
  refine isLimitOfEval _ _ fun n => ?_
  let ex (c : Cone (sys X ⋙ eval C _ n)) :=
    exists_lift X n (fun s => c.π.app (op s)) fun h => c.w (homOfLE h).op
  exact
    { lift := fun c => (ex c).choose
      fac := fun c s => (ex c).choose_spec s.unop
      uniq := fun c _ h => jointly X n fun s =>
        (h (op s)).trans ((ex c).choose_spec s).symm }

end CubeLimit

open CubeLimit

variable [HasProducts.{w} C] [HasLimitsOfShape (Finset I)ᵒᵖ C]
  [HasExactLimitsOfShape (Finset I)ᵒᵖ C]

/-- Totalization on the infinite cube sends pointwise quasi-isos to quasi-isos. -/
public lemma Cube.quasiIso {X Y : ChDiagram (Finset I) C} (f : X ⟶ Y)
    (h : ∀ i, QuasiIso (f.app i)) :
    QuasiIso ((cube I).totalMap f) :=
  HomologyLimit.quasiIso (isLimit X) (isLimit Y) (CubeLimit.map f) _
    (fun s => (CubeLimit.inc _).totalRes_naturality (inc_lower s.unop) f)
    (fun s => (cubeFr s.unop).quasiIso_totalMap ((CubeLimit.inc _).pullMap f) fun i => h i.val)

public lemma Cube.total_acyclic (X : ChDiagram (Finset I) C) (i : I)
    (h : ∀ s, i ∉ s → QuasiIso (X.map (homOfLE (Finset.subset_insert i s)))) :
    ((cube I).total X).Acyclic := by
  refine HomologyLimit.acyclic' (isLimit X) fun s => ?_
  let t := insert i s.unop
  refine ⟨op t, (homOfLE (Finset.subset_insert i s.unop)).op, ?_⟩
  have d := CubeFr.Slice.erase (show i ∈ t from Finset.mem_insert_self _ _)
  exact d.direction.total_acyclic_of_quasiIso ((CubeLimit.inc t).pull X) fun u => h _ (d.absent u)

/-- A cube invertible along one axis is acyclic, also for infinite cubes. -/
public lemma Cube.acyclic (X : Finset I ⥤ C) (i : I)
    (h : ∀ s, i ∉ s → IsIso (X.map (homOfLE (Finset.subset_insert i s)))) :
    ((cube I).cochain X).Acyclic := by
  intro n
  refine (exactAt_iff_of_quasiIsoAt ((cube I).totalSingle₀ X).hom n).mp
    (Cube.total_acyclic _ i (fun s hs => ?_) n)
  have := h s hs
  change QuasiIso ((single C (ComplexShape.up ℤ) 0).map
    (X.map (homOfLE (Finset.subset_insert i s))))
  infer_instance

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
