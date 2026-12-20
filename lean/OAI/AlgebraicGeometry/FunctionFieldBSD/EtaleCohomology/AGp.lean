module

public import OAI.NumberTheory.Transcendence.Deep.Et.EtO
public import OAI.NumberTheory.Transcendence.Deep.Et.LocTower
public import OAI.NumberTheory.Transcendence.Geo.Limit.Base
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbArrow
public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.GroupSections

/-!
# The étale abelian sheaf of an algebraic group

Model with stalks definitionally points on strict henselizations.
Uses the germ/sheaf construction method of `Deep.Et.EtO`.
Assume S locally Noetherian (ensure local finite presentation).

* `A.et s` over any s : X ⟶ S.
* `A.etSections s`, `A.etSec s U`: identification of sections.
* `A.etPull f e` over f : Y ⟶ X, e : f ≫ s = s'.
* `g.et s` for vertical g : A ⟶ B; also Cart.et, HomRel.et.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry CategoryTheory OverPoint OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S T X Y Z : Scheme.{0}} {U V : X.EtChart}

namespace OverPoint
attribute [local implicit_reducible] WithTop.recTopCoe

lemma span_descend (x : X.GeomPt) (π : Y ⟶ S) [LocallyOfFinitePresentation π]
    (s : X ⟶ S) (a : x.loc ⟶ Y) (h : a ≫ π = x.locMap ≫ s) :
    ∃ (U : X.EtChart) (t : x.Lift U.hom) (b : U.left ⟶ Y),
      b ≫ π = U.hom ≫ s ∧ t.span ≫ b = a := by
  obtain ⟨i,hi⟩ := Spread.exists_stage (WithTop x.Idx)
  obtain ⟨j,hj,_,b,e,f⟩ := (x.locTower.descends_map hi π (x.locProj i ≫ s) a
    (by rw [h, locProj_nat_assoc]; rfl)).exists_stage
  rw [locProj_nat_assoc] at f
  exact ⟨x.locChart ⟨_,hj⟩, x.locLiftAt j, b, f, by rw [span_locLiftAt]; exact e⟩

lemma span_local_eq (x : X.GeomPt) (π : Y ⟶ S) [LocallyOfFiniteType π]
    (t : x.Lift U.hom) {a b : U.left ⟶ Y} (h : a ≫ π = b ≫ π)
    (e : t.span ≫ a = t.span ≫ b) :
    ∃ (V : X.EtChart) (v : x.Lift V.hom) (f : V ⟶ U),
      v.res f = t ∧ f.left ≫ a = f.left ≫ b := by
  obtain ⟨i,f,rfl⟩ := x.locChart_factor t
  rw [span_res, span_locLiftAt, Category.assoc, Category.assoc] at e
  obtain ⟨j,hj,hij,he⟩ := (x.locTower.eventually_map_eq i.property π
    (by rw [Category.assoc, Category.assoc, h]) e).exists_stage
  rw [← Category.assoc, ← Category.assoc] at he
  exact ⟨x.locChart ⟨_,hj⟩, x.locLiftAt j, x.locChartMap hij ≫ f,
    Lift.ext (x.locLiftAt_map_assoc hij f.left), he⟩

end OverPoint

namespace AGp

variable (A : AGp S) (s : X ⟶ S) {x : X.GeomPt}

abbrev etGerm (t : x.Lift U.hom) :
    Sec A (U.hom ≫ s) →+ A.pt (s.pt x.locPoint) :=
  Sec.atPt t.spanPt (by rw [Scheme.pt.pt_comp, Lift.pt_spanPt])

lemma etGerm_res (f : V ⟶ U) (t : x.Lift V.hom) (a : Sec A (U.hom ≫ s)) :
    A.etGerm s (t.res f) a = A.etGerm s t (Sec.pull f.left (f.w_assoc s) a) :=
  pt.ext (Scheme.pt.ext (by change (t.res f).span ≫ _ = _; rw [span_res, Category.assoc]; rfl))

variable [IsLocallyNoetherian S]

def etSheets : Sheets (fun x : (EtSite X).pt => A.pt (s.pt x.locPoint)) where
  Good {U} r := ∃ a : Sec A (U.hom ≫ s), ∀ x t, r x t = A.etGerm s t a
  res f _ := by
    rintro ⟨a,h⟩
    exact ⟨_, fun x t => (h ..).trans (A.etGerm_res s f t a)⟩
  locality {U r} h := by
    obtain ⟨a,ha⟩ := EtSite.glue_span (U := U) (fun x t => (r x t).val.hom) (by
      intro x t
      obtain ⟨V,v,f,hf,b,hb⟩ := h x t
      exact ⟨V,v,f,hf,b.hom,fun y u => congrArg (·.val.hom) (hb y u)⟩)
    have he : a ≫ A.alg.π = U.hom ≫ s := EtSite.ext_span U fun x t => by
      rw [← Category.assoc, ← ha, t.span_fac_assoc]
      exact congrArg Scheme.pt.hom (r x t).property
    exact ⟨⟨a,he⟩,fun x t => pt.ext (Scheme.pt.ext (ha x t))⟩
  exists_good {x} a := by
    obtain ⟨U,t,b,h,e⟩ := x.span_descend A.alg.π s a.val.hom (congrArg Scheme.pt.hom a.property)
    exact ⟨U,t,(fun _ v => A.etGerm s v ⟨b,h⟩),
      ⟨_,fun _ _ => rfl⟩,pt.ext (Scheme.pt.ext e)⟩
  local_eq := by
    rintro U _ _ ⟨a,ha⟩ ⟨b,hb⟩ x t h
    rw [ha,hb] at h
    obtain ⟨V,v,f,hf,e⟩ := x.span_local_eq A.alg.π t (a.over.trans b.over.symm)
      (congrArg (·.val.hom) h)
    refine ⟨V,v,f,hf,fun y u => ?_⟩
    rw [ha,hb]
    exact (A.etGerm_res s f u a).trans
      ((congrArg _ (Sec.ext e)).trans (A.etGerm_res s f u b).symm)

instance : (A.etSheets s).Additive where
  zero _ := ⟨0,fun _ _ => (map_zero _).symm⟩
  add := by
    rintro U _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun x t => by rw [map_add,← ha,← hb]⟩
  neg := by
    rintro U _ ⟨a,ha⟩
    exact ⟨-a,fun x t => by rw [map_neg,← ha]⟩

/-- Étale abelian sheaf represented by A over X. -/
abbrev et : AbSh.{1,0} (EtSite X) where
  stalk x := .of (A.pt (s.pt x.locPoint))
  sheets := A.etSheets s
  additive := by exact inferInstanceAs (A.etSheets s).Additive

lemma et_good_iff (r : (EtSite X).Fam (fun x => A.pt (s.pt x.locPoint)) U) :
    (A.et s).sheets.Good (U := U) r ↔
      ∃ a, ∀ x t, r x t = A.etGerm s t a := Iff.rfl

/-- Chart sections. -/
def etSec (U : X.EtChart) : Sec A (U.hom ≫ s) ≃+ (A.et s).Sec U where
  toEquiv := Equiv.ofBijective
    (fun a => (A.et s).sheets.mkSec (fun _ t => A.etGerm s t a) ⟨_,fun _ _ => rfl⟩)
    ⟨fun _ _ e => Sec.ext (EtSite.ext_span U fun x t => congrArg
      (fun r => (pt.val (r.app x t)).hom) e), fun r => by
      obtain ⟨a,h⟩ := r.good
      exact ⟨a,Sheets.Hom.ext (funext fun x => funext fun t => (h x t).symm)⟩⟩
  map_add' a b := Sheets.Hom.ext (funext fun _ => funext fun t => map_add (A.etGerm s t) a b)

@[simp] lemma etSec_apply (a : Sec A (U.hom ≫ s)) (t : x.Lift U.hom) :
    (A.etSec s U a).app x t = A.etGerm s t a := rfl

lemma et_global (a : Sec A s) :
    (A.et s).sheets.Global (fun x => Sec.atPt x.locPoint rfl a) := by
  intro U
  refine ⟨a.restrict U.hom,fun x t => pt.ext (Scheme.pt.ext ?_)⟩
  exact (t.span_fac_assoc a.hom).symm

/-- Global sections. -/
def etSections : Sec A s ≃+ (A.et s).Sections where
  toEquiv := Equiv.ofBijective
    (fun a => (A.et s).sheets.mkGlobal _ (A.et_global s a))
    ⟨fun _ _ e => Sec.ext (ext_locMap fun x => congrArg
      (fun r => (pt.val (r.app x ())).hom) e), fun r => by
      obtain ⟨a,h⟩ := r.isGlobal (Scheme.EtChart.of (𝟙 X))
      refine ⟨⟨a.hom,a.over.trans (Category.id_comp _)⟩,Sheets.Hom.ext ?_⟩
      funext x u
      let t : x.Lift (𝟙 X) := ⟨x.hom,Category.comp_id _⟩
      refine Eq.trans (pt.ext (Scheme.pt.ext ?_)) (h x t).symm
      exact congrArg (· ≫ a.hom)
        (t.span_fac.symm.trans (Category.comp_id _))⟩
  map_add' a b := Sheets.Hom.ext
    (funext fun x => funext fun _ => map_add (Sec.atPt x.locPoint rfl) a b)

@[simp] lemma etSections_apply (a : Sec A s) (x : X.GeomPt) (u : Unit) :
    (A.etSections s a).app x u = Sec.atPt x.locPoint rfl a := rfl

variable {s} {s' : Y ⟶ S}

omit [IsLocallyNoetherian S] in
lemma etPullPt (f : Y ⟶ X) (e : f ≫ s = s') (y : Y.GeomPt) :
    (s.pt (y.push f).locPoint).map (y.mapO f) = s'.pt y.locPoint := by
  rw [← Scheme.pt.pt_map, locPoint_mapO, ← Scheme.pt.pt_comp, e]

/-- Pullback on the represented étale sheaf. -/
@[implicit_reducible]
def etPull (f : Y ⟶ X) (e : f ≫ s = s') : (A.et s).Arrow (A.et s') where
  base := EtSite.map f
  app y := A.map _ (etPullPt f e y)
  map := by
    apply OverSite.from_pull
    intro U V g w r
    obtain ⟨a, rfl⟩ := (A.etSec s V).surjective r
    refine ⟨Sec.pull g (by rw [w.w_assoc, e]) a, fun y t => pt.ext ?_⟩
    change (a.hom.pt (t.map w).spanPt).map (y.mapO f) =
      Scheme.Hom.pt (g ≫ a.hom) t.spanPt
    rw [← Scheme.pt.pt_map, Lift.spanPt_map, Scheme.pt.pt_comp]

@[simp] lemma etPull_base (f : Y ⟶ X) (e : f ≫ s = s') :
    (A.etPull f e).base = EtSite.map f := rfl

lemma etPull_app (f : Y ⟶ X) (e : f ≫ s = s') (y : Y.GeomPt) :
    (A.etPull f e).app y = A.map _ (etPullPt f e y) := rfl

@[simp] lemma etPull_id :
    A.etPull (𝟙 X) (Category.id_comp s) = .id (A.et s) := by
  refine AbSh.Arrow.ext (EtSite.map_id ..) fun y => heq_of_eq (AddMonoidHom.ext fun a => ?_)
  exact (DFunLike.congr_fun (map_congr y.mapO_id) a).trans (map_id a)

lemma etPull_comp {s'' : Z ⟶ S}
    (f : Y ⟶ X) (e : f ≫ s = s') (g : Z ⟶ Y) (e' : g ≫ s' = s'') :
    (A.etPull g e').comp (A.etPull f e) =
      A.etPull (g ≫ f) (by rw [Category.assoc, e, e']) := by
  refine AbSh.Arrow.ext (EtSite.map_comp ..).symm fun y => heq_of_eq (AddMonoidHom.ext fun a => ?_)
  exact (map_map _ (etPullPt f e _) _ (etPullPt g e' y) a).trans
    (DFunLike.congr_fun (map_congr (y.mapO_comp g f).symm) a)

lemma etPull_bijective (f : Y ⟶ X) [StrictUniqueLift f] (e : f ≫ s = s') (y : Y.GeomPt) :
    Function.Bijective ((A.etPull f e).app y) :=
  (A.mapEquiv (.ofBijective _ (y.bijective_mapO f)) (etPullPt f e y)).bijective

variable {A} {B C : AGp S} (s)

/-- Functoriality in the group. -/
def Hom.et (f : A ⟶ B) (s : X ⟶ S) : (A.et s).Hom (B.et s) where
  app x := f.pt _
  map := by
    rintro U r ⟨a,h⟩
    refine ⟨Sec.map f a,fun x t => ?_⟩
    change f.pt _ (r x t) = _
    rw [h]
    exact (Sec.atPt_map ..).symm

lemma et_app (f : A ⟶ B) (x : X.GeomPt) :
    (f.et s).app x = f.pt (s.pt x.locPoint) := rfl

@[simp] lemma id_et : Hom.et (𝟙 A) s = .id (A.et s) := rfl

@[simp] lemma comp_et (f : A ⟶ B) (g : B ⟶ C) :
    Hom.et (f ≫ g) s = (g.et s).comp (f.et s) := rfl

@[simp] lemma zero_et : Hom.et (0 : A ⟶ B) s = 0 := rfl

@[simp] lemma add_et (f g : A ⟶ B) :
    Hom.et (f + g) s = f.et s + g.et s := rfl

@[simp] lemma neg_et (f : A ⟶ B) :
    Hom.et (-f) s = -f.et s := rfl

@[simp] lemma sub_et (f g : A ⟶ B) :
    Hom.et (f - g) s = f.et s - g.et s := rfl

@[simp] lemma nsmul_et (f : A ⟶ B) (n : ℕ) :
    Hom.et (n • f) s = n • f.et s := rfl

@[simp] lemma zsmul_et (f : A ⟶ B) (n : ℤ) :
    Hom.et (n • f) s = n • f.et s := rfl

lemma et_etPull (g : A ⟶ B) (f : Y ⟶ X) (e : f ≫ s = s') :
    (g.et s').arrow.comp (A.etPull f e) =
      (B.etPull f e).comp (g.et s).arrow :=
  AbSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm)
    fun y => heq_of_eq (AddMonoidHom.ext fun a =>
      g.naturality _ (etPullPt f e y) a)

end AGp

variable {A : AGp S} {B : AGp T} {u : S ⟶ T}
variable {s : X ⟶ S} {t : X ⟶ T}

lemma AGp.etMapPt (e : s ≫ u = t) (x : X.GeomPt) :
    u.pt (s.pt x.locPoint) = t.pt x.locPoint := by
  rw [← Scheme.pt.pt_comp,e]

variable [IsLocallyNoetherian S] [IsLocallyNoetherian T]

namespace PeriodRelations.ModularPeriods.HomRel

def et (g : HomRel A B u) (e : s ≫ u = t) : (A.et s).Hom (B.et t) where
  app x := g.pt (AGp.etMapPt e x)
  map := by
    rintro U r ⟨a,h⟩
    refine ⟨g.push (by rw [Category.assoc,e]) a,fun x t => ?_⟩
    change g.pt _ (r x t) = _
    rw [h]
    exact AGp.pt.ext (Scheme.pt.pt_comp ..).symm

lemma et_app (g : HomRel A B u) (e : s ≫ u = t) (x : X.GeomPt) :
    (g.et e).app x = g.pt (AGp.etMapPt e x) := rfl

@[simp] lemma ofHom_et {B : AGp S} (g : A ⟶ B) :
    (ofHom g).et (Category.comp_id s) = g.et s :=
  AbSh.Hom.app_injective (funext fun _ => AddMonoidHom.ext (ofHom_pt g))

lemma et_etPull {s' : Y ⟶ S} {t' : Y ⟶ T}
    (g : HomRel A B u) (e : s ≫ u = t)
    (f : Y ⟶ X) (hs : f ≫ s = s') (ht : f ≫ t = t') :
    (g.et (by rw [← hs,Category.assoc,e,ht])).arrow.comp (A.etPull f hs) =
      (B.etPull f ht).comp (g.et e).arrow :=
  AbSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm)
    fun _ => heq_of_eq (AddMonoidHom.ext fun _ =>
      AGp.pt.ext (Scheme.pt.pt_map ..))

end PeriodRelations.ModularPeriods.HomRel

namespace AGp.Cart

/-- The isomorphism induced by base change. -/
abbrev et (c : Cart u A B) (e : s ≫ u = t) : (A.et s).Hom (B.et t) :=
  (HomRel.ofCart c).et e

lemma et_app (c : Cart u A B) (e : s ≫ u = t) (x : X.GeomPt) :
    (c.et e).app x = (c.pt (AGp.etMapPt e x)).toAddMonoidHom := rfl

lemma et_bijective (c : Cart u A B) (e : s ≫ u = t) (x : X.GeomPt) :
    Function.Bijective ((c.et e).app x) :=
  (c.pt (AGp.etMapPt e x)).bijective

end AGp.Cart

end OAI.NumberTheory.Transcendence
