import OAI.Geometry.Skein.WeightedTangle.PortOrientation

/-!
A scale family adjoins a depth parameter to a prism. Admissibility of a scaled operation is
expressed by a local realization of its port layout.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

abbrev Scale := Ioo (0 : ℝ) 1

structure ScaleFamily where
  span : Topology.Prism
  scale : span → Scale
  pl : Topology.AffinePlot.IsPL (fun t => (scale t).val)

structure ScaleFamily.Hom (a b : ScaleFamily) where
  re : b.span ⟶ a.span
  ok (t : b.span) : a.scale (re t) = b.scale t

instance : SmallCategory ScaleFamily where
  Hom := ScaleFamily.Hom
  id _ := ⟨𝟙 _, fun _ => rfl⟩
  comp f g := ⟨g.re ≫ f.re, fun _ => (f.ok _).trans (g.ok _)⟩

abbrev ScaledPrism := Topology.Prismᵒᵖ × ScaleFamily

abbrev baseFunctor := CategoryTheory.Prod.fst Topology.Prismᵒᵖ ScaleFamily

abbrev productParameter (i : ScaledPrism) : Topology.Prism := i.1.unop.prod i.2.span

abbrev parameterFunctor : ScaledPrism ⥤ Topology.Prismᵒᵖ where
  obj i := .op (productParameter i)
  map f := (Topology.Prism.prodMap f.1.unop f.2.re).op
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev parameterProjection (i : ScaledPrism) : productParameter i ⟶ i.1.unop :=
  Topology.Prism.fst _ _

abbrev BareContexts := SpatialAlgebra.ColorsOverPrism (SpatialAlgebra.allSignatures .bare)

open OAI.CategoryTheory.DG.SubstitutionSystem

variable {K : ChamberFamily.{0}} {i j : ScaledPrism}

abbrev associatedBareSite (i : ScaledPrism) (c : ExtendedSitePresheaf K i.1) :
    BareContexts (parameterFunctor.obj i) :=
  (c.interior.pull (parameterProjection i)).showColor

abbrev BareOperation (i : ScaledPrism) (x : TermContext (ExtendedSitePresheaf K i.1))
    (c : ExtendedSitePresheaf K i.1) :=
  Term (x.post (associatedBareSite i)) (associatedBareSite i c)

structure SmallScaleModel (K : ChamberFamily.{0}) where
  admissible (i : ScaledPrism) (c : ExtendedSitePresheaf K i.1) : Prop
  ok (i : ScaledPrism) {x : TermContext (ExtendedSitePresheaf K i.1)} {c} (w : Term x c) (g : BareOperation i x c) : Prop
  support {i : ScaledPrism} {x : TermContext (ExtendedSitePresheaf K i.1)} {c} {w : Term x c} {g : BareOperation i x c} :
    ok i w g → used g = used w
  var_ok {i : ScaledPrism} (x : TermContext (ExtendedSitePresheaf K i.1)) (hx : ∀ a, admissible i (x.color a)) (a : x.Pos) :
    ok i (var x a) (var (x.post (associatedBareSite i)) a)
  sub_ok {i : ScaledPrism} {x y : TermContext (ExtendedSitePresheaf K i.1)} {c}
      {w : Term x c} {g : BareOperation i x c}
      {v : ∀ a, Term y (x.color a)} {h : ∀ a, BareOperation i y (x.color a)}
      (hx : ∀ a, admissible i (x.color a)) (hy : ∀ a, admissible i (y.color a)) (hc : admissible i c)
      {p q} : ok i w g → (∀ a, ok i (v a) (h a)) → ok i (sub w v p) (sub g h q)

  focus {i : ScaledPrism} (x : TermContext (ExtendedSitePresheaf K i.1)) {m} (r : Fin m → x.Pos) (hr : Function.Injective r)
      {c} (hx : ∀ a, admissible i (x.color a)) (hc : admissible i c)
      (w : Term (x.pre r) c) (g : BareOperation i (x.pre r) c) :
    ok i (sub w _ (x.pick r hr).apart)
      (sub g _ ((x.post (associatedBareSite i)).pick r hr).apart) → ok i w g
  carried {i j : ScaledPrism} (f : i ⟶ j) (c : ExtendedSitePresheaf K i.1) :
    admissible i c → admissible j (IndexedSubstitution.carry f.1 c)
  pull_ok {i j : ScaledPrism} (f : i ⟶ j) {x : TermContext (ExtendedSitePresheaf K i.1)} {c}
      (hx : ∀ a, admissible i (x.color a)) (hc : admissible i c) {w : Term x c} {g : BareOperation i x c} :
    ok i w g → ok j ((IndexedSubstitution.rename f.1).term w)
      ((IndexedSubstitution.rename (C := BareContexts) (parameterFunctor.map f)).term g)

namespace SmallScaleModel

variable (D : SmallScaleModel K)

structure AdmissibleColor (i : ScaledPrism) where
  color : ExtendedSitePresheaf K i.1
  admissible : D.admissible i color

variable {D}

abbrev toBare (c : D.AdmissibleColor i) := associatedBareSite i c.color

structure LiftedOperation (x : TermContext (D.AdmissibleColor i)) (c : D.AdmissibleColor i) where
  decoratedOp : Term (x.post AdmissibleColor.color) c.color
  bareOperation : BareOperation i (x.post AdmissibleColor.color) c.color
  ok : D.ok i decoratedOp bareOperation

section
variable {x y : TermContext (D.AdmissibleColor i)} {c : D.AdmissibleColor i}

lemma LiftedOperation.ext {p q : LiftedOperation x c}
    (h : p.decoratedOp = q.decoratedOp) (g : p.bareOperation = q.bareOperation) : p = q := by
  cases p; cases q; cases h; cases g; rfl

lemma LiftedOperation.support (p : LiftedOperation x c) :
    used p.bareOperation = used p.decoratedOp :=
  D.support p.ok

def LiftedOperation.self (x : TermContext (D.AdmissibleColor i)) (a : x.Pos) :
    LiftedOperation x (x.color a) :=
  ⟨_, _, D.var_ok (x.post AdmissibleColor.color) (fun a => (x.color a).admissible) a⟩

def LiftedOperation.join (p : LiftedOperation x c) (q : ∀ a, LiftedOperation y (x.color a))
    (h : DisjointSupports (fun a => used (q a).decoratedOp)) : LiftedOperation y c :=
  ⟨sub p.decoratedOp _ h, sub p.bareOperation (fun a => (q a).bareOperation)
      ((congrArg DisjointSupports (funext fun a => (q a).support)).mpr h),
    D.sub_ok (fun a => (x.color a).admissible) (fun a => (y.color a).admissible) c.admissible p.ok (fun a => (q a).ok)⟩

instance : SubstitutionSystem (D.AdmissibleColor i) where
  Term := LiftedOperation
  used {x} _ p := used (x := x.post AdmissibleColor.color) p.decoratedOp
  var := LiftedOperation.self
  sub := LiftedOperation.join
  used_var x a := used_var (x.post AdmissibleColor.color) a
  used_sub p q h := used_sub p.decoratedOp _ h
  var_sub {x y} a q h := LiftedOperation.ext
    (var_sub (x := x.post AdmissibleColor.color) a _ h)
    (var_sub (x := x.post toBare) a _ _)
  sub_vars p h := LiftedOperation.ext (sub_vars p.decoratedOp h) (sub_vars p.bareOperation _)
  sub_sub p q h v hv g := LiftedOperation.ext (sub_sub p.decoratedOp _ h _ hv g) (sub_sub p.bareOperation _ _ _ _ _)

  restrictSupport x {_} r hr c p hp h := by
    obtain ⟨w, hw, uw⟩ := restrictSupport (x.post AdmissibleColor.color) r hr _ p.decoratedOp hp h
    obtain ⟨g, hg, ug⟩ := restrictSupport (x.post toBare) r hr _ p.bareOperation
      (p.support.symm ▸ hp) ((x.post toBare).pick r hr).apart
    have o := D.focus (x.post AdmissibleColor.color) r hr
      (fun a => (x.color a).admissible) c.admissible w g
      (congrArg₂ (D.ok i) hw hg |>.symm ▸ p.ok)
    exact ⟨⟨w, g, o⟩, LiftedOperation.ext hw hg, fun q k => LiftedOperation.ext
      (uw q.decoratedOp (congrArg LiftedOperation.decoratedOp k)) (ug q.bareOperation (congrArg LiftedOperation.bareOperation k))⟩

end

def AdmissibleColor.pull (c : D.AdmissibleColor i) (f : i ⟶ j) : D.AdmissibleColor j :=
  ⟨_, D.carried f _ c.admissible⟩

instance : IndexedSubstitution D.AdmissibleColor where
  carry f c := c.pull f
  rename f := {
    term := fun {x c} p => ⟨_, _, D.pull_ok f (fun a => (x.color a).admissible) c.admissible p.ok⟩
    support _ := rfl
    variable_eq x a := LiftedOperation.ext
      ((IndexedSubstitution.rename (C := ExtendedSitePresheaf K) f.1).variable_eq (x.post AdmissibleColor.color) a)
      ((IndexedSubstitution.rename (C := BareContexts) (parameterFunctor.map f)).variable_eq (x.post toBare) a)
    substitution p q _ _ := LiftedOperation.ext
      ((IndexedSubstitution.rename (C := ExtendedSitePresheaf K) f.1).substitution (LiftedOperation.decoratedOp p) (fun a => LiftedOperation.decoratedOp (q a)) _ _)
      ((IndexedSubstitution.rename (C := BareContexts) (parameterFunctor.map f)).substitution (LiftedOperation.bareOperation p) (fun a => LiftedOperation.bareOperation (q a)) _ _)
  }
  id_act _ := rfl
  comp_act _ _ := rfl

variable (D)

def forgetCondition :
    IndexedSubstitution.Map D.AdmissibleColor (ExtendedSitePresheaf K) baseFunctor where
  send _ := AdmissibleColor.color
  map _ := {
    term := LiftedOperation.decoratedOp
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  nat _ := rfl

def realize : IndexedSubstitution.Map D.AdmissibleColor BareContexts parameterFunctor where
  send _ := toBare
  map _ := {
    term := LiftedOperation.bareOperation
    support := LiftedOperation.support
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  nat _ := rfl

structure AdmissibleSite (i : ScaledPrism) where
  page : IndexedSitePresheaf K i.1
  admissible : D.admissible i page.extendedSite

variable {D}

def AdmissibleSite.underlying (c : D.AdmissibleSite i) : D.AdmissibleColor i := ⟨_, c.admissible⟩

abbrev inclusionAt (K : ChamberFamily.{0}) (i : ScaledPrism) := (PortAction.includeSites K).map i.1

abbrev functorialAction (K : ChamberFamily.{0}) (i : ScaledPrism) :
    SubstitutionMap (fun c : IndexedSitePresheaf K i.1 => associatedBareSite i c.extendedSite) :=
  ((project K).map i.1).comp (IndexedSubstitution.rename (C := BareContexts)
      (parameterProjection i).op)

def plain (D : SmallScaleModel K) (i : ScaledPrism) {x : TermContext (IndexedSitePresheaf K i.1)}
    {c} (t : Term x c) :=
  D.ok i ((inclusionAt K i).term t) ((functorialAction K i).term t)

abbrev SiteOp (x : TermContext (D.AdmissibleSite i)) (c : D.AdmissibleSite i) :=
  Term (x.post AdmissibleSite.page) c.page

abbrev AdmissibleOp (x : TermContext (D.AdmissibleSite i)) (c : D.AdmissibleSite i) :=
  {t : SiteOp x c // D.plain i t}

namespace AdmissibleOp

variable {x y : TermContext (D.AdmissibleSite i)} {c : D.AdmissibleSite i}

def liftedOperation (t : SmallScaleModel.AdmissibleOp x c) :
    LiftedOperation (x.post AdmissibleSite.underlying) c.underlying :=
  ⟨_, _, t.2⟩

def self (x : TermContext (D.AdmissibleSite i)) (a : x.Pos) :
    SmallScaleModel.AdmissibleOp x (x.color a) := by
  refine ⟨var (x.post AdmissibleSite.page) a, ?_⟩
  unfold plain
  rw [SubstitutionMap.variable_eq, SubstitutionMap.variable_eq]
  exact D.var_ok ((x.post AdmissibleSite.underlying).post AdmissibleColor.color)
    (fun b => (x.color b).admissible) a

section
variable {C D : Type*} [SubstitutionSystem C] [SubstitutionSystem D] {p : C → D}
  (r : SubstitutionMap p)
  {x y : TermContext C} {c : C}

private lemma via (t : Term x c) (q : ∀ a, Term y (x.color a)) (h) :
    r.term (sub t q h) =
      sub (r.term t) _ (r.arrow (x := y) (y := x) ⟨q, h⟩).apart :=
  r.substitution t q h _

lemma via_pick {m} (e : Fin m → x.Pos) (he : Function.Injective e)
    (t : Term (x.pre e) c) :
    r.term (sub t _ (x.pick e he).apart) =
      sub (r.term t) _ ((x.post p).pick e he).apart := by
  have h : r.arrow (x.pick e he) = (x.post p).pick e he :=
    TermContext.hom_ext (fun a => r.variable_eq x (e a))
  rw [via]
  exact congrArg (fun g => sub (r.term t) g.term g.apart) h

end

def join (t : SmallScaleModel.AdmissibleOp x c) (q : ∀ a, SmallScaleModel.AdmissibleOp y
      (x.color a))
    (h : DisjointSupports (fun a => used (q a).val)) : SmallScaleModel.AdmissibleOp y c := by
  refine ⟨sub t.1 _ h, ?_⟩
  unfold plain
  rw [via, via]
  exact D.sub_ok (fun a => (x.color a).admissible) (fun a => (y.color a).admissible)
    c.admissible t.2 (fun a => (q a).2)

instance : SubstitutionSystem (D.AdmissibleSite i) where
  Term := SmallScaleModel.AdmissibleOp
  used {x} _ t := used (x := x.post AdmissibleSite.page) t.1
  var := self
  sub := join
  used_var x a := used_var (x.post AdmissibleSite.page) a
  used_sub t q h := used_sub t.1 _ h
  var_sub {x y} a q h := Subtype.ext (var_sub (x := x.post AdmissibleSite.page) a _ h)
  sub_vars t h := Subtype.ext (sub_vars t.1 h)
  sub_sub t q h v k e := Subtype.ext (sub_sub t.1 _ h _ k e)
  restrictSupport x {_} e he c t hf h := by
    obtain ⟨v, hv, u⟩ := restrictSupport (x.post AdmissibleSite.page) e he _ t.1 hf h
    have z : D.plain i (sub v _ ((x.post AdmissibleSite.page).pick e he).apart) := hv.symm ▸ t.2
    rw [plain, via_pick, via_pick] at z
    have zv := D.focus ((x.post AdmissibleSite.underlying).post AdmissibleColor.color) e he
      (fun a => (x.color a).admissible) c.admissible _ _ z
    exact ⟨⟨v, zv⟩, Subtype.ext hv, fun g k => Subtype.ext (u _ (congrArg Subtype.val k))⟩

end AdmissibleOp

lemma inclusionAt_pull (f : i ⟶ j) {x : TermContext (IndexedSitePresheaf K i.1)} {c}
    (t : Term x c) :
    (inclusionAt K j).term ((IndexedSubstitution.rename f.1).term t) =
      (IndexedSubstitution.rename f.1).term ((inclusionAt K i).term t) :=
  DecoratedOp.ext rfl (PartialOp.outline_pull t f.1.unop)

lemma functorialAction_pull (f : i ⟶ j) {x : TermContext (IndexedSitePresheaf K i.1)} {c}
    (t : Term x c) :
    (functorialAction K j).term ((IndexedSubstitution.rename f.1).term t) =
      (IndexedSubstitution.rename (C := BareContexts) (parameterFunctor.map f)).term
        ((functorialAction K i).term t) := rfl

lemma plain_pull (f : i ⟶ j) {x : TermContext (D.AdmissibleSite i)} {c}
    (t : SmallScaleModel.AdmissibleOp x c) :
    D.plain j ((IndexedSubstitution.rename f.1).term t.1) := by
  rw [plain, inclusionAt_pull f, functorialAction_pull f]
  exact D.pull_ok f (fun a => (x.color a).admissible) c.admissible t.2

instance : IndexedSubstitution D.AdmissibleSite where
  carry f c := ⟨IndexedSubstitution.carry f.1 c.page, D.carried f _ c.admissible⟩
  rename f := {
    term t := ⟨_, plain_pull f (show SmallScaleModel.AdmissibleOp _ _ from t)⟩
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  id_act _ := rfl
  comp_act _ _ := rfl

variable (D)

def forgetSiteCondition :
    IndexedSubstitution.Map D.AdmissibleSite (IndexedSitePresheaf K) baseFunctor where
  send _ := AdmissibleSite.page
  map _ := {
    term := Subtype.val
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  nat _ := rfl

def includeSites : IndexedSubstitution.Map D.AdmissibleSite D.AdmissibleColor (𝟭 _) where
  send _ := AdmissibleSite.underlying
  map i := {
    term := AdmissibleOp.liftedOperation
    support t := (inclusionAt K i).support t.1
    variable_eq x a := LiftedOperation.ext
      ((inclusionAt K i).variable_eq (x.post AdmissibleSite.page) a)
      ((functorialAction K i).variable_eq (x.post AdmissibleSite.page) a)
    substitution t q h _ := LiftedOperation.ext
      ((inclusionAt K i).substitution t.1 _ h _)
      ((functorialAction K i).substitution t.1 _ h _)
  }
  nat f := by
    rw [← SubstitutionMap.raw_comp, ← SubstitutionMap.raw_comp]
    exact SubstitutionMap.raw_eq_of_term (fun _ => rfl) (fun _ _ t =>
      heq_of_eq (LiftedOperation.ext (inclusionAt_pull f t.1).symm (functorialAction_pull f t.1).symm))

lemma square :
    D.forgetSiteCondition.totalMap ⋙ (PortAction.includeSites K).totalMap =
      D.includeSites.totalMap ⋙ D.forgetCondition.totalMap := by
  rw [← IndexedSubstitution.Map.totalMap_comp, ← IndexedSubstitution.Map.totalMap_comp]
  exact IndexedSubstitution.Map.totalMap_eq_of_term (fun _ _ => rfl) (fun _ _ _ _ => HEq.rfl)

open OAI.CategoryTheory.DG.Grothendieck

abbrev cross (x : TotalContext D.AdmissibleSite) :
    (project K).totalMap.obj (D.forgetSiteCondition.totalMap.obj x) ⟶
      D.realize.totalMap.obj (D.includeSites.totalMap.obj x) :=
  lift (IndexedSubstitution.indexedCat BareContexts) (parameterProjection x.base).op
    ((project K).totalMap.obj (D.forgetSiteCondition.totalMap.obj x)).fiber

def across :
    D.forgetSiteCondition.totalMap ⋙ (project K).totalMap ⟶
      D.includeSites.totalMap ⋙ D.realize.totalMap where
  app := D.cross
  naturality x y f := by
    let l := (project K).totalMap.map (D.forgetSiteCondition.totalMap.map f)
    let s := IndexedSubstitution.indexedCat BareContexts
    let h := (s.act (parameterProjection y.base).op).map l.fiber
    refine Grothendieck.ext rfl ?_
    let x' := ((project K).totalMap.obj (D.forgetSiteCondition.totalMap.obj x)).fiber
    let a := (s.act (parameterProjection x.base).op).obj x'
    change h ≫ 𝟙 _ = 𝟙 _ ≫ ((s.act (parameterFunctor.map f.base)).map (𝟙 a)) ≫ h
    rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).symm

end SmallScaleModel

end

end OAI.Geometry.Skein.WeightedTangle.PortAction

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace ScaleFamily
open OAI.Topology.Prism

abbrev pointAtScale (r : Scale) : ScaleFamily :=
  ⟨.unit, fun _ => r, Topology.AffinePlot.isPL_const unit.cell r.val⟩

open OAI.Topology.Prism.WeightInterpolation in
lemma sandwich (x y : ℝ) (t : Topology.Prism.interval) :
    weight (1-0) x y t ∈ Icc (min x y) (max x y) :=
  ⟨(fixed (by norm_num) _ t).symm.le.trans
      (WeightInterpolation.mono (min_le_left _ _) (min_le_right _ _)),
    (WeightInterpolation.mono (le_max_left _ _) (le_max_right _ _)).trans
      (fixed (by norm_num) _ t).le⟩

def interpolate (x y : Scale) (t : Topology.Prism.interval) : Scale :=
  ⟨WeightInterpolation.weight (1-0) x y t,
    lt_of_lt_of_le (lt_min x.prop.1 y.prop.1) (sandwich x y t).1,
    lt_of_le_of_lt (sandwich x y t).2 (max_lt x.prop.2 y.prop.2)⟩

lemma interpolate_eq (x y : Scale) (t : Topology.Prism.interval) :
    interpolate x y t ≤ x ∨ interpolate x y t ≤ y :=
  le_max_iff.mp (sandwich x y t).2

lemma interpolate_zero (x y : Scale) : interpolate x y 0 = x :=
  Subtype.ext (WeightInterpolation.first ..)

lemma interpolate_one (x y : Scale) : interpolate x y 1 = y :=
  Subtype.ext (WeightInterpolation.last (Ioo_subset_Icc_self x.prop) (Ioo_subset_Icc_self y.prop))

variable (r : Scale)

def bridge (v : ScaleFamily) : ScaleFamily where
  span := v.span.prod Topology.Prism.interval
  scale z := interpolate (v.scale (left z)) r (right z)
  pl := WeightInterpolation.weight_piecewiseLinear _ (v.pl.reindex (piecewiseLinear (fst _ _)))
    (Topology.AffinePlot.isPL_const (cell _) r.val) (snd _ _)

def interpolationFunctor : ScaleFamily ⥤ ScaleFamily where
  obj := bridge r
  map f := ⟨prodMap f.re (𝟙 _), fun z => congrArg (fun x => interpolate x r (right z)) (f.ok (left z))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def constantOnSpan : ScaleFamily ⥤ ScaleFamily where
  obj v := ⟨v.span, fun _ => r, Topology.AffinePlot.isPL_const v.span.cell r.val⟩
  map f := ⟨f.re, fun _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def back : interpolationFunctor r ⟶ 𝟭 _ where
  app _ := ⟨onLeft _ (0 : Topology.Prism.interval), fun _ => interpolate_zero ..⟩
  naturality _ _ _ := rfl

def forth : interpolationFunctor r ⟶ constantOnSpan r where
  app _ := ⟨onLeft _ (1 : Topology.Prism.interval), fun _ => interpolate_one ..⟩
  naturality _ _ _ := rfl

def root : (CategoryTheory.Functor.const ScaleFamily).obj (pointAtScale r) ⟶ constantOnSpan r where
  app _ := ⟨const _ unit.point, fun _ => rfl⟩
  naturality _ _ _ := rfl

structure ScaleContraction (F : ScaleFamily ⥤ Type) (b : F.obj (pointAtScale r)) where
  lift (v) : F.obj v → F.obj ((interpolationFunctor r).obj v)

  natural {v w} (f : v ⟶ w) (x : F.obj v) :
    F.map ((interpolationFunctor r).map f) (lift v x) = lift w (F.map f x)
  zero v x : F.map ((back r).app v) (lift v x) = x
  one v x : F.map ((forth r).app v) (lift v x) = F.map ((root r).app v) b

structure ContractibleAtSmallScales (F : ScaleFamily ⥤ Type) : Prop where
  eventually_nonempty : ∀ᶠ r in (atBot : Filter Scale), Nonempty (F.obj (pointAtScale r))
  scaleContraction (r : Scale) (b : F.obj (pointAtScale r)) : Nonempty (ScaleContraction r F b)

lemma scale_filter : (atBot : Filter Scale).NeBot := by
  have : Nonempty Scale := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
  infer_instance

section
variable {F G : ScaleFamily ⥤ Type}

lemma ContractibleAtSmallScales.of_bijective
    (h : ContractibleAtSmallScales F) (u : ∀ v, F.obj v → G.obj v) (w : ∀ v, Bijective (u v))
    (e : ∀ {v t} (f : v ⟶ t) (x : F.obj v), G.map f (u v x) = u t (F.map f x)) :
    ContractibleAtSmallScales G := by
  choose p hp using fun v => (w v).2
  have pu (v x) : p v (u v x) = x := (w v).1 (hp v _)
  refine ⟨h.eventually_nonempty.mono (fun _ a => a.map (u _)), fun r b => ?_⟩
  obtain ⟨k⟩ := h.scaleContraction r (p _ b)
  refine ⟨⟨fun v x => u _ (k.lift v (p v x)), fun f x => ?_, fun v x => ?_, fun v x => ?_⟩⟩

  · obtain ⟨y, rfl⟩ := (w _).2 x
    erw [pu, e ((interpolationFunctor r).map f), e f, k.natural, pu]
  · erw [e, k.zero, hp]
  · erw [e, k.one, ← e, hp]

def productFamily (F G : ScaleFamily ⥤ Type) : ScaleFamily ⥤ Type where
  obj v := F.obj v × G.obj v
  map f := ↾fun x => (F.map f x.1, G.map f x.2)
  map_id _ := by simp; rfl
  map_comp _ _ := by simp; rfl

lemma ContractibleAtSmallScales.productFamily (h : ContractibleAtSmallScales F)
    (k : ContractibleAtSmallScales G) :
    ContractibleAtSmallScales (productFamily F G) := by
  refine ⟨(h.eventually_nonempty.and k.eventually_nonempty).mono
      (fun _ a => ⟨(a.1.some, a.2.some)⟩), fun r b => ?_⟩
  obtain ⟨s⟩ := h.scaleContraction r b.1
  obtain ⟨t⟩ := k.scaleContraction r b.2
  exact ⟨⟨fun v x => (s.lift v x.1, t.lift v x.2),
    fun f x => Prod.ext (s.natural f x.1) (t.natural f x.2),
    fun v x => Prod.ext (s.zero v x.1) (t.zero v x.2),
    fun v x => Prod.ext (s.one v x.1) (t.one v x.2)⟩⟩

end

variable {J : Type}

def tuple (F : J → ScaleFamily ⥤ Type) : ScaleFamily ⥤ Type where
  obj v := ∀ j, (F j).obj v
  map f := ↾fun x j => (F j).map f (x j)
  map_id v := by
    ext x j
    exact congr($( (F j).map_id v ) _)
  map_comp f g := by
    ext x j
    exact congr($( (F j).map_comp f g ) _)

lemma contractibleAtSmallScales_tuple [Finite J] (F : J → ScaleFamily ⥤ Type)
    (h : ∀ j, ContractibleAtSmallScales (F j)) :
    ContractibleAtSmallScales (tuple F) where
  eventually_nonempty := (eventually_all.mpr (fun j => (h j).eventually_nonempty)).mono
    (fun _ x => ⟨fun j => (x j).some⟩)
  scaleContraction r b := by
    let t (j) := ((h j).scaleContraction r (b j)).some
    exact ⟨⟨fun v x j => (t j).lift v (x j),
      fun f x => funext fun j => (t j).natural f (x j),
      fun v x => funext fun j => (t j).zero v (x j),
      fun v x => funext fun j => (t j).one v (x j)⟩⟩

structure EventuallyStable (P : ScaleFamily → Prop) : Prop where
  eventually_holds : ∀ᶠ r in (atBot : Filter Scale), P (pointAtScale r)
  bridge {r : Scale} {v : ScaleFamily} : P (pointAtScale r) → P v → P (bridge r v)

lemma EventuallyStable.of {P Q : ScaleFamily → Prop} (h : EventuallyStable P) (e : ∀ v, P v ↔ Q v) :
    EventuallyStable Q :=
  show EventuallyStable Q from (show P = Q from funext fun v => propext (e v)) ▸ h

def predicateFamily (P : ScaleFamily → Prop) (f : ∀ {v w : ScaleFamily}, (v ⟶ w) → P v → P w) :
    ScaleFamily ⥤ Type where
  obj v := PLift (P v)
  map r := ↾fun x => ⟨f r x.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma EventuallyStable.predicateFamily {P : ScaleFamily → Prop} (h : EventuallyStable P)
    (f : ∀ {v w : ScaleFamily}, (v ⟶ w) → P v → P w) :
    ContractibleAtSmallScales (predicateFamily P f) :=
  ⟨h.eventually_holds.mono (fun _ x => ⟨⟨x⟩⟩), fun _ b =>
    ⟨⟨fun _ x => ⟨h.bridge b.down x.down⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩⟩

end ScaleFamily

open OAI.CategoryTheory.DG.SubstitutionSystem

variable {K : ChamberFamily.{0}} {H : Topology.Prismᵒᵖ} {v w : ScaleFamily}

abbrev vertical (H : Topology.Prismᵒᵖ) (f : v ⟶ w) :
    (H, v) ⟶ (H, w) := (𝟙 _, f)

namespace SmallScaleModel
variable (D : SmallScaleModel K)

abbrev admissibleAt (c : ExtendedSitePresheaf K H) (v : ScaleFamily) : Prop := D.admissible (H, v) c

abbrev admissibleAt_map (c : ExtendedSitePresheaf K H) (f : v ⟶ w) :
    D.admissibleAt c v → D.admissibleAt c w := D.carried (vertical H f) _

abbrev AdmissibleInputs (x : TermContext (ExtendedSitePresheaf K H)) (v : ScaleFamily) :=
  ∀ i, D.admissibleAt (x.color i) v

section
variable {x : TermContext (ExtendedSitePresheaf K H)} {c : ExtendedSitePresheaf K H}

def Covers (t : Term x c) (g : BareOperation (H, v) x c) : Prop :=
  D.AdmissibleInputs x v ∧ D.admissibleAt c v ∧ D.ok (H, v) t g

abbrev reindex (f : v ⟶ w) : BareOperation (H, v) x c → BareOperation (H, w) x c :=
  (IndexedSubstitution.rename (C := BareContexts) (parameterFunctor.map (vertical H f))).term

lemma covered (f : v ⟶ w) (t : Term x c)
    (g : BareOperation (H, v) x c) (h : D.Covers t g) :
    D.Covers t (reindex f g) :=
  ⟨fun i => D.admissibleAt_map _ f (h.1 i), D.admissibleAt_map c f h.2.1,
    D.pull_ok (vertical H f) h.1 h.2.1 h.2.2⟩

def realizationsOf (t : Term x c) : ScaleFamily ⥤ Type where
  obj v := {g : BareOperation (H, v) x c // D.Covers t g}
  map f := ↾fun g => ⟨_, D.covered f t g.1 g.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end

section
variable {x : TermContext (IndexedSitePresheaf K H)} {c : IndexedSitePresheaf K H}

def Fits (t : Term x c) (v : ScaleFamily) : Prop :=
  D.AdmissibleInputs (x.post IndexedSite.extendedSite) v ∧ D.admissibleAt c.extendedSite v ∧
    D.plain (H, v) t

lemma fits (t : Term x c) (f : v ⟶ w) (h : D.Fits t v) : D.Fits t w :=
  D.covered f ((inclusionAt K (H, v)).term t) ((functorialAction K (H, v)).term t) h

end

structure SmallScaleExistence : Prop where
  able {H : Topology.Prismᵒᵖ} (c : ExtendedSitePresheaf K H) : ScaleFamily.EventuallyStable (D.admissibleAt c)
  operations {H : Topology.Prismᵒᵖ} {x : TermContext (ExtendedSitePresheaf K H)} {c} (t : Term x c) :
    ScaleFamily.ContractibleAtSmallScales (D.realizationsOf t)
  plain {H : Topology.Prismᵒᵖ} {x : TermContext (IndexedSitePresheaf K H)} {c} (t : Term x c) :
    ScaleFamily.EventuallyStable (D.Fits t)

end SmallScaleModel

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
