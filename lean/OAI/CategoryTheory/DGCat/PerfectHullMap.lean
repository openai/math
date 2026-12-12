import OAI.CategoryTheory.DGCat.PerfectHull

/-!
Quasi-full faithfulness of maps between perfect hulls can be tested on the generating objects.
-/

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex BigradedDG Function Bigraded
open scoped BigOperators Classical
noncomputable section

variable {A B : DGCategory} (F : DGFunctor A B)
namespace CountableFamily
open BigradedDG.Cochain
variable (x y z : CountableFamily A) (a b : A.Obj)

def map : CountableFamily B := ⟨x.indices, F.obj ∘ x.obj⟩
local notation "X" => map F x

def mapColumn (a) : Hom (column A x a) (column B X (F.obj a)) :=
  Coprod.map _root_.id fun _ => F.map _ _

@[simp] lemma mapColumn_inclusion (a i q) :
    mapColumn F x a (Coprod.put (homFamily A x a) i q) = Coprod.put (homFamily B X _) i
      (F.map a _ q) := by
 erw [mapColumn, Coprod.map_put]; rfl

def mapHom : Hom (CountableFamily.homMatrix A x y) (CountableFamily.homMatrix B X (map F y)) :=
 GradedProduct.map _ fun i => mapColumn F y (x.obj i)

@[simp] lemma eval_mapHom (i q) :
    GradedProduct.ev (fun k => column B (map F y) ((map F x).obj k)) (mapHom F x y q) i =
    mapColumn F y (x.obj i) (GradedProduct.ev _ q i) := rfl

set_option maxHeartbeats 1200000 in
lemma mapColumn_precompose (U Y : A.Obj) (f q) :
  mapColumn F z U ((precomposeColumn z U Y).e f q) = (precomposeColumn (map F z) (F.obj U)
      (F.obj Y)).e (mapColumn F z Y f) (F.map U Y q) := by
 induction f using Coprod.induction with
 | _zero => simp | _add p q h k=> simp[*]
 | _put i f=>
   conv_lhs => erw [precomposeColumn_inclusion, mapColumn_inclusion]
   conv_rhs => erw [mapColumn_inclusion, precomposeColumn_inclusion]
   erw [F.map_comp]; rfl

lemma mapColumn_applyColumn (s : A.Obj) (f : homMatrix A y z) (q) :
    mapColumn F z s ((applyColumn s).e f q) = (applyColumn (F.obj s)).e (mapHom F y z f)
      (mapColumn F y s q) := by
 induction q using Coprod.induction with
 | _zero => simp | _add p q h k=> simp[*]
 | _put i p=>
   conv_lhs => erw [applyColumn_inclusion]
   conv_rhs => erw [mapColumn_inclusion, applyColumn_inclusion]
   exact mapColumn_precompose ..

theorem mapHom_comp {f : homMatrix A y z} {q : homMatrix A x y} :
    mapHom F x z ((comp A x y z).e f q) = (comp B (map F x) (map F y) (map F z)).e (mapHom F y z f)
      (mapHom F x y q) := by
 apply GradedProduct.ext;intro i
 erw [eval_mapHom, eval_comp, eval_comp]; exact mapColumn_applyColumn ..

theorem mapHom_unit : mapHom F x x (unit A x) = unit B X := by
 apply GradedProduct.ext; intro i; erw [eval_mapHom, eval_unit, eval_unit]; erw [mapColumn_inclusion, F.map_unit]; rfl

end CountableFamily

def sumMap : DGFunctor (sumClosure A) (sumClosure B) where
 obj := CountableFamily.map F
 map := CountableFamily.mapHom F
 map_comp _x _y := CountableFamily.mapHom_comp ..
 map_unit := CountableFamily.mapHom_unit F

abbrev twistedShiftMap : DGFunctor (twistedShifts A) (twistedShifts B) :=
  twistMap (sumMap (shiftMap F))

namespace Functoriality

variable {X Y Z : A.Obj}

def mapShiftIso {g} (j : ShiftIso A X Y g) : ShiftIso B (F.obj X) (F.obj Y) g where
 hom := F.map _ _ j.hom
 inv := F.map _ _ j.inv
 hom_degree := (F.map ..).preservesDegree j.hom_degree
 inv_degree := (F.map ..).preservesDegree j.inv_degree
 hom_closed := map_closed _ j.hom_closed
 inv_closed := map_closed _ j.inv_closed
 hom_inv := by rw [← F.map_comp, j.hom_inv, F.map_unit _]
 inv_hom := by rw [← F.map_comp, j.inv_hom, F.map_unit _]

def mapRetract (p : RetractData A (X := X) (Y := Y)) :
    RetractData B (X := F.obj X) (Y := F.obj Y) where
 inclusion := GradedTriangles.mapCohomology F p.inclusion
 projection := GradedTriangles.mapCohomology F p.projection
 inclusion_degree := (GradedTriangles.mapCohomology_degree F).hasDegree_apply_of_zero p.inclusion_degree; projection_degree := (GradedTriangles.mapCohomology_degree F).hasDegree_apply_of_zero p.projection_degree
 retract := by rw [← GradedTriangles.mapCohomology_comp,p.retract,GradedTriangles.mapCohomology_unit]

def mapExtension {f} (o : ExtensionData A X Y Z f) :
    ExtensionData B (F.obj X) (F.obj Y) (F.obj Z) (F.map _ _ f) where
 inl := F.map _ _ o.inl
 inr := F.map _ _ o.inr
 fst := F.map _ _ o.fst
 snd := F.map _ _ o.snd
 degree := (F.map ..).preservesDegree o.degree; cocycle := map_closed _ o.cocycle
 inl_degree := (F.map ..).preservesDegree o.inl_degree; inr_degree := (F.map ..).preservesDegree o.inr_degree
 fst_degree := (F.map ..).preservesDegree o.fst_degree; snd_degree := (F.map ..).preservesDegree o.snd_degree
 d_inl:= by rw [← CochainMap.commute_d,o.d_inl,F.map_comp]
 d_inr := map_closed _ o.d_inr; d_fst := map_closed _ o.d_fst
 d_snd:=by rw [← CochainMap.commute_d, o.d_snd,CochainMap.map_neg,F.map_comp]
 inl_fst:=by rw [← F.map_comp,o.inl_fst,F.map_unit]
 inr_snd:=by rw [← F.map_comp,o.inr_snd,F.map_unit]
 inl_snd:=by rw [← F.map_comp,o.inl_snd,CochainMap.map_zero]
 inr_fst:=by rw [← F.map_comp,o.inr_fst,CochainMap.map_zero]
 total:=by rw [← F.map_comp,← F.map_comp,← CochainMap.map_add,o.total,F.map_unit]

end Functoriality
namespace Functoriality

private lemma zeroTwist_ext {R : DGCategory} {x y : Twist R} (hx : x.twist = 0) (hy : y.twist = 0)
    (e : x.obj = y.obj) :
    x = y := by
 cases x with
 | mk x w h i => cases y with
    | mk y v k l =>
      change x = y at e
      subst y
      change w = 0 at hx; change v = 0 at hy; subst w; subst v; rfl

end Functoriality

namespace twistedShifts

set_option maxHeartbeats 800000 in
lemma inclusion_natural (a : A.Obj) :
    (twistedShiftMap F).obj ((inclusion A).obj a) = (inclusion B).obj (F.obj a) := by
 let w := (twistedShiftMap F).obj ((inclusion A).obj a)
 let u := (inclusion B).obj (F.obj a)
 change w = u
 let e : B.Obj := F.obj a
 have ww : (w : Twist _).twist = 0 := by
   let p := F.obj a
   change ((sumMap (shiftMap F)).map ((Singleton.inclusion (shiftClosure A)).obj
         ((shiftInclusion A).obj a)) ((Singleton.inclusion (shiftClosure A)).obj
         ((shiftInclusion A).obj a))) (0 : _) = 0
   exact CochainMap.map_zero _
 have wu : (u : Twist _).twist = 0 := rfl
 apply Functoriality.zeroTwist_ext ww wu
 rfl

end twistedShifts
namespace perfectHull

theorem preserves_perfect {x} (h : IsPerfect A x) : IsPerfect B ((twistedShiftMap F).obj x) := by
  induction h with
  | generator x => rw [twistedShifts.inclusion_natural]; exact IsPerfect.generator _
  | zero x h => refine IsPerfect.zero _ ?_; rw [← (twistedShiftMap F).map_unit, h]; exact CochainMap.map_zero _
  | shift e j he => exact IsPerfect.shift he (Functoriality.mapShiftIso (twistedShiftMap F) j)
  | extension l r t hl hr => exact IsPerfect.extension hl hr (Functoriality.mapExtension (twistedShiftMap F) t)
  | retract w p hw => exact IsPerfect.retract hw (Functoriality.mapRetract (twistedShiftMap F) p)

def map : DGFunctor (perfectHull A) (perfectHull B) where
 obj x := (⟨ _ , preserves_perfect F x.property⟩ : {y : (twistedShifts B).Obj//IsPerfect B y})
 map a b := (twistedShiftMap F).map a.val b.val
 map_comp x y := (twistedShiftMap F).map_comp x y
 map_unit x := (twistedShiftMap F).map_unit x.val

lemma inclusion_natural (x : A.Obj) :
    (map F).obj ((inclusion A).obj x) = (inclusion B).obj (F.obj x) :=
  Subtype.ext (twistedShifts.inclusion_natural F x)

end perfectHull

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

/-! ## Quasi-full faithfulness on generators -/

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex Bigraded Bigraded.TriangleCategory BigradedDG Function
noncomputable section

namespace perfectHull
open GradedTriangles
variable {R : DGCategory}

def reverseShift {D : DGCategory} {x y : D.Obj} {s} (u : ShiftIso D x y s) : ShiftIso D y x (-s) :=
  { hom := u.inv
    inv := u.hom
    hom_degree := u.inv_degree
    inv_degree:= by simpa only [neg_neg] using u.hom_degree
    inv_closed := u.hom_closed, hom_closed := u.inv_closed
    hom_inv := u.inv_hom, inv_hom := u.hom_inv }

private lemma thick_shift {x y : (perfectHull R).Obj} {s} (J : ShiftIso (perfectHull R) x y s)
    (P : (perfectHull R).Obj→Prop)
   (h : (perfectHull.cohomologyCategory R).IsThick P) (p : P x) : P y := by
 let v := hull.Cone.cohomologyShiftIso (reverseShift J)
 exact h.retract (a := -s) v.hom v.inv v.hom_degree v.inv_degree v.hom_inv p

lemma thick_induction (P : (perfectHull R).Obj→Prop)
    (h : (perfectHull.cohomologyCategory R).IsThick P) (u : ∀ x : R.Obj, P ((inclusion R).obj x)) :
    ∀ x, P x := by
 refine induction P u (fun x w => ?_) (fun x y d J => thick_shift J P h) (fun x y z f o a b => ?_)
   (fun x y j k => ?_)
 · apply h.zero
   exact Eq.trans (Cochain.cl_congr _ w) (Cochain.cl_zero _ (map_zero _))
 · let S := shiftIso x step
   let X := shift x step
   let J := reverseShift S
   let g := chainComp f J.hom
   have eq : hull.Cone.shiftSource g J = f := by
      unfold hull.Cone.shiftSource; rw [show g = _ from rfl, GradedTriangles.chainComp_assoc]
      rw [show chainComp J.hom J.inv = _ from J.inv_hom]; exact (perfectHull R).id_comp f
   have hh : g ∈ ((perfectHull R).homComplex X y).G 0 := by
      rw [← add_neg_cancel (a := step)]; exact ((perfectHull R).comp ..).deg o.degree J.hom_degree
   have cc : ((perfectHull R).homComplex X y).d g = 0 :=
     ((perfectHull R).comp ..).deriv_closed o.cocycle J.hom_closed
   let B := hull.Cone.coneData hh cc J (by rw [eq]; exact o)
   exact h.cone (x := X) (y := y) (z := z) (Distinguished.cone g _ _ B) (thick_shift S P h a) b
 apply h.retract (x := x) (y := y) (a := 0) j.inclusion j.projection j.inclusion_degree
   (show (GradedTriangles.cohomologyGrading (perfectHull R) y x).HasDegree
     (-(0 : Bidegree)) j.projection from by simpa using j.projection_degree) j.retract k

end perfectHull

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex BigradedDG Function Bigraded Bigraded.TriangleCategory
open scoped BigOperators Classical
noncomputable section

namespace perfectHull
variable {A : DGCategory}

private lemma thick_bijective_left {U V : TriangleCategory.{0}} (F : ExactFunctor U V) (u : U) :
 U.IsThick (fun x : U => Bijective (F.map x u)) := by
 let m :
     TriangleCategory.RightModule.ModuleHom (U.representableRight u)
       ((V.representableRight (F.obj u)).restrict F) := {
   app x := F.map x u
   naturality m f := F.map_comp m f }
 exact m.isThick_bijective

private lemma thick_bijective_right {U V : TriangleCategory.{0}} (F : ExactFunctor U V) (u : U) :
 U.IsThick (fun x : U => Bijective (F.map u x)) :=
 ((thick_bijective_left (U := U.op) (V := V.op) F.op u).op)

open GradedTriangles
local notation "comp" => GradedTriangles.cohomologyCategory (perfectHull A) (pretriangulated A)

theorem bijective_iff_on_generators {S : TriangleCategory.{0}} (F : ExactFunctor comp S) :
  (∀ (x y : comp), Bijective (F.map x y)) ↔ ∀ (x y : A.Obj),
    Bijective (F.map ((inclusion A).obj x) ((inclusion A).obj y)) := by
  refine ⟨fun h x y => h _ _, fun h x y => ?_⟩
  refine thick_induction _ (thick_bijective_left F y) ?_ x
  intro a
  exact thick_induction _ (thick_bijective_right F ((inclusion A).obj a)) (fun w => h a w) y

theorem quasi_of_generators (S : DGCategory) (d : GradedTriangles.HasTriangles S)
   (F : DGFunctor (perfectHull A) S) (test : ∀ a b : A.Obj,
       (F.map ((inclusion A).obj a) ((inclusion A).obj b)).QuasiIso) :
   ∀ x y : (perfectHull A).Obj, (F.map x y).QuasiIso := by
 let Q : ExactFunctor comp (GradedTriangles.cohomologyCategory S d) :=
   GradedTriangles.inducedFunctor F (pretriangulated A) d
 intro x y
 apply (quasi_iff_total _).mpr
 exact (bijective_iff_on_generators Q).mpr (fun a b => mapH_bijective _ (test a b)) x y

end perfectHull

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

namespace OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull

open OAI.Algebra.BigradedComplex Bigraded BigradedDG Function Bigraded.TriangleCategory
open scoped BigOperators Classical
noncomputable section

variable {A B : DGCategory} (F : DGFunctor A B)

private theorem cycles_shifted {X : Cochain} (s t : Degree) (i) (x : shiftedComplex X s t) :
   x ∈ (shiftedComplex X s t).cx.cycles i ↔ (show X from x) ∈ X.cx.cycles (i-s) := by
 rw [Complex.mem_cycles, Complex.mem_cycles]
 refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
 · change sign ℂ t • X.d x = 0 at h
   have e := congrArg (fun w : X => sign ℂ t • w) h
   rw [smul_smul, sign_sq, one_smul, smul_zero] at e
   exact e
 · change sign ℂ t • X.d x = 0
   rw [show X.d _ = 0 from h, smul_zero]

private theorem boundaries_shifted {X : Cochain} (s t : Degree) (i) (x : shiftedComplex X s t) :
   x ∈ (shiftedComplex X s t).cx.boundaries i ↔ (show X from x) ∈ X.cx.boundaries (i-s) := by
 rw [Complex.mem_boundaries, Complex.mem_boundaries]
 constructor
 · rintro ⟨y, hy, r⟩
   refine ⟨sign ℂ t • (show X from y), (X.cx.component _).smul_mem _ ?_, ?_⟩
   · change _ ∈ X.cx.component (i-step-s) at hy
     rw [sub_right_comm] at hy
     exact hy
   rw [map_smul]; exact r
 · rintro ⟨y, hy, r⟩
   refine ⟨(sign ℂ t) • (show shiftedComplex X s t from y),
       ((shiftedComplex X s t).cx.component _).smul_mem _ ?_, ?_⟩
   · change _ ∈ X.cx.component (i-step-s)
     rwa [sub_right_comm]
   change sign ℂ t • X.d (sign ℂ t • y) = _
   rw [map_smul, smul_smul, sign_sq, one_smul, r]

private theorem quasi_shiftMap (h : ∀ a b, (F.map a b).QuasiIso) :
    ∀ x y, ((shiftMap F).map x y).QuasiIso := by
 intro x y i
 constructor
 · apply (((shiftMap F).map x y).injective_iff i).mpr
   intro p hp q
   apply (boundaries_shifted _ _ i p).mpr
   exact ((F.map ..).injective_iff _).mp (h x.obj y.obj (i-(y.degree-x.degree))).1
      _ ((cycles_shifted (X := A.homComplex x.obj y.obj) (y.degree-x.degree) y.degree i _).mp hp) ((boundaries_shifted ..).mp q)
 · apply (((shiftMap F).map x y).surjective_iff i).mpr
   intro p hp
   obtain ⟨q, hq, j⟩ := ((F.map ..).surjective_iff _).mp (h x.obj y.obj (i-(y.degree-x.degree))).2
      _ ((cycles_shifted _ _ i _).mp hp)
   exact ⟨q, (cycles_shifted ..).mpr hq, (boundaries_shifted ..).mpr j⟩

variable (qc : ∀ a b, (F.map a b).QuasiIso)
open BigradedDG.Cochain
namespace CountableFamily

lemma quasi_mapHom (G : ∀ a b, (F.map a b).QuasiIso) (x y : CountableFamily A) :
    (CountableFamily.mapHom F x y).QuasiIso := by
 apply GradedProduct.quasi_map
 intro i
 refine Coprod.quasi _ _ ?_ ?_
 · exact bijective_id
 exact fun j => G _ _

end CountableFamily

section
variable {x y : Twist A}

private lemma d_of_zero_twists {X Y : Twist A} (u : X.twist = 0) (v : Y.twist = 0)
    (x : Twist.homComplex A X Y) :
  (Twist.homComplex A X Y).d x = (A.homComplex X.obj Y.obj).d x := by
 change Twist.differential A X Y _ = _; erw [Twist.differential_apply, u, v]; simp [Twist.compLinear]; rfl

lemma cycles_of_zero_twists {a b : Twist A} (p : a.twist = 0) (q : b.twist = 0) (j)
    (x : Twist.homComplex A a b) :
 x ∈ (Twist.homComplex A a b).cx.cycles j ↔ (show A.homComplex a.obj b.obj from x) ∈
   (A.homComplex a.obj b.obj).cx.cycles j := by
 constructor
 · intro i; exact ⟨i.1, (d_of_zero_twists p q x).symm.trans i.2⟩
 intro i; exact ⟨i.1, (d_of_zero_twists p q x).trans i.2⟩

lemma boundaries_of_zero_twists {a b : Twist A} (p : a.twist = 0) (q : b.twist = 0) (j)
    (x : Twist.homComplex A a b) :
 x ∈ (Twist.homComplex A a b).cx.boundaries j ↔ (show A.homComplex a.obj b.obj from x) ∈
   (A.homComplex a.obj b.obj).cx.boundaries j := by
 simp only [Complex.mem_boundaries]; refine ⟨?_, ?_⟩ <;> rintro ⟨y, hy, r⟩
 · exact ⟨y, hy, (d_of_zero_twists p q y).symm.trans r⟩
 exact ⟨y, hy, (d_of_zero_twists p q y).trans r⟩

private theorem quasi_twistMap_of_zero (F : DGFunctor A B) (x y : Twist A) (px : x.twist = 0)
    (py : y.twist = 0)
    (e : (F.map x.obj y.obj).QuasiIso) : ((twistMap F).map x y).QuasiIso := by
 let u := F.map x.obj y.obj
 let X := Twist.map F x; let Y := Twist.map F y
 have X0 : X.twist = 0 := by
   change (F.map _ _).map x.twist = _
   rw [px, map_zero]; rfl
 have Y0 : Y.twist = 0 := by
   change (F.map _ _).map y.twist = _
   rw [py, map_zero]; rfl
 intro i; constructor
 · apply (((twistMap F).map x y).injective_iff _).mpr
   intro p hp q; apply (boundaries_of_zero_twists px py i p).2
   exact ((F.map _ _).injective_iff i).mp (e i).1 p ((cycles_of_zero_twists px py i p).mp hp)
     ((boundaries_of_zero_twists X0 Y0 i _).mp q)
 apply (((twistMap F).map x y).surjective_iff _).mpr
 intro p hp; obtain ⟨q, hq, v⟩ := (u.surjective_iff i).mp (e i).2 (show B.homComplex (F.obj x.obj) (F.obj y.obj) from p) ((cycles_of_zero_twists X0 Y0 i _).mp hp)
 exact ⟨q, (cycles_of_zero_twists px py i q).mpr hq, (boundaries_of_zero_twists X0 Y0 i _).mpr v⟩

end

theorem quasi_perfectHullMap (F : DGFunctor A B) (G : ∀ a b, (F.map a b).QuasiIso) :
    ∀ a b, ((perfectHull.map F).map a b).QuasiIso := by
 apply perfectHull.quasi_of_generators _ (perfectHull.pretriangulated _) (perfectHull.map F)
 intro a b
 apply quasi_twistMap_of_zero _ (x := (twistedShifts.inclusion A).obj a)
   (y := (twistedShifts.inclusion A).obj b) rfl rfl
 exact CountableFamily.quasi_mapHom (shiftMap F) (quasi_shiftMap F G) _ _

end

end OAI.CategoryTheory.DGCat.TwistedComplex.CountableHull
