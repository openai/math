import Mathlib.AlgebraicTopology.ModelCategory.JoyalTrick
import OAI.CategoryTheory.DGCat.FixedObjects
import OAI.CategoryTheory.DGCat.Monoidal

/-!
We describe quasi-equivalences and fibrations for varying object sets and prove stability of
fibrations under pullback.
-/

namespace OAI.CategoryTheory.DGCat.Tabuada
open PathObject (ClosedZero IsHomotopyEquiv homotopyEquiv_iff_quasi_precomp precomp unitClass)
open PathObject (postcomp quasi_precomp quasi_postcomp mapH_precomp)

noncomputable section
open OAI.Algebra.BigradedComplex BigradedDG Function _root_.CategoryTheory MorphismProperty

variable {A B C D : DGCategory} {x y z w : A.Obj}

@[ext] structure HomotopyEquiv (A : DGCategory) (x y : A.Obj) where
 val : A.homComplex x y
 closed : ClosedZero A val
 invertible : IsHomotopyEquiv val closed

lemma comp_unitClass (a b) (f : (A.homComplex a b).coh) :
  (A.comp a a b).H.e f (unitClass a)= f := by obtain ⟨x,h,rfl⟩:= (A.homComplex a b).surj f; exact (A.homComplex _ _).cl_congr (A.id_comp ..)

lemma unitClass_comp (a b) (f : (A.homComplex a b).coh) :
    (A.comp a b b).H.e (unitClass b) f = f := by
  obtain ⟨x, h, rfl⟩ := (A.homComplex a b).surj f; exact (A.homComplex _ _).cl_congr (A.comp_id _)

lemma unitClass_degree (a) : unitClass a ∈ (A.homComplex a a).coh.G 0 :=
  (A.homComplex a a).cl_G _ A.unit_deg

lemma mapH_comp (F : A⟶B) (a b c y x) : mapH (DGFunctor.map F a c) ((A.comp a b c).H.e y x)
    = (B.comp (DGFunctor.obj F a) (DGFunctor.obj F b) (DGFunctor.obj F c)).H.e
                (mapH (DGFunctor.map F b c) y) (mapH (DGFunctor.map F a b) x) := by
 obtain ⟨u, q, rfl⟩ := (A.homComplex b c).surj y; obtain ⟨v, s, rfl⟩ := (A.homComplex a b).surj x
 exact (B.homComplex _ _).cl_congr (DGFunctor.map_comp F ..)

lemma mapH_unit (F : A⟶B) (a) :
    mapH (DGFunctor.map F a a) (unitClass a) = unitClass (DGFunctor.obj F a) :=
  (B.homComplex _ _).cl_congr (DGFunctor.map_unit F a)

lemma preserves_homotopyEquiv {i : A.homComplex x y} (F : A ⟶ B) (u : ClosedZero A i)
    (v : IsHomotopyEquiv i u) :
    IsHomotopyEquiv
 (DGFunctor.map F x y i) ((DGFunctor.map F x y).maps_cycles u) := by
 obtain ⟨w, t, r⟩ := v
 refine ⟨mapH (DGFunctor.map F y x) w, ?_ , ?_⟩
 · rw [← mapH_unit F x, ← t, Tabuada.mapH_comp]; rfl
 rw [← mapH_unit F y, ← r, Tabuada.mapH_comp]; rfl

lemma reflects_homotopyEquiv {i : A.homComplex x y} (F : A⟶ B) (u : ClosedZero A i)
    (Q : ∀ a b, (DGFunctor.map F a b).QuasiIso)
 (t : IsHomotopyEquiv (DGFunctor.map F x y i) ((DGFunctor.map F x y).maps_cycles u)) :
   IsHomotopyEquiv i u := by
 obtain ⟨w, p, g⟩ := t; obtain ⟨w, rfl⟩ := (mapH_bijective _ (Q y x)).2 w
 exact ⟨w, (mapH_bijective _ (Q x x)).1 (by rw [Tabuada.mapH_comp, mapH_unit]; exact p), (mapH_bijective _ (Q y y)).1 (by rw [Tabuada.mapH_comp, mapH_unit]; exact g)⟩

lemma surjective_HZero (a b) (F : A⟶B) (q : (DGFunctor.map F a b).QuasiIso) (y)
 (u : y ∈ (B.homComplex (DGFunctor.obj F a) (DGFunctor.obj F b)).coh.G 0) :
   ∃ x : (A.homComplex a b).coh, x ∈ (A.homComplex a b).coh.G 0 ∧ mapH (DGFunctor.map F a b) x =
     y := by
 obtain ⟨x, h⟩ := (mapH_bijective _ q).2 y
 refine ⟨x, (A.homComplex a b).coh.cx.mem_component.mpr ((mapH_bijective _ q).1 ?_), h⟩
 rw [hom_proj, h]; exact (B.homComplex ..).coh.cx.mem_component.mp u

namespace HomotopyEquiv
variable (i : HomotopyEquiv A x y)

lemma invertible_unit (x) :
    IsHomotopyEquiv (A.unit x) (show ClosedZero A (A.unit x) from ⟨A.unit_deg, A.unit_closed x⟩) :=
  ⟨unitClass x, comp_unitClass _ _ _, unitClass_comp _ _ _⟩

def unit (A : DGCategory) (x : A.Obj) : HomotopyEquiv A x x :=
  ⟨A.unit x, ⟨A.unit_deg, A.unit_closed x⟩, invertible_unit _⟩

lemma invertible_comp {x y z} {a : A.homComplex x y} {b : A.homComplex y z} (u : ClosedZero A a)
    (p : IsHomotopyEquiv a u) (v : ClosedZero A b) (q : IsHomotopyEquiv b v) :
    ∃ (k : ClosedZero A ((A.comp x y z).e b a)), IsHomotopyEquiv ((A.comp x y z).e b a) k := by
 have xg : ClosedZero A ((A.comp x y z).e b a) :=
   ⟨by simpa using (A.comp ..).deg v.1 u.1, ((postcomp x b v).maps_cycles u).2⟩
 refine ⟨xg, (homotopyEquiv_iff_quasi_precomp xg).2 (fun t => ?_)⟩
 rw [show precomp t ((A.comp x y z).e b a) xg = (precomp t a u).comp
     (precomp t b v) from CochainMap.eq_of_apply_eq (fun _ => A.assoc' ..)]
 exact CochainMap.quasiIso_comp _ _ (quasi_precomp v q _) (quasi_precomp u p _)

def comp (j : HomotopyEquiv A y z) : HomotopyEquiv A x z :=
  ⟨_, Classical.choose (invertible_comp i.closed i.invertible j.closed j.invertible),
      Classical.choose_spec (invertible_comp i.closed i.invertible j.closed j.invertible)⟩

def map (F : A⟶ B) : HomotopyEquiv B (DGFunctor.obj F x) (DGFunctor.obj F y) :=
  ⟨DGFunctor.map F x y i.val, (DGFunctor.map F x y).maps_cycles i.closed,
      preserves_homotopyEquiv F i.closed i.invertible⟩

def cast {A : DGCategory} {x y x' y' : A.Obj} (e : x = x') (p : y = y') (i : HomotopyEquiv A x y) :
    HomotopyEquiv A x' y' := e▸p▸i

lemma exists_inverse : ∃ j : HomotopyEquiv A y x, let a := (A.homComplex x y).cl i.val i.closed.2; let b := (A.homComplex y x).cl j.val j.closed.2; (A.comp x y x).H.e b a = unitClass x ∧ (A.comp y x y).H.e a b = unitClass y := by
 let F := precomp x i.val i.closed
 obtain ⟨w, k⟩ := (mapH_bijective _ (quasi_precomp i.closed i.invertible x)).2 (unitClass x)
 have g : w∈ (A.homComplex y x).coh.G 0 := (A.homComplex y x).coh.cx.mem_component.mpr <| (mapH_bijective F (quasi_precomp i.closed i.invertible x)).1 (by rw [hom_proj]; change mapH (precomp x i.val i.closed) w= unitClass x at k; change mapH F w= unitClass x at k; rw [k]; exact (A.homComplex x x).coh.cx.mem_component.mp (unitClass_degree x))
 obtain ⟨d, h, p, rfl⟩ := (A.homComplex y x).surj_G g
 let a := (A.homComplex x y).cl i.val i.closed.2; let b := (A.homComplex y x).cl d p
 have k : (A.comp x y x).H.e b a = unitClass x := (mapH_precomp i.closed _ _).symm.trans k
 have k' : (A.comp y x y).H.e a b = unitClass y := by
   apply (mapH_bijective _ (quasi_precomp i.closed i.invertible y)).1
   rw [mapH_precomp, mapH_precomp, ←A.toSemicategory.H_assoc, k, comp_unitClass, unitClass_comp]
 exact ⟨⟨d, ⟨h, p⟩, a, k', k⟩, k, k'⟩

def inverse : HomotopyEquiv A y x := Classical.choose i.exists_inverse

lemma nonempty_of_quasiFullyFaithful (F : A⟶B) (Q : ∀ a b, (DGFunctor.map F a b).QuasiIso)
 (v : HomotopyEquiv B (DGFunctor.obj F x) (DGFunctor.obj F y)) :
   Nonempty (HomotopyEquiv A x y) := by
 obtain ⟨w, g, k⟩ := surjective_HZero x y F (Q x y) _ ((B.homComplex ..).cl_G v.closed.2 v.closed.1)
 obtain ⟨z, p, r, rfl⟩ := (A.homComplex x y).surj_G g
 refine ⟨⟨z, ⟨p, r⟩, reflects_homotopyEquiv F _ Q ?_⟩⟩
 let p' : ClosedZero A z := ⟨p, r⟩
 obtain ⟨q, l, m⟩ := v.invertible
 refine ⟨q, ?_, ?_⟩
 · change (B.comp ..).H.e _ (mapH (DGFunctor.map F x y) ((A.homComplex x y).cl z r)) = _
   rw [k]; exact l
 change (B.comp ..).H.e (mapH (DGFunctor.map F x y) ((A.homComplex x y).cl z r)) _ = _
 rw [k]; exact m

end HomotopyEquiv

lemma comp_map (F : A⟶B) (G : B⟶C) a b :
    DGFunctor.map (F≫G) a b = (DGFunctor.map G (DGFunctor.obj F a) (DGFunctor.obj F b)).comp
      (DGFunctor.map F a b) := rfl

abbrev QuasiFullyFaithful {A B : DGCategory} (F : A⟶B) := ∀ a b, (DGFunctor.map F a b).QuasiIso

abbrev quasiEquivalences : MorphismProperty DGCategory :=
  fun _ _ F => QuasiFullyFaithful F ∧ ∀ y, ∃ x, Nonempty (HomotopyEquiv _ (DGFunctor.obj F x) y)

namespace quasiEquivalences
variable {F : A⟶B} {G : B⟶C}

theorem comp (p : quasiEquivalences F) (q : quasiEquivalences G) : quasiEquivalences (F≫G) := by
 refine ⟨fun a b => by rw [comp_map]; exact CochainMap.quasiIso_comp _ _ (p.1 a b) (q.1 _ _), fun z => ?_⟩
 obtain ⟨b, ⟨i⟩⟩ := q.2 z; obtain ⟨a, ⟨j⟩⟩ := p.2 b; exact ⟨a, ⟨(j.map G).comp i⟩⟩

theorem essSurj_of_comp (p : quasiEquivalences (F≫G)) :
    ∀ y, ∃ x, Nonempty (HomotopyEquiv _ (DGFunctor.obj G x) y) := by
 intro y; obtain ⟨x, u⟩ := p.2 y; exact ⟨DGFunctor.obj F x, u⟩

lemma quasi_cancel_left {X Y Z : Cochain} (f : Hom X Y) (g : Hom Y Z) (p : g.QuasiIso)
    (q : (g.comp f).QuasiIso) :
    f.QuasiIso := by
 rw [quasi_iff_total, BigradedDG.mapH_comp] at q
 have r : ⇑((mapH g).comp (mapH f)) = mapH g ∘ mapH f := rfl
 rw [r] at q; exact (quasi_iff_total f).mpr ((Bijective.of_comp_iff' (mapH_bijective g p) _).1 q)

lemma quasi_cancel_right {X Y Z : Cochain} (f : Hom X Y) (g : Hom Y Z) (p : f.QuasiIso)
    (q : (g.comp f).QuasiIso) :
    g.QuasiIso := by
 rw [quasi_iff_total, BigradedDG.mapH_comp] at q
 have r : ⇑((mapH g).comp (mapH f)) = mapH g ∘ mapH f := rfl
 rw [r] at q; exact (quasi_iff_total g).mpr ((Bijective.of_comp_iff _ (mapH_bijective f p)).1 q)

lemma quasi_of_equivalent_objects (F : A⟶B) {i j k l : A.Obj} (a : HomotopyEquiv A k i)
    (b : HomotopyEquiv A j l) (p : (DGFunctor.map F i j).QuasiIso) :
    (DGFunctor.map F k l).QuasiIso := by
 let u : Hom (A.homComplex i j) (A.homComplex k l) :=
   (precomp _ a.val a.closed).comp (postcomp _ b.val b.closed)
 let v := a.map F; let w := b.map F
 let s :
     Hom (B.homComplex (DGFunctor.obj F i) (DGFunctor.obj F j)) (B.homComplex (DGFunctor.obj F k)
         (DGFunctor.obj F l)) :=
   (precomp _ v.val v.closed).comp (postcomp _ w.val w.closed)
 apply quasi_cancel_right u _ (CochainMap.quasiIso_comp _ _ (quasi_postcomp b.closed b.invertible)
     (quasi_precomp a.closed a.invertible _))
 rw [show (DGFunctor.map F k l).comp u = s.comp (DGFunctor.map F i j) from CochainMap.eq_of_apply_eq
     (fun x => by
   change DGFunctor.map F k l ((A.comp ..).e ((A.comp ..).e b.val x) a.val) =
     (B.comp ..).e ((B.comp ..).e (DGFunctor.map F j l b.val) (DGFunctor.map F i j x))
     (DGFunctor.map F k i a.val)
   rw [DGFunctor.map_comp, DGFunctor.map_comp])]
 exact CochainMap.quasiIso_comp _ _ p (CochainMap.quasiIso_comp _ _
     (quasi_postcomp w.closed w.invertible) (quasi_precomp v.closed v.invertible _))

theorem of_precomp (p : quasiEquivalences F) (q : quasiEquivalences (F≫G)) :
    quasiEquivalences G := by
 refine ⟨fun a b => ?_, essSurj_of_comp q⟩
 obtain ⟨x, ⟨i⟩⟩ := p.2 a
 obtain ⟨y, ⟨j⟩⟩ := p.2 b
 exact quasi_of_equivalent_objects G i.inverse j (quasi_cancel_right _ _ (p.1 x y) (q.1 x y))

theorem of_postcomp (p : quasiEquivalences G) (q : quasiEquivalences (F≫G)) :
    quasiEquivalences F := by
 refine ⟨fun a b => quasi_cancel_left _ _ (p.1 (DGFunctor.obj F a) (DGFunctor.obj F b)) (q.1 a b),
     fun b => ?_⟩
 obtain ⟨a, ⟨i⟩⟩ := q.2 (DGFunctor.obj G b)
 exact ⟨a, HomotopyEquiv.nonempty_of_quasiFullyFaithful G p.1 i⟩

instance : quasiEquivalences.HasTwoOutOfThreeProperty where
 comp_mem _ _ := comp
 of_precomp _ _ := of_precomp
 of_postcomp _ _ := of_postcomp

lemma identity (A : DGCategory) : quasiEquivalences (𝟙 A) :=
  ⟨fun _ _ => CochainMap.quasiIso_id _, fun x => ⟨x, ⟨HomotopyEquiv.unit A x⟩⟩⟩

end quasiEquivalences

abbrev fibrations : MorphismProperty DGCategory :=
 fun A B f => (∀ a b, Surjective (DGFunctor.map f a b)) ∧
   ∀ a z (u : HomotopyEquiv B (DGFunctor.obj f a) z),
    ∃ (b : A.Obj) (i : HomotopyEquiv A a b) (e : DGFunctor.obj f b = z),
      HomotopyEquiv.cast rfl e (i.map f) = u

abbrev trivialFibrations : MorphismProperty DGCategory := fibrations⊓quasiEquivalences

lemma trivialFibration_iff {F : A⟶B} :
    trivialFibrations F ↔ Surjective (DGFunctor.obj F) ∧ ∀ a b,
      PathObject.AcyclicSurjection.BoundaryLifting (DGFunctor.map F a b) := by
 constructor
 · intro h
   let r := show fibrations F from And.left h; let q := show quasiEquivalences F from And.right h
   refine ⟨fun z => ?_, fun a b => PathObject.AcyclicSurjection.boundaryLifting_iff _|>.mpr
       ⟨r.1 a b, q.1 a b⟩⟩
   obtain ⟨x, ⟨i⟩⟩ := q.2 z
   obtain ⟨b, _, e, _⟩ := r.2 x z i; exact ⟨b, e⟩
 rintro ⟨t, H⟩
 have P : QuasiFullyFaithful F :=
   fun a b => (PathObject.AcyclicSurjection.surjective_quasi_of_boundaryLifting _ (H a b)).2
 refine ⟨⟨fun a b => (PathObject.AcyclicSurjection.surjective_quasi_of_boundaryLifting _ (H a b)).1,
       fun x y (u : HomotopyEquiv B _ _) => ?_⟩, P, fun y => ?_⟩
 · obtain ⟨b, rfl⟩ := t y
   obtain ⟨k, s, z, v⟩ := H x b 0 0 u.val (Submodule.zero_mem _) u.closed.1 (by rw [CochainMap.map_zero]; exact u.closed.2.symm)
   let p : ClosedZero A k := ⟨s, v⟩
   have m : IsHomotopyEquiv k p := reflects_homotopyEquiv F p P (by convert u.invertible using 1)
   exact ⟨b, ⟨k, p, m⟩, rfl, HomotopyEquiv.ext z⟩
 obtain ⟨x, rfl⟩ := t y; exact ⟨x, ⟨HomotopyEquiv.unit _ _⟩⟩

end

end OAI.CategoryTheory.DGCat.Tabuada

namespace OAI.CategoryTheory.DGCat.Tabuada
open PathObject (ClosedZero IsHomotopyEquiv homotopyEquiv_iff_quasi_precomp precomp unitClass)

open OAI.Algebra.BigradedComplex BigradedDG Function _root_.CategoryTheory MorphismProperty
noncomputable section

variable {A B C D W : DGCategory} {a b c d e : A.Obj}

lemma obj_eq {F G : A⟶B} (p : F = G) a : DGFunctor.obj F a = DGFunctor.obj G a := p ▸ rfl

structure HomFamily where
 fiber (A : DGCategory) (a b : A.Obj) : Type
 map {A B : DGCategory} (f : A⟶B) {a b} : fiber A a b→fiber B (DGFunctor.obj f a) (DGFunctor.obj f b)
 comp {A B C : DGCategory} (f : A⟶B)(g : B⟶C){a b}(x : fiber A a b) : map g (map f x) = map (f≫g) x
 id {A : DGCategory} {a b} (x : fiber A a b) : map (𝟙 A) x = x

namespace HomFamily
variable (S : HomFamily)

def cast (u : a = c) (v : b = d) : S.fiber A a b → S.fiber A c d := fun x => u▸v▸x

lemma cast_heq (u : a = c) (v : b = d) (x : S.fiber A a b) : HEq (S.cast u v x) x := by
  subst c d; rfl

lemma cast_eq_of_heq (u : a = c) (v : b = d) {x : S.fiber A a b} {y : S.fiber A c d} (p : HEq x y) :
    S.cast u v x = y :=
  eq_of_heq ((S.cast_heq u v x).trans p)

lemma map_heq {f g : A⟶B} (h : f = g) (x : S.fiber A a b) : HEq (S.map f x) (S.map g x) := by
  subst h; rfl

lemma map_heq_of_heq {f g : A⟶B} (h : f = g) (u : a = c) (v : b = d) {x : S.fiber A a b}
    {y : S.fiber A c d} (p : HEq x y) :
    HEq (S.map f x) (S.map g y) := by
  subst c d h; rw [eq_of_heq p]

variable {f : A⟶B} {g : C⟶D} (h : RetractArrow f g)

lemma retract_heq {i : A⟶C} {r : C⟶A} (h : i≫r=𝟙 A) (x : S.fiber A a b) :
    HEq (S.map r (S.map i x)) x := by
  rw [S.comp]; exact (S.map_heq h x).trans (heq_of_eq (S.id x))

def Full : MorphismProperty DGCategory := fun _ _ f => ∀ a b, Surjective (S.map f (a := a) (b := b))

def Faithful : MorphismProperty DGCategory :=
  fun _ _ f => ∀ a b, Injective (S.map f (a := a) (b := b))
include h
set_option backward.isDefEq.respectTransparency false in
lemma full_of_retract (p : S.Full g) : S.Full f := by
 intro a b x
 let i := h.i.left; let j := h.i.right; let r := h.r.left; let s := h.r.right
 obtain ⟨y, q⟩ :=
   p (DGFunctor.obj i a) (DGFunctor.obj i b) (S.cast (obj_eq h.i_w a).symm (obj_eq h.i_w b).symm
       (S.map j x))
 refine ⟨S.cast (obj_eq h.retract_left a) (obj_eq h.retract_left b) (S.map r y), eq_of_heq ?_⟩
 have w : HEq (S.map f (S.map r y)) x := by
   rw [S.comp]; refine HEq.trans (S.map_heq (show r≫f = g≫s from h.r_w) y) ?_
   rw [← S.comp, q]; exact HEq.trans (S.map_heq_of_heq rfl (obj_eq h.i_w a) (obj_eq h.i_w b) (S.cast_heq ..)) (S.retract_heq h.retract_right x)
 exact HEq.trans (S.map_heq_of_heq (f := f) (g := f) rfl (obj_eq h.retract_left a).symm
     (obj_eq h.retract_left b).symm (S.cast_heq ..)) w

set_option backward.isDefEq.respectTransparency false in
lemma faithful_of_retract (p : S.Faithful g) : S.Faithful f := by
 intro a b x y e
 apply eq_of_heq
 have l (x:S.fiber A a b) : HEq (S.map g (S.map h.i.left x)) (S.map h.i.right (S.map f x)) := by rw [S.comp,S.comp]; exact S.map_heq h.i_w x
 have q : S.map h.i.left x=S.map h.i.left y:= p _ _ (eq_of_heq <| by refine HEq.trans (l x) ?_; rw [e]; exact (l y).symm)
 exact HEq.trans (S.retract_heq h.retract_left x).symm (HEq.trans (heq_of_eq (congrArg _ q))
     (S.retract_heq h.retract_left y))
omit h
def LiftsFromSource : MorphismProperty DGCategory :=
  fun _ _ f => ∀ a z (x : S.fiber _ (DGFunctor.obj f a) z), ∃ (b : _) (y : S.fiber _ a b)
    (e : DGFunctor.obj f b = z), S.cast rfl e (S.map f y) = x

def EssentiallySurjective : MorphismProperty DGCategory :=
  fun _ _ f => ∀ z, ∃ b, Nonempty (S.fiber _ (DGFunctor.obj f b) z)
include h
set_option backward.isDefEq.respectTransparency false in
lemma liftsFromSource_of_retract (p : S.LiftsFromSource g) : S.LiftsFromSource f := by
 let i := h.i.left; let j := h.i.right; let r := h.r.left; let s := h.r.right
 intro a z x
 let l := S.cast (obj_eq h.i_w a).symm rfl (S.map j x)
 obtain ⟨c, y, e, t⟩ := p (DGFunctor.obj i a) (DGFunctor.obj j z) l
 let ζ := S.cast (obj_eq h.retract_left a) rfl (S.map r y)
 have Q : DGFunctor.obj f (DGFunctor.obj r c) = z :=
   Eq.trans (obj_eq h.r_w c) ((congrArg (DGFunctor.obj s) e).trans (obj_eq h.retract_right z))
 refine ⟨DGFunctor.obj r c, ζ, Q, S.cast_eq_of_heq rfl Q ?_⟩
 have k : HEq (S.map f ζ) (S.map f (S.map r y)) :=
   S.map_heq_of_heq rfl (obj_eq h.retract_left a).symm rfl (S.cast_heq ..)
 rw [S.comp] at k
 refine k.trans ((S.map_heq h.r_w y).trans ?_)
 rw [← S.comp]; exact HEq.trans (S.map_heq_of_heq (f:=s) rfl (obj_eq h.i_w a) e <| HEq.trans (S.cast_heq rfl e (S.map g y)).symm <| HEq.trans (heq_of_eq t) (S.cast_heq ..)) (S.retract_heq h.retract_right x)

lemma essentiallySurjective_of_retract (p : S.EssentiallySurjective g) :
    S.EssentiallySurjective f := by
 intro z
 obtain ⟨b, ⟨x⟩⟩ := p (DGFunctor.obj h.i.right z)
 exact ⟨DGFunctor.obj h.r.left b, ⟨S.cast (obj_eq h.r_w b).symm (obj_eq h.retract_right z)
       (S.map h.r.right x)⟩⟩

end HomFamily

@[implicit_reducible] def equivalences : HomFamily where
 fiber := HomotopyEquiv
 map f _ _ x := x.map f
 comp := @ fun _ _ _ _ _ _ _ _ => HomotopyEquiv.ext rfl
 id _ := HomotopyEquiv.ext rfl

@[implicit_reducible] def chains : HomFamily where
 fiber A a b := A.homComplex a b
 map f a b x := DGFunctor.map f a b x
 comp := @ fun _ _ _ _ _ _ _ _ => rfl
 id _ := rfl

@[implicit_reducible] def cohomology : HomFamily where
 fiber A a b := (A.homComplex a b).coh
 map f a b := mapH (DGFunctor.map f a b)
 comp := by intro A B C f g a b x; change mapH _ (mapH _ x) = mapH _ x; rw [comp_map,BigradedDG.mapH_comp]; rfl
 id := by intro A a b x; obtain ⟨x,h,rfl⟩:= (A.homComplex a b).surj x; rfl

lemma cast_equiv_eq {u : a = c} {v : b = d} {i : HomotopyEquiv A a b} :
    equivalences.cast u v i = HomotopyEquiv.cast u v i := by
  subst c d; rfl

lemma fib_iff {f : A⟶B} : fibrations f ↔ chains.Full f ∧ equivalences.LiftsFromSource f := by
 constructor
 · rintro ⟨p, s⟩
   refine ⟨p, fun a b i => ?_⟩; obtain ⟨x, y, e, t⟩ := s a b i; exact ⟨x, y, e, cast_equiv_eq.trans t⟩
 rintro ⟨p, s⟩
 refine ⟨p, fun a b i => ?_⟩; obtain ⟨x, y, e, t⟩ := s a b i; exact ⟨x, y, e, cast_equiv_eq.symm.trans t⟩

lemma we_iff {f : A⟶B} :
    quasiEquivalences f ↔ cohomology.Faithful f ∧ cohomology.Full f ∧
      equivalences.EssentiallySurjective f := by
 constructor
 · rintro ⟨p, q⟩; exact ⟨fun a b => (mapH_bijective _ (p a b)).1, fun a b => (mapH_bijective _ (p a b)).2, q⟩
 rintro ⟨p, q, s⟩; exact ⟨fun a b => (quasi_iff_total _).mpr ⟨p a b, q a b⟩, s⟩

instance instIsStableUnderRetractsWE : quasiEquivalences.IsStableUnderRetracts where
 of_retract h p := we_iff.2 <| let p := we_iff.1 p; ⟨cohomology.faithful_of_retract h p.1,cohomology.full_of_retract h p.2.1,equivalences.essentiallySurjective_of_retract h p.2.2⟩

instance instIsStableUnderRetractsFib : fibrations.IsStableUnderRetracts where
 of_retract h p := fib_iff.2 ⟨chains.full_of_retract h (fib_iff.1 p).1, equivalences.liftsFromSource_of_retract h (fib_iff.1 p).2⟩

namespace HomFamily

instance (S : HomFamily) : S.Full.IsStableUnderComposition where
 comp_mem f g p q a b := by
   intro x; obtain ⟨y, rfl⟩ := q (DGFunctor.obj f a) (DGFunctor.obj f b) x; obtain ⟨u, rfl⟩ := p a b y; exact ⟨u, (S.comp f g u).symm⟩

instance (S : HomFamily) : S.LiftsFromSource.IsStableUnderComposition where
 comp_mem f g p q a z x := by
   obtain ⟨b, u, e, k⟩ := q (DGFunctor.obj f a) z x
   obtain ⟨c, w, v, l⟩ := p a b u
   refine ⟨c, w, (congrArg (DGFunctor.obj g) v).trans e, S.cast_eq_of_heq rfl
       ((congrArg (DGFunctor.obj g) v).trans e) ?_⟩
   rw [←S.comp]; exact HEq.trans (S.map_heq_of_heq (f:=g) rfl rfl v <| HEq.trans (S.cast_heq rfl v (S.map f w)).symm (heq_of_eq l)) <| HEq.trans (S.cast_heq rfl e (S.map g u)).symm (heq_of_eq k)

end HomFamily

instance instIsStableUnderCompositionFib : fibrations.IsStableUnderComposition where
 comp_mem f g p q := fib_iff.2 ⟨chains.Full.comp_mem f g (fib_iff.1 p).1 (fib_iff.1 q).1, equivalences.LiftsFromSource.comp_mem f g (fib_iff.1 p).2 (fib_iff.1 q).2⟩

end

end OAI.CategoryTheory.DGCat.Tabuada

namespace OAI.CategoryTheory.DGCat.Tabuada
open PathObject (ClosedZero IsHomotopyEquiv homotopyEquiv_iff_quasi_precomp precomp unitClass)

noncomputable section
open OAI.Algebra.BigradedComplex BigradedDG Function _root_.CategoryTheory Limits

open DGCat FixedObjects
variable {ι σ : Type} {A B C D : DGCategory} {x y z x' y' z' : A.Obj}

@[implicit_reducible] def restrictObjects (A : DGCategory) (w : ι→A.Obj) : FixedObjects ι where
 homComplex a b := A.homComplex (w a) (w b)
 comp a b c := A.comp (w a) (w b) (w c)
 unit a := A.unit (w a)
 unit_closed _ := ⟨A.unit_deg, A.unit_closed _⟩
 comp_unit _ _ x := A.id_comp x
 unit_comp _ _ x := A.comp_id x
 assoc _ _ _ := A.assoc' ..

@[implicit_reducible] def restrictionMap (A : DGCategory) (w : ι→A.Obj) :
    (restrictObjects A w).toDGCategory ⟶A where
 obj := w
 map _ _ := Cochain.id _
 map_unit _ := rfl
 map_comp _ _ := rfl

@[implicit_reducible] def homCast (e : x = x') (h : y = y') :
    BigradedDG.Hom (A.homComplex x y) (A.homComplex x' y') :=
  e▸h▸Cochain.id _

lemma homCast_heq (e : x = x') (h : y = y') (x) : HEq (homCast e h x) x := by subst x' y'; rfl

lemma homCast_comp (e : x = x') (h : y = y') (p : z = z') (a b) :
    homCast e p ((A.comp ..).e a b) = (A.comp ..).e (homCast h p a) (homCast e h b) := by
  subst x' y' z'; rfl

lemma homCast_unit (e : x = x') : homCast e e (A.unit x) = A.unit x' := by subst x'; rfl

lemma surjective_homCast (e : x = x') (h : y = y') : Surjective (homCast e h) := by
  subst x' y'; exact surjective_id

@[implicit_reducible] def restrictMap (F : A⟶B) (a : ι→A.Obj) (b : ι→B.Obj)
    (e : ∀ i, DGFunctor.obj F (a i) = b i) :
    restrictObjects A a ⟶ restrictObjects B b where
 homMap i j := (homCast (e i) (e j)).comp (DGFunctor.map F _ _)
 map_comp {i j k} f g := by
   change homCast (e i) (e k) (DGFunctor.map F (a i) (a k) ((A.comp ..).e f g)) = _
   rw [DGFunctor.map_comp, homCast_comp]; rfl
 map_unit i := by
   change homCast (e i) (e i) (DGFunctor.map F _ _ (A.unit _)) = B.unit (b i)
   rw [DGFunctor.map_unit, homCast_unit]

lemma hom_heq_of_apply {X : Cochain} {u : BigradedDG.Hom X (A.homComplex x y)}
    {v : BigradedDG.Hom X (A.homComplex x' y')} (e : x = x') (h : y = y')
    (p : ∀ x, HEq (u x) (v x)) :
    HEq u v := by
 subst x' y'; exact heq_of_eq (CochainMap.eq_of_apply_eq fun x => eq_of_heq (p x))

lemma functor_ext {F G : A⟶B} (p : ∀ a, DGFunctor.obj F a = DGFunctor.obj G a)
    (e : ∀ a b x, HEq (DGFunctor.map F a b x) (DGFunctor.map G a b x)) :
    F = G :=
  DGFunctor.ext_cast p (fun a b => hom_heq_of_apply (p a) (p b) (e a b))

end

end OAI.CategoryTheory.DGCat.Tabuada

namespace OAI.CategoryTheory.DGCat.Tabuada
open PathObject (ClosedZero IsHomotopyEquiv homotopyEquiv_iff_quasi_precomp precomp unitClass)

open OAI.Algebra.BigradedComplex BigradedDG Function _root_.CategoryTheory Limits
noncomputable section

open DGCat FixedObjects
namespace Pullback
variable {A B C D : DGCategory}
variable (p : A⟶B) (f : C⟶B)

abbrev Objects : Type := {z : A.Obj × C.Obj // DGFunctor.obj p z.1 = DGFunctor.obj f z.2}

abbrev fstObj (i : Objects p f) := i.val.1

abbrev sndObj (i : Objects p f) := i.val.2

abbrev leftCategory := restrictObjects A (fstObj p f)

abbrev baseCategory := restrictObjects B (DGFunctor.obj f ∘ sndObj p f)

abbrev rightCategory := restrictObjects C (sndObj p f)

abbrev leftMap : leftCategory p f⟶baseCategory p f := restrictMap p _ _ (fun i => i.property)

abbrev rightMap : rightCategory p f⟶baseCategory p f := restrictMap f _ _ (fun _ => rfl)

abbrev fixedPullback := Pullback.obj (leftMap p f) (rightMap p f)

abbrev fst : (fixedPullback p f).toDGCategory⟶A :=
  Hom.toDGFunctor (FixedObjects.Pullback.fst (leftMap p f) (rightMap p f))≫restrictionMap ..

abbrev snd : (fixedPullback p f).toDGCategory⟶C :=
  Hom.toDGFunctor (FixedObjects.Pullback.snd (leftMap p f) (rightMap p f))≫ restrictionMap ..

lemma comm : fst p f≫p = snd p f≫f := by
 refine Tabuada.functor_ext (fun a => a.property) ?_
 intro a b x; refine HEq.trans ?_ (heq_of_eq (PathObject.AcyclicSurjection.Pullback.condition (y := x) (Hom.homMap (leftMap p f) _ _) (Hom.homMap (rightMap p f) _ _)))
 exact (homCast_heq _ _ _).symm

variable (s : D⟶A) (t : D⟶C) (e : s≫p = t≫f)

abbrev liftObj (a : D.Obj) : Objects p f := ⟨(DGFunctor.obj s a, DGFunctor.obj t a), obj_eq e a⟩

open PathObject.AcyclicSurjection PathObject.AcyclicSurjection.Pullback

abbrev leftHom (a b : D.Obj) := Hom.homMap (leftMap p f) (liftObj p f s t e a) (liftObj p f s t e b)

abbrev rightHom (a b : D.Obj) :=
  Hom.homMap (rightMap p f) (liftObj p f s t e a) (liftObj p f s t e b)

@[implicit_reducible] def liftHom (a b : D.Obj) :
    BigradedDG.Hom (D.homComplex a b) ((fixedPullback p f).homComplex (liftObj p f s t e a)
        (liftObj p f s t e b)) :=
 PathObject.AcyclicSurjection.Pullback.lift (DGFunctor.map s _ _) (leftHom p f s t e a b)
   (rightHom p f s t e a b) (DGFunctor.map t _ _) (fun x =>
   eq_of_heq (HEq.trans (homCast_heq (obj_eq e a) (obj_eq e b) _) (chains.map_heq e x)))

lemma hom_ext (a b : Objects p f) {k l : ((fixedPullback p f).homComplex a b)}
    (s : DGFunctor.map (Tabuada.Pullback.fst p f) a b k = DGFunctor.map
      (Tabuada.Pullback.fst p f) a b l)
 (t : DGFunctor.map (Tabuada.Pullback.snd p f) a b k = DGFunctor.map (Tabuada.Pullback.snd p f) a b
     l) : k = l := FixedObjects.Pullback.hom_ext _ _ a b s t

@[implicit_reducible] def lift : D⟶ (fixedPullback p f).toDGCategory where
 obj := liftObj p f s t e
 map := liftHom p f s t e
 map_comp {a b c} h g := hom_ext p f _ _ (Eq.trans (DGFunctor.map_comp s h g) (DGFunctor.map_comp (Tabuada.Pullback.fst p f) (liftHom p f s t e b c h) (liftHom p f s t e a b g)).symm) (Eq.trans (DGFunctor.map_comp t h g) (DGFunctor.map_comp (Tabuada.Pullback.snd p f) (liftHom p f s t e b c h) (liftHom p f s t e a b g)).symm)
 map_unit i := hom_ext p f _ _ (Eq.trans (DGFunctor.map_unit s i) (DGFunctor.map_unit (Tabuada.Pullback.fst p f) (liftObj p f s t e i)).symm) (Eq.trans (DGFunctor.map_unit t i) (DGFunctor.map_unit (Tabuada.Pullback.snd p f) (liftObj p f s t e i)).symm)

lemma lift_fst : Tabuada.Pullback.lift p f s t e≫Tabuada.Pullback.fst p f = s :=
  Tabuada.functor_ext (fun _ => rfl) (fun _ _ _ => by rfl)

lemma lift_snd : Tabuada.Pullback.lift p f s t e≫Tabuada.Pullback.snd p f = t :=
  Tabuada.functor_ext (fun _ => rfl) (fun _ _ _ => by rfl)

lemma functor_ext {F G : D⟶(fixedPullback p f).toDGCategory} (h : F≫Tabuada.Pullback.fst p f =
      G≫Tabuada.Pullback.fst p f) (g : F≫Tabuada.Pullback.snd p f = G≫Tabuada.Pullback.snd p f) :
    F = G := by
 have θ a : DGFunctor.obj F a = DGFunctor.obj G a :=
   Subtype.ext (Prod.ext (obj_eq h a) (obj_eq g a))
 refine Tabuada.functor_ext θ (fun a b x => ?_)
 let X := DGFunctor.map F a b x
 let Y := DGFunctor.map G a b x
 let z := homCast (A := (fixedPullback p f).toDGCategory) (θ a) (θ b) X
 exact HEq.trans (homCast_heq (A := (fixedPullback p f).toDGCategory) (θ a) (θ b) X).symm
   (heq_of_eq (show z = Y from hom_ext p f _ _
   (eq_of_heq (HEq.trans (chains.map_heq_of_heq (f := Tabuada.Pullback.fst p f) rfl (θ a).symm (θ b).symm (homCast_heq (A := (fixedPullback p f).toDGCategory) (θ a) (θ b) X)) (chains.map_heq h x)))
   (eq_of_heq (HEq.trans (chains.map_heq_of_heq (f := Tabuada.Pullback.snd p f) rfl (θ a).symm (θ b).symm (homCast_heq (A := (fixedPullback p f).toDGCategory) (θ a) (θ b) X)) (chains.map_heq g x)))))

theorem isPullback : IsPullback (Tabuada.Pullback.fst p f) (Tabuada.Pullback.snd p f) p f :=
  IsPullback.mk' (comm p f) (fun {_ _ _} => Pullback.functor_ext p f)
    (fun {_} _ _ h => ⟨_, lift_fst p f _ _ h, lift_snd p f _ _ h⟩)

instance : HasPullbacks DGCategory :=
  @hasPullbacks_of_hasLimit_cospan _ _ (fun {_ _ _ f g} => (isPullback f g).hasPullback)

end Pullback

end

end OAI.CategoryTheory.DGCat.Tabuada

namespace OAI.CategoryTheory.DGCat.Tabuada
open PathObject (ClosedZero IsHomotopyEquiv homotopyEquiv_iff_quasi_precomp precomp unitClass)

open OAI.Algebra.BigradedComplex BigradedDG Function _root_.CategoryTheory Limits
noncomputable section

namespace PullbackQuasiIso
open PathObject.AcyclicSurjection PathObject.AcyclicSurjection.Pullback BigradedDG.Subquotient
  BigradedDG.Subquotient.SquareZeroExtension
variable {X Y Z W E U U' W' : Cochain}

variable {X' Y' Z' : Cochain}
variable (p : Hom X Y) (b : Hom Z Y) (p' : Hom X' Y') (b' : Hom Z' Y')

@[implicit_reducible] def cone (f : Hom X Y) : Cochain where
 V := X×Y
 cx := f.cone

@[implicit_reducible] def coneMap {f : Hom X Y} {g : Hom X' Y'} (s : Hom X X') (t : Hom Y Y')
    (k : ∀ x, t (f x) = g (s x)) :
    Hom (cone f) (cone g) where
 map := s.map.prodMap t.map
 preservesDegree i x h := g.mem_cone_component.mpr ⟨s.preservesDegree (f.mem_cone_component.mp h).1, t.preservesDegree (f.mem_cone_component.mp h).2⟩
 comm z := by
   apply Prod.ext
   · change s (- X.d z.1) = - X'.d (s z.1); rw [CochainMap.map_neg, s.commute_d]
   change t (f z.1+Y.d z.2) = _ + Y'.d _
   rw [CochainMap.map_add, k, t.commute_d]; rfl

variable (S : Hom X X') (T : Hom Y Y') (L : Hom Z Z')
 (m : ∀ x, T (p x) = p' (S x))(n : ∀ x, T (b x) = b' (L x))
 (h : Hom (obj p b) (obj p' b'))(i : ∀ x, fst _ _ (h x) = S (fst _ _ x))(j : ∀ x, snd _ _ (h x) =
     L (snd _ _ x))

lemma boundaryLifting_coneMap {f : Hom X Y} {g : Hom X' Y'} (f0 : f.QuasiIso) (g0 : g.QuasiIso)
    (u : Hom X X') (v : Hom Y Y') (k : ∀ x, v (f x) = g (u x)) (p : Surjective u)
    (q : Surjective v) :
    BoundaryLifting (coneMap u v k) := by
 apply (boundaryLifting_iff _).2
 constructor
 · rintro ⟨x, y⟩; obtain ⟨x, rfl⟩ := p x; obtain ⟨y, rfl⟩ := q y; exact ⟨(x, y), rfl⟩
 intro i
 have e := f.cone.acyclic_iff.mp (f.quasiIso_iff_acyclic_cone.mp f0) i
 have w := g.cone.acyclic_iff.mp (g.quasiIso_iff_acyclic_cone.mp g0) i
 exact ⟨fun _ _ _ => e.allEq .., fun _ => ⟨0, w.allEq ..⟩⟩
attribute [local implicit_reducible] Subcomplex.S SquareZeroExtension.sum Subcomplex.inclusion
lemma grade_of_components (f : Hom X Y) (g : Hom Z Y) (a : obj f g) (i) (p : fst f g a ∈ X.G i)
    (q : snd f g a ∈ Z.G i) :
    a ∈ (obj f g).G i :=
  kernel_grade _ ( (Grading.mem_prod ..).mpr ⟨p, q⟩)
include h i j m n
theorem quasi_pullback_map (P : Surjective p) (P' : Surjective p') (r : S.QuasiIso) (s : T.QuasiIso)
    (t : L.QuasiIso) :
    h.QuasiIso := by
 apply h.quasiIso_iff_acyclic_cone.mpr
 rintro a w k
 let f : Hom (cone h) (cone S) := coneMap (fst ..) (fst ..) i
 let g : Hom (cone h) (cone L) := coneMap (snd ..) (snd ..) j
 let u : Hom (cone S) (cone T) := coneMap p p' (fun x => (m x).symm)
 let v : Hom (cone L) (cone T) := coneMap b b' (fun x => (n x).symm)
 have l : BoundaryLifting u := boundaryLifting_coneMap r s p p' _ P P'
 obtain ⟨z, zh, d⟩ :=
   ((cone L).cx.mem_boundaries).mp (L.quasiIso_iff_acyclic_cone.mp t _ (g.maps_cycles k))
 have o x : u (f x) = v (g x) := Prod.ext (condition ..) (condition ..)
 have ph : f w∈ (cone S).cx.cycles (a-step+step) := by rw [sub_add_cancel]; exact f.maps_cycles k
 obtain ⟨x, e, c, q⟩ := l (a-step) (f w) (v z) ph (v.preservesDegree zh) (by change (cone L).d z = _ at d; rw [o, ← v.commute_d, d])
 obtain ⟨r₁, p₁, p₂⟩ := exists_mk p b x.1 z.1 (congrArg Prod.fst c)
 obtain ⟨r₂, p₃, p₄⟩ := exists_mk p' b' x.2 z.2 (congrArg Prod.snd c)
 let y : cone h := (r₁, r₂)
 have yx : f y = x := Prod.ext p₁ p₃
 have yz : g y = z := Prod.ext p₂ p₄
 use y
 refine ⟨h.mem_cone_component.mpr ⟨grade_of_components _ _ _ _
       (p₁.symm ▸ (S.mem_cone_component.mp e).1) (p₂.symm ▸ (L.mem_cone_component.mp zh).1),
       grade_of_components _ _ _ _ (p₃.symm ▸ (S.mem_cone_component.mp e).2)
       (p₄.symm ▸ (L.mem_cone_component.mp zh).2)⟩, ?_⟩
 have m₁ : f ((cone h).d y)= f w:= by rw [f.commute_d,yx,q]
 have m₂ : g ((cone h).d y)= g w:= by rw [g.commute_d,yz]; exact d
 apply Prod.ext
 · have r₁ := congrArg Prod.fst m₁; have r₂ := congrArg Prod.fst m₂
   exact ext r₁ r₂
 have r₁ := congrArg Prod.snd m₁; have r₂ := congrArg Prod.snd m₂
 exact ext r₁ r₂

end PullbackQuasiIso

end

end OAI.CategoryTheory.DGCat.Tabuada

namespace OAI.CategoryTheory.DGCat.Tabuada
open PathObject (ClosedZero IsHomotopyEquiv homotopyEquiv_iff_quasi_precomp precomp unitClass)
open PathObject (quasi_precomp)

open OAI.Algebra.BigradedComplex BigradedDG Function _root_.CategoryTheory Limits MorphismProperty
noncomputable section

namespace Pullback
open DGCat FixedObjects PathObject.AcyclicSurjection PathObject.AcyclicSurjection.Pullback
variable {A B C D : DGCategory}
variable (p : A⟶B) (f : C⟶B)
variable (e : fibrations p)
include e
theorem surjective_reindexed : ∀ a b, Surjective (Hom.homMap (leftMap p f) a b) :=
  fun a b => (surjective_homCast (a.property) b.property).comp (e.1 _ _)
attribute [local implicit_reducible] FixedObjects.Pullback.fst FixedObjects.Pullback.snd
  DGFunctor.comp Hom.toDGFunctor
set_option maxHeartbeats 300000 in
lemma invertible_of_projections (a b : Objects p f) (X : ((fixedPullback p f).homComplex a b))
    (g : X ∈ ((fixedPullback p f).homComplex a b).cx.cycles 0)
 (S : IsHomotopyEquiv (DGFunctor.map (Tabuada.Pullback.fst p f) a b X)
     ((DGFunctor.map (Tabuada.Pullback.fst p f) a b).maps_cycles g))
 (U : IsHomotopyEquiv (DGFunctor.map (Tabuada.Pullback.snd p f) a b X)
     ((DGFunctor.map (Tabuada.Pullback.snd p f) a b).maps_cycles g)) :
     IsHomotopyEquiv (B := (fixedPullback p f).toDGCategory) X g := by
 let α := FixedObjects.Pullback.fst (leftMap p f) (rightMap p f); let β := FixedObjects.Pullback.snd (leftMap p f) (rightMap p f)
 let XA := Hom.homMap α a b X; let XB := Hom.homMap β a b X
 let w := leftMap p f; let Γ := leftCategory p f; let Ω := baseCategory p f; let Θ := rightCategory p f
 have hv : Hom.homMap w a b XA = Hom.homMap (rightMap p f) a b XB :=
   Hom.congr_apply (FixedObjects.Pullback.condition ..) a b X
 let P := Hom.toDGFunctor α
 let Q := Hom.toDGFunctor β
 have n0 : ClosedZero Γ.toDGCategory XA := (DGFunctor.map P a b).maps_cycles g
 have n1 : ClosedZero Θ.toDGCategory XB := (DGFunctor.map Q a b).maps_cycles g

 have s : IsHomotopyEquiv (B := Γ.toDGCategory) XA n0 :=
   reflects_homotopyEquiv (restrictionMap A _) n0 (fun i j => CochainMap.quasiIso_id _) S
 have t : IsHomotopyEquiv (B := Θ.toDGCategory) XB n1 :=
   reflects_homotopyEquiv (restrictionMap C _) n1 (fun i j => CochainMap.quasiIso_id _) U
 let K := Hom.homMap w a b XA
 have u0 : ClosedZero Ω.toDGCategory K := (Hom.homMap w a b).maps_cycles n0
 have m0 : IsHomotopyEquiv (B := Ω.toDGCategory) K u0 :=
   preserves_homotopyEquiv (Hom.toDGFunctor w) n0 s
 apply homotopyEquiv_iff_quasi_precomp _|>.2
 intro d
 let T' := precomp (B := Ω.toDGCategory) d K u0
 let A' := precomp (B := Γ.toDGCategory) d XA n0; let B' := precomp (B := Θ.toDGCategory) d XB n1
 refine PullbackQuasiIso.quasi_pullback_map (Hom.homMap w b d) (Hom.homMap (rightMap p f) b d)
   (Hom.homMap w a d) (Hom.homMap (rightMap p f) a d) A' T' B' ?_ ?_ (precomp d X g) ?_ ?_
   (surjective_reindexed p f e b d) (surjective_reindexed p f e a d) (quasi_precomp n0 s _)
   (quasi_precomp u0 m0 _) (quasi_precomp n1 t _)
 · intro x; exact (Hom.map_comp w x XA).symm
 · intro x
   change (B.comp ..).e (Hom.homMap (rightMap p f) b d x) K = _
   dsimp only [K]
   rw [hv]
   exact (Hom.map_comp (rightMap p f) x XB).symm
 · intro x; exact @Hom.map_comp _ _ _ α a b d x X
 intro x; exact @Hom.map_comp _ _ _ β a b d x X

omit e in
lemma equiv_cast_of_heq {A : DGCategory} {a b x y : A.Obj} {i : HomotopyEquiv A a b}
    {j : HomotopyEquiv A x y} (u : a = x) (v : b = y) (p : HEq i j) :
    HEq i.val j.val := by
  subst x y; rw [eq_of_heq p]

set_option maxHeartbeats 400000 in
theorem fibration_snd : fibrations (Tabuada.Pullback.snd p f) := by
 constructor
 · intro a b x
   obtain ⟨y, t⟩ := surjective_reindexed p f e a b (Hom.homMap (rightMap p f) a b x)
   obtain ⟨z, r, s⟩ := exists_mk _ _ _ _ t
   exact ⟨z, s⟩
 intro a z j
 obtain ⟨b, i, s, h⟩ := (fib_iff.1 e).2 (fstObj p f a) (DGFunctor.obj f z)
    (equivalences.cast a.property.symm rfl (j.map f))
 let c : Objects p f := ⟨(b, z), s⟩
 have h₂ : HEq (i.map p) (j.map f) :=
   HEq.trans (equivalences.cast_heq rfl s (i.map p)).symm (HEq.trans (heq_of_eq h)
       (equivalences.cast_heq ..))
 have agreement : Hom.homMap (leftMap p f) a c i.val=Hom.homMap (rightMap p f) a c j.val:= eq_of_heq <| HEq.trans (homCast_heq a.property c.property _) (equiv_cast_of_heq a.property c.property h₂)
 obtain ⟨y, l, r⟩ := exists_mk _ _ _ _ agreement
 have Y : y ∈ ((fixedPullback p f).homComplex a c).cx.cycles 0 := by
   refine ⟨PullbackQuasiIso.grade_of_components _ _ _ _ ?_ ?_, hom_ext _ _ a c ?_ ?_⟩
   · exact l.symm ▸ i.closed.1
   · exact r.symm ▸ j.closed.1
   · exact ((PathObject.AcyclicSurjection.Pullback.fst _ _).commute_d y).trans
       ((congrArg _ l).trans ((show (A.homComplex ..).d i.val = 0 from i.closed.2).trans
           ((PathObject.AcyclicSurjection.Pullback.fst ..).map_zero.symm)))
   exact ((PathObject.AcyclicSurjection.Pullback.snd _ _).commute_d y).trans
     ((congrArg _ r).trans ((show (C.homComplex ..).d j.val = 0 from j.closed.2).trans
         ((PathObject.AcyclicSurjection.Pullback.snd ..).map_zero.symm)))
 have Q : IsHomotopyEquiv (B:=(fixedPullback p f).toDGCategory) y Y := invertible_of_projections p f e a c y Y (by convert i.invertible using 1 <;> first | rfl | exact l) (by convert j.invertible using 1 <;> first | rfl | exact l | exact r)
 exact ⟨c, ⟨y, Y, Q⟩, rfl, HomotopyEquiv.ext r⟩

instance instIsStableUnderBaseChangeFib : fibrations.IsStableUnderBaseChange := .of_forall_exists_isPullback <| fun _ p _ h=> ⟨_,_,_,(isPullback ..).flip,fibration_snd p _ h⟩

end Pullback

end

end OAI.CategoryTheory.DGCat.Tabuada
