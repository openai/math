import OAI.CategoryTheory.BigradedDG.Morita.Representability
import OAI.CategoryTheory.DG.Chains.GradedPieces

/-!
A free interval represents maps into a hom complex. Limits of DG categories are computed on objects
and hom complexes.
-/

/-! Bundle convention for higher algebra. -/

namespace OAI.CategoryTheory

namespace DG

/-- DG categories and strict dg functors. -/
abbrev DGCat := DGCat.DGCategory

end DG

open DG

abbrev DGCat.DGCategory.bundled (T : DG.DGCat) : BigradedDG.Morita.BundledCategory :=
  (BigradedDG.Morita.IndexedCategory.ofCategory T).bundled

abbrev BigradedDG.Morita.BundledCategory.dgCategory (S : BigradedDG.Morita.BundledCategory) :
    DGCat :=
  S.underlying.toCategory

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

variable {A B C D : DG.DGCat}

/-- Action of arrows on object sets. -/
def objs : DG.DGCat ⥤ Type where
  obj A := A.Obj
  map f := ↾f.obj
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Fiber maps -/

def on (f : A ⟶ B) {a b : A.Obj} {x y : B.Obj}
    (ha : f.obj a = x) (hb : f.obj b = y) :
    A.homComplex a b ⟶ B.homComplex x y :=
  ha ▸ hb ▸ f.map a b

lemma on_rfl (f : A ⟶ B) (a b : A.Obj) :
    on f (a := a) (b := b) rfl rfl = f.map a b :=
  rfl

lemma on_congr {f g : A ⟶ B} (h : f = g) {a b : A.Obj} {x y : B.Obj}
    (ha : f.obj a = x) (hb : f.obj b = y)
    (ha' : g.obj a = x) (hb' : g.obj b = y) :
    on f ha hb = on g ha' hb' := by cases h; rfl

lemma on_id (a b : A.Obj) : on (𝟙 A) rfl rfl = 𝟙 (A.homComplex a b) := rfl

lemma on_comp (f : A ⟶ B) (g : B ⟶ C) {a b : A.Obj} {x y : B.Obj} {u v : C.Obj}
    (ha : f.obj a = x) (hb : f.obj b = y)
    (hx : g.obj x = u) (hy : g.obj y = v) :
    on f ha hb ≫ on g hx hy =
      on (f ≫ g) ((congrArg g.obj ha).trans hx) ((congrArg g.obj hb).trans hy) := by
  cases ha; cases hb; cases hx; cases hy; rfl

lemma on_comp_map (f : A ⟶ B) (g : B ⟶ C)
    {a b : A.Obj} {x y : B.Obj} {u v : C.Obj}
    (ha : f.obj a = x) (hb : f.obj b = y)
    (hx : g.obj x = u) (hy : g.obj y = v)
    (m : A.homComplex a b) :
    (on g hx hy).map ((on f ha hb).map m) =
      (on (f ≫ g) ((congrArg g.obj ha).trans hx) ((congrArg g.obj hb).trans hy)).map m := by
  cases ha; cases hb; cases hx; cases hy; rfl

lemma on_unit (f : A ⟶ B) {a : A.Obj} {x : B.Obj} (ha : f.obj a = x) :
    (on f ha ha).map (A.unit a) = B.unit x := by
  cases ha
  exact f.map_unit _

lemma on_mul (f : A ⟶ B) {a b c : A.Obj} {x y z : B.Obj}
    (ha : f.obj a = x) (hb : f.obj b = y) (hc : f.obj c = z)
    (m n) :
    (on f ha hc).map ((A.comp _ b _).e m n) =
      (B.comp x y z).e ((on f hb hc).map m) ((on f ha hb).map n) := by
  cases ha; cases hb; cases hc
  exact f.map_comp m n

lemma hom_ext {f g : A ⟶ B} (e : ∀ a, f.obj a = g.obj a)
    (h : ∀ a b, on f (e a) (e b) = on g rfl rfl) : f = g := by
  obtain ⟨_, u, _, _⟩ := f
  obtain ⟨_, v, _, _⟩ := g
  cases funext e
  cases show u = v from funext fun a => funext fun b => h a b
  rfl

lemma hom_ext' {f g : A ⟶ B} {x : A.Obj → B.Obj}
    (ef : ∀ a, f.obj a = x a) (eg : ∀ a, g.obj a = x a)
    (h : ∀ a b, on f (ef a) (ef b) = on g (eg a) (eg b)) : f = g := by
  cases (funext eg).symm
  exact hom_ext ef h

lemma obj_congr {f g : A ⟶ B} (h : f = g) (a : A.Obj) : f.obj a = g.obj a := by
  cases h; rfl

lemma obj_bijective (f : A ⟶ B) [IsIso f] : Function.Bijective f.obj :=
  (isIso_iff_bijective (objs.map f)).mp (by infer_instance)

lemma inv_obj {f : A ⟶ B} [IsIso f] {a x} (h : f.obj a = x) :
    (inv f).obj x = a := by
  cases h
  exact obj_congr (IsIso.hom_inv_id f) a

instance on_isIso (f : A ⟶ B) [IsIso f] {a b : A.Obj} {x y : B.Obj}
    (ha : f.obj a = x) (hb : f.obj b = y) : IsIso (on f ha hb) := by
  refine ⟨on (inv f) (inv_obj ha) (inv_obj hb), ?_, ?_⟩
  · rw [on_comp, ← on_id]
    exact on_congr (IsIso.hom_inv_id f) ..
  · rw [on_comp, ← on_id]
    exact on_congr (IsIso.inv_hom_id f) ..

lemma chain_iso_bijective {X Y : Cochain} (f : X ⟶ Y) [IsIso f] :
    Function.Bijective f.map := by
  constructor
  · exact Function.LeftInverse.injective (g := (inv f).map)
      (fun x => congrArg (fun a : X ⟶ X => a.map x) (IsIso.hom_inv_id f))
  · intro y
    exact ⟨(inv f).map y, congrArg (fun a : Y ⟶ Y => a.map y) (IsIso.inv_hom_id f)⟩

theorem iso_of (f : A ⟶ B) (he : Function.Bijective f.obj)
    (hf : ∀ {a b x y} (ha : f.obj a = x) (hb : f.obj b = y), IsIso (on f ha hb)) :
    IsIso f := by

  have hmono (D : DG.DGCat) (a b : D ⟶ A) (e : a ≫ f = b ≫ f) : a = b := by
    apply hom_ext (fun x => he.1 (obj_congr e x))
    intro x y
    have := hf (a := b.obj x) (b := b.obj y) rfl rfl
    apply (cancel_mono (on f rfl rfl)).mp
    rw [on_comp, on_comp]
    exact on_congr e ..
  choose k hk using he.2
  have hiso (x y) : IsIso (on f (hk x) (hk y)) := hf ..
  have back (x y m) :
      (on f (hk x) (hk y)).map ((inv (on f (hk x) (hk y))).map m) = m :=
    congrArg (fun a : B.homComplex x y ⟶ B.homComplex x y => a.map m) (IsIso.inv_hom_id _)

  let g : B ⟶ A := {
    obj := k
    map := fun x y => inv (on f (hk x) (hk y))
    map_comp := by
      intro x y z m n
      apply (chain_iso_bijective (on f (hk x) (hk z))).1
      change (on f _ _).map ((inv (on f (hk x) (hk z))).map _) =
        (on f _ _).map ((A.comp _ _ _).e ((inv (on f (hk y) (hk z))).map _)
          ((inv (on f (hk x) (hk y))).map _))
      rw [back, on_mul f _ (hk y), back, back]
    map_unit := by
      intro x
      apply (chain_iso_bijective (on f (hk x) (hk x))).1
      exact (back x x (B.unit x)).trans (on_unit ..).symm
  }
  have e : g ≫ f = 𝟙 B := by
    apply hom_ext hk
    intro x y
    refine (on_comp g f rfl rfl (hk x) (hk y)).symm.trans ?_
    exact IsIso.inv_hom_id (on f (hk x) (hk y))
  refine ⟨g, ?_, e⟩
  exact hmono _ _ _ (by rw [Category.assoc, e, Category.comp_id, Category.id_comp])

open MonoidalCategory

abbrev point (a : A.Obj) : 𝟙_ DG.DGCat ⟶ A := DGCat.TensorUnit.point A a

lemma unit_ext {f g : 𝟙_ DG.DGCat ⟶ A} (e : f.obj () = g.obj ()) : f = g := by
  refine hom_ext (fun _ => e) ?_
  rintro ⟨⟩ ⟨⟩
  apply CochainMap.eq_of_apply_eq
  intro z
  let c : ℂ := z
  have h : z = c • (𝟙_ DG.DGCat).unit () := (mul_one c).symm
  change (on f e e).map z = (on g (a := ()) (b := ()) rfl rfl).map z
  rw [h, map_smul, map_smul, on_unit, on_unit]

lemma point_comp (a : A.Obj) (f : A ⟶ B) :
    point a ≫ f = point (f.obj a) :=
  unit_ext rfl

def objsRep : objs.CorepresentableBy (𝟙_ DG.DGCat) where
  homEquiv :=
    { toFun := fun f => f.obj ()
      invFun := point
      left_inv := fun _ => unit_ext rfl
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

instance : objs.IsCorepresentable := objsRep.isCorepresentable

/-- dg category with given objects and contractible (zero) fibers. -/
abbrev codisc (I : Type) : DG.DGCat where
  Obj := I
  homComplex _ _ := Cochain.zeroDifferential (DGCat.TensorUnit.trivialGrading Unit)
  comp _ _ _ := ⟨0, by intros; exact zero_mem _, by intros; rfl⟩
  assoc' _ _ _ := rfl
  units := ⟨fun _ => 0, fun _ => zero_mem _, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

abbrev codiscMap {I : Type} (f : A.Obj → I) : A ⟶ codisc I where
  obj := f
  map _ _ := 0
  map_comp _ _ := rfl
  map_unit _ := rfl

lemma codisc_ext {I : Type} {f g : A ⟶ codisc I} (e : ∀ a, f.obj a = g.obj a) :
    f = g :=
  hom_ext e fun _ _ => CochainMap.eq_of_apply_eq fun _ => rfl

def codiscEquiv (A : DG.DGCat) (I : Type) :
    (objs.obj A ⟶ I) ≃ (A ⟶ codisc I) where
  toFun f := codiscMap f
  invFun f := ↾f.obj
  left_inv _ := rfl
  right_inv _ := codisc_ext fun _ => rfl

instance : objs.IsLeftAdjoint :=
  (Adjunction.adjunctionOfEquivRight codiscEquiv
    (fun _ _ _ _ _ => codisc_ext fun _ => rfl)).isLeftAdjoint

lemma on_tensor (f : A ⟶ B) (g : C ⟶ D)
    {a b x y a' b' x' y'}
    (ha : f.obj a = x) (hb : f.obj b = y)
    (ha' : g.obj a' = x') (hb' : g.obj b' = y') :
    on (f ⊗ₘ g)
        (a := (a, a')) (b := (b, b'))
        (x := (x, x')) (y := (y, y'))
        (Prod.ext ha ha') (Prod.ext hb hb') =
      (on f ha hb ⊗ₘ on g ha' hb') := by
  cases ha; cases hb; cases ha'; cases hb'; rfl

end

end OAI.CategoryTheory.DG.DGCat

/-! ## Free interval on a complex -/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

namespace Interval

open DGCat.TensorUnit

variable (X : Cochain)

abbrev homComplex : Bool → Bool → Cochain
  | false, false | true, true => scalarComplex
  | false, true => X
  | true, false => Cochain.zeroDifferential (trivialGrading Unit)

def raction : Pairing X scalarComplex X where
  e := (scalarAction X).e.flip
  deg i j _ _ hx hy := add_comm j i ▸ (scalarAction X).deg hy hx
  diff _ x _ y := by
    rw [differential_zero, map_zero, smul_zero, add_zero]
    exact map_smul X.d (y : ℂ) x

def zeroPair (A B C : Cochain) : Pairing A B C :=
  ⟨0, by intros; exact zero_mem _, by intros; simp⟩

abbrev comp : (a b c : Bool) → Pairing (homComplex X b c) (homComplex X a b) (homComplex X a c)
  | false,false,false | true,true,true => DGCat.TensorUnit.mul
  | false,false,true => raction X
  | false,true,true => scalarAction X
  | true,false,true | false,true,false | true,false,false | true,true,false => zeroPair ..

lemma assoc {a b c d : Bool} (z : homComplex X c d) (y : homComplex X b c) (x : homComplex X a b) :
    (comp X a c d).e z ((comp X a b c).e y x) =
      (comp X a b d).e ((comp X b c d).e z y) x := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [comp, zeroPair, LinearMap.zero_apply, map_zero]
  · exact (mul_assoc (z : ℂ) y x).symm
  · change ((y : ℂ) * x) • (z : X) = (x : ℂ) • ((y : ℂ) • (z : X))
    rw [smul_smul, mul_comm]
  · exact smul_comm (z : ℂ) (x : ℂ) (y : X)
  · exact smul_smul (z : ℂ) (y : ℂ) (x : X)
  · exact (mul_assoc (z : ℂ) y x).symm

abbrev unit : (a : Bool) → homComplex X a a
  | false | true => (1 : ℂ)

end Interval

open _root_.OAI.CategoryTheory.DG.DGCat.Interval DGCat.TensorUnit

abbrev interval (X : Cochain) : DG.DGCat where
  Obj := Bool
  homComplex := homComplex X
  comp := comp X
  assoc' := assoc X
  units := {
    u := unit X
    deg a := by cases a <;> exact mem_degree_zero _
    d a := by cases a <;> rfl
    before a b x := by
      cases a <;> cases b
      exacts [mul_one (x : ℂ), one_smul ℂ (x : X), rfl, mul_one (x : ℂ)]
    after a b x := by
      cases a <;> cases b
      exacts [one_mul (x : ℂ), one_smul ℂ (x : X), rfl, one_mul (x : ℂ)] }

namespace Interval

variable {A : DG.DGCat} {X : Cochain}

section
variable {a b : A.Obj} (f : X ⟶ A.homComplex a b)

abbrev toObj (a b : A.Obj) : Bool → A.Obj
  | false => a
  | true => b

abbrev toMap : (i j : Bool) → Hom (homComplex X i j) (A.homComplex (toObj a b i) (toObj a b j))
  | false, true => f
  | false, false => (DGCat.TensorUnit.point A a).map () ()
  | true, true => (DGCat.TensorUnit.point A b).map () ()
  | true, false => 0

lemma toMap_comp {i j k : Bool} (y : homComplex X j k) (x : homComplex X i j) :
    toMap f i k ((comp X i j k).e y x) =
      (A.comp _ _ _).e (toMap f j k y) (toMap f i j x) := by
  cases i <;> cases j <;> cases k
  · exact (DGCat.TensorUnit.point A a).map_comp (a := ()) (b := ()) (c := ()) y x
  · change f.map ((x : ℂ) • (y : X)) =
      (A.comp a a b).e (f.map y) ((x : ℂ) • A.unit a)
    rw [map_smul, map_smul, A.id_comp]
  · rw [show toMap f true false y = 0 from rfl, map_zero, LinearMap.zero_apply]
    exact CochainMap.map_zero _
  · change f.map ((y : ℂ) • (x : X)) =
      (A.comp a b b).e ((y : ℂ) • A.unit b) (f.map x)
    rw [map_smul, map_smul, LinearMap.smul_apply, A.comp_id]
  · rw [show toMap f true false x = 0 from rfl, map_zero]
    exact CochainMap.map_zero _
  · rw [show toMap f true false x = 0 from rfl, map_zero]
    exact CochainMap.map_zero _
  · rw [show toMap f true false y = 0 from rfl, map_zero, LinearMap.zero_apply]
    exact CochainMap.map_zero _
  · exact (DGCat.TensorUnit.point A b).map_comp (a := ()) (b := ()) (c := ()) y x

abbrev lift : interval X ⟶ A where
  obj := toObj a b
  map := toMap f
  map_comp := toMap_comp f
  map_unit i := by cases i <;> exact one_smul ℂ _

end

lemma ext {f g : interval X ⟶ A} (ha : f.obj false = g.obj false)
    (hb : f.obj true = g.obj true)
    (h : on f ha hb = on g (a := false) (b := true) rfl rfl) : f = g := by
  have e (i) : f.obj i = g.obj i := by cases i <;> assumption
  refine hom_ext e ?_
  have diag (i) : on f (e i) (e i) = on g (a := i) (b := i) rfl rfl := by
    apply CochainMap.eq_of_apply_eq
    intro x
    obtain ⟨c, rfl⟩ : ∃ c : ℂ, x = c • (interval X).unit i := by
      cases i <;> exact ⟨x, (mul_one (x : ℂ)).symm⟩
    change (on f _ _).map _ = (on g _ _).map _
    rw [map_smul, map_smul, on_unit, on_unit]
  rintro (_|_) (_|_)
  · exact diag _
  · exact h
  · exact CochainMap.eq_of_apply_eq fun x =>
      (show x = 0 from rfl) ▸ ((on f _ _).map_zero.trans (on g _ _).map_zero.symm)
  · exact diag _

end Interval

end

end OAI.CategoryTheory.DG.DGCat

/-!
## Limits and the fiber diagram

For any two compatible sections of objects in a diagram of dg categories, we have a diagram
of complexes. Limits are computed on objects and fibers.
-/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

variable {J : Type*} [Category J]

structure Section (F : J ⥤ DG.DGCat) where
  obj : ∀ j, (F.obj j).Obj
  map {j k : J} (f : j ⟶ k) : (F.map f).obj (obj j) = obj k

variable {F G : J ⥤ DG.DGCat}

abbrev fiber (x y : Section F) : J ⥤ Cochain where
  obj j := (F.obj j).homComplex (x.obj j) (y.obj j)
  map f := on (F.map f) (x.map f) (y.map f)
  map_id _ := (on_congr (F.map_id _) _ _ rfl rfl)
  map_comp f g := (on_comp (F.map f) (F.map g) _ _ _ _).trans
    (on_congr (F.map_comp f g).symm ..) |>.symm

abbrev Section.mapAlong (x : Section F) (f : F ⟶ G) : Section G where
  obj j := (f.app j).obj (x.obj j)
  map p := (obj_congr (f.naturality p).symm _).trans (congrArg (f.app _).obj (x.map p))

abbrev fiberMap {x y : Section F} {x' y' : Section G} (f : F ⟶ G)
    (hx : ∀ j, (f.app j).obj (x.obj j) = x'.obj j)
    (hy : ∀ j, (f.app j).obj (y.obj j) = y'.obj j) : fiber x y ⟶ fiber x' y' where
  app j := on _ (hx j) (hy j)
  naturality j k p := by
    change on _ _ _ ≫ on _ _ _ = on _ _ _ ≫ on _ _ _
    rw [on_comp, on_comp]
    exact on_congr (f.naturality p) ..

abbrev fiberCone (c : Cone F) (x y : Section F) {a b : c.pt.Obj}
    (ha : ∀ j, (c.π.app j).obj a = x.obj j)
    (hb : ∀ j, (c.π.app j).obj b = y.obj j) : Cone (fiber x y) where
  pt := c.pt.homComplex a b
  π := {
    app := fun j => on _ (ha j) (hb j)
    naturality := fun j k p => by
      change 𝟙 _ ≫ _ = on _ _ _ ≫ on _ _ _
      rw [Category.id_comp, on_comp]
      exact on_congr (c.w p).symm .. }

abbrev coneSection (c : Cone F) (a : c.pt.Obj) : Section F where
  obj j := (c.π.app j).obj a
  map p := obj_congr (c.w p) _

lemma obj_ext {c : Cone F} (hc : IsLimit c) {a b : c.pt.Obj}
    (h : ∀ j, (c.π.app j).obj a = (c.π.app j).obj b) : a = b := by
  have : point a = point b := hc.hom_ext fun j => unit_ext (h j)
  exact obj_congr this ()

lemma lift_section {c : Cone F} (hc : IsLimit c) (x : Section F) :
    ∃ a : c.pt.Obj, ∀ j, (c.π.app j).obj a = x.obj j :=
  ((Types.isLimit_iff _).mp ⟨isLimitOfPreserves objs hc⟩ x.obj
    (fun {_ _} p => x.map p)).exists

abbrev intervalCone {x y : Section F} (s : Cone (fiber x y)) : Cone F where
  pt := interval s.pt
  π := {
    app := fun j => Interval.lift (a := x.obj j) (b := y.obj j) (s.π.app j)
    naturality := fun j k p => by
      change 𝟙 _ ≫ _ = _
      rw [Category.id_comp]
      symm
      apply Interval.ext (x.map p) (y.map p)
      exact (on_comp _ (F.map p) rfl rfl (x.map p) (y.map p)).symm.trans (s.w p) }

def fiberLimit {c : Cone F} (hc : IsLimit c) (x y : Section F) {a b : c.pt.Obj}
    (ha : ∀ j, (c.π.app j).obj a = x.obj j)
    (hb : ∀ j, (c.π.app j).obj b = y.obj j) :
    IsLimit (fiberCone c x y ha hb) := by
  let ia (s : Cone (fiber x y)) : (hc.lift (intervalCone s)).obj false = a :=
    obj_ext hc fun j => (obj_congr (hc.fac (intervalCone s) j) false).trans (ha j).symm
  let ib (s : Cone (fiber x y)) : (hc.lift (intervalCone s)).obj true = b :=
    obj_ext hc fun j => (obj_congr (hc.fac (intervalCone s) j) true).trans (hb j).symm
  refine ⟨fun s => on _ (ia s) (ib s), ?_, ?_⟩
  · intro s j
    change on _ _ _ ≫ on _ (ha j) (hb j) = _
    rw [on_comp]
    exact on_congr (hc.fac (intervalCone s) j) _ _ rfl rfl
  · intro s m hm
    let f := Interval.lift (a := a) (b := b) m
    have e : f = hc.lift (intervalCone s) := by
      refine hc.uniq (intervalCone s) f ?_
      intro j
      apply Interval.ext (ha j) (hb j)
      exact (on_comp f _ rfl rfl (ha j) (hb j)).symm.trans (hm j)
    exact on_congr e rfl rfl (ia s) (ib s)

abbrev diagonalCone (c : Cone F) (a b : c.pt.Obj) :=
  fiberCone c (coneSection c a) (coneSection c b)
    (a := a) (b := b) (fun _ => rfl) (fun _ => rfl)

/-- Detection of limits on objects and fibers. -/
def limitOfFiber [HasLimit F] (c : Cone F)
    (ho : IsLimit (objs.mapCone c)) (hf : ∀ a b, IsLimit (diagonalCone c a b)) :
    IsLimit c := by
  let d := limit.cone F
  let h : IsLimit d := limit.isLimit F
  let f := h.lift c
  have eo : (ho.conePointUniqueUpToIso (isLimitOfPreserves objs h)).hom =
      objs.map f := by
    refine ((isLimitOfPreserves objs h).uniq (objs.mapCone c) (objs.map f) ?_).symm
    intro j
    exact congrArg (fun g => objs.map g) (h.fac _ j)
  haveI : IsIso (objs.map f) := by rw [← eo]; infer_instance
  haveI iso : IsIso f := by
    refine iso_of f ((isIso_iff_bijective (objs.map f)).mp inferInstance) ?_
    intro a b x y hx hy
    cases hx; cases hy
    let L := fiberLimit h (coneSection c a) (coneSection c b)
      (a := f.obj a) (b := f.obj b)
      (fun j => obj_congr (h.fac _ j) a) (fun j => obj_congr (h.fac _ j) b)
    have e : on f (a := a) (b := b) rfl rfl =
        ((hf a b).conePointUniqueUpToIso L).hom := by
      refine L.uniq (diagonalCone c a b) _ ?_
      intro j
      change on f (a := a) (b := b) rfl rfl ≫ on (d.π.app j) (obj_congr (h.fac c j) a)
        (obj_congr (h.fac c j) b) = on (c.π.app j) rfl rfl
      rw [on_comp]
      exact on_congr (h.fac _ j) ..
    rw [e]
    infer_instance
  exact h.ofPointIso

end

end OAI.CategoryTheory.DG.DGCat

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

open BigradedDG.Subquotient

namespace Subcomplexes

variable {X Y Z : Cochain}

abbrev bot (X : Cochain) : Subcomplex X where
  σ := ⊥
  graded _ x hx := by rw [show x = 0 from hx, map_zero]; exact zero_mem _
  d_mem := by intro x hx; rw [show x = 0 from hx, map_zero]; exact zero_mem _

abbrev meet (P Q : Subcomplex X) : Subcomplex X where
  σ := P.σ ⊓ Q.σ
  graded i x h := ⟨P.graded i x h.1, Q.graded i x h.2⟩
  d_mem h := ⟨P.d_mem h.1, Q.d_mem h.2⟩

variable (P : Subcomplex Y)

abbrev into (f : X ⟶ Y) (h : ∀ x, f x ∈ P.σ) : X ⟶ P.S where
  map := f.map.codRestrict P.σ h
  preservesDegree := fun _ _ hx => (Y.cx.mem_restrict P.graded).mpr (f.preservesDegree hx)
  comm := fun x => Subtype.ext (f.comm x)

abbrev submap (Q : Subcomplex X) (P : Subcomplex Y)
    (f : X ⟶ Y) (h : ∀ x, x ∈ Q.σ → f x ∈ P.σ) :
    Q.S ⟶ P.S :=
  into P ((show Q.S ⟶ X from Q.inclusion) ≫ f) fun x => h _ x.property

abbrev intoPair (p : Pairing X Z Y) (h : ∀ x z, p.e x z ∈ P.σ) : Pairing X Z P.S :=
  (product _ _).post (into P (Tensor.lift p) (by
    refine Tensor.induction _ _ _ ?_ h ?_
    · rw [map_zero]; exact zero_mem _
    · intro _ _ hx hz; rw [map_add]; exact add_mem hx hz))

abbrev subpair (L : Subcomplex X) (Q : Subcomplex Y) (R : Subcomplex Z)
    (p : Pairing X Y Z)
    (h : ∀ x y, x ∈ L.σ → y ∈ Q.σ → p.e x y ∈ R.σ) :
    Pairing L.S Q.S R.S :=
  intoPair R ((p.arg₁ L.inclusion).arg₂ Q.inclusion)
    fun x y => h _ _ x.property y.property

end Subcomplexes

structure Slice (A : DG.DGCat) (I : Type) where
  obj : I → A.Obj
  part : ∀ i j, Subcomplex (A.homComplex (obj i) (obj j))
  mul : ∀ i j k x y, x ∈ (part j k).σ → y ∈ (part i j).σ →
    (A.comp _ _ _).e x y ∈ (part i k).σ
  unit : ∀ i, A.unit (obj i) ∈ (part i i).σ

namespace Slice

open Subcomplexes

variable {A B : DG.DGCat} {I : Type} (S : Slice A I)

abbrev cat : DG.DGCat where
  Obj := I
  homComplex i j := (S.part i j).S
  comp i j k := subpair _ _ _ (A.comp ..) (S.mul i j k)
  assoc' x y z := Subtype.ext (A.assoc' x.val y.val z.val)
  units := {
    u := fun i => ⟨_, S.unit i⟩
    deg := fun _ => ((A.homComplex _ _).cx.mem_restrict _).mpr A.unit_deg
    d := fun i => Subtype.ext (A.unit_closed (S.obj i))
    after := fun _ _ x => Subtype.ext (A.comp_id x.val)
    before := fun _ _ x => Subtype.ext (A.id_comp x.val) }

abbrev inclusion : S.cat ⟶ A where
  obj := S.obj
  map i j := (S.part i j).inclusion
  map_comp _ _ := rfl
  map_unit _ := rfl

lemma ext {f g : B ⟶ S.cat}
    (e : ∀ b, f.obj b = g.obj b)
    (h : f ≫ S.inclusion = g ≫ S.inclusion) : f = g := by
  refine hom_ext e fun a b => ?_
  have h' := (on_comp _ S.inclusion (e a) (e b) rfl rfl).trans
    ((on_congr h _ _ rfl rfl).trans
      (on_comp _ S.inclusion rfl rfl rfl rfl).symm)
  exact DFunLike.ext _ _ fun x => Subtype.ext (DFunLike.congr_fun h' x)

variable (f : B ⟶ A) (index : B.Obj → I)
  (e : ∀ b, f.obj b = S.obj (index b))
  (h : ∀ a b x, on f (e a) (e b) x ∈ (S.part (index a) (index b)).σ)

abbrev lift : B ⟶ S.cat where
  obj := index
  map a b := into _ (on f (e a) (e b)) (h a b)
  map_comp := fun {_ b _} x y => Subtype.ext (on_mul f _ (e b) _ x y)
  map_unit := fun b => Subtype.ext (on_unit f (e b))

lemma lift_inclusion : S.lift f index e h ≫ S.inclusion = f :=
  Eq.symm (hom_ext e fun _ _ => rfl)

end Slice

end

end OAI.CategoryTheory.DG.DGCat
