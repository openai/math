module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.KProj

/-!
# Viewing a net on modules

A view on modules is via some additive functor to a module category.
So there's the canonical view below (`glass`), but e.g. the ℤ-modules
with R-action may come from actual R-modules and we can use those directly.
Allow larger universes, useful with Freyd–Mitchell.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open HomologicalComplex Function

namespace Wire
universe u v

/-- Crossing rings or universes by additive isomorphism. -/
structure Cross {S T : Type*} [Ring S] [Ring T]
    (X : CochainComplex (ModuleCat S) ℤ) (Y : CochainComplex (ModuleCat T) ℤ) where
  atTerm : ∀ i, X.X i ≃+ Y.X i
  comm : ∀ i j x, atTerm j (X.d i j x) = Y.d i j (atTerm i x)

namespace Cross

variable {S T : Type*} [Ring S] [Ring T]
  {X X' : CochainComplex (ModuleCat.{u} S) ℤ} {Y Y' : CochainComplex (ModuleCat.{v} T) ℤ}
  (e : Cross X Y) (i : ℤ)

lemma cycle (x : X.X i) (h : X.d i (i+1) x = 0) :
    Y.d i (i+1) (e.atTerm i x) = 0 := by rw [← e.comm,h,map_zero]

lemma cls_iff (x y : X.X i) (hx : X.d i (i+1) x = 0) (hy : X.d i (i+1) y = 0) :
    X.cls i x hx = X.cls i y hy ↔
    Y.cls i _ (e.cycle i x hx) = Y.cls i _ (e.cycle i y hy) := by
  rw [CochainComplex.cls_eq_iff,CochainComplex.cls_eq_iff,
    (e.atTerm (i-1)).surjective.exists]
  refine exists_congr (fun z => ?_)
  rw [← e.comm,← map_sub,(e.atTerm i).injective.eq_iff]

lemma exists_read (z : X.homology i) :
    ∃ w, ∀ x hx, X.cls i x hx = z → Y.cls i _ (e.cycle i x hx) = w := by
  obtain ⟨x,hx,rfl⟩ := X.exists_cls i z
  exact ⟨_,fun _ _ h => (e.cls_iff ..).mp h⟩

def read (z : X.homology i) := (e.exists_read i z).choose

lemma read_cls (x : X.X i) (hx : X.d i (i+1) x = 0) :
    e.read i (X.cls i x hx) = Y.cls i _ (e.cycle i x hx) :=
  ((e.exists_read i _).choose_spec _ _ rfl).symm

lemma read_bijective : Bijective (e.read i) := by
  constructor
  · intro x y
    obtain ⟨_,_,rfl⟩ := X.exists_cls i x
    obtain ⟨_,_,rfl⟩ := X.exists_cls i y
    rw [read_cls,read_cls,← e.cls_iff]; exact id
  · intro y
    obtain ⟨x,hx,rfl⟩ := Y.exists_cls i y
    obtain ⟨x,rfl⟩ := (e.atTerm i).surjective x
    have h : X.d i (i+1) x = 0 := (e.atTerm _).injective (by rw [e.comm,hx,map_zero])
    exact ⟨_,e.read_cls i x h⟩

def coho : X.homology i ≃+ Y.homology i where
  __ := Equiv.ofBijective _ (e.read_bijective i)
  map_add' x y := by
    obtain ⟨_,_,rfl⟩ := X.exists_cls i x
    obtain ⟨_,_,rfl⟩ := X.exists_cls i y
    change e.read i _ = e.read i _ + e.read i _
    rw [← CochainComplex.cls_add, read_cls,read_cls,read_cls,← CochainComplex.cls_add]
    exact Y.cls_congr i (map_add ..)

variable (e' : Cross X' Y') (f : X ⟶ X') (g : Y ⟶ Y')

lemma natural (h : ∀ x, e'.atTerm i (f.f i x) = g.f i (e.atTerm i x))
    (x : X.homology i) :
    e'.coho i (homologyMap f i x) = homologyMap g i (e.coho i x) := by
  change e'.read i _ = homologyMap g i (e.read i _)
  obtain ⟨x,hx,rfl⟩ := X.exists_cls i x
  rw [read_cls, CochainComplex.homologyMap_cls,CochainComplex.homologyMap_cls,read_cls]
  exact Y'.cls_congr i (h x)

lemma quasi (h : ∀ i x, e'.atTerm i (f.f i x) = g.f i (e.atTerm i x)) :
    QuasiIso f ↔ QuasiIso g := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap,
    ConcreteCategory.isIso_iff_bijective]
  refine forall_congr' fun j => ?_
  have eq : e'.coho j ∘ homologyMap f j = homologyMap g j ∘ e.coho j :=
    funext (e.natural j e' f g (h j))
  rw [← (e'.coho j).bijective.of_comp_iff', eq,(e.coho j).bijective.of_comp_iff]

end Cross

variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]
  {D : Type*} [Category* D] [Abelian D]
  {S : Type*} [Ring S] {F : D ⥤ ModuleCat.{v} S} [F.Additive]
  {X Y : Net J R D} {a b : J} {i j : ℤ}

abbrev extend {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    (G : D ⥤ E) [G.Additive] :=
  G.mapHomologicalComplex (ComplexShape.up ℤ)

abbrev obj (X : Net J R D) (i : ℤ) (a : J) : D := (X.diag.obj a).X i
abbrev edge (X : Net J R D) (i : ℤ) (e : a ⟶ b) : obj X i a ⟶ obj X i b :=
  (X.diag.map e).f i
abbrev diff (X : Net J R D) (i j : ℤ) (a : J) : obj X i a ⟶ obj X j a :=
  (X.diag.obj a).d i j
abbrev times (X : Net J R D) (i : ℤ) (a : J) (r : R) : obj X i a ⟶ obj X i a :=
  ((X.act r).app a).f i

structure Arrow (X Y : Net J R D) where
  map : X.diag ⟶ Y.diag
  comm : ∀ r, X.act r ≫ map = map ≫ Y.act r

abbrev Arrow.atTerm (f : Arrow X Y) (i : ℤ) (a : J) : obj X i a ⟶ obj Y i a :=
  (f.map.app a).f i

structure View (F : D ⥤ ModuleCat.{v} S) (X : Net J R D) (Z : Big.{u,v} J R) where
  el : ∀ i a, F.obj (obj X i a) ≃+ T Z i a
  edge_el : ∀ i {a b} (e : a ⟶ b) x, el i b (F.map (edge X i e) x) = arr Z i e (el i a x)
  diff_el : ∀ i j a x, el j a (F.map (diff X i j a) x) = δ Z i j (el i a x)
  times_el : ∀ i a r x, el i a (F.map (times X i a r) x) = r • el i a x

def directView (U : Chain J R) : View (𝟭 (ModuleCat ℤ)) (record (𝟭 _) U) U where
  el i a := AddEquiv.refl (T U i a)
  edge_el _ _ _ _ _ := rfl
  diff_el _ _ _ _ := rfl
  times_el _ _ _ _ := rfl

section Glass
variable (F X)

def action (i : ℤ) (a : J) : R →+* End (obj X i a) :=
  let G := (evaluation J (CochainComplex D ℤ)).obj a ⋙ eval _ _ i
  (pushEnd G _).comp X.act

def actionMod (i : ℤ) (a : J) : R →+* AddMonoid.End (F.obj (obj X i a)) :=
  let M := obj X i a
  let forget : End (F.obj M) →+* AddMonoid.End (F.obj M) :=
    { toFun := fun f => f.hom.toAddMonoidHom
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  forget.comp ((pushEnd F _).comp (action X i a))

def seen (i : ℤ) (a : J) : ModuleCat R :=
  let M := F.obj (obj X i a)
  @ModuleCat.of R _ M _ (Module.compHom M (actionMod F X i a))

variable {X}

def seenMap (f : obj X i a ⟶ obj Y j b)
    (h : ∀ r, times X i a r ≫ f = f ≫ times Y j b r) :
    seen F X i a ⟶ seen F Y j b :=
  ModuleCat.ofHom (X:=seen F X i a) (Y:=seen F Y j b)
    { (F.map f).hom.toAddMonoidHom with
      map_smul' := fun r x => by
        have t := congrArg F.map (h r)
        rw [F.map_comp,F.map_comp] at t
        exact ConcreteCategory.congr_hom t x }


def observed (X : Net J R D) : Big.{u,v} J R where
  obj a :=
    { X := fun i => seen F X i a
      d := fun i j => seenMap F (diff X i j a) (fun r => ((X.act r).app a).comm i j)
      shape := by
        intro i j h; ext x
        exact ConcreteCategory.congr_hom (((extend F).obj (X.diag.obj a)).shape i j h) x
      d_comp_d' := by
        intro i j k _ _; ext x
        exact ConcreteCategory.congr_hom (((extend F).obj (X.diag.obj a)).d_comp_d i j k) x }
  map e :=
    { f := fun i => seenMap F (edge X i e) fun r => congr_hom ((X.act r).naturality e).symm i
      comm' := by
        intro i j _; ext x
        exact ConcreteCategory.congr_hom (((extend F).map (X.diag.map e)).comm i j) x }
  map_id a := by
    ext i x
    exact ConcreteCategory.congr_hom (congr_hom ((X.diag ⋙ extend F).map_id a) i) x
  map_comp e e' := by
    ext i x
    exact ConcreteCategory.congr_hom (congr_hom ((X.diag ⋙ extend F).map_comp e e') i) x

def glass (X : Net J R D) : View F X (observed F X) where
  el _ _ := AddEquiv.refl _
  edge_el _ _ _ _ _ := rfl
  diff_el _ _ _ _ := rfl
  times_el _ _ _ _ := rfl

def arrow (f : Arrow X Y) : observed F X ⟶ observed F Y where
  app a :=
    { f := fun i => seenMap F (f.atTerm i a) fun r =>
        congr_hom (NatTrans.congr_app (f.comm r) a) i
      comm' := by
        intro i j _; ext x
        exact ConcreteCategory.congr_hom (((extend F).map (f.map.app a)).comm i j) x }
  naturality _ _ e := by
    ext i x
    exact ConcreteCategory.congr_hom (congr_hom
      ((Functor.whiskerRight f.map (extend F)).naturality e) i) x

def observedCross (X : Net J R D) (a : J) :
    Cross ((extend F).obj (X.diag.obj a)) ((observed F X).obj a) where
  atTerm _ := AddEquiv.refl _
  comm _ _ _ := rfl

lemma arrow_QE [F.PreservesHomology] (f : Arrow X Y) (h : QE f.map) :
    QE (arrow F f) := by
  intro a
  have := h a
  refine ((observedCross F X a).quasi (observedCross F Y a)
    ((extend F).map (f.map.app a)) _ (by intros; rfl)).mp ?_
  unfold extend
  infer_instance

end Glass

end Wire
end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
