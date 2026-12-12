import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import OAI.CategoryTheory.DG.DerivedTensor

/-!
Representing objects for disks and their boundaries specify cell attachments and tests for the
resulting cofibrations.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MorphismProperty

structure CellGenerators (C : Type 1) [Category.{0} C] where
  point : C
  boundaries : C ⥤ Type
  disks : C ⥤ Type
  boundary : disks ⟶ boundaries

namespace CellGenerators

set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] (K : CellGenerators C)
variable {X Y : C} {I : Type}

lemma boundary_map (f : X ⟶ Y) (x : K.disks.obj X) :
    K.boundary.app _ (K.disks.map f x) = K.boundaries.map f (K.boundary.app _ x) :=
  ConcreteCategory.congr_hom (K.boundary.naturality _) x

/-- Universal attachment for boundary data b. -/
structure Attachment {X : C} {I : Type} (b : I → K.boundaries.obj X) where
  obj : C
  ι : X ⟶ obj
  gen : I → K.disks.obj obj
  boundary i : K.boundary.app _ (gen i) = K.boundaries.map ι (b i)
  lift {Y : C} (f : X ⟶ Y) (x : I → K.disks.obj Y)
    (h : ∀ i, K.boundary.app _ (x i) = K.boundaries.map f (b i)) :
    ∃ g, ι ≫ g = f ∧ ∀ i, K.disks.map g (gen i) = x i

  ext {Y : C} {g h : obj ⟶ Y} : ι ≫ g = ι ≫ h →
    (∀ i, K.disks.map g (gen i) = K.disks.map h (gen i)) → g = h

def liftingClass : MorphismProperty C :=
  fun X Y f =>
    (∀ y : K.point ⟶ Y, ∃ x, x ≫ f = y) ∧
    ∀ (b : K.boundaries.obj X) (y : K.disks.obj Y), K.boundary.app _ y = K.boundaries.map f b →
      ∃ x, K.boundary.app _ x = b ∧ K.disks.map f x = y

instance : K.liftingClass.IsStableUnderRetracts where
  of_retract {X Y Z W f g} r hg := by
    constructor
    · intro y
      obtain ⟨x, hx⟩ := hg.1 (y ≫ r.i.right)
      refine ⟨x ≫ r.r.left, ?_⟩
      rw [Category.assoc, r.r_w, ← Category.assoc, hx, Category.assoc,
        r.retract_right, Category.comp_id]
    · intro b y hy
      obtain ⟨x, hx, eq⟩ := hg.2 (K.boundaries.map r.i.left b) (K.disks.map r.i.right y)
        (by erw [boundary_map, hy, ← Functor.map_comp_apply, ← r.i_w,
          Functor.map_comp_apply]; rfl)
      refine ⟨K.disks.map r.r.left x, ?_, ?_⟩
      · erw [boundary_map, hx, ← Functor.map_comp_apply, r.retract_left, Functor.map_id_apply]
      · erw [← Functor.map_comp_apply, r.r_w, Functor.map_comp_apply, eq,
          ← Functor.map_comp_apply, r.retract_right, Functor.map_id_apply]

lemma point_llp [HasInitial C] : K.liftingClass.llp (initial.to K.point) := by
  intro _ _ p hp
  constructor
  intro _ y _
  obtain ⟨x, hx⟩ := hp.1 y
  exact ⟨⟨⟨x, initial.hom_ext .., hx⟩⟩⟩

variable {K}

lemma Attachment.llp {b : I → K.boundaries.obj X} (A : K.Attachment b) :
    K.liftingClass.llp A.ι := by
  intro _ _ p hp
  constructor
  intro f g s
  choose x hx ex using fun i => hp.2 (K.boundaries.map f (b i)) (K.disks.map g (A.gen i)) (by
    rw [boundary_map, A.boundary, ← Functor.map_comp_apply, ← s.w, Functor.map_comp_apply])
  obtain ⟨k, hk, wk⟩ := A.lift f x hx
  refine ⟨⟨⟨k, hk, A.ext ?_ ?_⟩⟩⟩
  · rw [← Category.assoc, hk, s.w]
  · intro i
    rw [Functor.map_comp_apply, wk, ex]

namespace Attachment

variable {b : I → K.boundaries.obj X} (A : K.Attachment b)
  (f : X ⟶ Y) (x : I → K.disks.obj Y)
  (h : ∀ i, K.boundary.app _ (x i) = K.boundaries.map f (b i))

def desc : A.obj ⟶ Y := (A.lift f x h).choose

lemma ι_desc : A.ι ≫ A.desc f x h = f := (A.lift f x h).choose_spec.1

lemma desc_gen (i) : K.disks.map (A.desc f x h) (A.gen i) = x i :=
  (A.lift f x h).choose_spec.2 i

lemma push {b' : I → K.boundaries.obj Y} (A' : K.Attachment b') (k : A.obj ⟶ A'.obj)
    (hb : ∀ i, b' i = K.boundaries.map f (b i))
    (hι : f ≫ A'.ι = A.ι ≫ k)
    (hx : ∀ i, K.disks.map k (A.gen i) = A'.gen i) :
    IsPushout f A.ι A'.ι k := by
  apply IsPushout.mk' hι
  · intro T m n he hm
    refine A'.ext he fun i => ?_
    rw [← hx, ← Functor.map_comp_apply, hm, Functor.map_comp_apply]
  · intro T m n w
    obtain ⟨l, hl, wl⟩ := A'.lift m (fun i => K.disks.map n (A.gen i)) (fun i => by
      rw [boundary_map, A.boundary, hb, ← Functor.map_comp_apply, ← w, Functor.map_comp_apply])
    refine ⟨l, hl, A.ext ?_ (fun i => ?_)⟩
    · rw [← Category.assoc, ← hι, Category.assoc, hl, w]
    · rw [Functor.map_comp_apply, hx, wl]

end Attachment

variable (K)

structure SmallObjectArgument where
  attach {X : C} {I : Type} (b : I → K.boundaries.obj X) : K.Attachment b
  small {F : ℕ ⥤ C} {c : Cocone F} (h : IsColimit c)
    (b : K.boundaries.obj c.pt) : ∃ n x, K.boundaries.map (c.ι.app n) x = b

section Start

variable [HasColimits C]

def points (Y : C) := ∐ fun _ : K.point ⟶ Y => K.point

def pointInclusion {Y} (y : K.point ⟶ Y) : K.point ⟶ K.points Y :=
  Sigma.ι (fun _ => K.point) y

def pointsMap (f : X ⟶ Y) : K.points X ⟶ K.points Y :=
  Sigma.desc (fun x => K.pointInclusion (x ≫ f))

@[reassoc] lemma pointInclusion_map (f : X ⟶ Y) (x : K.point ⟶ X) :
    K.pointInclusion x ≫ K.pointsMap f = K.pointInclusion (x ≫ f) := Sigma.ι_comp_desc ..

lemma points_ext {f g : K.points X ⟶ Y}
    (h : ∀ x, K.pointInclusion x ≫ f = K.pointInclusion x ≫ g) : f = g :=
  Sigma.hom_ext _ _ h

def evaluate (Y : C) : K.points Y ⟶ Y := Sigma.desc id

@[reassoc] lemma pointInclusion_evaluate (x : K.point ⟶ X) :
    K.pointInclusion x ≫ K.evaluate X = x :=
  Sigma.ι_comp_desc ..

def first : Arrow C ⥤ C where
  obj f := f.left ⨿ K.points f.right
  map g := coprod.map g.left (K.pointsMap g.right)
  map_id f := by
    have e : K.pointsMap (𝟙 f.right) = 𝟙 _ := K.points_ext (fun _ => by simp [pointInclusion_map])
    simp [e]
  map_comp {a b c} f g := by
    have e : K.pointsMap (f.right ≫ g.right) =
        K.pointsMap f.right ≫ K.pointsMap g.right :=
      K.points_ext (fun _ => by simp [pointInclusion_map, pointInclusion_map_assoc])
    simp [e]

def firstIn : Arrow.leftFunc ⟶ K.first where
  app _ := coprod.inl
  naturality _ _ _ := (coprod.inl_map ..).symm

def firstOut : K.first ⟶ Arrow.rightFunc where
  app f := coprod.desc f.hom (K.evaluate _)
  naturality _ _ f := by
    have e : K.pointsMap f.right ≫ K.evaluate _ = K.evaluate _ ≫ f.right :=
      K.points_ext (fun _ => by rw [pointInclusion_map_assoc, pointInclusion_evaluate, pointInclusion_evaluate_assoc])
    apply coprod.hom_ext <;> simp [first, e]

lemma inl_llp (X : C) (I : Type) :
    K.liftingClass.llp (coprod.inl : X ⟶ X ⨿ (∐ fun _ : I => K.point)) := by
  intro _ _ p hp
  constructor
  intro f g s
  let y := fun i => Sigma.ι _ i ≫ (coprod.inr ≫ g)
  choose x hx using fun i => hp.1 (y i)
  refine ⟨⟨⟨coprod.desc f (Sigma.desc x), coprod.inl_desc .., coprod.hom_ext ?_ ?_⟩⟩⟩
  · rw [coprod.inl_desc_assoc, s.w]
  · rw [coprod.inr_desc_assoc]
    exact Sigma.hom_ext _ _ (fun i => by rw [Sigma.ι_comp_desc_assoc]; exact hx i)

end Start

structure LiftingProblem (p : X ⟶ Y) where
  boundary : K.boundaries.obj X
  disk : K.disks.obj Y
  w : K.boundary.app _ disk = K.boundaries.map p boundary

variable {K}

lemma LiftingProblem.ext {p : X ⟶ Y} {i j : K.LiftingProblem p} (b : i.boundary = j.boundary)
    (t : i.disk = j.disk) :
    i = j := by
  cases i; cases j; congr

structure PartialFactorization (C : Type 1) [Category.{0} C] where
  src : Arrow C ⥤ C
  p : src ⟶ Arrow.rightFunc

variable {f g h : Arrow C}

namespace PartialFactorization

variable (S : PartialFactorization C)

def map (φ : f ⟶ g) (i : K.LiftingProblem (S.p.app f)) : K.LiftingProblem (S.p.app g) where
  boundary := K.boundaries.map (S.src.map φ) i.boundary
  disk := K.disks.map φ.right i.disk
  w := by
    erw [boundary_map, i.w]
    erw [← Functor.map_comp_apply, ← Functor.map_comp_apply, S.p.naturality φ]; rfl

lemma map_id (i : K.LiftingProblem (S.p.app f)) : S.map (𝟙 f) i = i := by
  apply LiftingProblem.ext <;> simp [map]

lemma map_comp (φ : f ⟶ g) (ψ : g ⟶ h) (i : K.LiftingProblem (S.p.app f)) :
    S.map (φ ≫ ψ) i = S.map ψ (S.map φ i) := by
  apply LiftingProblem.ext <;> simp [map]

end PartialFactorization

namespace SmallObjectArgument

variable (P : K.SmallObjectArgument) (S : PartialFactorization C)

def fill (f : Arrow C) :
    K.Attachment (fun i : K.LiftingProblem (S.p.app f) => i.boundary) := P.attach _

def map (φ : f ⟶ g) : (P.fill S f).obj ⟶ (P.fill S g).obj :=
  (P.fill S f).desc (S.src.map φ ≫ (P.fill S g).ι)
    (fun i => (P.fill S g).gen (S.map φ i))
    (fun i => by rw [Attachment.boundary, Functor.map_comp_apply]; rfl)

@[reassoc] lemma ι_map (φ : f ⟶ g) :
    (P.fill S f).ι ≫ P.map S φ = S.src.map φ ≫ (P.fill S g).ι :=
  Attachment.ι_desc ..

lemma map_gen (φ : f ⟶ g) (i : K.LiftingProblem (S.p.app f)) :
    K.disks.map (P.map S φ) ((P.fill S f).gen i) = (P.fill S g).gen (S.map φ i) :=
  Attachment.desc_gen ..

def nextSource : Arrow C ⥤ C where
  obj f := (P.fill S f).obj
  map φ := P.map S φ
  map_id f := by
    refine (P.fill S f).ext (by simp [ι_map]) (fun i => ?_)
    rw [map_gen, PartialFactorization.map_id, Functor.map_id_apply]
  map_comp {f _ _} φ ψ := by
    refine (P.fill S f).ext (by simp [ι_map, ι_map_assoc]) (fun i => ?_)
    rw [map_gen, PartialFactorization.map_comp, Functor.map_comp_apply, map_gen, map_gen]

def out (f : Arrow C) : (P.fill S f).obj ⟶ f.right :=
  (P.fill S f).desc (S.p.app f) LiftingProblem.disk LiftingProblem.w

@[reassoc] lemma ι_out (f) : (P.fill S f).ι ≫ P.out S f = S.p.app f :=
  Attachment.ι_desc ..

lemma out_gen (i : K.LiftingProblem (S.p.app f)) :
    K.disks.map (P.out S f) ((P.fill S f).gen i) = i.disk :=
  Attachment.desc_gen ..

def next : PartialFactorization C where
  src := P.nextSource S
  p := {
    app := P.out S
    naturality f g φ := by
      change P.map S φ ≫ P.out S g = P.out S f ≫ Arrow.rightFunc.map φ
      apply (P.fill S f).ext
      · erw [ι_map_assoc, ι_out, ι_out_assoc, NatTrans.naturality]
      · intro i
        erw [Functor.map_comp_apply, map_gen, out_gen, Functor.map_comp_apply, out_gen]
        rfl
  }

def transition : S.src ⟶ (P.next S).src where
  app f := (P.fill S f).ι
  naturality _ _ φ := (P.ι_map S φ).symm

lemma transition_next : P.transition S ≫ (P.next S).p = S.p :=
  NatTrans.ext (funext fun f => P.ι_out S f)

variable [HasColimits C]

def stage : ℕ → PartialFactorization C :=
  Nat.rec ⟨K.first, K.firstOut⟩ fun _ s => P.next s

def tower : ℕ ⥤ Arrow C ⥤ C :=
  Functor.ofSequence (X := fun n => (P.stage n).src) (fun n => P.transition (P.stage n))

lemma tower_map (n) : P.tower.map (homOfLE (Nat.le_add_right n 1)) =
    P.transition (P.stage n) := Functor.ofSequence_map_homOfLE_succ _ _

def cocone : Cocone P.tower := ⟨Arrow.rightFunc,
  NatTrans.ofSequence (fun n => (P.stage n).p) (fun n => by
    erw [tower_map, Functor.const_obj_map, Category.comp_id]
    exact P.transition_next (P.stage n))⟩

def middle : Arrow C ⥤ C := colimit P.tower

def inclusion (f : Arrow C) (n) : (P.stage n).src.obj f ⟶ P.middle.obj f :=
  (colimit.ι P.tower n).app f

lemma inclusion_w (f : Arrow C) (n) :
    (P.fill (P.stage n) f).ι ≫ P.inclusion f (n+1) = P.inclusion f n := by
  have e := colimit.w P.tower (homOfLE (Nat.le_add_right n 1))
  rw [tower_map] at e
  exact NatTrans.congr_app e f

def right : P.middle ⟶ Arrow.rightFunc := colimit.desc _ P.cocone

def left : Arrow.leftFunc ⟶ P.middle := K.firstIn ≫ colimit.ι P.tower 0

lemma inclusion_right (f : Arrow C) (n) :
    P.inclusion f n ≫ P.right.app f = (P.stage n).p.app f :=
  NatTrans.congr_app (colimit.ι_desc P.cocone n) f

lemma fac : P.left ≫ P.right = Arrow.leftToRight := by
  refine NatTrans.ext (funext fun f => ?_)
  change (K.firstIn.app f ≫ P.inclusion f 0) ≫ _ = _
  erw [Category.assoc, inclusion_right]
  exact coprod.inl_desc ..

def pointwise (f : Arrow C) :=
  ((evaluation _ _).obj f).mapCocone (colimit.cocone P.tower)

def colim (f : Arrow C) : IsColimit (P.pointwise f) :=
  isColimitOfPreserves _ (colimit.isColimit _)

lemma liftingClass_right (f : Arrow C) : K.liftingClass (P.right.app f) := by
  constructor
  · intro y
    refine ⟨(K.pointInclusion y ≫ coprod.inr) ≫ P.inclusion f 0, ?_⟩
    erw [Category.assoc, inclusion_right]
    change (K.pointInclusion y ≫ coprod.inr) ≫ coprod.desc f.hom (K.evaluate _) = y
    erw [Category.assoc, coprod.inr_desc, pointInclusion_evaluate]
  · intro b y hy
    obtain ⟨n, c, e⟩ := P.small (P.colim f) b
    change K.boundaries.map (P.inclusion f n) c = b at e
    let i : K.LiftingProblem ((P.stage n).p.app f) :=
      ⟨c, y, by erw [hy, ← inclusion_right, Functor.map_comp_apply, e]⟩
    let A := P.fill (P.stage n) f
    refine ⟨K.disks.map (P.inclusion f (n+1)) (A.gen i), ?_, ?_⟩
    · erw [boundary_map, A.boundary, ← Functor.map_comp_apply, P.inclusion_w]
      exact e
    · erw [← Functor.map_comp_apply, inclusion_right]
      exact P.out_gen (P.stage n) i

end SmallObjectArgument

universe u v

/-- Closure under sequential composition. -/
def ClosedUnderSeqComp {E : Type u} [Category.{v} E] (W : MorphismProperty E) : Prop :=
  ∀ {F : ℕ ⥤ E} {c : Cocone F}, IsColimit c →
    (∀ n, W (F.map (homOfLE (Nat.le_add_right n 1)))) → W (c.ι.app 0)

lemma closedUnderSeqComp {E : Type u} [Category.{v} E] (W : MorphismProperty E)
    [W.IsStableUnderTransfiniteCompositionOfShape ℕ] : ClosedUnderSeqComp W := by
  intro F c h hp
  exact transfiniteCompositionsOfShape_le W ℕ _ ⟨{
    F := F
    isoBot := Iso.refl _
    incl := c.ι
    isColimit := h
    fac := Category.id_comp _
    map_mem := fun n _ => hp n
  }⟩

variable [HasColimits C] (P : K.SmallObjectArgument)

structure ClosedUnderCells (W : MorphismProperty C) : Prop where
  cells {X : C} {I : Type} (b : I → K.boundaries.obj X) : W (P.attach b).ι
  points (X : C) (I : Type) : W (coprod.inl : X ⟶ X ⨿ (∐ fun _ : I => K.point))
  comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : W f → W g → W (f ≫ g)
  seq : ClosedUnderSeqComp W

def ClosedUnderRetract (W : MorphismProperty C) : Prop :=
  ∀ {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) (s : Y ⟶ Z) (r : Z ⟶ Y),
    f ≫ s = g → s ≫ r = 𝟙 _ → W g → W f

omit [HasColimits C] in
lemma closedUnderRetract_of_retract (W : MorphismProperty C) [W.IsStableUnderRetracts] :
    ClosedUnderRetract W := by
  intro X Y Z f g s r hf hs hg
  refine of_retract ?_ hg
  have h : g ≫ r = f := by rw [← hf, Category.assoc, hs, Category.comp_id]
  exact {
    i := Arrow.homMk (𝟙 _) s (by simp [hf])
    r := Arrow.homMk (𝟙 _) r (by simp [h])
    retract := by ext <;> simp [hs]
  }

namespace SmallObjectArgument

lemma ClosedUnderCells_left (W : MorphismProperty C) (S : ClosedUnderCells P W)
    (f : Arrow C) : W (P.left.app f) := by
  refine S.comp (K.firstIn.app f) (P.inclusion f 0) (S.points _ _) ?_
  refine S.seq (P.colim f) ?_
  intro n
  change W ((P.tower.map _).app f)
  erw [tower_map]
  exact S.cells _

lemma llp_left (f : Arrow C) : K.liftingClass.llp (P.left.app f) :=
  P.ClosedUnderCells_left _ {
    cells := fun b => (P.attach b).llp
    points := K.inl_llp
    comp := fun _ _ => comp_mem _ _ _
    seq := closedUnderSeqComp _
  } f

include P in
lemma factor : HasFunctorialFactorization K.liftingClass.llp K.liftingClass :=
  ⟨⟨{ Z := P.middle, i := P.left, p := P.right, fac := P.fac
      hi := P.llp_left, hp := P.liftingClass_right }⟩⟩

/-- Induction on a cofibration. -/
lemma induction (W : MorphismProperty C) (S : ClosedUnderCells P W) (split : ClosedUnderRetract W) :
    K.liftingClass.llp ≤ W := by
  intro X Y f hf
  let g : X ⟶ _ := P.left.app (Arrow.mk f)
  let r := P.right.app (Arrow.mk f)
  have e : g ≫ r = f := NatTrans.congr_app P.fac (Arrow.mk f)
  have sq : CommSq g f r (𝟙 _) := ⟨e.trans (Category.comp_id _).symm⟩
  have : HasLiftingProperty f r := hf r (P.liftingClass_right _)
  exact split f g sq.lift r sq.fac_left sq.fac_right (P.ClosedUnderCells_left W S _)

end SmallObjectArgument
end CellGenerators

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.CellGenerators

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MorphismProperty

set_option backward.isDefEq.respectTransparency false

universe v v' u u'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

variable (W : MorphismProperty D)

section

variable (X : ℕ ⥤ C)

abbrev chainUnder : ℕ ⥤ Under (X.obj 0) where
  obj n := Under.mk (X.map (homOfLE (Nat.zero_le n)))
  map f := Under.homMk (X.map f) (X.map_comp _ _).symm
  map_id n := Under.UnderMorphism.ext (X.map_id n)
  map_comp f g := Under.UnderMorphism.ext (X.map_comp f g)

abbrev underCocone (c : Cocone X) : Cocone (chainUnder X) where
  pt := Under.mk (c.ι.app 0)
  ι := {
    app n := Under.homMk (c.ι.app n) (c.w _)
    naturality _ _ f := Under.UnderMorphism.ext (c.ι.naturality f)
  }

lemma test_underCocone [W.IsStableUnderColimitsOfShape ℕ]
    {F G : Under (X.obj 0) ⥤ D}
    [PreservesColimitsOfShape ℕ F] [PreservesColimitsOfShape ℕ G]
    (t : F ⟶ G)
    (h : ∀ n, W (t.app (Under.mk (X.map (homOfLE (Nat.zero_le n))))))
    {c : Cocone X} (hc : IsColimit c) :
    W (t.app (Under.mk (c.ι.app 0))) := by
  let hd : IsColimit (underCocone X c) := isColimitOfReflects (Under.forget _) hc
  exact IsStableUnderColimitsOfShape.condition _ _ _ _
    (isColimitOfPreserves F hd) (isColimitOfPreserves G hd)
    (Functor.whiskerLeft _ t) h _ (fun _ => t.naturality _)

end

variable {X Y Z : C}

lemma test_closedUnderRetract [W.IsStableUnderRetracts]
    {F G : Under X ⥤ D} (t : F ⟶ G)
    (f : X ⟶ Y) (g : X ⟶ Z) (s : Y ⟶ Z) (r : Z ⟶ Y)
    (e : f ≫ s = g) (h : s ≫ r = 𝟙 Y)
    (wg : W (t.app (Under.mk g))) :
    W (t.app (Under.mk f)) := by
  let i : Under.mk f ⟶ Under.mk g := Under.homMk s e
  let j : Under.mk g ⟶ Under.mk f :=
    Under.homMk r (show g ≫ r = f by rw [← e, Category.assoc, h, Category.comp_id])
  have ij : i ≫ j = 𝟙 _ := Under.UnderMorphism.ext h
  refine of_retract ?_ wg
  refine {
    i := CategoryTheory.Arrow.homMk _ _ (t.naturality i)
    r := CategoryTheory.Arrow.homMk _ _ (t.naturality j)
    retract := ?_
  }
  refine CategoryTheory.Arrow.hom_ext _ _ ?_ ?_
  · change F.map i ≫ F.map j = 𝟙 _
    rw [← F.map_comp, ij, F.map_id]
  · change G.map i ≫ G.map j = 𝟙 _
    rw [← G.map_comp, ij, G.map_id]

variable [HasPushouts C]

/-- The canonical map into the pushout along u. -/
def pushoutInclusion (u : X ⟶ Y) :
    Under.forget X ⟶ Under.pushout u ⋙ Under.forget Y where
  app f := pushout.inl f.hom u
  naturality := by intros; exact (pushout.inl_desc ..).symm

end

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MorphismProperty

set_option backward.isDefEq.respectTransparency false

universe v u
variable {C : Type u} [Category.{v} C] [HasCofFactorization C] [Relative C]
  [LeftProper C] [HasPushouts C]

lemma trivial_cobase (h : trivialFib C ≤ equivs C) :
    (cof C ⊓ equivs C).IsStableUnderCobaseChange where
  of_isPushout := by
    intro A B D E f g f' g' sq hf
    refine ⟨of_isPushout sq hf.1, ?_⟩
    let F := factorizationData (cof C) (trivialFib C) g
    let l := IsPushout.of_hasPushout F.i f
    have e := LeftProper.cobase l F.hi hf.2
    have c := of_isPushout l hf.1
    let r := IsPushout.of_hasPushout F.p (pushout.inl F.i f)
    have p : WeakEq F.p := h _ F.hp
    have e' := LeftProper.cobase r.flip c p
    have last : WeakEq (pushout.inl F.p (pushout.inl F.i f)) := by
      rw [← p.right, r.w]
      exact e.comp e'
    have both := l.paste_horiz r
    rw [F.fac] at both
    rw [← sq.inl_isoPushout_inv, ← both.inl_isoPushout_hom]
    exact (last.comp (WeakEq.iso _)).comp (WeakEq.iso _)

lemma cofCategory (h : trivialFib C ≤ equivs C)
    (s : ∀ {X Y : C} (f : X ⟶ Y), IsIso (ho f) → WeakEq f)
    [(equivs C).IsStableUnderColimitsOfShape ℕ]
    [IsStableUnderCoproducts.{0} (equivs C)] :
    CofCategory C where
  trivial := h
  sat := s
  push := trivial_cobase h
  coprod := ⟨fun _ => ⟨fun _ _ _ _ hc hd f hf g w =>
    ⟨IsStableUnderColimitsOfShape.condition _ _ _ _ hc hd f (fun i => (hf i).1) g w,
      IsStableUnderColimitsOfShape.condition _ _ _ _ hc hd f (fun i => (hf i).2) g w⟩⟩⟩

end

end OAI.CategoryTheory.DG.CellGenerators
