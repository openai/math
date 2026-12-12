import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import OAI.CategoryTheory.DG.DGCat.FilteredColimit
import OAI.CategoryTheory.DGCat.TabuadaModel

/-!
A vector in a hom complex together with its two endpoints varies functorially with the DG category.
-/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

set_option backward.isDefEq.respectTransparency false

variable {A B : DG.DGCat}

structure HomVector (A : DG.DGCat) where
  src : A.Obj
  tgt : A.Obj
  val : A.homComplex src tgt

def HomVector.map (f : A ⟶ B) (x : HomVector A) : HomVector B :=
  ⟨_, _, f.map _ _ x.val⟩

def homVectors : DG.DGCat ⥤ Type where
  obj := HomVector
  map f := ↾(HomVector.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma HomVector.iff_map (f : A ⟶ B) {a b x y}
    (hx : f.obj a = x) (hy : f.obj b = y) (m n) :
    homVectors.map f ⟨a, b, m⟩ = ⟨x, y, n⟩ ↔ on f hx hy m = n := by
  cases hx; cases hy
  change HomVector.mk _ _ _ = _ ↔ _
  simp only [HomVector.mk.injEq, true_and, heq_eq_eq]
  rfl

instance : homVectors.ReflectsIsomorphisms where
  reflects f h := by
    obtain ⟨i, s⟩ := (isIso_iff_bijective (homVectors.map f)).mp h
    have inj : Function.Injective f.obj := by
      intro a b e
      have : (⟨a, a, 0⟩ : homVectors.obj _) = ⟨b, b, 0⟩ := i
        (((HomVector.iff_map f e e _ _).mpr (map_zero _)).trans
          ((HomVector.iff_map f rfl rfl _ _).mpr (map_zero _)).symm)
      exact congrArg HomVector.src this
    refine iso_of f ⟨inj, ?_⟩ ?_
    · intro x
      obtain ⟨z, e⟩ := s ⟨x, x, 0⟩
      exact ⟨z.src, congrArg HomVector.src e⟩
    · rintro a b _ _ rfl rfl
      rw [Chains.iso_iff]
      constructor
      · intro u v e
        have t : HomVector.mk a b u = HomVector.mk a b v :=
          i ((HomVector.iff_map f rfl rfl ..).mpr e)
        exact eq_of_heq (HomVector.mk.inj t).2.2
      · intro n
        obtain ⟨⟨x, y, m⟩, e⟩ := s ⟨_, _, n⟩
        have ax : x = a := inj (congrArg HomVector.src e)
        have by' : y = b := inj (congrArg HomVector.tgt e)
        subst x y
        exact ⟨m, (HomVector.iff_map f rfl rfl ..).mp e⟩

instance : PreservesFiniteLimits homVectors := by
  refine ⟨fun J _ _ => ⟨fun {F} => ⟨fun {c} h =>
    (Types.isLimit_iff _).mpr ?_⟩⟩⟩
  intro s hs
  change ∀ j, HomVector (F.obj j) at s
  let x : Section F := ⟨fun j => (s j).src, fun f => congrArg HomVector.src (hs f)⟩
  let y : Section F := ⟨fun j => (s j).tgt, fun f => congrArg HomVector.tgt (hs f)⟩
  obtain ⟨a, hx⟩ := lift_section h x
  obtain ⟨b, hy⟩ := lift_section h y
  let L := isLimitOfPreserves elements (fiberLimit h x y hx hy)
  obtain ⟨v, hv, u⟩ := (Types.isLimit_iff _).mp ⟨L⟩ (fun j => (s j).val)
    (fun f => (HomVector.iff_map _ (x.map f) (y.map f) ..).mp (hs f))
  refine ⟨⟨a, b, v⟩, fun j => (HomVector.iff_map _ (hx j) (hy j) ..).mpr (hv j), ?_⟩
  rintro ⟨a', b', w⟩ hw
  have ea : a' = a := obj_ext h fun j => (congrArg HomVector.src (hw j)).trans (hx j).symm
  have eb : b' = b := obj_ext h fun j => (congrArg HomVector.tgt (hw j)).trans (hy j).symm
  subst a' b'
  exact congrArg (HomVector.mk a b) (u w fun j =>
    (HomVector.iff_map _ (hx j) (hy j) ..).mp (hw j))

lemma HomVector.matching (f : A ⟶ B) {a b x y}
    (hx : f.obj a = x) (hy : f.obj b = y) (m n) :
    homVectors.map f ⟨a, b, m⟩ = homVectors.map f ⟨a, b, n⟩ ↔
      on f hx hy m = on f hx hy n := by
  cases hx; cases hy
  exact HomVector.iff_map f rfl rfl ..

variable {J : Type} [SmallCategory J] [IsFiltered J]
  {F : J ⥤ DG.DGCat} {c : Cocone F}

lemma section_equal (hc : IsColimit c) (x y : Section F)
    {a b : c.pt.Obj}
    (hx : ∀ j, (c.ι.app j).obj (x.obj j) = a)
    (hy : ∀ j, (c.ι.app j).obj (y.obj j) = b)
    (i : J) (m n)
    (e : homVectors.map (c.ι.app i) ⟨x.obj i, y.obj i, m⟩ =
      homVectors.map (c.ι.app i) ⟨x.obj i, y.obj i, n⟩) :
    ∃ (j : J) (p : i ⟶ j), homVectors.map (F.map p) ⟨_, _, m⟩ =
      homVectors.map (F.map p) ⟨_, _, n⟩ := by
  let L := isColimitOfPreserves elements (fiberColimit hc x y hx hy)
  obtain ⟨j, p, w⟩ := (Types.FilteredColimit.isColimit_eq_iff' L
    (i := i) m n).mp ((HomVector.matching _ (hx i) (hy i) ..).mp e)
  exact ⟨j, p, (HomVector.matching _ (x.map p) (y.map p) ..).mpr w⟩

lemma aligned (hc : IsColimit c) (i : J) (x y : HomVector (F.obj i))
    (ha : x.src = y.src) (hb : x.tgt = y.tgt)
    (e : homVectors.map (c.ι.app i) x = homVectors.map (c.ι.app i) y) :
    ∃ (j : J) (p : i ⟶ j), homVectors.map (F.map p) x = homVectors.map (F.map p) y := by
  rcases x with ⟨a, b, m⟩
  rcases y with ⟨_, _, n⟩
  cases ha; cases hb
  let p := F.map (𝟙 i)
  have h : p = 𝟙 _ := F.map_id _
  have id (z : HomVector (F.obj i)) : homVectors.map p z = z := by rw [h]; rfl
  have e' : homVectors.map (c.ι.app i) (homVectors.map p ⟨a, b, m⟩) =
      homVectors.map (c.ι.app i) (homVectors.map p ⟨a, b, n⟩) := by
    rw [id, id]; exact e
  obtain ⟨j, q, w⟩ := section_equal
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget i) _).symm hc)
    (tailSection a) (tailSection b) (tail_eq c rfl) (tail_eq c rfl)
    (Under.mk (𝟙 i)) (p.map _ _ m) (p.map _ _ n) e'
  refine ⟨j.right, q.right, ?_⟩
  rw [← id ⟨a, b, m⟩, ← id ⟨a, b, n⟩]
  exact w

instance : PreservesColimitsOfShape J homVectors := by
  refine ⟨fun {F} => ⟨fun {c} hc => ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩⟩⟩
  · rintro ⟨a, b, m⟩
    obtain ⟨i, x, y, hx, hy⟩ := lift_pair hc a b
    obtain ⟨j, z, e⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves elements (tailColimit hc hx hy)) m
    exact ⟨j.right, ⟨_, _, z⟩,
      ((HomVector.iff_map _ (tail_eq c hx j) (tail_eq c hy j) ..).mpr e).symm⟩
  · intro i x y e
    let ends (z : HomVector (F.obj i)) : Bool → (F.obj i).Obj
      | false => z.src
      | true => z.tgt
    obtain ⟨j, p, h⟩ := Stage.equalize (isColimitOfPreserves objs hc) (j := i)
      (ends x) (ends y) (by
        rintro (_|_)
        · exact congrArg HomVector.src e
        · exact congrArg HomVector.tgt e)
    let d := homVectors.mapCocone c
    have ep := (ConcreteCategory.congr_hom (d.w p) x).trans
      (e.trans (ConcreteCategory.congr_hom (d.w p) y).symm)
    obtain ⟨k, q, w⟩ := aligned hc j (homVectors.map (F.map p) x)
      (homVectors.map (F.map p) y) (h false) (h true) ep
    refine ⟨k, p ≫ q, ?_⟩
    rw [Functor.map_comp]
    exact w

instance : PreservesFiniteLimits (colim : (J ⥤ DG.DGCat) ⥤ DG.DGCat) := by
  refine ⟨fun I _ _ => ?_⟩
  have : ReflectsLimitsOfShape I homVectors := reflectsLimitsOfShape_of_reflectsIsomorphisms
  have : PreservesLimitsOfShape I ((colim : (J ⥤ DG.DGCat) ⥤ DG.DGCat) ⋙ homVectors) :=
    preservesLimitsOfShape_of_natIso (preservesColimitNatIso _).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ homVectors

end

/-! ## Filtered continuity of dg tensor -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open MonoidalCategory

set_option backward.isDefEq.respectTransparency false

lemma onLeft {B C : DG.DGCat} (A : DG.DGCat) (a b : A.Obj)
    (f : B ⟶ C) {x y u v} (hx : f.obj x = u) (hy : f.obj y = v) :
    on ((tensorLeft A).map f) (a := (a, x)) (b := (b, y))
      (x := (a, u)) (y := (b, v))
      (Prod.ext rfl hx) (Prod.ext rfl hy) =
      (tensorLeft (A.homComplex a b)).map (on f hx hy) := by
  cases hx; cases hy; rfl

variable {J : Type} [SmallCategory J] [IsFiltered J]
  {F : J ⥤ DG.DGCat} {c : Cocone F}

def tensorColimit (A : DG.DGCat) (h : IsColimit c) :
    IsColimit ((tensorLeft A).mapCocone c) := by
  let ho := isColimitOfPreserves (tensorLeft A.Obj) (isColimitOfPreserves objs h)
  refine colimitOfFiber _ ho ?_
  rintro j ⟨a, x⟩ ⟨b, y⟩ _ _ rfl rfl
  have k := isColimitOfPreserves (tensorLeft (A.homComplex a b))
    (tailColimit h (x := x) (y := y) rfl rfl)
  refine IsColimit.equivOfNatIsoOfIso ?_ _ _ ?_ k
  · refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro r s p
    exact (onLeft A a b (F.map p.right)
      ((tailSection x).map p) ((tailSection y).map p)).symm
  · refine Cocone.ext (Iso.refl _) ?_
    intro u
    exact (onLeft A a b (c.ι.app u.right)
      (tail_eq c (x := x) rfl u) (tail_eq c (x := y) rfl u)).symm

instance (A : DG.DGCat) : PreservesColimitsOfShape J (tensorLeft A) :=
  ⟨fun {_} => ⟨fun {_} h => ⟨tensorColimit A h⟩⟩⟩

instance (A : DG.DGCat) : PreservesColimitsOfShape J (tensorRight A) :=
  preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight A)

end

end OAI.CategoryTheory.DG.DGCat
