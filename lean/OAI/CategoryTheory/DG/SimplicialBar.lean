import OAI.AlgebraicTopology.SimplicialSet.HomotopyColimit
import OAI.CategoryTheory.DG.AsphericCovers

/-!
The bar model assembles simplices of a diagram over strings of arrows and represents its homotopy
colimit.
-/

namespace OAI.CategoryTheory.DG.SimplicialHomotopy

noncomputable section

open _root_.CategoryTheory Functor Category Limits
open OAI.AlgebraicTopology.SimplicialSet
open OAI.AlgebraicTopology.SimplicialSet.HomotopyColimit (level hocolim)

set_option backward.isDefEq.respectTransparency false

local notation "Bop" => SimplexCategoryᵒᵖ

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

def barFunctor (I : Type) [SmallCategory I] : (I ⥤ SmallSSet) ⥤ SmallSSet where
  obj := hocolim
  map := HomotopyColimit.map
  map_id _ := rfl
  map_comp _ _ := rfl

theorem homotopical_bar (I : Type) [SmallCategory I] : Homotopical (barFunctor I) :=
  fun _ _ f hf => HomotopyColimit.weakEquiv_map f hf

section Individual

variable (X : I ⥤ SmallSSet)

private def stringRows : I ⥤ Bop ⥤ SmallSSet :=
  (X.flip ⋙ elementStringsFunctor I).flip

private def discreteRows : I ⥤ Bop ⥤ SmallSSet :=
  X ⋙ (whiskeringRight Bop (Type) SmallSSet).obj discreteSSet

private def augmentRows : stringRows X ⟶ discreteRows X where
  app i := {
    app := fun n => (elementAugmentation (HomotopyColimit.level X n)).app i
    naturality := fun _ m g =>
      congr_app (elementAugmentation_natural (Y := HomotopyColimit.level X m) (𝟭 I) (X.flip.map g)).symm i
  }
  naturality _ _ f := NatTrans.ext (funext fun n => (elementAugmentation (HomotopyColimit.level X n)).naturality f)

private def totalRows : stringRows X ⟶ (const I).obj (HomotopyColimit.simplicialReplacement X) where
  app i := {
    app := fun n => (elementTotal (HomotopyColimit.level X n)).app i
    naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- Bar diagram with variable endpoint. Its value at `i` is the diagonal of the nerves of the
categories of string-starts equipped with a map to `i`. -/
def barStrings : I ⥤ SmallSSet := stringRows X ⋙ diagonal

def barAugmentation : barStrings X ⟶ X := whiskerRight (augmentRows X) diagonal

def barTotal : barStrings X ⟶ (const I).obj (hocolim X) :=
  diagonal_coconeMap (totalRows X)

lemma barAugmentation_weakEq : WeakEq (barAugmentation X) :=
  fun i => diagonal_homotopical (f := (augmentRows X).app i) (fun n => elementAugmentation_weakEq
      (HomotopyColimit.level X n) i)

local instance : IsIso (ho (barAugmentation X)) := (barAugmentation_weakEq X).isIso

lemma isHocolim_barTotal : IsHocolim (ho (barTotal X)) := by
  refine diagonal_coconeMap_isHocolim (totalRows X) ?_
  rw [param_cocone_iff]
  intro n
  rw [Homotopical.mapCocone, Homotopical.post_ho, ← ho_comp]
  exact isHocolim_comma (Functor.Elements.π (HomotopyColimit.level X n))

def barCocone : DerivedHom X ((const I).obj (hocolim X)) :=
  inv (ho (barAugmentation X)) ≫ ho (barTotal X)

lemma isHocolim_bar : IsHocolim (barCocone X) :=
  (isHocolim_barTotal X).pre _

private def openRows (i : I) : (discreteRows X).obj i ⟶ (stringRows X).obj i where
  app n := elementSection (HomotopyColimit.level X n) i
  naturality _ _ _ := rfl

def barSection (i : I) : X.obj i ⟶ (barStrings X).obj i :=
  diagonal.map (openRows X i)

lemma barSection_augmentation (i : I) :
    barSection X i ≫ (barAugmentation X).app i = 𝟙 _ := by
  ext n x
  exact (HomotopyColimit.level X n).map_id_apply i x

variable {X} {Z : SmallSSet}

lemma barTotal_bound (p : X ⟶ (const I).obj Z) :
    barTotal X ≫ (const I).map (HomotopyColimit.ofCocone p) =
      barAugmentation X ≫ p := by
  ext i n s
  exact ConcreteCategory.congr_hom (congr_app (p.naturality (s.obj 0).hom).symm n)
    (s.obj 0).left.2

lemma bar_desc (p : X ⟶ (const I).obj Z) :
    barCocone X ≫ hoConst I (ho (HomotopyColimit.ofCocone p)) = ho p := by
  rw [barCocone, assoc, hoConst_ho, ← ho_comp, barTotal_bound, ho_comp, IsIso.inv_hom_id_assoc]

lemma isHocolim_bar_iff (p : X ⟶ (const I).obj Z) :
    IsHocolim (ho p) ↔ WeakEq (HomotopyColimit.ofCocone p) := by
  rw [← bar_desc p, IsHocolim, (isHocolim_bar X).post_iff]
  exact ⟨sat _, WeakEq.isIso⟩

def barStringsFunctor (I : Type) [SmallCategory I] : (I ⥤ SmallSSet) ⥤ (I ⥤ SmallSSet) :=
  flipFunctor I Bop (Type) ⋙
    (whiskeringRight Bop _ _).obj (elementStringsFunctor I) ⋙
    flipFunctor Bop I SmallSSet ⋙
    (whiskeringRight I _ _).obj diagonal

def barStringMap {X' : I ⥤ SmallSSet} (f : X ⟶ X') : barStrings X ⟶ barStrings X' :=
  (barStringsFunctor I).map f

lemma barAugmentation_natural {X' : I ⥤ SmallSSet} (f : X ⟶ X') :
    barAugmentation X ≫ f = barStringMap f ≫ barAugmentation X' := by
  ext i n s
  exact ConcreteCategory.congr_hom (congr_app (f.naturality (s.obj 0).hom) n)
    (s.obj 0).left.2

lemma barTotal_natural {X' : I ⥤ SmallSSet} (f : X ⟶ X') :
    barTotal X ≫ (const I).map (HomotopyColimit.map f) =
      barStringMap f ≫ barTotal X' := rfl

end Individual

/-! ## With parameters -/

namespace BarParam

variable (X : I ⥤ K ⥤ SmallSSet)

def strings : I ⥤ K ⥤ SmallSSet :=
  (X.flip ⋙ barStringsFunctor I).flip

def close : BarParam.strings X ⟶ X where
  app i := {
    app := fun k => (barAugmentation (X.flip.obj k)).app i
    naturality := fun _ _ g => congr_app (barAugmentation_natural (X.flip.map g)).symm i }
  naturality _ _ f := NatTrans.ext (funext fun k => (barAugmentation (X.flip.obj k)).naturality f)

lemma close_weakEq : WeakEq (BarParam.close X) :=
  fun i k => barAugmentation_weakEq (X.flip.obj k) i

local instance : IsIso (ho (BarParam.close X)) := (BarParam.close_weakEq X).isIso

end BarParam

end

end OAI.CategoryTheory.DG.SimplicialHomotopy

/-! ## Pullback of homotopy colimits -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

open HomotopicalAlgebra MonoidalCategory
open scoped OAI.AlgebraicTopology.SimplicialSet.KanTest.KanModel

namespace SimplicialHomotopy

open OAI.AlgebraicTopology.SimplicialSet
open OAI.AlgebraicTopology.SimplicialSet.HomotopyColimit (hocolim map ofCocone rowIso)
open Simplicial

variable {X X' : I ⥤ SmallSSet} {n : SimplexCategoryᵒᵖ}

/-- Coordinate equivalence at each degree. -/
def barCoords (X : I ⥤ SmallSSet) (n : SimplexCategoryᵒᵖ) :
    (hocolim X).obj n ≃ Σ s : (nerve I).obj n, (X.obj (s.obj 0)).obj n :=
  ((rowIso (T := X) (m := n)).app n).toEquiv

def barSimplex (s : (nerve I).obj n) (x : (X.obj (s.obj 0)).obj n) : (hocolim X).obj n :=
  (barCoords X n).symm ⟨s, x⟩

theorem barCoords_simplex (s : (nerve I).obj n) (x : (X.obj (s.obj 0)).obj n) :
    barCoords X n (barSimplex s x) = ⟨s, x⟩ :=
  Equiv.apply_symm_apply ..

theorem barSimplex_surjective (x : (hocolim X).obj n) :
    ∃ (s : (nerve I).obj n) (a : (X.obj (s.obj 0)).obj n), barSimplex s a = x :=
  ⟨_, _, (barCoords X n).symm_apply_apply x⟩

theorem barCoords_mapBar (g : X ⟶ X') (z : (hocolim X).obj n) :
    barCoords X' n ((map g).app n z) =
      ⟨(barCoords X n z).1, (g.app _).app n (barCoords X n z).2⟩ := rfl

theorem mapBar_simplex (g : X ⟶ X') (s : (nerve I).obj n) (x : (X.obj (s.obj 0)).obj n) :
    (map g).app n (barSimplex s x) = barSimplex s ((g.app _).app n x) := by
  apply (barCoords X' n).injective
  rw [barCoords_simplex, barCoords_mapBar, barCoords_simplex]

variable {B B' : SmallSSet}

theorem barCoords_bound (p : X ⟶ (const I).obj B) (z : (hocolim X).obj n) :
    (ofCocone p).app n z =
      (p.app _).app n (barCoords X n z).2 := rfl

theorem bound_simplex (p : X ⟶ (const I).obj B)
    (s : (nerve I).obj n) (x : (X.obj (s.obj 0)).obj n) :
    (ofCocone p).app n (barSimplex s x) = (p.app _).app n x := by
  rw [barCoords_bound, barCoords_simplex]

variable {p : X ⟶ (const I).obj B} {p' : X' ⟶ (const I).obj B'}
variable {g : X ⟶ X'} {f : B ⟶ B'}

theorem bar_pullback (h : ∀ i, IsPullback (g.app i) (p.app i) (p'.app i) f) :
    IsPullback (map g) (ofCocone p) (ofCocone p') f := by
  apply IsPullback.of_forall_isPullback_app
  intro n
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.ext_apply
    intro z
    obtain ⟨s, x, rfl⟩ := barSimplex_surjective z
    rw [comp_apply, comp_apply, mapBar_simplex, bound_simplex, bound_simplex]
    exact ConcreteCategory.congr_hom ((h _).app n).w x
  · rintro x y ⟨a, b⟩
    obtain ⟨s, x, rfl⟩ := barSimplex_surjective x
    obtain ⟨t, y, rfl⟩ := barSimplex_surjective y
    rw [mapBar_simplex, mapBar_simplex] at a
    rw [bound_simplex, bound_simplex] at b
    replace a := congrArg (barCoords X' n) a
    rw [barCoords_simplex, barCoords_simplex] at a
    obtain rfl : s = t := congrArg Sigma.fst a
    have a' := sigma_mk_injective a
    have : x = y := Types.ext_of_isPullback ((h _).app n) a' b
    rw [this]
  · intro x y w
    obtain ⟨s, x, rfl⟩ := barSimplex_surjective x
    rw [bound_simplex] at w
    obtain ⟨z, hz, hz'⟩ := Types.exists_of_isPullback ((h _).app n) _ _ w
    exact ⟨barSimplex s z, by rw [mapBar_simplex, hz], by rw [bound_simplex, hz']⟩

theorem cocone_pullback [Fibration f] (hp' : IsHocolim (ho p'))
    (h : ∀ i, IsPullback (g.app i) (p.app i) (p'.app i) f) :
    IsHocolim (ho p) := by
  rw [isHocolim_bar_iff]
  exact right_proper (bar_pullback h).flip ((isHocolim_bar_iff p').mp hp')

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
open Functor Opposite

set_option backward.isDefEq.respectTransparency false

variable {I J : Type} [SmallCategory I] [SmallCategory J] {n : ℕ}

def NerveFillsBoundaries (n : ℕ) (I : Type) [SmallCategory I] : Prop :=
  SimplicialHomotopy.FillsBoundaries n (nerve I)

namespace SimplicialHomotopy

open OAI.AlgebraicTopology.SimplicialSet.HomotopyColimit (level hocolim)

lemma FillsBoundaries.cocone_iff (n : ℕ) {X : I ⥤ SmallSSet} {A B : SmallSSet}
    {p : DerivedHom X ((const I).obj A)} {q : DerivedHom X ((const I).obj B)}
    (hp : IsHocolim p) (hq : IsHocolim q) :
    FillsBoundaries n A ↔ FillsBoundaries n B := by
  have := hp.isIso_desc hq
  exact iff_iso _ (asIso (hp.desc q))

open SSet Simplicial

private def stringsAt (k : ℕ) : (I ⥤ Type) ⥤ Type where
  obj X := (nerve X.Elements).obj (op ⦋k⦌)
  map f := (nerveMap f.mapElements).app (op ⦋k⦌)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma low_bar {X Y : I ⥤ SmallSSet} (f : X ⟶ Y)
    (hf : ∀ i, IsoThrough n (f.app i)) :
    IsoThrough n ((barFunctor I).map f) := by
  intro k hk
  let g := ((flipFunctor _ _ _).map f).app (op ⦋k⦌)
  have apps (i) : IsIso (g.app i) := hf i k hk
  have : IsIso g := NatIso.isIso_of_isIso_app _
  exact show IsIso ((stringsAt k).map g) from inferInstance

lemma FillsBoundaries.bar_weakEq (n : ℕ) {X Y : I ⥤ SmallSSet} (f : X ⟶ Y) (hf : WeakEq f) :
    FillsBoundaries n (hocolim X) ↔ FillsBoundaries n (hocolim Y) :=
  iff_weakEq n (homotopical_bar I hf)

/-- Suppose each value of a diagram has depth n. -/
lemma bar_fillsBoundaries (X : I ⥤ SmallSSet) (h : ∀ i, FillsBoundaries n (X.obj i)) :
    (NerveFillsBoundaries n I → FillsBoundaries n (hocolim X)) ∧
    (FillsBoundaries (n+1) (hocolim X) → NerveFillsBoundaries (n+1) I) := by
  -- X→K is pointwise Kan replacement. Its n-coskeleton L is pointwise contractible and has bar
  -- agreeing through degree n.
  let K := X ⋙ kan
  let L := K ⋙ cosk n
  let f : X ⟶ K := whiskerLeft X toKan
  have hf : WeakEq f := fun i => (toKan_trivial _).2
  let g : K ⟶ L := whiskerLeft K (coskAdj n).unit
  have low := low_bar g (fun i => low_cosk n _)
  let v := constantTerminal.from L
  have hv : WeakEq v := by
    intro i
    have d : FillsBoundaries n (kan.obj (X.obj i)) := (FillsBoundaries.iff_weakEq _ (hf i)).mp (h i)
    exact (FillsBoundaries.iff_fills.mp d).cosk_contractible
  have lab (m : ℕ) : FillsBoundaries m (hocolim L) ↔ NerveFillsBoundaries m I :=
    (FillsBoundaries.bar_weakEq _ v hv).trans
      (FillsBoundaries.cocone_iff _ (isHocolim_bar _) (isHocolim_nerve I))
  rw [FillsBoundaries.bar_weakEq _ f hf, FillsBoundaries.bar_weakEq _ f hf, ← lab, ← lab]
  exact ⟨low.fillsBoundaries, low.fillsBoundaries_succ⟩

end SimplicialHomotopy

open SimplicialHomotopy

lemma aspheric_iff_nerveFillsBoundaries : Aspheric I ↔ ∀ n, NerveFillsBoundaries n I :=
  FillsBoundaries.contractible_iff

lemma Aspheric.nerveFillsBoundaries (h : Aspheric I) (n : ℕ) : NerveFillsBoundaries n I :=
  aspheric_iff_nerveFillsBoundaries.mp h n

lemma NerveFillsBoundaries.zero (i : I) : NerveFillsBoundaries 0 I :=
  FillsBoundaries.zero (terminal.from _ ≫ FiniteParts.point i)

lemma nerveFillsBoundaries_iff_equiv (n : ℕ) (e : I ≌ J) :
    NerveFillsBoundaries n I ↔ NerveFillsBoundaries n J :=
  FillsBoundaries.iff_weakEq n (weakEq_nerveMap_equivalence e.functor)

theorem nerveFillsBoundaries_costructured (u : I ⥤ J)
    (h : ∀ j, NerveFillsBoundaries n (CostructuredArrow u j)) :
    (NerveFillsBoundaries n J → NerveFillsBoundaries n I) ∧
    (NerveFillsBoundaries (n+1) I → NerveFillsBoundaries (n+1) J) := by
  have iff (m : ℕ) :=
    FillsBoundaries.cocone_iff m (isHocolim_bar (commaNerve u)) (isHocolim_comma u)
  unfold NerveFillsBoundaries
  rw [← iff, ← iff]
  exact bar_fillsBoundaries (commaNerve u) h

/-! Compare nerves of a category and its opposite by computing the total of discrete hom in two
ways. -/

private lemma elem_terminal (X : I ⥤ Type) (a : Aspheric X.Elements)
    (p : DerivedHom (X ⋙ discreteSSet) ((const I).obj (⊤_ SmallSSet))) :
    IsHocolim p := by
  have w := WeakEq.isIso a
  have := (isHocolim_element X).post (ho (terminal.from _))
  exact (terminalHo constantTerminal).hom_ext _ p ▸ this

theorem nerveFillsBoundaries_op_iff (I : Type) [SmallCategory I] (n : ℕ) :
    NerveFillsBoundaries n Iᵒᵖ ↔ NerveFillsBoundaries n I := by
  let H : Iᵒᵖ × I ⥤ Type := uncurry.obj coyoneda
  let p := ho (constantTerminal.from (H ⋙ discreteSSet))
  have r : IsLan (CategoryTheory.Prod.fst Iᵒᵖ I)
      (Y := (const _).obj (⊤_ SmallSSet)) p := by
    rw [lan_fst_iff]
    intro i
    let X := Prod.sectR i I ⋙ H
    suffices a : Aspheric X.Elements from elem_terminal X a _
    let x : X.Elements := X.elementsMk i.unop (𝟙 _)
    have eval (y : X.Elements) (f : i.unop ⟶ y.1) :
        X.map f x.2 = f := by
      change (𝟙 _ ≫ 𝟙 _) ≫ f = f
      rw [id_comp, id_comp]
    exact .isInitial (i := x) (IsInitial.ofUniqueHom
      (fun y => ⟨y.2, eval y _⟩)
      (fun y f => CategoryTheory.Functor.Elements.Hom.ext ((eval y _).symm.trans f.map_val)))
  have s : IsLan (CategoryTheory.Prod.snd Iᵒᵖ I)
      (Y := (const _).obj (⊤_ SmallSSet)) p := by
    rw [lan_snd_iff]
    intro i
    let X := Prod.sectL Iᵒᵖ i ⋙ H
    suffices a : Aspheric X.Elements from elem_terminal X a _
    let x : X.Elements := X.elementsMk (op i) (𝟙 _)
    have eval (y : X.Elements) (f : op i ⟶ y.1) :
        X.map f x.2 = f.unop := by
      change (f.unop ≫ 𝟙 _) ≫ 𝟙 _ = f.unop
      rw [comp_id, comp_id]
    exact .isInitial (i := x) (IsInitial.ofUniqueHom
      (fun y => ⟨Quiver.Hom.op y.2, eval y _⟩)
      (fun y f => CategoryTheory.Functor.Elements.Hom.ext (congrArg Quiver.Hom.op ((eval y _).symm.trans f.map_val))))
  exact FillsBoundaries.cocone_iff n
    (r.hocolimEquiv.cocone (isHocolim_nerve _))
    (s.hocolimEquiv.cocone (isHocolim_nerve _))

/-- Finite-connectivity theorem A (structured variant). -/
theorem nerveFillsBoundaries_structured (u : I ⥤ J)
    (h : ∀ j, NerveFillsBoundaries n (StructuredArrow j u)) :
    (NerveFillsBoundaries n J → NerveFillsBoundaries n I) ∧
    (NerveFillsBoundaries (n+1) I → NerveFillsBoundaries (n+1) J) := by
  rw [← nerveFillsBoundaries_op_iff J n, ← nerveFillsBoundaries_op_iff I n,
      ← nerveFillsBoundaries_op_iff J (n+1), ← nerveFillsBoundaries_op_iff I (n+1)]
  apply nerveFillsBoundaries_costructured u.op
  rintro ⟨j⟩
  exact (nerveFillsBoundaries_iff_equiv _ (structuredArrowOpEquivalence u j)).mp
    ((nerveFillsBoundaries_op_iff ..).mpr (h j))

end

end OAI.CategoryTheory.DG
