import OAI.CategoryTheory.DG.HomotopyFinality
import OAI.CategoryTheory.DG.PreserveHomotopyColimits

/-!
The diagonal of a bisimplicial set models the homotopy colimit in one simplicial direction.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits

set_option backward.isDefEq.respectTransparency false

universe w z

variable {C : Type z} [Category.{w} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

namespace SimplicialHomotopy

open OAI.AlgebraicTopology.SimplicialSet.Lifting

local notation "Bop" => SimplexCategoryᵒᵖ

def diagonal : (Bop ⥤ SmallSSet) ⥤ SmallSSet where
  obj X := AlgebraicTopology.SimplicialSet.Lifting.diagonal X
  map f := RelativeDiagonal.map f
  map_id _ := rfl
  map_comp _ _ := rfl

theorem diagonal_homotopical : Homotopical diagonal :=
  fun _ _ f h => AlgebraicTopology.SimplicialSet.weakEquiv_diagonal f fun _ => h _

def diagonalMap : HoAction SimplicialHomotopy.diagonal.obj := diagonal_homotopical.hoAction

@[simp] theorem diagonalMap_ho {X Y : Bop ⥤ SmallSSet} (f : X ⟶ Y) :
    diagonalMap (ho f) = ho (SimplicialHomotopy.diagonal.map f) :=
  diagonal_homotopical.map_ho _

theorem diagonal_hoConst {X Y : SmallSSet} (f : DerivedHom X Y) :
    diagonalMap (hoConst Bop f) = f :=
  HoAction.same ((hoConst Bop).trans diagonalMap) .refl
    (by intros; rw [HoAction.trans_apply, hoConst_ho, diagonalMap_ho]; rfl) _

namespace DiagonalRightAdjoint

variable {m n n' k k' l : Bop} {Y : SmallSSet}

structure PrismSimplex (Y : SmallSSet) (k n : Bop) where
  read {m : Bop} (a : k ⟶ m) (b : n ⟶ m) : Y.obj m
  law {m l : Bop} (a : k ⟶ m) (b : n ⟶ m) (c : m ⟶ l) :
    read (a ≫ c) (b ≫ c) = Y.map c (read a b)

theorem PrismSimplex.ext (r s : PrismSimplex Y k n)
    (h : ∀ m (a : k ⟶ m) (b : n ⟶ m), r.read a b = s.read a b) : r = s := by
  cases r; cases s
  congr
  exact funext fun _ => funext fun _ => funext fun _ => h ..

def CotensorDiagram (Y : SmallSSet) : Bop ⥤ SmallSSet where
  obj k := {
    obj := PrismSimplex Y k
    map := fun {n _} f => ↾fun (r : PrismSimplex Y k n) =>
      ⟨fun a b => r.read a (f ≫ b), fun a b c => r.law a (f ≫ b) c⟩
    map_id := fun _ => by
      ext r
      apply PrismSimplex.ext; intro m a b
      exact congrArg (PrismSimplex.read r a) (id_comp b)
    map_comp := fun _ _ => rfl }
  map {k _} f :=
    ⟨fun n => ↾fun (r : PrismSimplex Y k n) =>
      ⟨fun a b => r.read (f ≫ a) b, fun a b c => r.law (f ≫ a) b c⟩,
      fun _ _ _ => rfl⟩
  map_id k := by
    ext n r
    apply PrismSimplex.ext; intro m a b
    exact congrArg (fun c => PrismSimplex.read r c b) (id_comp a)
  map_comp _ _ := rfl

def cotensorDiagramMap {Z : SmallSSet} (g : Y ⟶ Z) : CotensorDiagram Y ⟶ CotensorDiagram Z where
  app k :=
    ⟨fun n => ↾fun (r : PrismSimplex Y k n) =>
      ⟨fun a b => g.app _ (r.read a b), fun a b c => by
        rw [r.law, g.naturality_apply]⟩, fun _ _ _ => rfl⟩
  naturality _ _ _ := rfl

def constantMap (Y : SmallSSet) : (CategoryTheory.Functor.const Bop).obj Y ⟶ CotensorDiagram Y where
  app k :=
    ⟨fun n => ↾fun (y : Y.obj n) =>
      ⟨fun _ b => Y.map b y, fun _ b c => Y.map_comp_apply b c y⟩, by
        intro _ _ f; ext y; apply PrismSimplex.ext; intro m a b
        exact (Y.map_comp_apply f b y).symm⟩
  naturality _ _ _ := rfl

theorem constantMap_map {Z : SmallSSet} (g : Y ⟶ Z) :
    (CategoryTheory.Functor.const Bop).map g ≫ constantMap Z = constantMap Y ≫
      cotensorDiagramMap g := by
  ext k n y; apply PrismSimplex.ext; intro m a b
  exact (g.naturality_apply b y).symm

open SSet Opposite Simplicial MonoidalCategory

def zeroVertex (k : Bop) (n : Bop) : k ⟶ n :=
  (SimplexCategory.const _ _ 0).op

def eval (Y : SmallSSet) (k : Bop) : (CotensorDiagram Y).obj k ⟶ Y where
  app n := ↾fun (r : PrismSimplex Y k n) => r.read (zeroVertex k n) (𝟙 n)
  naturality n _ f := by
    ext (r : PrismSimplex Y k n)
    exact r.law (zeroVertex k n) (𝟙 n) f

theorem constantMap_eval (Y : SmallSSet) (k : Bop) :
    (constantMap Y).app k ≫ eval Y k = 𝟙 Y := by
  ext n y
  exact Y.map_id_apply n y

private def shorten (t : (Δ[1] : SmallSSet).obj n) (a : k ⟶ m) (b : n ⟶ m) : k ⟶ m :=
  let r := stdSimplex.asOrderHom t
  let u := SimplexCategory.Hom.toOrderHom a.unop
  let v := SimplexCategory.Hom.toOrderHom b.unop
  (show m.unop ⟶ k.unop from SimplexCategory.Hom.mk
    ⟨fun i => if r (v i) = 0 then 0 else u i, by
      intro i j h
      have := r.monotone (v.monotone h)
      dsimp only
      split
      · exact Fin.zero_le _
      split
      · rename_i h1 h2
        rw [h2] at this
        exact (h1 (le_antisymm this (Fin.zero_le _))).elim
      · exact u.monotone h⟩).op

private def contract (Y : SmallSSet) (k : Bop) :
    (CotensorDiagram Y).obj k ⊗ Δ[1] ⟶ (CotensorDiagram Y).obj k where
  app n := ↾fun x =>
    let r : PrismSimplex Y k n := x.1
    ⟨fun a b => r.read (shorten x.2 a b) b,
      fun a b c => r.law (shorten x.2 a b) b c⟩
  naturality _ _ _ := rfl

theorem constantMap_weakEq (Y : SmallSSet) : WeakEq (constantMap Y) := by
  intro k
  refine sat _ ⟨ho (eval Y k), ?_, ?_⟩
  · rw [← ho_comp, ← ho_id]
    exact congrArg ho (constantMap_eval Y k)
  rw [← ho_comp, ← ho_id]
  refine ho_homotopy (homotopy (contract Y k) ?_ ?_)
  · ext n (r : PrismSimplex Y k n); apply PrismSimplex.ext; intro m a b
    have e : shorten ((ι₀ (X := (CotensorDiagram Y).obj k)).app n r).2 a b = zeroVertex k m := by
      apply Quiver.Hom.unop_inj
      ext i
      rfl
    exact (congrArg (fun z => r.read z b) e).trans (by
      simpa only [id_comp] using! r.law (zeroVertex k n) (𝟙 n) b)
  · ext n (r : PrismSimplex Y k n); apply PrismSimplex.ext; intro m a b
    have e : shorten ((ι₁ (X := (CotensorDiagram Y).obj k)).app n r).2 a b = a := by
      apply Quiver.Hom.unop_inj
      ext i
      rfl
    exact congrArg (fun z => r.read z b) e

def counit (Y : SmallSSet) : SimplicialHomotopy.diagonal.obj (CotensorDiagram Y) ⟶ Y where
  app n := ↾fun (r : PrismSimplex Y n n) => r.read (𝟙 n) (𝟙 n)
  naturality n _ f := by
    ext (r : PrismSimplex Y n n)
    exact r.law (𝟙 n) (𝟙 n) f

theorem constantMap_counit (Y : SmallSSet) :
    SimplicialHomotopy.diagonal.map (constantMap Y) ≫ counit Y = 𝟙 Y := by
  ext n y
  exact Y.map_id_apply n y

variable (X : Bop ⥤ SmallSSet)

theorem diagonal_act {k n : Bop} (c : k ⟶ n) (x : (X.obj k).obj k) :
    (SimplicialHomotopy.diagonal.obj X).map c x = (X.map c).app n ((X.obj k).map c x) := rfl

def unit : X ⟶ CotensorDiagram (SimplicialHomotopy.diagonal.obj X) where
  app k := {
    app := fun n => ↾fun x =>
      ⟨fun a b => (X.map a).app _ ((X.obj k).map b x), by
        intro m l a b c
        rw [diagonal_act, map_comp, map_comp_apply, NatTrans.comp_app,
            ConcreteCategory.comp_apply, NatTrans.naturality_apply]⟩
    naturality := fun n _ f => by
      ext x; apply PrismSimplex.ext; intro m a b
      exact congrArg ((X.map a).app m) ((X.obj k).map_comp_apply f b x).symm }
  naturality k k' f := by
    ext n x; apply PrismSimplex.ext; intro m a b
    change (X.map a).app m ((X.obj k').map b ((X.map f).app n x)) =
      (X.map (f ≫ a)).app m ((X.obj k).map b x)
    rw [map_comp, ← NatTrans.naturality_apply]
    rfl

theorem unit_counit :
    SimplicialHomotopy.diagonal.map (unit X) ≫ counit (SimplicialHomotopy.diagonal.obj X) =
      𝟙 _ := by
  ext n x
  exact (SimplicialHomotopy.diagonal.obj X).map_id_apply n x

theorem unit_map {X X' : Bop ⥤ SmallSSet} (f : X ⟶ X') :
    f ≫ unit X' = unit X ≫ cotensorDiagramMap (SimplicialHomotopy.diagonal.map f) := by
  ext k n x; apply PrismSimplex.ext; intro m a b
  change (X'.map a).app m ((X'.obj k).map b ((f.app k).app n x)) =
    (f.app m).app m ((X.map a).app m ((X.obj k).map b x))
  rw [← (f.app k).naturality_apply]
  exact ConcreteCategory.congr_hom (congr_app (f.naturality a).symm m) _

end DiagonalRightAdjoint

open DiagonalRightAdjoint

local instance (Y : SmallSSet) : IsIso (ho (constantMap Y)) := (constantMap_weakEq Y).isIso

def diagonalCocone (X : Bop ⥤ SmallSSet) :
    DerivedHom X ((const Bop).obj (SimplicialHomotopy.diagonal.obj X)) :=
  ho (unit X) ≫ inv (ho (constantMap (SimplicialHomotopy.diagonal.obj X)))

@[reassoc]
theorem diagonalCocone_natural {X X' : Bop ⥤ SmallSSet} (f : DerivedHom X X') :
    f ≫ diagonalCocone X' =
      diagonalCocone X ≫ hoConst Bop (diagonalMap f) :=
  HoAction.natural .refl (diagonalMap.trans (hoConst Bop)) diagonalCocone (by
    intro U V g
    simp only [HoAction.refl_apply, HoAction.trans_apply, diagonalMap_ho, hoConst_ho]
    rw [← cancel_mono (ho (constantMap (SimplicialHomotopy.diagonal.obj V)))]
    erw [diagonalCocone, diagonalCocone, assoc, assoc, IsIso.inv_hom_id,
      comp_id, ← ho_comp, unit_map, ho_comp,
      assoc, ← ho_comp ((CategoryTheory.Functor.const Bop).map _), constantMap_map, ho_comp, assoc,
      IsIso.inv_hom_id_assoc]) f

theorem diagonalCocone_const (Y : SmallSSet) :
    diagonalCocone ((const Bop).obj Y) = 𝟙 _ :=
  IsIso.hom_inv_id (ho (constantMap Y))

theorem diagonal_desc {X : Bop ⥤ SmallSSet} {Y : SmallSSet}
    (p : DerivedHom X ((const Bop).obj Y)) :
    diagonalCocone X ≫ hoConst Bop (diagonalMap p) = p := by
  rw [← diagonalCocone_natural, diagonalCocone_const, comp_id]

theorem diagonal_diagonalCocone (X : Bop ⥤ SmallSSet) :
    diagonalMap (diagonalCocone X) = 𝟙 _ := by
  let Y := SimplicialHomotopy.diagonal.obj X
  have a : diagonalMap (inv (ho (constantMap Y))) = ho (counit Y) := by
    erw [← cancel_epi (diagonalMap (ho (constantMap Y))), ← HoAction.comp,
      IsIso.hom_inv_id, HoAction.id, diagonalMap_ho, ← ho_comp,
      constantMap_counit, ho_id]
  erw [diagonalCocone, HoAction.comp, a, diagonalMap_ho, ← ho_comp, unit_counit, ho_id]

theorem diagonal_desc_unique (X : Bop ⥤ SmallSSet) {Y : SmallSSet}
    (f : DerivedHom (SimplicialHomotopy.diagonal.obj X) Y) :
    diagonalMap (diagonalCocone X ≫ hoConst Bop f) = f := by
  erw [HoAction.comp, diagonal_diagonalCocone, diagonal_hoConst, id_comp]

theorem isHocolim_diagonal (X : Bop ⥤ SmallSSet) :
    IsHocolim (diagonalCocone X) where
  exists_desc p := ⟨_, diagonal_desc p⟩
  ext h := by
    simpa only [diagonal_desc_unique] using! congrArg (fun f => diagonalMap f) h

theorem isHocolim_iff_diagonal {X : Bop ⥤ SmallSSet} {Y : SmallSSet}
    (p : DerivedHom X ((const Bop).obj Y)) :
    IsHocolim p ↔ IsIso (diagonalMap p) := by
  simpa only [diagonal_desc] using! (isHocolim_diagonal X).post_iff (diagonalMap p)

theorem hocolimEquiv_iff_diagonal {X Y : Bop ⥤ SmallSSet} (f : DerivedHom X Y) :
    HocolimEquiv (𝟭 _) (Y := Y) f ↔ IsIso (diagonalMap f) := by
  erw [HocolimEquiv.test (𝟭 _) f (isHocolim_diagonal Y), HocolimEquiv.pull, res_id,
    isHocolim_iff_diagonal, HoAction.comp, diagonal_diagonalCocone, comp_id]

theorem hocolimEquiv_ho_iff_diagonal {X Y : Bop ⥤ SmallSSet} (f : X ⟶ Y) :
    HocolimEquiv (𝟭 _) (Y := Y) (ho f) ↔ WeakEq (SimplicialHomotopy.diagonal.map f) := by
  rw [hocolimEquiv_iff_diagonal, diagonalMap_ho]
  exact ⟨sat _, WeakEq.isIso⟩

instance : PreservesColimitsOfSize.{0, 0} diagonal := by
  refine preservesColimits_of_evaluation _ fun n => ?_
  exact inferInstanceAs (PreservesColimitsOfSize.{0, 0}
    ((evaluation Bop SmallSSet).obj n ⋙ (evaluation Bop (Type)).obj n))

theorem diagonal_preservesCof : PreservesCof diagonal := by
  intro _ _ f hf
  refine (cof_iff _).mpr ((NatTrans.mono_iff_mono_app _).mpr fun n => ?_)
  exact (NatTrans.mono_iff_mono_app (f.app n)).mp
    ((cof_iff _).mp (cof_app hf n)) n

theorem diagonal_keeps : diagonal_homotopical.KeepsColimits :=
  diagonal_homotopical.keeps_of_preserves diagonal_preservesCof

def diagonal_coconeMap {X : J ⥤ Bop ⥤ SmallSSet} {Y : Bop ⥤ SmallSSet}
    (p : X ⟶ (const J).obj Y) :
    X ⋙ SimplicialHomotopy.diagonal ⟶ (const J).obj (SimplicialHomotopy.diagonal.obj Y) :=
  whiskerRight p SimplicialHomotopy.diagonal ≫ (constComp _ _ _).hom

theorem diagonal_coconeMap_isHocolim {X : J ⥤ Bop ⥤ SmallSSet} {Y : Bop ⥤ SmallSSet}
    (p : X ⟶ (const J).obj Y) (h : IsHocolim (ho p)) :
    IsHocolim (ho (diagonal_coconeMap p)) := by
  have := diagonal_keeps h
  rw [Homotopical.mapCocone, Homotopical.post_ho, ← ho_comp] at this
  exact this

end SimplicialHomotopy

end

end OAI.CategoryTheory.DG
