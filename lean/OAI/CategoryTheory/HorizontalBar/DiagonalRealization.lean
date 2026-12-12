import OAI.CategoryTheory.HorizontalBar.ExternalProduct
import OAI.CategoryTheory.HorizontalBar.IteratedBar
import OAI.CategoryTheory.HorizontalBar.Realization

/-!
Realization extends to bimodules. Iterated and diagonal realizations of a bisimplicial diagram are
linked by weak equivalences preserving the corner.
-/

/-! ## Realizing bimodules -/

namespace OAI.CategoryTheory.HorizontalBar.Realization

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG DG.SimplicialTotal
open scoped Whiskering DG.Ho
open Functor.LaxMonoidal

attribute [local irreducible] functor
local notation "ice" => Functor.const HorizontalBar.SimplexOp

section Lead

/-- The initial simplex. -/
noncomputable def degeneracy (i : HorizontalBar.SimplexOp) : simplex 0 ⟶ i :=
  Quiver.Hom.op (SimplexCategory.const _ _ 0)

lemma eq_degeneracy {i : HorizontalBar.SimplexOp} (f : simplex 0 ⟶ i) : f = degeneracy i := by
  apply Quiver.Hom.unop_inj
  ext j
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (f.unop.toOrderHom j).isLt)

noncomputable def zeroMap {C : Type*} [Category* C] (x : HorizontalBar.SimplexOp ⥤ C) :
    (ice).obj (x.obj (simplex 0)) ⟶ x where
  app i := x.map (degeneracy i)
  naturality i j f := by
    change 𝟙 _ ≫ _ = _
    rw [id_comp, ←x.map_comp, eq_degeneracy (degeneracy i ≫ f)]

/-- Inclusion at level zero into realization. -/
noncomputable def includeZero (x : SimplicialAlgebra) : x.obj (simplex 0) ⟶ functor.obj x :=
  constantIn _ ≫ functor.map (zeroMap x)

@[reassoc]
lemma includeZero_map {x y : SimplicialAlgebra} (f : x ⟶ y) :
    includeZero x ≫ functor.map f = f.app (simplex 0) ≫ includeZero y := by
  rw [includeZero, includeZero, ←assoc (f.app _), constantIn_map, assoc, assoc, ← functor.map_comp,
      ←functor.map_comp]
  exact congrArg (fun g => constantIn _ ≫ functor.map g)
    (NatTrans.ext (funext fun i => f.naturality (degeneracy i)))

lemma includeZero_constant (X : BigradedDG.Morita.DGAlgebra) :
    includeZero ((ice).obj X) = constantIn X := by
  change constantIn X ≫ functor.map (𝟙 _) = _
  rw [functor.map_id, comp_id]

lemma includeZero_inducedMap {x : SimplicialAlgebra} {X : BigradedDG.Morita.DGAlgebra}
    (f : x ⟶ (ice).obj X) :
    includeZero x ≫ functor.map f ≫ constantOut.app X = f.app (simplex 0) := by
  erw [includeZero_map_assoc, includeZero_constant, constantIn_base, comp_id]

variable {X Y : BigradedDG.Morita.DGAlgebra} {x y : SimplicialAlgebra} {a : Comparison X x}
  {b : Comparison Y y}

/-- Placement of degree zero. -/
noncomputable def CompatibleAtZero (a : Comparison X x) (s : x.obj (simplex 0) ⟶ X) : Prop :=
  s ≫ a.map = includeZero x

lemma includeZeroConstantComparison (X) :
    CompatibleAtZero (Realization.constantComparison X) (𝟙 _) :=
  (id_comp _).trans (includeZero_constant X).symm

lemma includeZeroIdentityComparison (x) :
    CompatibleAtZero (identityComparison x) (includeZero x) := comp_id _

lemma includeZero_iff {s} :
    CompatibleAtZero a s ↔ CompatibleMap (Realization.constantComparison _) a s (zeroMap x).app :=
  ⟨fun h => ⟨_, rfl, h⟩, fun h => h.square _⟩

lemma CompatibleAtZero.pair {s t} (h : CompatibleAtZero a s) (k : CompatibleAtZero b t) :
    CompatibleAtZero (tensorComparisonMap a b) (s ⊗ₘ t) :=
  includeZero_iff.mpr <|
    ((CompatibleMap.to_tensorConstant ..).seq ((includeZero_iff.mp h).pair
          (includeZero_iff.mp k))).adjust
      (id_comp _) fun _ => id_comp _

lemma CompatibleMap.includeBimoduleZero [Invertible b] {u fu} (h : CompatibleMap a b u fu)
    {s t} (hs : CompatibleAtZero a s) (ht : CompatibleAtZero b t) :
    s ≫ u = fu (simplex 0) ≫ t := by
  obtain ⟨f, rfl, q⟩ := h
  rw [← cancel_mono b.map, assoc, q, ← assoc, hs, assoc, ht, includeZero_map]

lemma includeZero_tensor (x y : SimplicialAlgebra) :
    (includeZero x ⊗ₘ includeZero y) ≫ μ functor x y = includeZero (x ⊗ y) :=
  ((CompatibleMap.tensorConstraint x y).includeBimoduleZero ((includeZeroIdentityComparison x).pair
        (includeZeroIdentityComparison y))
    (includeZeroIdentityComparison (x ⊗ y))).trans (id_comp _)

end Lead

variable {A B A' B' : BarAlgebra}

abbrev SimplicialBimodule (A B : BarAlgebra) := HorizontalBar.SimplexOp ⥤ Bimodule A B

abbrev row (X : SimplicialBimodule A B) (l r : ℕ) : SimplicialAlgebra := X ⋙ Bimodule.eval _ _ l r

structure RespectsOperations (X : SimplicialBimodule A B) (l : ℕ) {x} (M : ModuleAction B x)
    (a : ∀ r, Comparison (x r) (row X l r)) : Prop where
  act {i j} (f : LastPreserving i j) :
    CompatibleMap (a i) (a j) (M.act f) (fun p => ((X.obj p).rightAction l).act f)
  split {n} (i j) (h : i+j = n) :
    CompatibleMap (a n) (tensorComparisonMap (a i) (Realization.constantComparison _)) (M.split i j h)
      (fun p => ((X.obj p).rightAction l).split i j h)

/-- Compatibility of bimodule structures. -/
structure RealizationModel (X : SimplicialBimodule A B) (M : Bimodule A B) where
  comparison (l r : ℕ) : Comparison (M.obj l r) (row X l r)
  invertible (l r : ℕ) : Invertible (comparison l r)

  right (l : ℕ) : RespectsOperations X l (M.rightAction l) (comparison l)
  left (r : ℕ) : RespectsOperations (X ⋙ Bimodule.swapFunctor ..) r (M.leftAction r) (comparison · r)

attribute [instance] RealizationModel.invertible

variable {X : SimplicialBimodule A B} {Y : SimplicialBimodule A' B'}

lemma RespectsOperations.includeBimoduleZero {l x} {M : ModuleAction B x} {a}
    (h : RespectsOperations X l M a) [∀ i, Invertible (a i)]
    {u : ∀ i, (X.obj (simplex 0)).obj l i ⟶ x i}
    (hu : ∀ i, CompatibleAtZero (a i) (u i)) :
    ((X.obj (simplex 0)).rightAction l).RespectsAction M (𝟙 _) u where
  act f := ((h.act f).includeBimoduleZero (hu _) (hu _)).symm
  split i j e := (h.split i j e).includeBimoduleZero (hu _) ((hu _).pair (includeZeroConstantComparison _))

lemma RespectsOperations.respectsAction {l x y} {M : ModuleAction B x} {N : ModuleAction B' y} {a b}
    (h : RespectsOperations X l M a) (k : RespectsOperations Y l N b) [∀ i, Invertible (b i)]
    {g : B ⟶ B'} {v : ∀ p i, (X.obj p).obj l i ⟶ (Y.obj p).obj l i}
    (hv : ∀ p, ((X.obj p).rightAction l).RespectsAction ((Y.obj p).rightAction l) g (v p))
    {u : ∀ i, x i ⟶ y i}
    (hu : ∀ i, CompatibleMap (a i) (b i) (u i) (v · i)) :
    M.RespectsAction N g u where
  act f := ((h.act f).seq (hu _)).unique ((hu _).seq (k.act f))
    fun p => (hv p).act f

  split i j e := ((hu _).seq (k.split i j e)).unique
    ((h.split i j e).seq ((hu _).pair (.constantMap (g.app _)))) fun p => (hv p).split i j e

noncomputable def RealizationModel.transfer {M N} (a : RealizationModel X M)
    (b : RealizationModel Y N)
    {f g} (v : DiagramMapOver X Y f g)
    {u : ∀ l r, M.obj l r ⟶ N.obj l r}
    (hu : ∀ l r, CompatibleMap (a.comparison l r) (b.comparison l r) (u l r) (v.eval l r).app) :
    M.HomOver N f g where
  app := u
  right l := (a.right l).respectsAction (b.right l) (fun p => (v.app p).right l) (hu l)
  left r := (a.left r).respectsAction (b.left r) (fun p => (v.app p).left r) (hu · r)

noncomputable def constantModel (M : Bimodule A B) : RealizationModel ((ice).obj M) M where
  comparison l r := Realization.constantComparison (M.obj l r)
  invertible _ _ := constantComparison_invertible _
  right _ := { act := fun _ => CompatibleMap.constantMap _
               split := fun _ _ _ => CompatibleMap.constantComparisonPair _ }
  left _ := { act := fun _ => CompatibleMap.constantMap _
              split := fun _ _ _ => CompatibleMap.constantComparisonPair _ }

instance (M : Bimodule A B) (l r) : EssentiallyConstant ((constantModel M).comparison l r) :=
  constantComparison_essentiallyConstant _

namespace ModuleOperations

variable (X) (l : ℕ) {i j n : ℕ}

noncomputable def respectsAction (f : LastPreserving i j) : row X l i ⟶ row X l j where
  app p := ((X.obj p).rightAction l).act f
  naturality _ _ g := ((X.map g).right l).act f |>.symm

noncomputable def degreewiseSplit (i j) (h : i+j = n) :
    row X l n ⟶ row X l i ⊗ (ice).obj (B.obj j) where
  app p := ((X.obj p).rightAction l).split i j h
  naturality _ _ g := ((X.map g).right l).split i j h

noncomputable def act (f : LastPreserving i j) :
    functor.obj (row X l i) ⟶ functor.obj (row X l j) :=
  functor.map (respectsAction X l f)

noncomputable def split (i j) (h : i+j = n) :
    functor.obj (row X l n) ⟶ functor.obj (row X l i) ⊗ B.obj j :=
  inducedMap (identityComparison _) (tensorComparisonMap (identityComparison _)
      (Realization.constantComparison _)) (degreewiseSplit X l i j h)

lemma compatibleMapAct (f : LastPreserving i j) :
    CompatibleMap (identityComparison _) (identityComparison _) (act X l f)
      (fun p => ((X.obj p).rightAction l).act f) :=
  CompatibleMap.map (respectsAction X l f)

lemma compatibleMapSplit (i j) (h : i+j = n) :
    CompatibleMap (identityComparison _) (tensorComparisonMap (identityComparison _)
        (Realization.constantComparison _)) (split X l i j h)
      (fun p => ((X.obj p).rightAction l).split i j h) :=
  CompatibleMap.inducedMap _ _ (degreewiseSplit X l i j h)

private def actionOfCompatibleMaps (x : ℕ → BigradedDG.Morita.DGAlgebra)
    (w : ∀ i, Comparison (x i) (row X l i))
    [∀ i, Invertible (w i)]
    (u : ∀ {i j}, LastPreserving i j → (x i ⟶ x j))
    (v : ∀ {n} (i j : ℕ), i+j = n → (x n ⟶ x i ⊗ B.obj j))
    (hu : ∀ {i j} (f : LastPreserving i j),
      CompatibleMap (w i) (w j) (u f) (fun p => ((X.obj p).rightAction l).act f))
    (hv : ∀ {n} (i j : ℕ) (h : i+j = n),
      CompatibleMap (w n) (tensorComparisonMap (w i) (Realization.constantComparison _)) (v i j h) (fun p => ((X.obj p).rightAction l).split i j h)) :
    ModuleAction B x where
  act := u
  split := v
  act_id i :=
    (hu (.id i)).unique (.identity _) fun p => ((X.obj p).rightAction l).act_id i
  act_seq f g :=
    (hu (f.seq g)).unique
      ((hu f).seq (hu g)) fun p => ((X.obj p).rightAction l).act_seq f g
  act_split := by
    intro i j k l' n m f g q h e s
    exact ((hu f).seq (hv k l' e)).unique
      ((hv i j h).seq ((hu g).pair (.constantMap (B.forward.act q))))
      fun p => ((X.obj p).rightAction l).act_split h e s
  split_zero i :=
    (hv i 0 rfl).unique
      ((CompatibleMap.rightUnitor _).seq ((CompatibleMap.constantMap B.unitIso.inv).tensorLeft _)) fun p => ((X.obj p).rightAction l).split_zero i
  coassoc i j k a b p q h e :=
    ((hv a k h).seq
      (((hv i j p).tensorRight _).seq (.alpha ..))).unique
      ((hv i b e).seq ((CompatibleMap.constantComparisonPair (B.forward.split j k q)).tensorLeft _))
      fun t => ((X.obj t).rightAction l).coassoc i j k a b p q h e
  weakEq i j h := (hv i j h).weakEq fun p => ((X.obj p).rightAction l).weakEq i j h

noncomputable def action : ModuleAction B (fun i => functor.obj (row X l i)) :=
  actionOfCompatibleMaps X l _ (fun i => identityComparison (row X l i)) (act X l) (split X l)
    (compatibleMapAct X l) (compatibleMapSplit X l)

lemma respectsOperations :
    RespectsOperations X l (action X l) (fun i => identityComparison (row X l i)) where
  act := compatibleMapAct X l
  split := compatibleMapSplit X l

lemma hasUnitLift : (action X l).HasUnitLift :=
  ((respectsOperations X l).includeBimoduleZero (fun _ => includeZeroIdentityComparison
        _)).hasUnitLift ((X.obj (simplex 0)).right_hasUnitLift l)

end ModuleOperations

open ModuleOperations

abbrev swapDiagram (X : SimplicialBimodule A B) := X ⋙ Bimodule.swapFunctor A B

private lemma RespectsOperations.actL {x : ℕ → ℕ → BigradedDG.Morita.DGAlgebra}
    {a : ∀ l r, Comparison (x l r) (row X l r)}
    {r i j} {L : ModuleAction A (x · r)} (H : RespectsOperations (swapDiagram X) r L (a · r))
      (f : LastPreserving i j) :
    CompatibleMap (a i r) (a j r) (L.act f) (fun p => ((X.obj p).leftAction r).act f) :=
  H.act f

private lemma RespectsOperations.splitL {x : ℕ → ℕ → BigradedDG.Morita.DGAlgebra}
    {a : ∀ l r, Comparison (x l r) (row X l r)}
    {r n} {L : ModuleAction A (x · r)} (H : RespectsOperations (swapDiagram X) r L (a · r))
      (i j : ℕ) (h : i+j = n) :
    CompatibleMap (a n r) (tensorComparisonMap (a i r) (Realization.constantComparison _))
      (L.split i j h) (fun p => ((X.obj p).leftAction r).split i j h) :=
  H.split i j h

private def bimoduleOfCompatibleActions (X : SimplicialBimodule A B)
    (x : ℕ → ℕ → BigradedDG.Morita.DGAlgebra)
    (a : ∀ l r, Comparison (x l r) (row X l r)) [∀ l r, Invertible (a l r)]
    (R : ∀ l, ModuleAction B (x l)) (L : ∀ r, ModuleAction A (x · r))
    (vR : (R 0).HasUnitLift) (vL : (L 0).HasUnitLift)
    (hR : ∀ l, RespectsOperations X l (R l) (a l))
    (hL : ∀ r, RespectsOperations (swapDiagram X) r (L r) (a · r)) : Bimodule A B where
  obj := x
  rightAction := R
  leftAction := L
  hasUnitLiftR := vR
  hasUnitLiftL := vL
  act_act f g :=
    (((hL _).actL (a := a) f).seq ((hR _).act g)).unique
      (((hR _).act g).seq ((hL _).actL (a := a) f))
      fun p => (X.obj p).act_act f g
  actL f i j h :=
    (((hL _).actL (a := a) f).seq ((hR _).split i j h)).unique
      (((hR _).split i j h).seq (((hL _).actL (a := a) f).tensorRight _))
      fun p => (X.obj p).actL f i j h
  actR f i j h :=
    (((hR _).act f).seq ((hL _).splitL (a := a) i j h)).unique
      (((hL _).splitL (a := a) i j h).seq (((hR _).act f).tensorRight _))
      fun p => (X.obj p).actR f i j h

  split_comm i j k l h e :=
    (((hL _).splitL (a:=a) i j h).seq <|
      (((hR _).split k l e).tensorRight _).seq <|
        (CompatibleMap.alpha ..).seq ((CompatibleMap.braid ..).tensorLeft _)).unique
      (((hR _).split k l e).seq <|
        (((hL _).splitL (a := a) i j h).tensorRight _).seq (.alpha ..))
      fun p => (X.obj p).split_comm i j k l h e

noncomputable def realizeBimodule (X : SimplicialBimodule A B) : Bimodule A B :=
  bimoduleOfCompatibleActions X _ (fun l r => identityComparison (row X l r)) (action X)
    (action (swapDiagram X))
    (hasUnitLift X _) (hasUnitLift (swapDiagram X) _) (respectsOperations X)
      (respectsOperations (swapDiagram X))

noncomputable def realizationModel (X : SimplicialBimodule A B) :
    RealizationModel X (realizeBimodule X) where
  comparison l r := identityComparison (row X l r)
  invertible _ _ := identityComparison_invertible _
  right := respectsOperations X
  left := respectsOperations (swapDiagram X)

noncomputable def includeBimoduleZero (X : SimplicialBimodule A B) :
    X.obj (simplex 0) ⟶ realizeBimodule X where
  app l r := includeZero (row X l r)
  right l := (respectsOperations X l).includeBimoduleZero (fun _ => includeZeroIdentityComparison _)
  left r := (respectsOperations (swapDiagram X) r).includeBimoduleZero (fun _ => includeZeroIdentityComparison _)

variable {f : A ⟶ A'} {g : B ⟶ B'}

noncomputable def over (v : DiagramMapOver X Y f g) :
    (realizeBimodule X).HomOver (realizeBimodule Y) f g :=
  (realizationModel X).transfer (realizationModel Y) v (fun l r => CompatibleMap.map (v.eval l r))

lemma over_includeBimoduleZero (v : DiagramMapOver X Y f g) (l r) :
    (includeBimoduleZero X).app l r ≫ (over v).app l r =
      (v.app (simplex 0)).app l r ≫ (includeBimoduleZero Y).app l r :=
  includeZero_map (v.eval l r)

lemma over_weakEq (v : DiagramMapOver X Y f g) (l r)
    (h : ∀ p, WeakEq ((v.app p).app l r)) :
    WeakEq ((over v).app l r) :=
  homotopical (f := v.eval l r) h

noncomputable def bimoduleFunctor (A B : BarAlgebra) :
    (HorizontalBar.SimplexOp ⥤ Bimodule A B) ⥤ Bimodule A B where
  obj := realizeBimodule
  map v := over (.ofNat v)
  map_id U := Bimodule.HomOver.ext fun l r => functor.map_id (row U l r)
  map_comp v w := Bimodule.HomOver.ext fun l r =>
    functor.map_comp ((DiagramMapOver.ofNat v).eval l r) ((DiagramMapOver.ofNat w).eval l r)

lemma homotopical_bimoduleFunctor (A B : BarAlgebra) : Homotopical (bimoduleFunctor A B) :=
  fun _ _ v h => over_weakEq (.ofNat v) 0 0 h

lemma CompatibleMap.base (X : BigradedDG.Morita.DGAlgebra) :
    CompatibleMap (identityComparison ((ice).obj X)) (Realization.constantComparison X)
      (constantOut.app X) (fun _ => 𝟙 _) :=
  ⟨𝟙 _, rfl, (base_constantIn _).trans (by rw [functor.map_id, comp_id]; try rfl)⟩

noncomputable def base (A B : BarAlgebra) : ice ⋙ bimoduleFunctor A B ⟶ 𝟭 (Bimodule A B) where
  app M := (realizationModel _).transfer (constantModel M) (.ofNat (𝟙 _)) fun _ _ => CompatibleMap.base _
  naturality _ _ v := Bimodule.HomOver.ext fun l r => constantOut.naturality (v.app l r)

lemma CompatibleMap.toBase (X : BigradedDG.Morita.DGAlgebra) :
    CompatibleMap (Realization.constantComparison X) (identityComparison ((ice).obj X))
      (constantIn X) (fun _ => 𝟙 _) :=
  ⟨𝟙 _, rfl, by rw [functor.map_id]; rfl⟩

noncomputable def includeConstant (M : Bimodule A B) : M ⟶ realizeBimodule ((ice).obj M) :=
  (constantModel M).transfer (realizationModel _) (.ofNat (𝟙 _)) fun _ _ => CompatibleMap.toBase _

instance (A B : BarAlgebra) : IsIso (base A B) := by
  have (M : Bimodule A B) : IsIso ((base A B).app M) :=
    ⟨Realization.includeConstant M, Bimodule.HomOver.ext fun l r => base_constantIn (M.obj l r),
      Bimodule.HomOver.ext fun l r => constantIn_base (M.obj l r)⟩
  exact NatIso.isIso_of_isIso_app _

end

end OAI.CategoryTheory.HorizontalBar.Realization

/-!
## Diagonal comparison

Realization twice compares with diagonal realization by a zigzag of weak equivalences
respecting the placements of the (0,0)-entry. Also realization and simplicial reversal.
-/

namespace OAI.CategoryTheory.HorizontalBar.Realization

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG DG.SimplicialTotal
open scoped Whiskering DG.Ho
open Functor.LaxMonoidal

attribute [local irreducible] functor
local notation "ice" => Functor.const HorizontalBar.SimplexOp

universe u v
variable {C : Type u} [Category.{v} C]
open Opposite

abbrev Bisimplicial (C : Type u) [Category.{v} C] :=
  HorizontalBar.SimplexOp ⥤ HorizontalBar.SimplexOp ⥤ C

local notation "O" => simplex 0

abbrev corner (X : Bisimplicial C) := (X.obj O).obj O

def diagonal (X : Bisimplicial C) : HorizontalBar.SimplexOp ⥤ C where
  obj i := (X.obj i).obj i
  map {i j} f := (X.map f).app i ≫ (X.obj j).map f
  map_id i := by rw [X.map_id,(X.obj i).map_id,comp_id]; rfl
  map_comp f g := by
    rw [X.map_comp, (X.obj _).map_comp, NatTrans.comp_app, assoc,
      assoc, (X.map g).naturality_assoc]

namespace Diagonal

def functor (C : Type u) [Category.{v} C] : Bisimplicial C ⥤ (HorizontalBar.SimplexOp ⥤ C) where
  obj := diagonal
  map {X Y} f := {
    app := fun i => (f.app i).app i
    naturality := fun i j g => by
      dsimp only [diagonal]
      rw [assoc, (f.app j).naturality, ←assoc, ←assoc,
        ←NatTrans.comp_app, f.naturality, NatTrans.comp_app] }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X Y : Bisimplicial C}

def mapHomotopy (s : IntervalHomotopy X Y) : IntervalHomotopy (diagonal X) (diagonal Y) where
  atTime t := (s.atTime t).app _
  nat g t := by
    dsimp only [diagonal]
    rw [← assoc, ←NatTrans.comp_app, s.nat g t, NatTrans.comp_app, assoc, ← NatTrans.naturality,
      assoc]

lemma fold {f : X ⟶ Y} (h : DeformationRetract f) :
    DeformationRetract ((Diagonal.functor C).map f) := by
  obtain ⟨r, e, s, a, b, p, q⟩ := h
  exact ⟨(Diagonal.functor C).map r,
    congrArg (Diagonal.functor C).map e,
    mapHomotopy s, a, b, congrArg (Diagonal.functor C).map p, congrArg (Diagonal.functor C).map q⟩

abbrev decalage (X : Bisimplicial C) := Decalage.decalage X ⋙ Diagonal.functor C

abbrev rowsOfConstant (X : Bisimplicial C) := constSecond X ⋙ Diagonal.functor C

def early (X : Bisimplicial C) : decalage X ⟶ rowsOfConstant X :=
  Functor.whiskerRight (Decalage.firstProjection X) (Diagonal.functor C)

lemma rows (X : Bisimplicial C) (i) : DeformationRetract ((early X).app i) :=
  fold (Decalage.deformationRetract_firstProjection X i)

def late (X : Bisimplicial C) : decalage X ⟶ constFirst (diagonal X) :=
  Functor.whiskerRight (Decalage.secondProjection X) (Diagonal.functor C)

lemma columns (X : Bisimplicial C) (j) :
    DeformationRetract (((flipFunctor HorizontalBar.SimplexOp HorizontalBar.SimplexOp C).map
          (late X)).app j) :=
  (Decalage.deformationRetract_secondProjection X j).map
    ((CategoryTheory.evaluation HorizontalBar.SimplexOp C).obj j)

def projectRows (X : Bisimplicial C) : rowsOfConstant X ⟶ X where
  app i := {
    app := fun _ => 𝟙 _
    naturality := fun _ _ f => by
      change (𝟙 _ ≫ (X.obj i).map f) ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [comp_id] }
  naturality _ _ _ := NatTrans.ext (funext fun _ => (comp_id _).trans (id_comp _).symm)

instance (X : Bisimplicial C) : IsIso (projectRows X) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun _ =>
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun _ => IsIso.id _

def flipMap (X : Bisimplicial C) : diagonal X ⟶ diagonal X.flip where
  app _ := 𝟙 _
  naturality _ _ f := by
    rw [comp_id, id_comp]
    exact ((X.map f).naturality f).symm

instance (X : Bisimplicial C) : IsIso (flipMap X) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun _ => IsIso.id _

end Diagonal

section Mark
variable [Relative C]

/-- Weak comparison respecting a map from a fixed object. -/
inductive ZigzagUnder {D : C} :
    {P Q : C} → (D ⟶ P) → (D ⟶ Q) → Prop where
  | step {P Q} {p : D ⟶ P} {q : D ⟶ Q}
      (f : P ⟶ Q) (w : WeakEq f) (h : p ≫ f = q) : ZigzagUnder p q
  | symm {P Q} {p : D ⟶ P} {q : D ⟶ Q} :
      ZigzagUnder p q → ZigzagUnder q p

  | trans {P Q R} {p : D ⟶ P} {q : D ⟶ Q} {r : D ⟶ R} :
      ZigzagUnder p q → ZigzagUnder q r → ZigzagUnder p r

/-- Properties used here of a realization functor. -/
structure VertexData (T : (HorizontalBar.SimplexOp ⥤ C) ⥤ C) where
  includeZero : (evaluation HorizontalBar.SimplexOp C).obj O ⟶ T
  constantIso : ice ⋙ T ⟶ 𝟭 C
  [iso : IsIso constantIso]
  includeZero_constantIso (P : C) :
    includeZero.app ((ice).obj P) ≫ constantIso.app P = 𝟙 _
  rows {X Y : Bisimplicial C} (f : X ⟶ Y) :
    (∀ i, DeformationRetract (f.app i)) → WeakEq ((iteratedRealization T).map f)
  columns {X Y : Bisimplicial C} (f : X ⟶ Y) :
    (∀ j, DeformationRetract (((flipFunctor HorizontalBar.SimplexOp HorizontalBar.SimplexOp C).map f).app j)) → WeakEq ((iteratedRealization T).map f)

attribute [instance] VertexData.iso

omit [Relative C] in
lemma degeneracy_face (X : HorizontalBar.SimplexOp ⥤ C) {i : HorizontalBar.SimplexOp} (g : i ⟶ O) :
    X.map (degeneracy i) ≫ X.map g = 𝟙 _ := by
  rw [← X.map_comp, eq_degeneracy (degeneracy i ≫ g), ← eq_degeneracy (𝟙 O), X.map_id]

namespace VertexData

variable {T : (HorizontalBar.SimplexOp ⥤ C) ⥤ C} (v : VertexData T)

@[reassoc]
lemma includeZero_nat {X Y : HorizontalBar.SimplexOp ⥤ C} (f : X ⟶ Y) :
    v.includeZero.app X ≫ T.map f = f.app O ≫ v.includeZero.app Y :=
  (v.includeZero.naturality f).symm

def includeCorner (X : Bisimplicial C) :
    corner X ⟶ (iteratedRealization T).obj X :=
  v.includeZero.app (X.obj O) ≫ v.includeZero.app (X ⋙ T)

lemma includeCorner_nat {X Y : Bisimplicial C} (f : X ⟶ Y) :
    v.includeCorner X ≫ (iteratedRealization T).map f =
      (f.app O).app O ≫ v.includeCorner Y := by
  change _ ≫ T.map (Functor.whiskerRight f T) = _
  unfold includeCorner
  rw [assoc, v.includeZero_nat, ←assoc]
  exact (congrArg (· ≫ _) (v.includeZero_nat (f.app O))).trans (assoc ..)

lemma zigzagUnder_of_weakEquiv {Z X : Bisimplicial C}
    (a : Z ⟶ X) (wa : WeakEq ((iteratedRealization T).map a))
    {z : corner X ⟶ corner Z}
    (ha : z ≫ (a.app O).app O = 𝟙 _) :
    ZigzagUnder (z ≫ v.includeCorner Z) (v.includeCorner X) :=
  .step _ wa (by rw [assoc, v.includeCorner_nat, ←assoc, ha, id_comp])

lemma constFirst_zigzagUnder (X : HorizontalBar.SimplexOp ⥤ C) :
    ZigzagUnder (v.includeCorner (constFirst X)) (v.includeZero.app X) := by
  refine .step (T.map (SimplicialTotal.constantComparison T X) ≫ v.constantIso.app _) (.iso _) ?_
  rw [includeCorner, assoc]
  erw [includeZero_nat_assoc, v.includeZero_constantIso]
  exact (congrArg (_ ≫ ·) (comp_id _)).trans (comp_id _)

lemma constSecond_zigzagUnder (X : HorizontalBar.SimplexOp ⥤ C) :
    ZigzagUnder (v.includeCorner (constSecond X)) (v.includeZero.app X) := by
  refine .step (T.map (Functor.whiskerLeft X v.constantIso)) (.iso _) ?_
  erw [includeCorner, assoc, v.includeZero_nat, ←assoc]
  exact (congrArg (· ≫ _) (v.includeZero_constantIso (X.obj O))).trans (id_comp _)

lemma diagonal (X : Bisimplicial C) :
    ZigzagUnder (v.includeCorner X) (v.includeZero.app (Realization.diagonal X)) := by
  have d : ZigzagUnder (v.includeCorner (Diagonal.rowsOfConstant X)) (v.includeCorner X) :=
    .step ((iteratedRealization T).map (Diagonal.projectRows X)) (.iso _)
      ((v.includeCorner_nat _).trans (id_comp _))

  let z : corner X ⟶ corner (Diagonal.decalage X) :=
    (X.map (degeneracy (simplex 1))).app O
  have d1 : ZigzagUnder (z ≫ v.includeCorner _) (v.includeCorner (Diagonal.rowsOfConstant X)) :=
    v.zigzagUnder_of_weakEquiv (Diagonal.early X) (v.rows _ (Diagonal.rows X))
      (congrArg (fun f => f.app O) (degeneracy_face X (OrdinalSum.l (O).unop (O).unop).op))
  have d2 :
      ZigzagUnder (z ≫ v.includeCorner _) (v.includeCorner (constFirst (Realization.diagonal X))) :=
    v.zigzagUnder_of_weakEquiv (Diagonal.late X) (v.columns _ (Diagonal.columns X))
      (congrArg (fun f => f.app O) (degeneracy_face X (OrdinalSum.r (O).unop (O).unop).op))
  exact d.symm.trans <| d1.symm.trans <| d2.trans (v.constFirst_zigzagUnder _)

lemma turn (X : Bisimplicial C) : ZigzagUnder (v.includeCorner X) (v.includeCorner X.flip) := by
  have h :
      ZigzagUnder (v.includeZero.app (Realization.diagonal X)) (v.includeZero.app
          (Realization.diagonal X.flip)) :=
    .step (T.map (Diagonal.flipMap X)) (.iso _)
      ((v.includeZero_nat _).trans (id_comp _))
  exact (v.diagonal X).trans <| h.trans (v.diagonal X.flip).symm

lemma flip (X : HorizontalBar.SimplexOp ⥤ C) :
    ZigzagUnder (v.includeZero.app X) (v.includeZero.app (SimplexCategory.rev.op ⋙ X)) := by
  let Y := SimplexCategory.rev.op ⋙ X
  let F :=
    (Functor.whiskeringLeft HorizontalBar.SimplexOp HorizontalBar.SimplexOp C).obj
      SimplexCategory.rev.op
  let Z := Decalage.decalage X ⋙ F
  let a : Z ⟶ constSecond X := Functor.whiskerRight (Decalage.firstProjection X) F
  let b : Z ⟶ constFirst Y := Functor.whiskerRight (Decalage.secondProjection X) F

  let z : X.obj O ⟶ corner Z := X.map (degeneracy (simplex 1))
  have d1 : ZigzagUnder (z ≫ v.includeCorner _) (v.includeCorner (constSecond X)) :=
    v.zigzagUnder_of_weakEquiv a (v.rows _ (fun i => (Decalage.deformationRetract_firstProjection X i).reverse))
      (degeneracy_face X (OrdinalSum.l (O).unop (O).unop).op)
  have d2 : ZigzagUnder (z ≫ v.includeCorner _) (v.includeCorner (constFirst Y)) :=
    v.zigzagUnder_of_weakEquiv b (v.columns _ (fun j => Decalage.deformationRetract_secondProjection X j))
      (degeneracy_face X (OrdinalSum.r (O).unop (O).unop).op)
  exact (v.constSecond_zigzagUnder X).symm.trans <| d1.symm.trans <| d2.trans (v.constFirst_zigzagUnder _)

end VertexData
end Mark

noncomputable def algebraVertexData : VertexData functor where
  includeZero :=
          { app := includeZero
            naturality := fun _ _ f => (includeZero_map f).symm }
  constantIso := constantOut
  includeZero_constantIso P := (congrArg (· ≫ constantOut.app P) (includeZero_constant P)).trans (constantIn_base _)
  rows f hf :=
    homotopical (f := Functor.whiskerRight f functor) fun i => calibrated.deformationRetract (hf i)
  columns f hf := by
    rw [← (WeakEq.iso (augmentedResolution.switch.app _)).left,
        augmentedResolution.switch.naturality]
    exact (WeakEq.iso _).comp <|
      homotopical (f := Functor.whiskerRight ((flipFunctor ..).map f) functor)
        fun j => calibrated.deformationRetract (hf j)

noncomputable abbrev vertexFunctor (A B : BarAlgebra) :=
  (Functor.whiskeringRight HorizontalBar.SimplexOp _ _).obj (Bimodule.eval A B 0 0)

noncomputable def vertexData (A B : BarAlgebra) : VertexData (bimoduleFunctor A B) where
  includeZero := {
    app := includeBimoduleZero
    naturality := fun _ _ f => Bimodule.HomOver.ext fun l r =>
      (over_includeBimoduleZero (DiagramMapOver.ofNat f) l r).symm }
  constantIso := base A B
  includeZero_constantIso P := Bimodule.HomOver.ext fun l r => algebraVertexData.includeZero_constantIso (P.obj l r)
  rows f hf :=
    algebraVertexData.rows (Functor.whiskerRight f (vertexFunctor A B))
      (fun i => (hf i).map (Bimodule.eval A B 0 0))
  columns f hf :=
    algebraVertexData.columns (Functor.whiskerRight f (vertexFunctor A B))
      (fun i => (hf i).map (Bimodule.eval A B 0 0))

end

end OAI.CategoryTheory.HorizontalBar.Realization

/-! Suppose given a family of grafts with one side constant. Realizing the family gives a graft
of that side with the realization of the other. -/

namespace OAI.CategoryTheory.HorizontalBar.Realization

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG DG.SimplicialTotal
open scoped Whiskering DG.Ho
open Functor.LaxMonoidal

attribute [local irreducible] functor

variable {A B C A' B' : BarAlgebra}

abbrev BisimplicialBimodule (A C : BarAlgebra) :=
  HorizontalBar.SimplexOp ⥤ HorizontalBar.SimplexOp ⥤ Bimodule A C

/-- Realize in the first direction. -/
abbrev realizeFirst (Z : BisimplicialBimodule A C) := Z.flip ⋙ bimoduleFunctor A C

variable {M : Bimodule A B} {N : Bimodule B.rev C}
    {X : SimplicialBimodule A B} {Y : SimplicialBimodule B.rev C} {Z : BisimplicialBimodule A C}
    (d : BarFamily X Y Z)
    (a : RealizationModel X M) (b : RealizationModel Y N)
    {n : ℕ}

namespace RealizeFamily

noncomputable def degreewiseCut (l r i j) (h : i+j = n) :
    row (Z.flip.obj (simplex n)) l r ⟶
      row X l i ⊗ row Y j r where
  app p := (d.presentation p).cut l r i j h
  naturality _ _ f := d.preservesCuts f l r i j h

variable [∀ l i j r, Invertible (tensorComparisonMap (a.comparison l i) (b.comparison j r))]

noncomputable def cut (l r i j) (h : i+j = n) :
    ((realizeFirst Z).obj (simplex n)).obj l r ⟶ M.obj l i ⊗ N.obj j r :=
  inducedMap (identityComparison _) (tensorComparisonMap (a.comparison l i) (b.comparison j r))
    (degreewiseCut d l r i j h)

lemma cut_compatible (l r i j) (h : i+j = n) :
    CompatibleMap (identityComparison (row (Z.flip.obj (simplex n)) l r))
      (tensorComparisonMap (a.comparison l i) (b.comparison j r)) (cut d a b l r i j h)
      (fun p => (d.presentation p).cut l r i j h) :=
  CompatibleMap.inducedMap _ _ (degreewiseCut d l r i j h)

end RealizeFamily

section

open RealizeFamily

variable [∀ l i j r, Invertible (tensorComparisonMap (a.comparison l i) (b.comparison j r))]
variable [∀ l i j r W,
  Invertible (tensorComparisonMap (a.comparison l i) (tensorComparisonMap (Realization.constantComparison W) (b.comparison j r)))]

noncomputable def realizeFamily : BarPresentation M N (realizeFirst Z) where
  cut := RealizeFamily.cut d a b
  weakEq l r i j h := (cut_compatible d a b l r i j h).weakEq (fun p => (d.presentation p).weakEq l r i j h)
  match_cut l r i t j s s' hs hs' h k :=
    ((cut_compatible d a b l r s j h).seq <|
      (((a.right l).split i t hs).tensorRight _).seq (.alpha ..)).unique
      ((cut_compatible d a b l r i s' k).seq ((((b.left r).split j t hs').seq (.braid ..)).tensorLeft _))
      fun p => (d.presentation p).match_cut l r i t j s s' hs hs' h k

  move := by
    intro l r n m i j i' j' f u v s
    exact ((CompatibleMap.map ((DiagramMapOver.ofNat (Z.flip.map f.toHom)).eval l r)).seq
        (cut_compatible d a b l r i' j' s.tgt)).unique
      ((cut_compatible d a b l r i j s.src).seq <|
        ((a.right l).act u).pair ((b.left r).act v))
      fun p => (d.presentation p).move l r s
  actL := by
    intro l l' n f r i j h
    exact ((ModuleOperations.compatibleMapAct (swapDiagram (Z.flip.obj (simplex n))) r f).seq
        (cut_compatible d a b l' r i j h)).unique
      ((cut_compatible d a b l r i j h).seq (((a.left i).act f).tensorRight _))
      fun p => (d.presentation p).actL f r i j h
  actR := by
    intro r r' n f l i j h
    exact ((ModuleOperations.compatibleMapAct (Z.flip.obj (simplex n)) l f).seq
        (cut_compatible d a b l r' i j h)).unique
      ((cut_compatible d a b l r i j h).seq (((b.right j).act f).tensorLeft _))
      fun p => (d.presentation p).actR f l i j h
  splitL := by
    intro n l s t r i j e h
    exact ((ModuleOperations.compatibleMapSplit (swapDiagram (Z.flip.obj (simplex n))) r s t e).seq
        ((cut_compatible d a b s r i j h).tensorRight _)).unique
      ((cut_compatible d a b l r i j h).seq <|
        (((a.left i).split s t e).tensorRight _).seq <|
        (CompatibleMap.alpha ..).seq <|
          ((CompatibleMap.braid ..).tensorLeft _).seq (.back ..))
      fun p => (d.presentation p).splitL s t r i j e h

  splitR := by
    intro n r l s t i j e h
    exact ((ModuleOperations.compatibleMapSplit (Z.flip.obj (simplex n)) l s t e).seq
        ((cut_compatible d a b l s i j h).tensorRight _)).unique
      ((cut_compatible d a b l r i j h).seq <|
        (((b.right j).split s t e).tensorLeft _).seq (.back ..))
      fun p => (d.presentation p).splitR l s t i j e h

lemma realizeFamily_includeBimoduleZero (l r i j) (h : i+j = n)
    {u v} (hu : CompatibleAtZero (a.comparison l i) u) (hv : CompatibleAtZero
        (b.comparison j r) v) :
    includeZero (row (Z.flip.obj (simplex n)) l r) ≫ (realizeFamily d a b).cut l r i j h =
      (d.presentation (simplex 0)).cut l r i j h ≫ (u ⊗ₘ v) :=
  (cut_compatible d a b l r i j h).includeBimoduleZero (includeZeroIdentityComparison _)
    (hu.pair hv)

end

variable {X : SimplicialBimodule A B} {Y : SimplicialBimodule A' B'}

lemma RespectsOperations.extTensor {l : ℕ} {x y} {L : ModuleAction B x} {L' : ModuleAction B' y}
    {u v}
    (p : RespectsOperations X l L u) (q : RespectsOperations Y l L' v) :
    RespectsOperations (Bimodule.extTensorDiagram X Y) l (L.extTensor L')
      (fun i => (tensorComparisonMap (u i) (v i) :)) where
  act f := ((p.act f).pair (q.act f) :)
  split i j h := by
    have e := ((p.split i j h).pair (q.split i j h)).seq <|
        (CompatibleMap.interchange ..).seq ((CompatibleMap.of_tensorConstant ..).tensorLeft _)
    exact e.adjust
      (by rw [whiskerLeft_id, comp_id]; rfl)
      (fun _ => by erw [whiskerLeft_id, comp_id]; try rfl)

noncomputable def RealizationModel.extTensorTransfer {M N P}
    (p : RealizationModel X M) (q : RealizationModel Y N) (r : RealizationModel
        (Bimodule.extTensorDiagram X Y) P)
    (u : ∀ i j, M.obj i j ⊗ N.obj i j ⟶ P.obj i j)
    (hu : ∀ i j, CompatibleMap (tensorComparisonMap (p.comparison i j) (q.comparison i j))
        (r.comparison i j)
      (u i j) (fun _ => 𝟙 _)) :
    M.extTensor N ⟶ P where
  app := u
  right l := ((p.right l).extTensor (q.right l)).respectsAction (r.right l)
    (fun _ => ModuleAction.RespectsAction.id _) (hu l)
  left j := ((p.left j).extTensor (q.left j)).respectsAction (r.left j)
    (fun _ => ModuleAction.RespectsAction.id _) (hu · j)

variable (X Y)

noncomputable def tensorComparison :
    (realizeBimodule X).extTensor (realizeBimodule Y) ⟶ realizeBimodule
      (Bimodule.extTensorDiagram X Y) :=
  (realizationModel X).extTensorTransfer (realizationModel Y) (realizationModel
      (Bimodule.extTensorDiagram X Y))
    (fun l r => (μ functor (row X l r) (row Y l r) :))
    (fun l r => (CompatibleMap.tensorConstraint (row X l r) (row Y l r) :))

lemma weakEq_tensorComparison : WeakEq (tensorComparison X Y) :=
  weakEq_tensorConstraint (row X 0 0) (row Y 0 0)

end

end OAI.CategoryTheory.HorizontalBar.Realization
