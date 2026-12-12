import OAI.CategoryTheory.DG.DGModule.ProjectivelyCofibrant
import OAI.CategoryTheory.DG.FreeBarResolution
import OAI.CategoryTheory.DG.SimplicialTotal.AlexanderWhitney

/-!
Totalizing the free simplicial bar construction gives a homotopically projective oplax monoidal
resolution.
-/

namespace OAI.CategoryTheory.DG.BarResolution.WeightedColimit

noncomputable section

open _root_.CategoryTheory Category Limits Opposite SimplicialTotal

set_option backward.isDefEq.respectTransparency false

variable {I : Type} [SmallCategory I] {C D : Type*} [Category* C] [Category* D]
  (T : Iᵒᵖ ⥤ C ⥤ D)

def stage (X : I ⥤ C) : TwistedArrow I ⥤ D where
  obj s := (T.obj (op s.j)).obj (X.obj s.i)
  map {s t} f := (T.obj _).map (X.map f.l) ≫ (T.map f.r.op).app _
  map_id s := by
    change (T.obj _).map (X.map (𝟙 _)) ≫ (T.map (𝟙 _)).app _ = _
    simp only [CategoryTheory.Functor.map_id, id_comp, NatTrans.id_app]
  map_comp f g := by
    change (T.obj _).map (X.map (_ ≫ _)) ≫ (T.map (f.r.op ≫ g.r.op)).app _ = _
    rw [X.map_comp, T.map_comp, NatTrans.comp_app, Functor.map_comp, assoc, assoc,
      NatTrans.naturality_assoc]

def stageMap : (I ⥤ C) ⥤ TwistedArrow I ⥤ D where
  obj := stage T
  map f := {
    app s := (T.obj (op s.j)).map (f.app s.i)
    naturality := fun s t g => by
      dsimp only [stage]

      rw [assoc, ← NatTrans.naturality, ← Functor.map_comp_assoc, f.naturality,
        Functor.map_comp, assoc] }
  map_id _ := NatTrans.ext (funext fun _ => CategoryTheory.Functor.map_id _ _)
  map_comp _ _ := NatTrans.ext (funext fun _ => Functor.map_comp ..)

variable [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]
    [∀ i, PreservesColimitsOfSize.{0, 0} (T.obj i)]

def weightedColimit : (I ⥤ C) ⥤ D := stageMap T ⋙ colim

instance : PreservesColimitsOfSize.{0, 0} (stageMap T) := by
  apply preservesColimits_of_evaluation
  intro s
  have : PreservesColimitsOfSize.{0, 0} ((evaluation I C).obj s.i) := ⟨@fun _ _ => inferInstance⟩
  exact inferInstanceAs (PreservesColimitsOfSize.{0, 0}
    ((evaluation I C).obj s.i ⋙ T.obj (op s.j)))

instance : PreservesColimitsOfSize.{0, 0} (weightedColimit T) := by
  unfold weightedColimit; infer_instance

variable (i : I)

def freeDiagram (x : C) := stage T ((evaluationLeftAdjoint C i).obj x)

variable (x : C)

def cell (s : TwistedArrow I) (f : i ⟶ s.i) :
    (T.obj (op s.j)).obj x ⟶ (freeDiagram T i x).obj s :=
  (T.obj _).map (Sigma.ι (fun _ => x) f)

omit [HasColimitsOfSize.{0, 0, v_2, u_2} D] [∀ (i : Iᵒᵖ), PreservesColimitsOfSize.{0, 0, v_1, v_2,
      u_1, u_2} (T.obj i)] in
@[reassoc]
lemma cell_map {s t : TwistedArrow I} (g : s ⟶ t) (f : i ⟶ s.i) :
    cell T i x s f ≫ (freeDiagram T i x).map g =
      (T.map g.r.op).app x ≫ cell T i x t (f ≫ g.l) := by
  unfold cell freeDiagram
  dsimp only [stage, evaluationLeftAdjoint]
  rw [← Functor.map_comp_assoc, Sigma.ι_comp_desc, NatTrans.naturality]

def head : (T.obj (op i)).obj x ⟶
    (weightedColimit T).obj ((evaluationLeftAdjoint C i).obj x) :=
  cell T i x (TwistedArrow.point i) (𝟙 i) ≫ colimit.ι (freeDiagram T i x) (TwistedArrow.point i)

def cellColim (s : TwistedArrow I) :
    IsColimit (Cofan.mk _ (cell T i x s)) :=
  isColimitOfHasCoproductOfPreservesColimit (T.obj (op s.j))
    (fun _ : i ⟶ s.i => x)

lemma inverse :
    ∃ v : colimit (freeDiagram T i x) ⟶ (T.obj (op i)).obj x, head T i x ≫ v = 𝟙 _ := by
  let k (s : TwistedArrow I) (f : i ⟶ s.i) :=
    (T.map (f ≫ s.mid).op).app x
  let u s : (freeDiagram T i x).obj s ⟶ (T.obj (op i)).obj x :=
    (cellColim T i x s).desc (Cofan.mk _ (k s))
  have e s f : cell T i x s f ≫ u s = k s f :=
    (cellColim T i x s).fac _ ⟨f⟩
  let c : Cocone (freeDiagram T i x) :=
    { pt := _
      ι := {
        app := u
        naturality := fun s t g => by
          rw [Functor.const_obj_map]
          refine Eq.trans ?_ (comp_id _).symm
          refine (cellColim T i x s).hom_ext (fun ⟨f⟩ => ?_)
          change cell T i x s f ≫ _ = cell T i x s f ≫ u s
          rw [cell_map_assoc, e, e]
          unfold k
          rw [← NatTrans.comp_app, ← T.map_comp,
            ← op_comp, assoc, assoc, g.w] } }
  refine ⟨colimit.desc _ c, ?_⟩
  unfold head
  rw [assoc, colimit.ι_desc]
  change _ ≫ u _ = _
  rw [e]
  simp [k, TwistedArrow.point]

omit [∀ (i : Iᵒᵖ), PreservesColimitsOfSize.{0, 0, v_1, v_2, u_1, u_2} (T.obj i)] in
@[reassoc]
lemma point (j : I) (f : i ⟶ j) :
    cell T i x (TwistedArrow.point j) f ≫ colimit.ι (freeDiagram T i x) (TwistedArrow.point j) =
    (T.map f.op).app x ≫ head T i x := by
  let s : TwistedArrow I := ⟨_, _, f⟩
  have h := congrArg (cell T i x s (𝟙 i) ≫ ·)
    ((colimit.w (freeDiagram T i x) s.right).trans (colimit.w _ s.left).symm)
  rw [cell_map_assoc, cell_map_assoc] at h
  dsimp only [TwistedArrow.right, TwistedArrow.left] at h
  simpa [head, s, TwistedArrow.point] using h

instance : IsIso (head T i x) := by
  have : Epi (head T i x) := by
    constructor
    intro Z a b h
    apply TwistedArrow.ext (colimit.isColimit (freeDiagram T i x))
    intro j
    refine (cellColim T i x _).hom_ext (fun ⟨f⟩ => ?_)
    change cell T i x (TwistedArrow.point j) f ≫ colimit.ι _ _ ≫ _ =
      cell T i x (TwistedArrow.point j) f ≫ colimit.ι _ _ ≫ _
    rw [point_assoc, point_assoc, h]
  obtain ⟨v, e⟩ := inverse T i x
  refine ⟨v, e, ?_⟩
  rw [← cancel_epi (head T i x), ← assoc, e, id_comp, comp_id]

open MorphismProperty

lemma preservesCof [HasCofFactorization C] [HasCofFactorization D]
    (h : ∀ i, PreservesCof (T.obj i)) :
    PreservesCof (weightedColimit T) := by
  refine preservesCof_hoDiagram (PreservesConnectedColimits.of_preserves _) (fun i x y f hf => ?_)
  let g := (weightedColimit T).map ((evaluationLeftAdjoint C i).map f)
  change cof D g
  let e : CategoryTheory.Arrow.mk ((T.obj (op i)).map f) ≅ CategoryTheory.Arrow.mk g :=
    Arrow.isoMk (asIso (head T i x)) (asIso (head T i y)) (by
      change head T i x ≫ g = (T.obj (op i)).map f ≫ head T i y
      unfold head
      change (_ ≫ colimit.ι ((stageMap T).obj _) _) ≫
        colim.map ((stageMap T).map ((evaluationLeftAdjoint C i).map f)) = _
      rw [assoc, colimit.ι_map]
      dsimp only [cell, stageMap, evaluationLeftAdjoint]
      rw [← Functor.map_comp_assoc, Sigma.ι_comp_desc, Functor.map_comp, assoc]
      rfl)
  exact ((cof D).arrow_mk_iso_iff e).mp ((h _).map hf)

end

end OAI.CategoryTheory.DG.BarResolution.WeightedColimit

/-! Pointwise totalization on modules. -/

namespace OAI.CategoryTheory.DG.BarResolution

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

namespace TotalRepDiagram

open SimplicialTotal DGModule Grassmann Opposite

variable {A : DG.DGCat} (M : SimplexOp ⥤ DGModule A)

abbrev fiber (a) := M ⋙ ev a

abbrev F := M ⋙ tensored

local instance (i : SimplexOp) : PreservesColimits ((F M).obj i) :=
  inferInstanceAs (PreservesColimits (tensored.obj (M.obj i)))

abbrev weightedDiagram := WeightedColimit.stage (F M) standardChains

def fiberIso (a) : weightedDiagram M ⋙ ev a ≅ coendDiagram.obj (fiber M a) :=
  NatIso.ofComponents (fun s => β_ _ _) (fun {s t} f => by
    let l := standardChains.map f.l
    let r := (fiber M a).map f.r.op
    change ((_ ◁ₘ l) ≫ (r ▷ₘ _)) ≫ (β_ _ _).hom = (β_ _ _).hom ≫ (l ⊗ₘ r)
    rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
      id_comp, comp_id]
    exact BraidedCategory.braiding_naturality ..)

def fiberCocone (a) : Cocone (weightedDiagram M ⋙ ev a) :=
  (Cocone.precompose (fiberIso M a).hom).obj (colimit.cocone _)

def fiberIsColimit (a) : IsColimit (fiberCocone M a) :=
  (IsColimit.precomposeHomEquiv (fiberIso M a) _).symm (colimit.isColimit _)

def repCocone : Cocone (weightedDiagram M) :=
  Colimit.cocone _ (fiberIsColimit M)

@[implicit_reducible]
def total : DGModule A where
  C a := realize.obj (fiber M a)
  act := (repCocone M).pt.act
  assoc' := (repCocone M).pt.assoc'
  unit := (repCocone M).pt.unit

lemma hp_total (h : ∀ i, (M.obj i).ProjectivelyCofibrant) : (total M).ProjectivelyCofibrant :=
  ProjectivelyCofibrant.transfer ((colimit.isColimit (weightedDiagram M)).coconePointUniqueUpToIso
    (Colimit.isColimit _ (fiberIsColimit M)))
    ((free_iff _).mp
      ((WeightedColimit.preservesCof (F M) (fun i => preservesCof_tensored (h i))).cofibrant cofibrant_standardChains))

def ι (i) :
    tensorChain (M.obj (op i)) (standardChains.obj i) ⟶ total M :=
  (repCocone M).ι.app (TwistedArrow.point i)

lemma ι_weightMap (i a m w) :
    Grassmann.send (ι M i) a (pair m w) = generator (fiber M a) w m := by
  change map ((β_ _ _).hom ≫ coendIncl (fiber M a) i) _ = _
  rw [Grassmann.map_comp, map_braiding]; rfl

lemma act_weightMap {a b} (x : GrassmannHom A a b) {i} (w : Grassmann (standardChains.obj i)) (m) :
    act (total M) x (generator (fiber M a) w m) =
      generator (fiber M b) w (act (M.obj (op i)) x m) := by
  rw [← ι_weightMap, ← send_act, act_tensorChain, ι_weightMap]

end TotalRepDiagram

end

end OAI.CategoryTheory.DG.BarResolution

/-! Operations on totalized modules. -/

namespace OAI.CategoryTheory.DG.BarResolution

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains

set_option backward.isDefEq.respectTransparency false

open Category

namespace TotalRepDiagram

open SimplicialTotal DGModule Grassmann Opposite Functor.OplaxMonoidal

variable {A B : DG.DGCat}
variable (M : SimplexOp ⥤ DGModule A) (N : SimplexOp ⥤ DGModule B)

attribute [local irreducible] splitGenerator generator realize constAug

def along (f : A ⟶ B)
    (k : ∀ a, fiber M a ⟶ fiber N (f.obj a))
    (u : ∀ i, M.obj i ⟶ restrict f (N.obj i))
    (h : ∀ i a, (k a).app i = (ev a).map (u i)) :
    total M ⟶ restrict f (total N) :=
  Grassmann.assemble (fun a => realize.map (k a)) (by
    intro a b x
    refine generator_ext (by fun_prop) (by fun_prop) ?_
    intro i w m
    rw [act_restrict, act_weightMap, map_generator, map_generator, act_weightMap, h, h, map_send,
      send_over_act]; rfl)

def augment (R : DGModule A)
    (k : ∀ a, fiber M a ⟶ constDiagram.obj (R.C a))
    (u : ∀ i, M.obj i ⟶ R)
    (h : ∀ i a, (k a).app i = (ev a).map (u i)) :
    total M ⟶ R :=
  Grassmann.assemble (fun a => realize.map (k a) ≫ constAug.app _) (by
    intro a b x
    refine generator_ext (by fun_prop) (by fun_prop) ?_

    intro i w m
    rw [act_weightMap, map_comp, map_comp, map_generator, map_generator, constant_generator,
        constant_generator,
      h, h, map_send, send_act]
    generalize map (aug _) w = t
    revert t
    refine unitVec_ext (by fun_prop) (by fun_prop) ?_
    rw [map_leftUnitor, map_leftUnitor]; rfl)

variable {p q : (A ⊗ B).Obj}

abbrev tensorFibers (p : (A ⊗ B).Obj) :=
  fiber M p.1 ⊗ fiber N p.2

abbrev oplaxTensor (p : (A ⊗ B).Obj) :=
  δ realize (fiber M p.1) (fiber N p.2)

private lemma act_pair {P : DGModule A} {Q : DGModule B}
    {a a'} {b b'} (x : GrassmannHom A a a') (y : GrassmannHom B b b')
    (m : GrassmannFiber P a) (n : GrassmannFiber Q b) :
    act (externalTensor P Q) (tensorHom x y) (pair m n) =
      pair (act P x m) (act Q y n) :=
  act_externalPair ..

lemma act_fork {i} (w : Grassmann (standardChains.obj i)) (x : GrassmannHom (A ⊗ B) p q)
    (v : GrassmannFiber (externalTensor (M.obj (op i)) (N.obj (op i))) p) :
    map (oplaxTensor M N q) (generator (tensorFibers M N q) w
      (act (externalTensor (M.obj _) (N.obj _)) x v)) =
      act (externalTensor (total M) (total N)) x
        (map (oplaxTensor M N p) (generator (tensorFibers M N p) w v)) := by
  have h (r) : EvenLinear (fun v => map (oplaxTensor M N r) (generator (tensorFibers M N r) w v)) :=
    (evenLinear_map _).comp (evenLinear_generator_x _)
  revert x
  refine Grassmann.tensorHom_ext ((h q).comp (evenLinear_act_left v)) (by fun_prop) ?_
  intro x y
  revert v
  refine Grassmann.pair_ext ((h q).comp (evenLinear_act_right ..))
    ((evenLinear_act_right ..).comp (h p)) ?_
  intro m n
  unfold oplaxTensor tensorFibers
  rw [act_pair, map_δ_generator, map_δ_generator]

  generalize map (awDiagonal _) w = z
  revert z
  refine Grassmann.pair_ext (by fun_prop) ((evenLinear_act_right ..).comp
      (evenLinear_splitGenerator ..)) ?_
  intro u v
  rw [splitGenerator_pair, splitGenerator_pair, act_pair, act_weightMap, act_weightMap]

def tensorComponent (Z : SimplexOp ⥤ DGModule (A ⊗ B))
    (k : ∀ p, fiber Z p ⟶ tensorFibers M N p)
    (u : ∀ i, Z.obj i ⟶ externalTensor (M.obj i) (N.obj i))
    (h : ∀ i p, (k p).app i = (ev p).map (u i)) :
    total Z ⟶ externalTensor (total M) (total N) :=
  Grassmann.assemble (fun p => realize.map (k p) ≫ oplaxTensor M N p) (by
    intro p q x
    refine generator_ext (by fun_prop) (by fun_prop) ?_
    intro i w m
    rw [act_weightMap, map_comp, map_comp, map_generator, map_generator, h, h, map_send, send_act]
    exact act_fork ..)

end TotalRepDiagram

end

end OAI.CategoryTheory.DG.BarResolution

/-! Totalization yields a frame. -/

namespace OAI.CategoryTheory.DG.BarResolution

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

namespace TotalLift

open SimplicialTotal TotalRepDiagram Functor.OplaxMonoidal

noncomputable def atX (X : TotalRep) : OplaxLift ⥤ DGModule X.base where
  obj s := s.M X
  map f := f.module X
  map_id _ := rfl
  map_comp _ _ := rfl

variable (S : SimplexOp ⥤ OplaxLift) {X Y : TotalRep}

noncomputable abbrev repDiagram (X) := S ⋙ atX X

noncomputable abbrev fiber (X a) := TotalRepDiagram.fiber (repDiagram S X) a

noncomputable def mapPiece (f : X ⟶ Y) (a) :
    TotalLift.fiber S X a ⟶ TotalLift.fiber S Y (mapIndex f a) where
  app i := (S.obj i).mapPiece f a
  naturality _ _ g := ((S.map g).comm f a).symm

noncomputable def unitComponent : TotalLift.fiber S (𝟙_ TotalRep) () ⟶ 𝟙_ _ where
  app i := (S.obj i).unitComponent
  naturality _ _ g := (S.map g).unitComponent

noncomputable def tensorComponent (X Y a b) :
    TotalLift.fiber S (X ⊗ Y) (a, b) ⟶ TotalLift.fiber S X a ⊗ TotalLift.fiber S Y b where
  app i := (S.obj i).tensorComponent X Y a b
  naturality _ _ g := (S.map g).tensorComponent X Y a b

noncomputable def liftData : Data where
  M X := total (repDiagram S X)
  map f := along _ _ _ (mapPiece S f) (fun i => (S.obj i).map f) (fun _ _ => rfl)
  unit := TotalRepDiagram.augment _ _ (fun _ => unitComponent S) (fun i => (S.obj i).unit) (fun _ _ => rfl)

  pair X Y :=
    TotalRepDiagram.tensorComponent _ _ _ (fun p => TotalLift.tensorComponent S X Y p.1 p.2)
      (fun i => (S.obj i).pair X Y) (fun _ _ => rfl)

noncomputable abbrev totalObj (X a) := realize.obj (TotalLift.fiber S X a)

noncomputable abbrev totalMap (f : X ⟶ Y) (a) := realize.map (mapPiece S f a)

noncomputable abbrev totalUnit := realize.map (unitComponent S) ≫ η realize

noncomputable abbrev totalTensor (X Y a b) :=
  realize.map (TotalLift.tensorComponent S X Y a b) ≫ δ realize _ _

attribute [local irreducible] realize

lemma id (X a) : totalMap S (𝟙 X) a = 𝟙 _ := by
  have : mapPiece S (𝟙 X) a = 𝟙 _ :=
    NatTrans.ext (funext fun i => (S.obj i).id X a)
  rw [totalMap, this, realize.map_id]

variable {Z : TotalRep}

lemma comp (f : X ⟶ Y) (g : Y ⟶ Z) (a) :
    totalMap S (f ≫ g) a = totalMap S f a ≫ totalMap S g (mapIndex f a) := by
  unfold totalMap
  rw [← realize.map_comp]
  exact congrArg realize.map (NatTrans.ext (funext fun i => (S.obj i).comp f g a))

lemma natural {X' Y'} (f : X ⟶ X') (g : Y ⟶ Y') (a b) :
    totalTensor S X Y a b ≫ (totalMap S f a ⊗ₘ totalMap S g b) =
      totalMap S (f ⊗ₘ g) (a, b) ≫ totalTensor S X' Y' (mapIndex f a) (mapIndex g b) := by
  unfold totalMap totalTensor
  rw [assoc, δ_natural, ← realize.map_comp_assoc, ← realize.map_comp_assoc]
  congr 2
  exact NatTrans.ext (funext fun i => (S.obj i).natural f g a b)

lemma left (X a) :
    (λ_ (totalObj S X a)).inv =
      totalMap S (λ_ X).inv a ≫ totalTensor S (𝟙_ TotalRep) X () a ≫ totalUnit S ▷ₘ _ := by
  unfold totalObj totalMap totalTensor totalUnit
  rw [oplax_left_unitality, comp_whiskerRight, assoc, δ_natural_left_assoc,
    ← realize.map_comp_assoc, ← realize.map_comp_assoc]
  congr 2
  exact NatTrans.ext (funext fun i => (S.obj i).left X a)

lemma right (X a) :
    (ρ_ (totalObj S X a)).inv =
      totalMap S (ρ_ X).inv a ≫ totalTensor S X (𝟙_ TotalRep) a () ≫ _ ◁ₘ totalUnit S := by
  unfold totalObj totalMap totalTensor totalUnit
  rw [oplax_right_unitality, MonoidalCategory.whiskerLeft_comp, assoc,
    δ_natural_right_assoc, ← realize.map_comp_assoc, ← realize.map_comp_assoc]
  congr 2
  exact NatTrans.ext (funext fun i => (S.obj i).right X a)

lemma triple (X Y Z a b c) :
    totalTensor S (X ⊗ Y) Z (a, b) c ≫ totalTensor S X Y a b ▷ₘ _ ≫ (α_ _ _ _).hom =
      totalMap S (α_ X Y Z).hom ((a, b), c) ≫
        totalTensor S X (Y ⊗ Z) a (b, c) ≫ _ ◁ₘ totalTensor S Y Z b c := by
  unfold totalMap totalTensor
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    assoc, assoc, assoc, δ_natural_left_assoc, δ_natural_right_assoc,
    oplax_associativity]
  rw [← realize.map_comp_assoc, ← realize.map_comp_assoc,
    ← realize.map_comp_assoc, ← realize.map_comp_assoc]
  congr 2
  rw [assoc, assoc]
  exact NatTrans.ext (funext fun i => (S.obj i).assoc X Y Z a b c)

noncomputable def oplaxLift : OplaxLift where
  toData := liftData S
  id := id S
  comp := comp S
  natural := natural S
  left := left S
  right := right S
  assoc := triple S

variable {S} {t : OplaxLift} (k : S ⟶ (Functor.const SimplexOp).obj t)

noncomputable def leg (X a) :
    TotalLift.fiber S X a ⟶ constDiagram.obj (t.fiberObj X a) where
  app i := (k.app i).app X a
  naturality _ _ g := congrArg (fun f => OplaxLift.FiberMap.app (OplaxLift.Hom.toFiberMap f) X a)
    (k.naturality g)

noncomputable abbrev fiberAugmentation (X a) : totalObj S X a ⟶ t.fiberObj X a :=
  realize.map (leg k X a) ≫ constAug.app _

noncomputable def proj (X) : (oplaxLift S).M X ⟶ t.M X :=
  TotalRepDiagram.augment _ _ (leg k X) (fun i => (k.app i).module X) (fun _ _ => rfl)

attribute [local irreducible] constAug

@[reassoc]
lemma const_map {A B : Cochain} (f : A ⟶ B) :
    constAug.app A ≫ f =
      realize.map (constDiagram.map f) ≫ constAug.app B :=
  (constAug.naturality f).symm

lemma fiberAugmentation_comm (f : X ⟶ Y) (a) :
    totalMap S f a ≫ fiberAugmentation k Y (mapIndex f a) = fiberAugmentation k X a ≫
      t.mapPiece f a := by
  unfold totalMap fiberAugmentation
  rw [assoc, const_map, ← realize.map_comp_assoc, ← realize.map_comp_assoc]
  congr 2
  exact NatTrans.ext (funext fun i => (k.app i).comm f a)

lemma fiberAugmentation_unitComponent :
    fiberAugmentation k (𝟙_ TotalRep) () ≫ t.unitComponent = totalUnit S := by
  unfold fiberAugmentation totalUnit
  rw [realize_η, assoc, const_map, ← realize.map_comp_assoc]
  congr 2
  exact NatTrans.ext (funext fun i => (k.app i).unitComponent)

lemma fiberAugmentation_tensorComponent (X Y a b) :
    fiberAugmentation k (X ⊗ Y) (a, b) ≫ t.tensorComponent X Y a b =
      totalTensor S X Y a b ≫ (fiberAugmentation k X a ⊗ₘ fiberAugmentation k Y b) := by
  unfold fiberAugmentation totalTensor
  rw [assoc, const_map, assoc, δ_aug, ← realize.map_comp_assoc, ← realize.map_comp_assoc]
  congr 2
  exact NatTrans.ext (funext fun i => (k.app i).tensorComponent X Y a b)

noncomputable def augmentation : oplaxLift S ⟶ t where
  app := fiberAugmentation k
  linear X := (proj k X).linear
  comm := fiberAugmentation_comm k
  unitComponent := fiberAugmentation_unitComponent k
  tensorComponent := fiberAugmentation_tensorComponent k

end TotalLift

end

end OAI.CategoryTheory.DG.BarResolution

/-! Existence of vertical oplax resolution. -/

namespace OAI.CategoryTheory.DG.BarResolution

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains

set_option backward.isDefEq.respectTransparency false

open Category

open Functor.OplaxMonoidal

lemma eta_iso {t : OplaxLift} (k : t ⟶ identityOplaxLift)
    (h : IsIso (k.module (𝟙_ TotalRep))) : IsIso (η t.functor) := by
  have eq : (TotalRep.fiber _).map (k.module (𝟙_ TotalRep)) = η t.functor :=
    k.transform_unit
  rw [← eq]
  infer_instance

namespace TotalLift

open SimplicialTotal

variable (t : OplaxLift)

attribute [local irreducible] realize constAug

open OplaxLift

noncomputable def base {S : SimplexOp ⥤ OplaxLift} {t : OplaxLift}
    (k : S ⟶ (Functor.const SimplexOp).obj t) :
    SimplicialObject.Augmented UnderlyingLift where
  left := S ⋙ forgetLinearity
  right := forgetLinearity.obj t
  hom :=
    { app := fun i => forgetLinearity.map (k.app i)
      naturality := fun _ _ f => congrArg forgetLinearity.map (k.naturality f) }

open SimplicialObject.Augmented

lemma base_leg {S : SimplexOp ⥤ OplaxLift}
    (k : S ⟶ (Functor.const SimplexOp).obj t) (X a) :
    leg k X a =
      (((whiskering _ _).obj (evaluation X a)).obj (base k)).hom :=
  NatTrans.ext (funext fun _ => rfl)

lemma general {S : SimplexOp ⥤ OplaxLift}
    (k : S ⟶ (Functor.const SimplexOp).obj t) (d : (base k).ExtraDegeneracy)
    (X a) : WeakEq (realize.map (leg k X a)) := by
  rw [base_leg]
  exact extra_weakEq (d.map (evaluation X a))

lemma leg_weakEq (X a) : WeakEq (realize.map (leg t.counit X a)) :=
  general t t.counit (freeExtension.extra t) X a

lemma augmentation_weakEq (X) : WeakEq ((augmentation t.counit).module X) :=
  fun a => (leg_weakEq t X a).comp (WeakEq.iso (constAug.app _))

lemma leg_iso : IsIso (leg t.counit (𝟙_ TotalRep) ()) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro i
  exact t.iso_counit i

lemma augmentation_iso : IsIso ((augmentation t.counit).module (𝟙_ TotalRep)) := by
  have := leg_iso t
  rw [DGModule.iso_iff]
  rintro ⟨⟩
  change IsIso (realize.map (leg t.counit (𝟙_ TotalRep) ()) ≫ constAug.app _)
  infer_instance

lemma hp (X) : ((oplaxLift t.bars).M X).ProjectivelyCofibrant :=
  TotalRepDiagram.hp_total (repDiagram t.bars X) (fun i => t.hp_bars i X)

end TotalLift

open TotalLift

noncomputable def resolution : Resolution where
  oplaxLift := oplaxLift identityOplaxLift.bars
  augmentation := augmentation identityOplaxLift.counit
  hp := hp identityOplaxLift
  weakEq_module := augmentation_weakEq identityOplaxLift
  iso_eta := eta_iso _ (augmentation_iso identityOplaxLift)

end

end OAI.CategoryTheory.DG.BarResolution
