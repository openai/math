import OAI.CategoryTheory.DG.SimplicialTotal.HomotopyInvariance

/-!
We compare the two orders of realization of a bisimplicial complex and their monoidal structures.
-/

/-! Interchange for (candidate) realization functors. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

variable {I C : Type*} [Category* I] [Category* C]
variable (T : (I ⥤ C) ⥤ C)

abbrev realizeRows := (Functor.whiskeringRight I (I ⥤ C) C).obj T

abbrev iteratedRealization := realizeRows T ⋙ T

/-- Constant in the first slot. -/
abbrev constFirst (X : I ⥤ C) := (Functor.const I).obj X

/-- Constant in the second slot. -/
abbrev constSecond (X : I ⥤ C) := (constFirst X).flip

def constantComparison (X : I ⥤ C) : constFirst X ⋙ T ⟶ (Functor.const I).obj (T.obj X) where
  app _ := 𝟙 _
  naturality _ _ f := by
    change T.map (𝟙 X) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [T.map_id]

instance (X : I ⥤ C) : IsIso (constantComparison T X) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun _ => IsIso.id _)

structure Interchange where
  base : Functor.const I ⋙ T ⟶ 𝟭 C
  base_iso : IsIso base
  switch : iteratedRealization T ⟶ flipFunctor I I C ⋙ iteratedRealization T
  double (X) : switch.app X ≫ switch.app X.flip = 𝟙 _
  edge (X : I ⥤ C) :

    switch.app (constFirst X) ≫ T.map (Functor.whiskerLeft X base) =
      T.map (constantComparison T X) ≫ base.app (T.obj X)

attribute [instance] Interchange.base_iso

variable {T} (d : Interchange T)

instance : IsIso d.switch :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun X =>
    ⟨d.switch.app X.flip, d.double X, d.double X.flip⟩

open Functor.LaxMonoidal

def Interchange.Multiplicative [MonoidalCategory C] [T.LaxMonoidal] : Prop :=
  ∀ X Y : I ⥤ I ⥤ C,
    μ (iteratedRealization T) X Y ≫ d.switch.app (X ⊗ Y) =
      (d.switch.app X ⊗ₘ d.switch.app Y) ≫ μ (iteratedRealization T) X.flip Y.flip

end

/-! Interchange for chain totalization. -/

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

open Grassmann

attribute [local irreducible] generator realize

variable {X Y : SimplexOp ⥤ SimplexOp ⥤ Cochain}
  {i j : SimplexCategory}

abbrev doubleGenerator (X : SimplexOp ⥤ SimplexOp ⥤ Cochain)
    (u : Grassmann (standardChains.obj i)) (v : Grassmann (standardChains.obj j))
    (x : Grassmann ((X.obj (op i)).obj (op j))) :
    Grassmann ((iteratedRealization realize).obj X) :=
  generator (X ⋙ realize) u (generator (X.obj _) v x)

lemma doubleGenerator_ext {Z} {f g : Grassmann ((iteratedRealization realize).obj X) → Grassmann Z}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ i j (u : Grassmann (standardChains.obj i)) (v : Grassmann (standardChains.obj j)) x,
      f (doubleGenerator X u v x) = g (doubleGenerator X u v x)) :
    ∀ x, f x = g x :=
  generator_ext hf hg (fun i u =>
    generator_ext (hf.comp (evenLinear_generator_x _)) (hg.comp (evenLinear_generator_x _))
      (fun _ => h i _ u))

lemma iteratedRealization_doubleGenerator (f : X ⟶ Y)
    (u : Grassmann (standardChains.obj i)) (v : Grassmann (standardChains.obj j)) (x) :
    map ((iteratedRealization realize).map f) (doubleGenerator X u v x) =
      doubleGenerator Y u v (map ((f.app _).app _) x) := by
  unfold doubleGenerator
  change map (realize.map ((realizeRows realize).map f)) _ = _
  erw [map_generator ((realizeRows realize).map f)]
  change generator (Y ⋙ realize) u (map (realize.map (f.app _)) _) = _
  rw [map_generator]

namespace Switch

variable (X)

def inner (u : Grassmann (standardChains.obj i)) :
    DinaturalPairing (X.obj (op i)) ((iteratedRealization realize).obj X.flip) where
  read v x := doubleGenerator X.flip v u x
  evenLinear_w _ := evenLinear_generator_w _
  evenLinear_x _ := (evenLinear_generator_x _).comp (evenLinear_generator_x _)
  dinatural g v x := by
    unfold doubleGenerator
    rw [← generator_dinatural]
    change _ = generator (X.flip ⋙ realize) v (map (realize.map (X.flip.map g.op)) _)
    rw [map_generator]; rfl

def outer : DinaturalPairing (X ⋙ realize) ((iteratedRealization realize).obj X.flip) where
  read u := (inner X u).desc
  evenLinear_w x := by
    refine generator_samples.external (fun u => (inner X u).desc)
      (fun _ => DinaturalPairing.evenLinear_desc _) ?_ x
    rintro ⟨j, v, x⟩
    simp only [DinaturalPairing.desc_generator]
    exact (evenLinear_generator_x _).comp (evenLinear_generator_w _)
  evenLinear_x u := DinaturalPairing.evenLinear_desc _
  dinatural g u := by
    refine generator_ext ((DinaturalPairing.evenLinear_desc _).comp (evenLinear_map _))
      (DinaturalPairing.evenLinear_desc _) ?_
    intro j v x
    change (inner X u).desc (map (realize.map (X.map g.op)) _) = _
    rw [map_generator, DinaturalPairing.desc_generator, DinaturalPairing.desc_generator]
    simp only [inner, doubleGenerator]
    rw [← generator_dinatural]
    rfl

lemma eqv : (outer X).Equivariant := by
  intro t i u
  refine generator_samples.transform_ext t (DinaturalPairing.evenLinear_desc (inner X u))
    (DinaturalPairing.evenLinear_desc (inner X _)) ?_
  rintro ⟨j, v, x⟩
  dsimp only [outer]
  rw [transform_generator, DinaturalPairing.desc_generator, DinaturalPairing.desc_generator]
  simp only [inner, doubleGenerator]
  erw [transform_generator (X := X.flip ⋙ realize) t v, transform_generator
      (X := X.flip.obj (op j)) t u]
  rfl

def morph : (iteratedRealization realize).obj X ⟶ (iteratedRealization realize).obj X.flip :=
  (outer X).descHom (eqv _)

lemma morph_doubleGenerator (u : Grassmann (standardChains.obj i))
    (v : Grassmann (standardChains.obj j)) (x) :
    map (morph X) (doubleGenerator X u v x) = doubleGenerator X.flip v u x := by
  unfold morph doubleGenerator
  rw [DinaturalPairing.descHom_generator]
  exact (inner X u).desc_generator v x

def switch :
    iteratedRealization realize ⟶ flipFunctor SimplexOp SimplexOp Cochain ⋙ iteratedRealization
      realize where
  app := morph
  naturality X Y f := by
    change _ = morph X ≫ (iteratedRealization realize).map ((flipFunctor ..).map f)
    apply faithful
    refine doubleGenerator_ext (evenLinear_map _) (evenLinear_map _) ?_
    intro i j u v x
    rw [map_comp, map_comp, morph_doubleGenerator, iteratedRealization_doubleGenerator, iteratedRealization_doubleGenerator, morph_doubleGenerator]; rfl

lemma double : morph X ≫ morph X.flip = 𝟙 _ := by
  apply faithful
  refine doubleGenerator_ext (evenLinear_map _) (evenLinear_map _) ?_
  intro i j u v x
  rw [map_comp, morph_doubleGenerator, morph_doubleGenerator, map_id]
  rfl

lemma edge (Y : SimplexOp ⥤ Cochain) :
    morph (constFirst Y) ≫ realize.map (Functor.whiskerLeft Y constAug) =
      realize.map (constantComparison realize Y) ≫ constAug.app (realize.obj Y) := by
  apply faithful
  refine doubleGenerator_ext (evenLinear_map _) (evenLinear_map _) ?_
  intro i j u v x
  rw [map_comp, map_comp, morph_doubleGenerator]
  unfold doubleGenerator
  erw [map_generator (constantComparison realize Y), map_generator (Functor.whiskerLeft Y constAug)]
  change generator Y v (map (constAug.app (Y.obj _)) (generator (constDiagram.obj (Y.obj _)) u x)) =
    map _ (generator (constDiagram.obj (realize.obj Y)) u (map (𝟙 _) (generator Y v x)))
  rw [Grassmann.map_id, constant_generator, constant_generator]
  generalize map (aug _) u = p
  revert p
  refine unitVec_ext (by fun_prop) (by fun_prop) ?_
  rw [map_leftUnitor, map_leftUnitor]

end Switch

def interchange : Interchange realize where
  base := constAug
  base_iso := by infer_instance
  switch := Switch.switch
  double := Switch.double
  edge := Switch.edge

lemma switch_doubleGenerator (u : Grassmann (standardChains.obj i))
    (v : Grassmann (standardChains.obj j)) (x) :
    map (interchange.switch.app X) (doubleGenerator X u v x) = doubleGenerator X.flip v u x :=
  Switch.morph_doubleGenerator ..

end

/-! Double simplex labels and square evaluation. -/

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

open Grassmann

attribute [local irreducible] generator realize

variable {X Y : SimplexOp ⥤ SimplexOp ⥤ Cochain}

variable {K M : SSet.{0}}

structure BisimplicialLabel (X : SimplexOp ⥤ SimplexOp ⥤ Cochain) (K M : SSet.{0}) where
  point {i j} : K.obj (op i) → M.obj (op j) → Grassmann ((X.obj (op i)).obj (op j))
  first {i i' j} (f : i ⟶ i') (e) (d : M.obj (op j)) :
    point (K.map f.op e) d = map ((X.map f.op).app _) (point e d)
  second {i j j'} (g : j ⟶ j') (e : K.obj (op i)) (d) :
    point e (M.map g.op d) = map ((X.obj _).map g.op) (point e d)

variable {i j : SimplexCategory}

namespace BisimplicialLabel

variable (a : BisimplicialLabel X K M)

def flip : BisimplicialLabel X.flip M K where
  point d e := a.point e d
  first g d e := a.second g e d
  second f d e := a.first f e d

def row (e : K.obj (op i)) : Label (X.obj (op i)) M where
  atSimplex := a.point e
  action g d := a.second g e d

def outer (v : Grassmann (normalizedChains.obj M)) : Label (X ⋙ realize) K where
  atSimplex e := evalLabel (a.row e) v
  action f e := by
    change _ = map (realize.map (X.map f.op)) _
    rw [evalLabel_post]
    congr 1
    exact label_ext (fun _ _ => a.first ..)

def eval (u : Grassmann (normalizedChains.obj K)) (v : Grassmann (normalizedChains.obj M)) :
    Grassmann ((iteratedRealization realize).obj X) :=
  evalLabel (a.outer v) u

@[fun_prop] lemma evenLinear_eval_left (v) : EvenLinear (fun u => a.eval u v) :=
  evenLinear_evalLabel _

@[fun_prop] lemma evenLinear_eval_right (u) : EvenLinear (a.eval u) :=
  evenLinear_label_evalLabel a.outer (fun _ _ => evenLinear_evalLabel _) u

lemma eval_at (e : Δstd.obj i ⟶ K) (d : Δstd.obj j ⟶ M) (u v) :
    a.eval (map (normalizedChains.map e) u) (map (normalizedChains.map d) v) =
      doubleGenerator X u v (a.point (e.app _ (topSimplex _)) (d.app _ (topSimplex _))) := by
  unfold eval
  rw [evalLabel_generator]
  change generator (X ⋙ realize) u (evalLabel (a.row (e.app _ (topSimplex _)))
      (map (normalizedChains.map d) v)) = _
  rw [evalLabel_generator]; rfl

lemma map_switch :
    ∀ u v, map (interchange.switch.app X) (a.eval u v) =
      a.flip.eval v u := by
  intro u v
  revert u
  refine chain_ext ((evenLinear_map _).comp (a.evenLinear_eval_left _))
    (a.flip.evenLinear_eval_right _) ?_
  intro i e u
  revert v
  refine chain_ext ((evenLinear_map _).comp (a.evenLinear_eval_right _))
    (a.flip.evenLinear_eval_left _) ?_
  intro j d v
  rw [eval_at, eval_at, switch_doubleGenerator]
  rfl

def start (x : Grassmann ((X.obj (op i)).obj (op j))) :
    BisimplicialLabel X (Δstd.obj i) (Δstd.obj j) where
  point {k _} e d :=
    map ((X.obj (op k)).map (SSet.stdSimplex.objEquiv d).op)
      (map ((X.map (SSet.stdSimplex.objEquiv e).op).app _) x)
  first f e d := by
    change map _ (map ((X.map (f ≫ SSet.stdSimplex.objEquiv e).op).app _) x) = _
    rw [op_comp, X.map_comp, NatTrans.comp_app, map_comp,
      ← map_comp, ← NatTrans.naturality, map_comp]
  second g e d := by
    change map ((X.obj _).map (g ≫ SSet.stdSimplex.objEquiv d).op) _ = _
    rw [op_comp, Functor.map_comp, map_comp]

lemma start_top (x : Grassmann ((X.obj (op i)).obj (op j))) :
    (start x).point (topSimplex _) (topSimplex _) = x := by
  change map ((X.obj _).map (𝟙 _)) (map ((X.map (𝟙 _)).app _) x) = _
  rw [X.map_id, NatTrans.id_app, (X.obj _).map_id, Grassmann.map_id, Grassmann.map_id]

lemma start_eval (x : Grassmann ((X.obj (op i)).obj (op j))) (u v) :
    (start x).eval u v = doubleGenerator X u v x := by
  have h := (start x).eval_at (𝟙 _) (𝟙 _) u v
  rw [normalizedChains.map_id, normalizedChains.map_id, Grassmann.map_id, Grassmann.map_id] at h
  change _ = doubleGenerator _ _ _ ((start x).point (topSimplex _) (topSimplex _)) at h
  rwa [start_top] at h

lemma eval_ext {Z} {f g : Grassmann ((iteratedRealization realize).obj X) → Grassmann Z}
    (hf : EvenLinear f) (hg : EvenLinear g)
    (h : ∀ K M (a : BisimplicialLabel X K M) u v, f (a.eval u v) = g (a.eval u v)) :
    ∀ x, f x = g x :=
  doubleGenerator_ext hf hg (fun _ _ _ _ _ => by rw [← start_eval]; apply h)

end BisimplicialLabel

end

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category

open Grassmann

attribute [local irreducible] generator realize

variable {X Y : SimplexOp ⥤ SimplexOp ⥤ Cochain}
  {i j : SimplexCategory}

open Functor.LaxMonoidal (μ)

variable {K M K' M' : SSet.{0}}

namespace BisimplicialLabel

variable (a : BisimplicialLabel X K M) (b : BisimplicialLabel Y K' M')

def mul : BisimplicialLabel (X ⊗ Y) (K ⊗ K') (M ⊗ M') where
  point e d := pair (a.point e.1 d.1) (b.point e.2 d.2)
  first f e d := by
    change pair (a.point (K.map f.op e.1) _) (b.point (K'.map f.op e.2) _) =
      map ((X.map f.op).app _ ⊗ₘ (Y.map f.op).app _) _
    rw [a.first,b.first,map_tensorHom]
  second g e d := by
    change pair (a.point _ (M.map g.op d.1)) (b.point _ (M'.map g.op d.2)) =
      map ((X.obj _).map g.op ⊗ₘ (Y.obj _).map g.op) _
    rw [a.second, b.second, map_tensorHom]

lemma outer_mul (v v') :
    ((a.outer v).mul (b.outer v')).post (μ (realizeRows realize) X Y) =
      (a.mul b).outer (map (shuffle _ _) (pair v v')) := by
  apply label_ext
  intro i e
  change map (μ realize _ _)
    (pair (evalLabel (a.row e.1) v) (evalLabel (b.row e.2) v')) = _
  rw [map_μ, shuffleProduct_evalLabel]; rfl

lemma map_μ_eval (u v u' v') :
    map (μ (iteratedRealization realize) X Y) (pair (a.eval u v) (b.eval u' v')) =
      (a.mul b).eval
        (map (shuffle _ _) (pair u u'))
        (map (shuffle _ _) (pair v v')) := by
  unfold eval
  change map (μ realize (X ⋙ realize) (Y ⋙ realize) ≫ realize.map (μ (realizeRows realize) X Y)) _ =
    _
  erw [map_comp, map_μ, shuffleProduct_evalLabel, evalLabel_post, outer_mul]

end BisimplicialLabel

theorem multiplicative : interchange.Multiplicative := by
  intro X Y
  apply hom_pair_ext
  intro x y
  revert x
  refine BisimplicialLabel.eval_ext (by fun_prop) (by fun_prop) ?_
  intro _ _ a u v
  revert y
  refine BisimplicialLabel.eval_ext (by fun_prop) (by fun_prop) ?_
  intro _ _ b u' v'
  rw [map_comp, map_comp, BisimplicialLabel.map_μ_eval, map_tensorHom,
    BisimplicialLabel.map_switch, BisimplicialLabel.map_switch, BisimplicialLabel.map_switch, BisimplicialLabel.map_μ_eval]
  rfl

end

end OAI.CategoryTheory.DG.SimplicialTotal
