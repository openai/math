import OAI.CategoryTheory.DG.SimplicialTotal.HomotopyInvariance
import OAI.CategoryTheory.DGCat.DoldKan

/-!
The Alexander–Whitney diagonal gives an oplax monoidal structure on simplicial realization.
-/

/-! Comparison with `DGCat.DoldKan` explicit space. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

open DGCat.DoldKan SSet.stdSimplex

variable {i j : SimplexCategory} {X Y Z : Cochain} {n : ℕ}

def simplexChain (s : ⦋n⦌ ⟶ i) : standardChains.obj i := cell true _ (objEquiv.symm s)

lemma map_simplexChain (g : i ⟶ j) (s : ⦋n⦌ ⟶ i) :
    standardChains.map g (simplexChain s) = simplexChain (s ≫ g) := by
  unfold simplexChain
  exact map_cell ..

lemma deg_simplexChain (s : ⦋n⦌ ⟶ i) :
    objEquiv.{0}.symm s ∈ (Δstd.obj i).degenerate n ↔ ¬ Function.Injective s.toOrderHom := by
  cases i
  rw [← SimplexCategory.mono_iff_injective,
    ← objEquiv_symm_mem_nonDegenerate_iff_mono.{0},
    SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not]

lemma int_sign (x : X) (k : ℕ) :
    (-1 : ℂ)^k • x = (-1 : ℤ)^k • x := by
  rw [← Int.cast_smul_eq_zsmul ℂ]
  simp

def simplexLaw (f : standardChains.obj i ⟶ X) : simplices X i 0 :=
  ⟨fun _ s => f (simplexChain s), show IsNormalizedChainMap .. from
    { degree := fun _ s => f.preservesDegree (cell_mem ..)
      degenerate := by
        intro n s h
        rw [simplexChain, cell_zero _ _ ((deg_simplexChain s).mpr h), map_zero]
      cycles := by
        intro s
        erw [diff_app, simplexChain, d_cell_zero, map_zero]
      map_boundary := by
        intro n s
        erw [diff_app, simplexChain, d_cell_succ, map_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [map_zsmul, int_sign]
        rfl }⟩

lemma simplexLaw_bijective : Function.Bijective (simplexLaw (i := i) (X := X)) := by
  constructor
  · intro f g e
    refine cell_ext true _ ?_
    intro n s
    obtain ⟨s, rfl⟩ := objEquiv.symm.surjective s
    exact congrArg (fun a : simplices X i 0 => a.1 n s) e
  intro a
  have h : IsNormalizedChainMap _ _ _ _ := a.property
  obtain ⟨f, hf⟩ := cell_lift true (Δstd.obj i) (fun n e => a.val n (objEquiv e))
    (by
      intro _ n e g
      exact h.degenerate n _ ((deg_simplexChain _).mp (by rwa [Equiv.symm_apply_apply])))
    (fun n _ => h.degree n _)
    (fun _ => h.cycles _)
    (fun n s => (h.map_boundary n (objEquiv s)).trans
      (Finset.sum_congr rfl (fun _ _ => int_sign _ _)))
  exact ⟨f, simplex_ext (fun n s => hf n (objEquiv.symm s))⟩

def simplexLawEquiv (i : SimplexCategory) (X : Cochain) :
    (standardChains.obj i ⟶ X) ≃ simplices X i 0 :=
  Equiv.ofBijective simplexLaw simplexLaw_bijective

lemma simplexLaw_restrict (r : i ⟶ j) (f : standardChains.obj j ⟶ X) :
    simplexLaw (standardChains.map r ≫ f) = DGCat.DoldKan.restrict 0 r (simplexLaw f) :=
  simplex_ext (fun _ s => congrArg f (map_simplexChain r s))

def tensorPairing (W₁ W₂ : Cochain) : Pairing W₁ W₂ (W₁ ⊗ W₂) := product _ _

def awDiagonal (i : SimplexCategory) :
    standardChains.obj i ⟶ standardChains.obj i ⊗ standardChains.obj i :=
  (simplexLawEquiv i _).symm
    (AlexanderWhitney.cup (tensorPairing _ _) (simplexLaw (𝟙 _)) (simplexLaw (𝟙 _)))

lemma simplexLaw_awDiagonal (i) :
    simplexLaw (awDiagonal i) =
      AlexanderWhitney.cup (tensorPairing _ _) (simplexLaw (𝟙 _)) (simplexLaw (𝟙 _)) :=
  (simplexLawEquiv _ _).apply_symm_apply _

lemma simplexLaw_cup (f : standardChains.obj i ⟶ X) (g : standardChains.obj i ⟶ Y) (r : X ⊗ Y ⟶ Z) :
    simplexLaw (awDiagonal i ≫ (f ⊗ₘ g) ≫ r) =
      AlexanderWhitney.cup ((tensorPairing _ _).post r) (simplexLaw f) (simplexLaw g) := by
  apply simplex_ext
  intro m s
  let k : (standardChains.obj i ⊗ standardChains.obj i).V →ₗ[ℂ] Z := ((f ⊗ₘ g) ≫ r).map
  change k ((simplexLaw (awDiagonal i)).val m s) = _
  rw [simplexLaw_awDiagonal]

  change k (AlexanderWhitney.sumCuts m _) = AlexanderWhitney.sumCuts m _
  rw [AlexanderWhitney.lmap_cuts]
  refine AlexanderWhitney.cuts_congr m (fun a b h => ?_)
  exact congrArg r (tensor_tmul f g _ _)

lemma simplexLaw_pair (f : standardChains.obj i ⟶ X) (g : standardChains.obj i ⟶ Y) :
    simplexLaw (awDiagonal i ≫ (f ⊗ₘ g)) =
      AlexanderWhitney.cup (tensorPairing _ _) (simplexLaw f) (simplexLaw g) := by
  rw [← comp_id (f ⊗ₘ g), simplexLaw_cup]; rfl

lemma awDiagonal_nat (r : i ⟶ j) :
    standardChains.map r ≫ awDiagonal j =
      awDiagonal i ≫ (standardChains.map r ⊗ₘ standardChains.map r) := by
  apply simplexLaw_bijective.injective
  rw [simplexLaw_pair, simplexLaw_restrict, simplexLaw_awDiagonal]
  erw [AlexanderWhitney.restrict_cup, ← simplexLaw_restrict, comp_id]

lemma seed_grade :
    (show (𝟙_ Cochain).V from (1 : ℂ)) ∈ (𝟙_ Cochain).G (0, 0) :=
  DGCat.TensorUnit.mem_degree_zero _

lemma simplexLaw_aug (i) :
    simplexLaw (i := i) (aug _) = AlexanderWhitney.constant i _ seed_grade rfl := by
  apply simplex_ext
  intro m s
  exact (aug_cell _ (objEquiv.symm s)).trans (by cases m <;> rfl)

lemma α_tmul (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).hom (tmul (tmul x y) z) = tmul x (tmul y z) := rfl

lemma awDiagonal_assoc (i) :
    awDiagonal i ≫ awDiagonal i ▷ₘ _ ≫ (α_ _ _ _).hom =
      awDiagonal i ≫ _ ◁ₘ awDiagonal i := by
  apply simplexLaw_bijective.injective
  rw [← tensorHom_id, ← id_tensorHom, simplexLaw_cup, simplexLaw_pair]
  simp only [simplexLaw_awDiagonal]
  apply Subtype.ext
  exact AlexanderWhitney.cup_assoc _ _ _ _ (fun x y z => α_tmul x y z) _ _ _

lemma awDiagonal_left (i) :
    awDiagonal i ≫ aug _ ▷ₘ _ ≫ (λ_ _).hom = 𝟙 _ := by
  apply simplexLaw_bijective.injective
  rw [← tensorHom_id, simplexLaw_cup, simplexLaw_aug]
  exact Subtype.ext (AlexanderWhitney.cup_left_unit _ _ _ _ _ (fun x => one_smul ℂ x) _)

lemma awDiagonal_right (i) :
    awDiagonal i ≫ _ ◁ₘ aug _ ≫ (ρ_ _).hom = 𝟙 _ := by
  apply simplexLaw_bijective.injective
  rw [← id_tensorHom, simplexLaw_cup, simplexLaw_aug]
  exact Subtype.ext (AlexanderWhitney.cup_right_unit _ _ _ _ _
      (fun x => (DGCat.TensorUnit.rightUnitor_hom _ x 1).trans (one_smul ℂ x)) _)

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

open Grassmann

variable {X Y Z : SimplexOp ⥤ Cochain} {K M : SSet.{0}}
variable {i j : SimplexCategory}

def splitGenerator (X Y : SimplexOp ⥤ Cochain) (x : Grassmann (X.obj (op i)))
    (y : Grassmann (Y.obj (op i))) :
    Grassmann (standardChains.obj i ⊗ standardChains.obj i) → Grassmann (realize.obj X ⊗
        realize.obj Y) :=
  tensorLift (fun w v => pair (generator X w x) (generator Y v y))
    (by intro; fun_prop) (by intro; fun_prop)

section
variable (X Y) (x : Grassmann (X.obj (op i))) (y : Grassmann (Y.obj (op i)))

@[fun_prop] lemma evenLinear_splitGenerator : EvenLinear (splitGenerator X Y x y) :=
  evenLinear_tensorLift ..

lemma splitGenerator_pair (w v) :
    splitGenerator X Y x y (pair w v) = pair (generator X w x) (generator Y v y) :=
      tensorLift_pair ..

@[fun_prop] lemma evenLinear_splitGenerator_x (p) :
    EvenLinear (fun x => splitGenerator X Y x y p) := by
  refine pair_determining.external _ (fun _ => evenLinear_splitGenerator ..) ?_ p
  rintro ⟨w, v⟩
  simp only [splitGenerator_pair]
  fun_prop

@[fun_prop] lemma evenLinear_splitGenerator_y (p) :
    EvenLinear (fun y => splitGenerator X Y x y p) := by
  refine pair_determining.external _ (fun _ => evenLinear_splitGenerator ..) ?_ p
  rintro ⟨w, v⟩
  simp only [splitGenerator_pair]
  fun_prop

@[simp] lemma transform_splitGenerator (t) :
    ∀ p, transform t (splitGenerator X Y x y p) =
      splitGenerator X Y (transform t x) (transform t y) (transform t p) := by
  apply pair_determining.transform_ext t (evenLinear_splitGenerator ..)
    (evenLinear_splitGenerator ..)
  simp [splitGenerator_pair]

end

lemma splitGenerator_dinatural (X Y : SimplexOp ⥤ Cochain) (r : i ⟶ j) (x y) :
    ∀ p, splitGenerator X Y (map (X.map r.op) x) (map (Y.map r.op) y) p =
      splitGenerator X Y x y (map (standardChains.map r ⊗ₘ standardChains.map r) p) := by
  refine Grassmann.pair_ext (by fun_prop) (by fun_prop) ?_
  intro u v
  rw [map_tensorHom, splitGenerator_pair, splitGenerator_pair, generator_dinatural,
      generator_dinatural]

def alexanderWhitneyData (X Y : SimplexOp ⥤ Cochain) :
    DinaturalTriple X Y (realize.obj X ⊗ realize.obj Y) where
  read w x y := splitGenerator X Y x y (map (awDiagonal _) w)
  evenLinear_w _ _ := by fun_prop
  evenLinear_x _ _ := by fun_prop
  evenLinear_y _ _ := by fun_prop
  dinatural _ _ _ _ := by
    rw [splitGenerator_dinatural, ← map_comp, ← awDiagonal_nat, map_comp]

def alexanderWhitney (X Y : SimplexOp ⥤ Cochain) :
    realize.obj (X ⊗ Y) ⟶ realize.obj X ⊗ realize.obj Y :=
  (alexanderWhitneyData X Y).descHom (by intros t i w x y; simp [alexanderWhitneyData])

lemma alexanderWhitney_generator (w : Grassmann (standardChains.obj i)) (x y) :
    map (alexanderWhitney X Y) (generator (X ⊗ Y) w (pair x y)) =
      splitGenerator X Y x y (map (awDiagonal _) w) :=
  DinaturalTriple.descHom_pair ..

lemma alexanderWhitney_nat {X' Y'} (f : X ⟶ X') (g : Y ⟶ Y') :
    realize.map (f ⊗ₘ g) ≫ alexanderWhitney _ _ = alexanderWhitney X Y ≫
      (realize.map f ⊗ₘ realize.map g) := by
  apply hom_dinaturalTriple_ext
  intro i w x y
  rw [map_comp, map_comp, map_generator, Monoidal.tensorHom_app, map_tensorHom,
    alexanderWhitney_generator, alexanderWhitney_generator]

  generalize map (awDiagonal i) w = p
  revert p
  refine Grassmann.pair_ext (by fun_prop) (by fun_prop) ?_
  intro u v
  rw [splitGenerator_pair, splitGenerator_pair, map_tensorHom, map_generator, map_generator]

variable (X Y Z : SimplexOp ⥤ Cochain) (x : Grassmann (X.obj (op i)))
    (y : Grassmann (Y.obj (op i))) (z : Grassmann (Z.obj (op i)))

def splitTriple :
    Grassmann (standardChains.obj i ⊗ (standardChains.obj i ⊗ standardChains.obj i)) →
      Grassmann (realize.obj X ⊗ (realize.obj Y ⊗ realize.obj Z)) :=
  tensorLift (fun u v => pair (generator X u x) (splitGenerator Y Z y z v))
    (by intro; fun_prop) (by intro; fun_prop)

@[fun_prop] lemma evenLinear_splitTriple : EvenLinear (splitTriple X Y Z x y z) :=
  evenLinear_tensorLift ..

lemma splitTriple_pair (u v) :
    splitTriple X Y Z x y z (pair u v) =
      pair (generator X u x) (splitGenerator Y Z y z v) := tensorLift_pair ..

lemma splitTriple_left (v) :
    ∀ u, map (α_ _ _ _).hom (pair (splitGenerator X Y x y u) (generator Z v z)) =
      splitTriple X Y Z x y z (map (α_ _ _ _).hom (pair u v)) := by
  refine Grassmann.pair_ext (by fun_prop) (by fun_prop) ?_
  intro a b
  rw [splitGenerator_pair, map_associator, map_associator, splitTriple_pair, splitGenerator_pair]

lemma splitGenerator_left :
    ∀ p, map (alexanderWhitney X Y ▷ₘ _ ≫ (α_ _ _ _).hom)
        (splitGenerator (X ⊗ Y) Z (pair x y) z p) =
      splitTriple X Y Z x y z (map (awDiagonal i ▷ₘ _ ≫ (α_ _ _ _).hom) p) := by
  refine Grassmann.pair_ext (by fun_prop) (by fun_prop) ?_
  intro u v
  rw [map_comp, map_comp, splitGenerator_pair, map_whiskerRight, map_whiskerRight,
    alexanderWhitney_generator, splitTriple_left]

lemma splitGenerator_right :
    ∀ p, map (_ ◁ₘ alexanderWhitney Y Z)
        (splitGenerator X (Y ⊗ Z) x (pair y z) p) =
      splitTriple X Y Z x y z (map (_ ◁ₘ awDiagonal i) p) := by
  refine Grassmann.pair_ext (by fun_prop) (by fun_prop) ?_
  intro u v
  rw [splitGenerator_pair, map_whiskerLeft, map_whiskerLeft, alexanderWhitney_generator,
      splitTriple_pair]

lemma alexanderWhitney_assoc :
    alexanderWhitney (X ⊗ Y) Z ≫ alexanderWhitney X Y ▷ₘ _ ≫ (α_ _ _ _).hom =
      realize.map (α_ _ _ _).hom ≫ alexanderWhitney X (Y ⊗ Z) ≫ _ ◁ₘ alexanderWhitney Y Z := by
  apply hom_dinaturalTriple_ext
  intro i w p z
  have s := (evenLinear_generator_x (X := (X ⊗ Y) ⊗ Z) w).comp (evenLinear_pair_left z)
  revert p
  refine Grassmann.pair_ext ((evenLinear_map _).comp s) ((evenLinear_map _).comp s) ?_
  intro x y
  conv_lhs => rw [map_comp, alexanderWhitney_generator, splitGenerator_left]
  rw [map_comp _ (_ ≫ _), map_generator, Monoidal.associator_hom_app, map_associator,
    map_comp (alexanderWhitney _ _), alexanderWhitney_generator, splitGenerator_right,
    ← map_comp, ← map_comp, awDiagonal_assoc]

end

end OAI.CategoryTheory.DG.SimplicialTotal

/-! Oplax totalization and relation to lax structure on constant factors. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

open Grassmann

variable {X Y Z : SimplexOp ⥤ Cochain} {K M : SSet.{0}}
variable {i j : SimplexCategory}

attribute [local irreducible] splitGenerator generator alexanderWhitney includeConstant realize
  constAug
section
variable {A : Cochain} (X : SimplexOp ⥤ Cochain) (x : Grassmann (X.obj (op i))) (a : Grassmann A)

lemma splitGenerator_cst_left :
    ∀ p, splitGenerator (constDiagram.obj A) X a x p =
      pair (includeConstant (A := A) a) (generator X (map (aug _ ▷ₘ _ ≫ (λ_ _).hom) p) x) := by
  refine Grassmann.pair_ext (by fun_prop) (by fun_prop) ?_
  intro u v
  rw [splitGenerator_pair, map_comp, map_whiskerRight,
    ← includeConstant_constant (generator (constDiagram.obj A) _ _), constant_generator]
  generalize map (aug _) u = t
  revert t
  refine unitVec_ext (by fun_prop) (by fun_prop) ?_
  rw [map_leftUnitor, map_leftUnitor]

lemma splitGenerator_cst_right :
    ∀ p, splitGenerator X (constDiagram.obj A) x a p =
      pair (generator X (map (_ ◁ₘ aug _ ≫ (ρ_ _).hom) p) x) (includeConstant (A := A) a) := by
  refine Grassmann.pair_ext (by fun_prop) (by fun_prop) ?_
  intro u v
  rw [splitGenerator_pair, map_comp, map_whiskerLeft,
    ← includeConstant_constant (generator (constDiagram.obj A) _ _), constant_generator]
  generalize map (aug _) v = t
  revert t
  refine unitVec_ext (by fun_prop) (by fun_prop) ?_
  rw [map_leftUnitor, map_rightUnitor]

lemma alexanderWhitney_left (w) :
    map (alexanderWhitney (constDiagram.obj A) X) (generator _ w (pair a x)) =
      pair (includeConstant (A := A) a) (generator X w x) := by
  rw [alexanderWhitney_generator, splitGenerator_cst_left, ← map_comp, awDiagonal_left, map_id]

lemma alexanderWhitney_right (w) :
    map (alexanderWhitney X (constDiagram.obj A)) (generator _ w (pair x a)) =
      pair (generator X w x) (includeConstant (A := A) a) := by
  rw [alexanderWhitney_generator, splitGenerator_cst_right, ← map_comp, awDiagonal_right, map_id]

end

instance : realize.OplaxMonoidal where
  η := constAug.app _
  δ := alexanderWhitney
  δ_natural_left f X := by
    simpa only [realize.map_id, tensorHom_id] using (alexanderWhitney_nat f (𝟙 X)).symm
  δ_natural_right X f := by
    simpa only [realize.map_id, id_tensorHom] using (alexanderWhitney_nat (𝟙 X) f).symm
  oplax_associativity := alexanderWhitney_assoc
  oplax_left_unitality X := by
    apply hom_generator_ext
    intro i w x
    rw [map_comp, map_comp, map_generator, Monoidal.leftUnitor_inv_app, map_leftUnitor_inv,
        map_leftUnitor_inv]
    erw [alexanderWhitney_left X x unitVec w, map_whiskerRight, constant_includeConstant]
  oplax_right_unitality X := by
    apply hom_generator_ext
    intro i w x
    rw [map_comp, map_comp, map_generator, Monoidal.rightUnitor_inv_app, map_rightUnitor_inv,
        map_rightUnitor_inv]
    erw [alexanderWhitney_right X x unitVec w, map_whiskerLeft, constant_includeConstant]

open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal

lemma map_δ_generator (w : Grassmann (standardChains.obj i)) (x y) :
    map (δ realize X Y) (generator (X ⊗ Y) w (pair x y)) =
      splitGenerator X Y x y (map (awDiagonal _) w) :=
  alexanderWhitney_generator ..

lemma realize_η : η realize = constAug.app _ := rfl

instance : IsIso (η realize) := by rw [realize_η]; infer_instance

lemma δ_cst_left (A : Cochain) (X : SimplexOp ⥤ Cochain) :
    δ realize (constDiagram.obj A) X = inv (μ realize (constDiagram.obj A) X) := by
  rw [← cancel_mono (μ realize _ _), IsIso.inv_hom_id]
  apply hom_dinaturalTriple_ext
  intro i w a x
  erw [map_comp, alexanderWhitney_left, map_id, map_μ, includeConstant_left]

lemma δ_constant (A B : Cochain) :
    δ realize (constDiagram.obj A) (constDiagram.obj B) ≫ (constAug.app A ⊗ₘ constAug.app B) =
      realize.map (μ constDiagram A B) ≫ constAug.app (A ⊗ B) := by
  rw [δ_cst_left, ← cancel_epi (μ _ _ _), IsIso.hom_inv_id_assoc]
  symm
  have h := NatTrans.IsMonoidal.tensor (τ := constAug) A B
  change (μ realize _ _ ≫ realize.map (μ constDiagram A B)) ≫ _ = _ ≫ 𝟙 _ at h
  rwa [Category.assoc, comp_id] at h

lemma δ_aug {A B : Cochain} (f : X ⟶ constDiagram.obj A) (g : Y ⟶ constDiagram.obj B) :
    δ realize X Y ≫ ((realize.map f ≫ constAug.app A) ⊗ₘ (realize.map g ≫ constAug.app B)) =
      realize.map ((f ⊗ₘ g) ≫ μ constDiagram A B) ≫ constAug.app (A ⊗ B) := by
  rw [← tensorHom_comp_tensorHom, δ_natural_assoc, δ_constant, realize.map_comp, Category.assoc]

end

end OAI.CategoryTheory.DG.SimplicialTotal
