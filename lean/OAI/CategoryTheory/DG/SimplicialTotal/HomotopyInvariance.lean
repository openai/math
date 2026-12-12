import OAI.CategoryTheory.DG.SimplicialTotal.ExtraDegeneracy
import OAI.CategoryTheory.DG.SimplicialTotal.MonoidalStructure

/-!
Realization carries simplicial homotopies to chain homotopies and preserves objectwise weak
equivalences.
-/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category

local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

open Grassmann

variable {X Y Z : SimplexOp ⥤ Cochain} {K M : SSet.{0}}
variable {i j : SimplexCategory}

abbrev Interval := Δstd.obj ⦋1⦌

def endpoint (b : Fin 2) : (𝟙_ SSet.{0}) ⟶ Interval where
  app _ := ↾fun _ => SSet.stdSimplex.objEquiv.symm (constantEndpoint _ b)
  naturality _ _ _ := rfl

def endpointChain (b : Fin 2) : 𝟙_ Cochain ⟶ normalizedChains.obj Interval :=
  unitIncl ≫ normalizedChains.map (endpoint b)

lemma endpointChain_aug (b) : endpointChain b ≫ aug _ = 𝟙 _ := by
  rw [endpointChain, assoc, aug_nat, unitIncl_aug]

variable (s : IntervalHomotopy X Y)

def applyHomotopy (a : Label X K) : Label Y (Interval ⊗ K) where
  atSimplex e := map (s.atTime (SSet.stdSimplex.objEquiv e.1)) (a.atSimplex e.2)
  action g e := by
    let t := SSet.stdSimplex.objEquiv e.1
    change map (s.atTime (g ≫ t)) (a.atSimplex (K.map _ _)) = _
    rw [a.action, ← map_comp, ← s.nat, map_comp]
    rfl

lemma transformLabel_applyHomotopy (a : Label X K) (t) :
    (applyHomotopy s a).transformLabel t = applyHomotopy s (a.transformLabel t) :=
  label_ext (fun _ _ => transform_map ..)

def realizeHomotopy (u : Grassmann (normalizedChains.obj Interval)) :
    DinaturalPairing X (realize.obj Y) where
  read w x := evalLabel (applyHomotopy s (representedLabel X x)) (map (shuffle _ _) (pair u w))
  evenLinear_w _ := by fun_prop
  evenLinear_x _ := evenLinear_label_evalLabel _ (fun _ _ => (evenLinear_map _).comp (evenLinear_map _)) _
  dinatural g w x := by
    rw [representedLabel_pre]
    change _ = evalLabel _ (map _ (pair u (map (normalizedChains.map (Δstd.map g)) _)))
    rw [← map_whiskerLeft, ← map_comp, shuffle_right_nat, map_comp, evalLabel_pre]
    rfl

lemma evenLinear_realizeHomotopy (x : Grassmann (realize.obj X)) :
    EvenLinear (fun u => (realizeHomotopy s u).desc x) := by
  refine generator_samples.external _ (fun _ => DinaturalPairing.evenLinear_desc _) ?_ x
  rintro ⟨i, w, z⟩
  simp only [DinaturalPairing.desc_generator, realizeHomotopy]
  fun_prop

lemma transform_realizeHomotopy (t u) :
    ∀ x, transform t ((realizeHomotopy s u).desc x) =
      (realizeHomotopy s (transform t u)).desc (transform t x) := by
  refine generator_samples.transform_ext t (DinaturalPairing.evenLinear_desc _)
    (DinaturalPairing.evenLinear_desc _) ?_
  rintro ⟨i, w, x⟩
  simp [DinaturalPairing.desc_generator, realizeHomotopy, transformLabel_applyHomotopy,
      representedLabel_transform]

def realizeHomotopyMap : normalizedChains.obj Interval ⊗ realize.obj X ⟶ realize.obj Y :=
  pairingMap (fun u => (realizeHomotopy s u).desc) (evenLinear_realizeHomotopy s)
    (fun _ => DinaturalPairing.evenLinear_desc _) (transform_realizeHomotopy s)

lemma applyHomotopy_endpoint (a : Label X K) (b : Fin 2) :
    ((applyHomotopy s a).pre (endpoint b ▷ₘ K)).pre (λ_ K).inv =
      a.post (s.endpoint b) := rfl

lemma evalLabel_applyHomotopy_endpoint (a : Label X K) (b : Fin 2) (w) :
    evalLabel (applyHomotopy s a) (map (shuffle _ _) (pair (map (endpointChain b) unitVec) w)) =
      map (realize.map (s.endpoint b)) (evalLabel a w) := by
  rw [evalLabel_post, endpointChain, map_comp, ← map_whiskerRight, ← map_comp, shuffle_left_nat,
      map_comp]
  change evalLabel _ (map _ (map _ (pair unitElement _))) = _
  rw [shuffled_unitElement_left, evalLabel_pre, evalLabel_pre, applyHomotopy_endpoint]

lemma map_realizeHomotopyMap (u x) :
    map (realizeHomotopyMap s) (pair u x) = (realizeHomotopy s u).desc x := by
  rw [realizeHomotopyMap, map_pairingMap]

lemma realizeHomotopy_endpoint_desc (b) :
    ∀ x, (realizeHomotopy s (map (endpointChain b) unitVec)).desc x =
      map (realize.map (s.endpoint b)) x := by
  refine generator_ext (by fun_prop) (by fun_prop) ?_
  intro i w x
  rw [DinaturalPairing.desc_generator, ← evalLabel_representedLabel]
  exact evalLabel_applyHomotopy_endpoint ..

lemma realizeHomotopy_endpoint (b) :
    endpointChain b ▷ₘ realize.obj X ≫ realizeHomotopyMap s =
      (λ_ _).hom ≫ realize.map (s.endpoint b) := by
  apply hom_pair_ext
  intro u x
  revert u
  refine unitVec_ext (by fun_prop) (by fun_prop) ?_
  rw [map_comp, map_comp, map_leftUnitor, map_whiskerRight, map_realizeHomotopyMap,
      realizeHomotopy_endpoint_desc]

lemma interval_ho {A B D : Cochain} (p : D ⟶ 𝟙_ Cochain) (w : WeakEq p)
    (n : Fin 2 → (𝟙_ Cochain ⟶ D)) (sec : ∀ b, n b ≫ p = 𝟙 _)
    (r : D ⊗ A ⟶ B) (f : Fin 2 → (A ⟶ B))
    (tip : ∀ b, n b ▷ₘ A ≫ r = (λ_ _).hom ≫ f b) (a b) :
    ho (f a) = ho (f b) := by
  have : IsIso (ho (λ_ A).hom) := (WeakEq.iso _).isIso
  rw [← cancel_epi (ho (λ_ _).hom), ← ho_comp, ← ho_comp, ← tip, ← tip,
    ho_comp, ho_comp]
  have : IsIso (ho (p ▷ₘ A)) := (w.whiskerRight _).isIso
  have h : ho (n a ▷ₘ A) = ho (n b ▷ₘ A) := by
    rw [← cancel_mono (ho (p ▷ₘ A)),
      ← ho_comp, ← ho_comp, ← comp_whiskerRight, ← comp_whiskerRight, sec, sec]
  rw [h]

lemma intervalHomotopy_ho (a b) :
    ho (realize.map (s.endpoint a)) = ho (realize.map (s.endpoint b)) :=
  interval_ho (aug Interval) (trivialFib_weakEq (hasExtraDegeneracy_std _).trivialFib) endpointChain
    endpointChain_aug
    (realizeHomotopyMap s) (fun i => realize.map (s.endpoint i)) (realizeHomotopy_endpoint s) a b

lemma deformationRetract_weakEq {f : X ⟶ Y} (h : DeformationRetract f) :
    WeakEq (realize.map f) := by
  obtain ⟨r, u, s, a, b, start, last⟩ := h
  have g := intervalHomotopy_ho s a b
  rw [start, last, realize.map_comp, realize.map_id, ho_comp, ho_id] at g
  have : IsIso (ho (realize.map f)) :=
    ⟨ho (realize.map r), g, by rw [← ho_comp, ← realize.map_comp, u, realize.map_id, ho_id]⟩
  exact weakEq_of_ho_isIso _

end

end OAI.CategoryTheory.DG.SimplicialTotal

/-! Ports for a paired input. The tensorator is an iso if one input is constant. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category

open Grassmann

variable {X Y Z : SimplexOp ⥤ Cochain} {K M : SSet.{0}}
variable {i j : SimplexCategory}

variable {A B : Cochain}

lemma dinaturalTriple_ext {f g : Grassmann (realize.obj (X ⊗ Y)) → Grassmann A} (hf : EvenLinear f)
    (hg : EvenLinear g)
    (h : ∀ i (w : Grassmann (standardChains.obj i)) x y,
      f (generator (X ⊗ Y) w (pair x y)) = g (generator (X ⊗ Y) w (pair x y))) :
    ∀ u, f u = g u := by
  refine generator_ext hf hg ?_
  intro i w
  exact Grassmann.pair_ext (hf.comp (evenLinear_generator_x _)) (hg.comp (evenLinear_generator_x _))
    (h i w)

lemma hom_dinaturalTriple_ext {f g : realize.obj (X ⊗ Y) ⟶ A}
    (h : ∀ i (w : Grassmann (standardChains.obj i)) x y,
      map f (generator (X ⊗ Y) w (pair x y)) = map g (generator (X ⊗ Y) w (pair x y))) :
    f = g :=
  faithful (dinaturalTriple_ext (evenLinear_map _) (evenLinear_map _) h)

structure DinaturalTriple (X Y : SimplexOp ⥤ Cochain) (A : Cochain) where
  read : ∀ {i}, Grassmann (standardChains.obj i) → Grassmann (X.obj (op i)) → Grassmann (Y.obj (op i)) → Grassmann A
  evenLinear_w : ∀ {i} (x y), EvenLinear (fun w : Grassmann (standardChains.obj i) => read w x y)
  evenLinear_x : ∀ {i} (w : Grassmann (standardChains.obj i)) (y), EvenLinear (fun x => read w x y)
  evenLinear_y : ∀ {i} (w : Grassmann (standardChains.obj i)) (x), EvenLinear (read w x)
  dinatural : ∀ {i j} (g : i ⟶ j) (w x y),
    read w (map (X.map g.op) x) (map (Y.map g.op) y) = read (map (standardChains.map g) w) x y

namespace DinaturalTriple
attribute [fun_prop] evenLinear_w evenLinear_x evenLinear_y

variable (d : DinaturalTriple X Y A)

def dinaturalPairing : DinaturalPairing (X ⊗ Y) A where
  read w := tensorLift (d.read w) (d.evenLinear_x w) (d.evenLinear_y w)
  evenLinear_x _ := evenLinear_tensorLift ..
  evenLinear_w z := by
    refine pair_determining.external _ (fun _ => evenLinear_tensorLift ..) ?_ z
    rintro ⟨x, y⟩
    simp only [tensorLift_pair]
    exact d.evenLinear_w _ _
  dinatural g w := by
    refine Grassmann.pair_ext ((evenLinear_tensorLift ..).comp (evenLinear_map _))
      (evenLinear_tensorLift ..) ?_
    intro x y
    rw [Monoidal.tensorObj_map, map_tensorHom, tensorLift_pair, tensorLift_pair, d.dinatural]

def Equivariant : Prop :=
  ∀ t {i} (w : Grassmann (standardChains.obj i)) (x y),
    transform t (d.read w x y) = d.read (transform t w) (transform t x) (transform t y)

def descHom (e : d.Equivariant) : realize.obj (X ⊗ Y) ⟶ A :=
  d.dinaturalPairing.descHom (by
    intro t i w
    simp only [dinaturalPairing]
    refine pair_determining.transform_ext t (evenLinear_tensorLift ..) (evenLinear_tensorLift ..) ?_
    simp [e _])

lemma descHom_pair (e : d.Equivariant) (w : Grassmann (standardChains.obj i)) (x y) :
    map (d.descHom e) (generator (X ⊗ Y) w (pair x y)) = d.read w x y := by
  rw [descHom, DinaturalPairing.descHom_generator, dinaturalPairing]
  exact tensorLift_pair ..

end DinaturalTriple

open Functor.LaxMonoidal (μ)

def inverseTensorData (A : Cochain) (X : SimplexOp ⥤ Cochain) :
    DinaturalTriple (constDiagram.obj A) X (realize.obj (constDiagram.obj A) ⊗ realize.obj X) where
  read w a x := pair (includeConstant a) (generator X w x)
  evenLinear_w _ _ := by fun_prop
  evenLinear_x _ _ := by fun_prop
  evenLinear_y _ _ := by fun_prop
  dinatural g w a x := by
    erw [Grassmann.map_id, generator_dinatural]

lemma inverseTensorData_eqv (A : Cochain) (X : SimplexOp ⥤ Cochain) :
    (inverseTensorData A X).Equivariant := by
  intro t i w a x
  simp [inverseTensorData]

instance (A : Cochain) (X : SimplexOp ⥤ Cochain) : IsIso (μ realize (constDiagram.obj A) X) := by
  refine ⟨(inverseTensorData A X).descHom (inverseTensorData_eqv A X), ?_, ?_⟩
  · apply hom_pair_ext
    intro a
    obtain ⟨a, rfl⟩ := includeConstant_surjective A a
    refine generator_ext (by fun_prop) (by fun_prop) ?_
    intro i w x
    rw [Grassmann.map_id, map_comp, map_μ, includeConstant_left, DinaturalTriple.descHom_pair]
    rfl
  · apply hom_dinaturalTriple_ext
    intro i w a x
    rw [Grassmann.map_id, map_comp, DinaturalTriple.descHom_pair]
    simp only [inverseTensorData]
    rw [map_μ, includeConstant_left]

instance (A : Cochain) (X : SimplexOp ⥤ Cochain) : IsIso (μ realize X (constDiagram.obj A)) := by
  have :
      IsIso (μ realize X (constDiagram.obj A) ≫ realize.map (β_ X (constDiagram.obj A)).hom) := by
    rw [Functor.LaxBraided.braided]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (realize.map (β_ X (constDiagram.obj A)).hom)

end

end OAI.CategoryTheory.DG.SimplicialTotal

/-! Extending over monos using freeness of W. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category

open DGCat.HomComplex

variable {X Y : SimplexOp ⥤ Cochain} {Z : Cochain}

def contravariantHom (Z : Cochain) : Cochainᵒᵖ ⥤ Cochain where
  obj A := space A.unop Z
  map f := pre Z f.unop
  map_id _ := pre_id
  map_comp f g := (pre_comp g.unop f.unop).symm

def homDiagram (X : SimplexOp ⥤ Cochain) (Z : Cochain) : SimplexCategory ⥤ Cochain :=
  X.rightOp ⋙ contravariantHom Z

def precompHom (f : X ⟶ Y) (Z : Cochain) : homDiagram Y Z ⟶ homDiagram X Z where
  app i := (contravariantHom Z).map (f.app (op i)).op
  naturality i j g := by
    change (contravariantHom Z).map (Y.map g.op).op ≫ _ =
      _ ≫ (contravariantHom Z).map (X.map g.op).op
    rw [← Functor.map_comp, ← Functor.map_comp,
      ← op_comp, ← op_comp, f.naturality]

def curryLeg (u : realize.obj X ⟶ Z) : standardChains ⟶ homDiagram X Z where
  app i := Chains.curry (coendIncl X i ≫ u)
  naturality i j g := by
    refine DFunLike.ext _ _ fun w => ev_ext' fun x => ?_
    change (ev _ _).e (Chains.curry (coendIncl X j ≫ u) (standardChains.map g w)) x =
      (ev _ _).e (pre Z (X.map g.op) (Chains.curry (coendIncl X i ≫ u) w)) _
    erw [ev_pre, Chains.ev_curry, Chains.ev_curry]
    rw [← whiskerRight_tmul, ← whiskerLeft_tmul, ← Chains.comp_apply, ← Chains.comp_apply]
    exact app_eq _ (dinatural_assoc X g u).symm

lemma lift_omit (f : X ⟶ Y) (u : realize.obj X ⟶ Z)
    (thinRow : ∀ i, trivialFib Cochain ((precompHom f Z).app i)) :
    ∃ t : realize.obj Y ⟶ Z, realize.map f ≫ t = u := by
  obtain ⟨a, ha⟩ :=
    (cofibrant_iff _).mp cofibrant_standardChains (precompHom f Z) thinRow (curryLeg u)
  obtain ⟨t, ht⟩ := coendIncl_desc (X := Y) (Z := Z)
    (fun i => Chains.uncurry (a.app i)) (by
      intro i j g
      refine tensor_ext (fun w y => ?_)
      rw [Chains.comp_apply, whiskerLeft_tmul, Chains.comp_apply, whiskerRight_tmul]
      have h := app_eq w (a.naturality g)
      change a.app j (standardChains.map g w) = pre Z (Y.map g.op) (a.app i w) at h
      change (ev _ _).e (a.app i w) (Y.map g.op y) =
        (ev _ _).e (a.app j (standardChains.map g w)) y
      erw [h, ev_pre]
      rfl)
  refine ⟨t, coendIncl_ext (fun i => ?_)⟩
  erw [coendIncl_map_assoc, ht]
  refine tensor_ext (fun w x => ?_)
  rw [Chains.comp_apply, whiskerLeft_tmul]
  have h := app_eq w (NatTrans.congr_app ha i)
  change pre Z (f.app (op i)) (a.app i w) = Chains.curry (coendIncl X i ≫ u) w at h
  erw [uncurry_tmul, ← ev_pre, h, Chains.ev_curry]
  rfl

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category

open scoped ZeroObject
open DGCat.HomComplex

variable {X Y : SimplexOp ⥤ Cochain} {Z : Cochain}

lemma acyclic_map (F : Cochain ⥤ Cochain) [F.PreservesZeroMorphisms]
    (d : Homotopical F) (h : Acyclic Z) : Acyclic (F.obj Z) :=
  (weakEq_acyclic (d (weakEq_of_acyclic (0 : 0 ⟶ Z)
    (acyclic_of_zero (isZero_zero Cochain)) h))).mp
      (acyclic_of_zero (F.map_isZero (isZero_zero _)))

lemma acyclic_maps (h : Acyclic Z) (A : Cochain) : Acyclic (space A Z) := by
  have : PreservesLimits (internalHom A) := (adj A).rightAdjoint_preservesLimits
  exact acyclic_map _ (homotopical_internalHom A) h

lemma extend (f : X ⟶ Y) [Mono f] (u : realize.obj X ⟶ Z)
    (w : WeakEq f ∨ Acyclic Z) :
    ∃ v, realize.map f ≫ v = u := by
  refine lift_omit f u (fun i => (Chains.trivialFib_iff _).mpr ⟨(epi_iff _).mpr ?_, ?_⟩)
  · exact pre_surjective _ ((mono_iff _).mp (inferInstance : Mono (f.app (op i))))
  · rcases w with w | h
    · exact pre_quasi (w (op i))
    · exact weakEq_of_acyclic _ (acyclic_maps h _) (acyclic_maps h _)

instance : realize.PreservesMonomorphisms where
  preserves {X Y} f h := by
    obtain ⟨v, hv⟩ :=
      extend f (identityConeIncl.app (realize.obj X)) (.inr (identityCone_acyclic _))
    have : Mono (realize.map f ≫ v) := by rw [hv]; infer_instance
    exact mono_of_mono _ v

instance : realize.Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts realize
  exact realize.additive_of_preservesBinaryBiproducts

instance : PreservesFiniteLimits realize := by
  have := realize.preservesHomology_of_preservesMonos_and_cokernels
  exact realize.preservesFiniteLimits_of_preservesHomology

end

end OAI.CategoryTheory.DG.SimplicialTotal

/-! Totalization respects objectwise weak equivalences. -/

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft

variable {X Y : SimplexOp ⥤ Cochain}

lemma acyclic_tensor (A : Cochain) {B : Cochain} (h : Acyclic B) :
    Acyclic (A ⊗ B) :=
  acyclic_map (tensorLeft A) (by intro _ _ _ w; exact w.whiskerLeft A) h

lemma acyclic_retract {A B : Cochain} (i : A ⟶ B) (p : B ⟶ A)
    (e : i ≫ p = 𝟙 _) (h : Acyclic B) : Acyclic A := by
  have w := (weakEq_of_acyclic (p ≫ i) h h).isIso
  rw [ho_comp] at w
  have z : ho i ≫ ho p = 𝟙 _ := by rw [← ho_comp,e,ho_id]
  have epi : Epi (ho i) := epi_of_epi (ho p) _
  have : IsIso (ho i) :=
    ⟨ho p, z, by rw [← cancel_epi (ho i), ← assoc, z, id_comp, comp_id]⟩
  exact (weakEq_acyclic (weakEq_of_ho_isIso i)).mpr h

open Functor.LaxMonoidal (μ)

lemma acyclic (h : ∀ i, Acyclic (X.obj i)) : Acyclic (realize.obj X) := by
  let A := identityCone.obj (𝟙_ Cochain)
  have dA : Acyclic A := identityCone_acyclic _
  let j : X ⟶ X ⊗ constDiagram.obj A :=
    (ρ_ X).inv ≫ X ◁ₘ constDiagram.map (identityConeIncl.app (𝟙_ Cochain))
  have : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    intro i
    change Mono ((ρ_ _).inv ≫ (tensorLeft (X.obj i)).map (identityConeIncl.app _))
    infer_instance
  have w : WeakEq j := fun i =>
    weakEq_of_acyclic _ (h i) (acyclic_tensor _ dA)
  obtain ⟨p, e⟩ := extend j (𝟙 _) (.inl w)
  exact acyclic_retract _ p e
    ((weakEq_acyclic (WeakEq.iso (μ realize X (constDiagram.obj A)))).mp
      (acyclic_tensor _ ((weakEq_acyclic (WeakEq.iso (constAug.app A))).mpr dA)))

lemma weakEq_f {s : ShortComplex (SimplexOp ⥤ Cochain)} (hs : s.ShortExact)
    (w : WeakEq s.f) : WeakEq (realize.map s.f) := by
  have := hs.mono_f
  have := hs.epi_g
  exact (weakEq_f_iff (hs.map realize)).mpr
    (acyclic (fun i =>
      (weakEq_f_iff (hs.map ((evaluation _ _).obj i))).mp (w i)))

lemma weakEq_g {s : ShortComplex (SimplexOp ⥤ Cochain)} (hs : s.ShortExact)
    (w : WeakEq s.g) : WeakEq (realize.map s.g) := by
  have := hs.mono_f
  have := hs.epi_g
  exact (weakEq_g_iff (hs.map realize)).mpr
    (acyclic (fun i =>
      (weakEq_g_iff (hs.map ((evaluation _ _).obj i))).mp (w i)))

open MorphismProperty

lemma transfer_f {C : Type*} [Category* C] [Abelian C]
    (P : MorphismProperty C)
    (h : ∀ {s : ShortComplex C}, s.ShortExact → P s.f)
    {X Y : C} (f : X ⟶ Y) [Mono f] : P f := by
  have c : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  exact h c

lemma transfer_g {C : Type*} [Category* C] [Abelian C]
    (P : MorphismProperty C)
    (h : ∀ {s : ShortComplex C}, s.ShortExact → P s.g)
    {X Y : C} (f : X ⟶ Y) [Epi f] : P f := by
  have k : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel f }
  exact h k

lemma weakEq_mono {f : X ⟶ Y} [Mono f] : WeakEq f → WeakEq (realize.map f) :=
  transfer_f (fun _ _ f => WeakEq f → WeakEq (realize.map f)) (fun h => weakEq_f h) f

lemma weakEq_epi {f : X ⟶ Y} [Epi f] : WeakEq f → WeakEq (realize.map f) :=
  transfer_g (fun _ _ f => WeakEq f → WeakEq (realize.map f)) (fun h => weakEq_g h) f

lemma mono_cof {f : X ⟶ Y} (h : cof _ f) : Mono f :=
  (NatTrans.mono_iff_mono_app _).mpr
    (fun i => (cof_iff _).mp (cof_app h i))

lemma epi_trivialFib {f : X ⟶ Y} (h : trivialFib _ f) : Epi f :=
  (NatTrans.epi_iff_epi_app _).mpr
    (fun i => ((Chains.trivialFib_iff _).mp ((trivialFib_iff_app _).mp h i)).1)

theorem homotopical_realize : Homotopical realize := by
  intro X Y f w
  obtain ⟨Z, g, p, e, hg, hp⟩ := factorizationData (cof _) (trivialFib _) f
  have := mono_cof hg
  have := epi_trivialFib hp
  have t := trivialFib_weakEq hp
  rw [← e, realize.map_comp]
  exact WeakEq.comp (weakEq_mono ((WeakEq.left t).mp (e.symm ▸ w))) (weakEq_epi t)

end

end OAI.CategoryTheory.DG.SimplicialTotal

namespace OAI.CategoryTheory.DG.SimplicialTotal

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains Simplicial Opposite

set_option backward.isDefEq.respectTransparency false

lemma extra_weakEq {X : SimplicialObject.Augmented Cochain}
    (d : X.ExtraDegeneracy) : WeakEq (realize.map X.hom) :=
  deformationRetract_weakEq (deformationRetract_extra d)

end

end OAI.CategoryTheory.DG.SimplicialTotal
