import OAI.CategoryTheory.DG.DerivedBimodule.BaseChange
import OAI.CategoryTheory.DG.Kernel.BarAugmentation
import OAI.CategoryTheory.DG.SimplicialTotal.AlgebraRealization

/-!
Simplicial totalization preserves balanced tensor product presentations up to quasi-isomorphism.
This yields base change for totalized algebra squares.
-/

/-! Compatibility of simplicial totalization with balanced tensor. -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Grassmann OAI.Algebra.BigradedComplex BigradedDG

variable {A X X' Y D D' : Cochain}

abbrev EnvelopeAction (A X : Cochain) := Grassmann A → Grassmann X → Grassmann X

structure BalancedPresentation (r : EnvelopeAction A X) (l : EnvelopeAction A Y)
    (p : Grassmann X → Grassmann Y → Grassmann D) where
  carrier : Cochain
  toBalanced : Grassmann X → Grassmann Y → Grassmann carrier
  evenLinear_l (y) : EvenLinear (fun x => toBalanced x y)
  evenLinear_r (x) : EvenLinear (toBalanced x)
  equivariant (t x y) : transform t (toBalanced x y) = toBalanced (transform t x) (transform t y)
  balance (a x y) : toBalanced (r a x) y = toBalanced x (l a y)
  determining : Determining (fun z : Grassmann X × Grassmann Y => toBalanced z.1 z.2)
  desc_exists {T : Cochain} (b : Grassmann X → Grassmann Y → Grassmann T)
    (_ : ∀ y, EvenLinear (fun x => b x y))
    (_ : ∀ x, EvenLinear (b x))
    (_ : ∀ a x y, b (r a x) y = b x (l a y)) :
    ∃ f : Grassmann carrier → Grassmann T, EvenLinear f ∧ ∀ x y, f (toBalanced x y) = b x y
  comparison : carrier ⟶ D
  comparison_toBalanced (x y) : map comparison (toBalanced x y) = p x y

def IsQuasiPairing (r : EnvelopeAction A X) (l : EnvelopeAction A Y)
    (p : Grassmann X → Grassmann Y → Grassmann D) :
    Prop :=
  ∃ e : BalancedPresentation r l p, WeakEq e.comparison

namespace BalancedPresentation
attribute [fun_prop] evenLinear_l evenLinear_r

variable {r : EnvelopeAction A X} {r' : EnvelopeAction A X'} {l : EnvelopeAction A Y}
  {p : Grassmann X → Grassmann Y → Grassmann D} {p' : Grassmann X' → Grassmann Y → Grassmann D'}
  (e : BalancedPresentation r l p) (e' : BalancedPresentation r' l p')

lemma hom_ext {T : Cochain} {f g : e.carrier ⟶ T}
    (h : ∀ x y, map f (e.toBalanced x y) = map g (e.toBalanced x y)) :
    f = g :=
  Grassmann.faithful (e.determining (evenLinear_map _) (evenLinear_map _) (fun _ => h ..))

variable (u : X ⟶ X') (h : ∀ a x, map u (r a x) = r' a (map u x))

include h in
lemma send_exists :
    ∃ f : e.carrier ⟶ e'.carrier, ∀ x y, map f (e.toBalanced x y) = e'.toBalanced (map u x) y := by
  obtain ⟨g, s, k⟩ := e.desc_exists (fun x y => e'.toBalanced (map u x) y)
    (by intro; fun_prop) (by intro; fun_prop) (by intros; rw [h, balance])
  refine ⟨form g s ?_, fun x y => by rw [map_form, k]⟩
  intro t
  apply Determining.transform_ext e.determining t s s
  intro
  rw [equivariant, k, k, equivariant, transform_map]

def send : e.carrier ⟶ e'.carrier := (e.send_exists e' u h).choose

lemma send_toBalanced (x y) : map (e.send e' u h) (e.toBalanced x y) = e'.toBalanced (map u x) y :=
  (e.send_exists e' u h).choose_spec x y

def uniqueIso (f : BalancedPresentation r l p) : e.carrier ≅ f.carrier where
  hom := e.send f (𝟙 _) (by simp)
  inv := f.send e (𝟙 _) (by simp)
  hom_inv_id := e.hom_ext (by simp [send_toBalanced])
  inv_hom_id := f.hom_ext (by simp [send_toBalanced])

lemma quasiPairing_iff : IsQuasiPairing r l p ↔ WeakEq e.comparison := by
  refine ⟨?_, fun h => ⟨e, h⟩⟩
  rintro ⟨f, hf⟩
  have s : e.comparison = (e.uniqueIso f).hom ≫ f.comparison :=
    e.hom_ext (by simp [uniqueIso, send_toBalanced, comparison_toBalanced])
  rw [s]
  exact (WeakEq.iso _).comp hf

def flip : BalancedPresentation l r (fun y x => p x y) where
  carrier := e.carrier
  toBalanced y x := e.toBalanced x y
  evenLinear_l := e.evenLinear_r
  evenLinear_r := e.evenLinear_l
  equivariant _ _ _ := e.equivariant ..
  balance _ _ _ := (e.balance ..).symm
  determining := fun hf hg h => e.determining hf hg (fun a => h a.swap)
  desc_exists b hl hr k := by
    obtain ⟨f, s, h⟩ := e.desc_exists (fun x y => b y x) hr hl

      (fun a x y => (k a y x).symm)
    exact ⟨f, s, fun _ _ => h ..⟩
  comparison := e.comparison
  comparison_toBalanced _ _ := e.comparison_toBalanced ..

end BalancedPresentation

lemma IsQuasiPairing.flip {r : EnvelopeAction A X} {l : EnvelopeAction A Y}
    {p : Grassmann X → Grassmann Y → Grassmann D}
    (h : IsQuasiPairing r l p) : IsQuasiPairing l r (fun y x => p x y) :=
  let ⟨e, h⟩ := h
  ⟨e.flip, h⟩

open SimplicialTotal

/-- Family including the totalization leg. -/
structure DiagramPresentation (X D : SimplexOp ⥤ Cochain) (r : EnvelopeAction A (realize.obj X))
    (p : Grassmann (realize.obj X) → Grassmann Y → Grassmann (realize.obj D)) where
  action (i : SimplexOp) : EnvelopeAction A (X.obj i)
  pair (i : SimplexOp) : Grassmann (X.obj i) → Grassmann Y → Grassmann (D.obj i)
  action_map {i j} (u : i ⟶ j) (a x) :
    map (X.map u) (action i a x) = action j a (map (X.map u) x)
  pair_map {i j} (u : i ⟶ j) (x y) :
    map (D.map u) (pair i x y) = pair j (map (X.map u) x) y
  evenLinear_r (a) : EvenLinear (r a)
  evenLinear_p (y) : EvenLinear (fun x => p x y)
  action_includeTerm {i : SimplexCategory} (a) (w : Grassmann (standardChains.obj i)) (x) :
    r a (generator X w x) = generator X w (action _ a x)
  pair_includeTerm {i : SimplexCategory} (w : Grassmann (standardChains.obj i)) (x y) :
    p (generator X w x) y = generator D w (pair _ x y)

namespace DiagramPresentation

variable {X D : SimplexOp ⥤ Cochain} {r : EnvelopeAction A (realize.obj X)}
  {p : Grassmann (realize.obj X) → Grassmann Y → Grassmann (realize.obj D)}
  (H : DiagramPresentation X D r p) {l : EnvelopeAction A Y}
  (e : ∀ i, BalancedPresentation (H.action i) l (H.pair i))

def carrierDiagram : SimplexOp ⥤ Cochain where
  obj i := (e i).carrier
  map u := (e _).send (e _) (X.map u) (H.action_map u)
  map_id i := (e i).hom_ext (by simp [BalancedPresentation.send_toBalanced])
  map_comp _ _ := (e _).hom_ext (by simp [BalancedPresentation.send_toBalanced])

lemma map_toBalanced {i j} (u : i ⟶ j) (x y) :
    map ((H.carrierDiagram e).map u) ((e i).toBalanced x y) = (e j).toBalanced
      (map (X.map u) x) y :=
  BalancedPresentation.send_toBalanced (e i) (e j) _ (H.action_map u) x y

def comparisonNatTrans : H.carrierDiagram e ⟶ D where
  app i := (e i).comparison
  naturality i _ u := (e i).hom_ext (by
    intro x y
    rw [map_comp, map_comp, map_toBalanced, BalancedPresentation.comparison_toBalanced, BalancedPresentation.comparison_toBalanced, H.pair_map])

def balancedComponent (y : Grassmann Y) :
    SimplicialTotal.DinaturalPairing X (realize.obj (H.carrierDiagram e)) where
  read w x := generator _ w ((e _).toBalanced x y)
  evenLinear_w _ := evenLinear_generator_w _
  evenLinear_x _ := (evenLinear_generator_x _).comp ((e _).evenLinear_l y)
  dinatural u w x := by rw [← H.map_toBalanced, generator_dinatural]

def toBalanced (x : Grassmann (realize.obj X)) (y : Grassmann Y) := (H.balancedComponent e y).desc x

lemma evenLinear_x (y) : EvenLinear (fun x => H.toBalanced e x y) :=
  (H.balancedComponent e y).evenLinear_desc

lemma toBalanced_includeTerm {i} (w : Grassmann (standardChains.obj i)) (x y) :
    H.toBalanced e (generator X w x) y = generator (H.carrierDiagram e) w ((e _).toBalanced x y) :=
  (H.balancedComponent e y).desc_generator w x

lemma toBalanced_desc {T : Cochain} (b : Grassmann (realize.obj X) → Grassmann Y → Grassmann T)
    (bx : ∀ y, EvenLinear (fun x => b x y)) (by' : ∀ x, EvenLinear (b x))
    (k : ∀ a x y, b (r a x) y = b x (l a y)) :
    ∃ f : Grassmann (realize.obj (H.carrierDiagram e)) → Grassmann T, EvenLinear f ∧ ∀ x y, f (H.toBalanced e x y) = b x y := by
  choose f s h using fun (i) (w : Grassmann (standardChains.obj i)) =>
    (e (Opposite.op i)).desc_exists (fun x y => b (generator X w x) y)
      (fun y => (bx y).comp (evenLinear_generator_x w))
      (fun _ => by' _)
      (fun a x y => by rw [← H.action_includeTerm, k])
  let reader : SimplicialTotal.DinaturalPairing (H.carrierDiagram e) T := {
    read := @f
    evenLinear_w := fun {i} z => Determining.external (e _).determining (f i) (s i) (by
      rintro ⟨x, y⟩
      simp only [h]
      exact (bx y).comp (evenLinear_generator_w x)) z
    evenLinear_x := s _
    dinatural := fun u w =>
      (e _).determining ((s _ w).comp (evenLinear_map _)) (s _ _) (by
        rintro ⟨x, y⟩
        rw [H.map_toBalanced, h, h, generator_dinatural])
  }
  refine ⟨reader.desc, reader.evenLinear_desc, fun x y =>
    generator_ext (reader.evenLinear_desc.comp (H.evenLinear_x e y)) (bx y) ?_ x⟩
  intro i w z
  rw [toBalanced_includeTerm, reader.desc_generator]
  exact h i w z y

def balancedPresentation : BalancedPresentation r l p where
  carrier := realize.obj (H.carrierDiagram e)
  toBalanced := H.toBalanced e
  evenLinear_l := H.evenLinear_x e
  evenLinear_r := generator_samples.external (fun y x => H.toBalanced e x y) (H.evenLinear_x e) (by
    rintro ⟨i, w, x⟩
    simp only [toBalanced_includeTerm]
    exact (evenLinear_generator_x _).comp (BalancedPresentation.evenLinear_r ..))
  equivariant t x y := generator_samples.transform_ext t (H.evenLinear_x e y) (H.evenLinear_x e _) (by
    rintro ⟨i, w, z⟩
    erw [toBalanced_includeTerm, transform_generator, transform_generator, toBalanced_includeTerm, BalancedPresentation.equivariant]) x
  balance a x y := generator_ext ((H.evenLinear_x e y).comp (H.evenLinear_r a)) (H.evenLinear_x e _) (by
    intro i w z
    rw [H.action_includeTerm, toBalanced_includeTerm, toBalanced_includeTerm, BalancedPresentation.balance]) x
  desc_exists := H.toBalanced_desc e
  determining := fun sf sg k => generator_ext sf sg fun i w =>
    (e _).determining (sf.comp (evenLinear_generator_x _)) (sg.comp (evenLinear_generator_x _)) (by
      rintro ⟨x, y⟩
      rw [← toBalanced_includeTerm]
      exact k (_, _))
  comparison := realize.map (H.comparisonNatTrans e)
  comparison_toBalanced x y := generator_ext ((evenLinear_map _).comp (H.evenLinear_x e y)) (H.evenLinear_p y) (by
    intro i w z
    rw [toBalanced_includeTerm, map_generator, H.pair_includeTerm]
    exact congrArg (generator D w) ((e _).comparison_toBalanced z y)) x

lemma quasiPairing (h : ∀ i, IsQuasiPairing (H.action i) l (H.pair i)) : IsQuasiPairing r l p := by
  choose f wf using h
  exact ⟨H.balancedPresentation f, homotopical_realize (f := H.comparisonNatTrans f) wf⟩

end DiagramPresentation

end

/-! A discharge is quasi iff, using a flat resolution on one side, the resulting pairing
`IsQuasiPairing`. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Grassmann OAI.Algebra.BigradedComplex BigradedDG

variable {A B C : Morita.DGAlgebra} {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C}
  {R : Morita.Bimodule A C}

namespace BarPairing

def right (K : Kernel A.toCategory B.toCategory) : EnvelopeAction B.complex (K.C ((), ())) :=
  fun b => act (K.row ()) (op b)

def left (H : Kernel B.toCategory C.toCategory) : EnvelopeAction B.complex (H.C ((), ())) :=
  fun b => act (H.column ()) b

variable {K : Kernel A.toCategory B.toCategory} {H : Kernel B.toCategory C.toCategory}
  (u : (K.bimodule : Morita.Bimodule A B) ⟶ P)
  (v : (H.bimodule : Morita.Bimodule B C) ⟶ Q)
  (d : Morita.BalancedPairing P Q R)

def balancedPresentation : BalancedPresentation (right K) (left H) (fun x y =>
    bi (d.pairing () () ()) (mapFiber u () () x) (mapFiber v () () y)) where
  carrier := (K.compose H).C ((), ())
  toBalanced := composePair K H () () ()
  evenLinear_l := evenLinear_composePair_left K H () () ()
  evenLinear_r := evenLinear_composePair_right K H () () ()
  equivariant _ _ _ := transform_composePair K H _ () () () _ _
  balance b := composePair_balance K H b () ()
  determining := fun sf sg k => composePair_ext (P := K) (Q := H) sf sg (fun _ x y => k (x, y))
  desc_exists b sl sr h := by
    obtain ⟨f, s, e⟩ := balancedTensor.exists_desc (K.row ()) (H.column ())
      (fun _ => b) (fun _ => sl) (fun _ => sr) (fun _ _ => h)
    exact ⟨f, s, e ()⟩
  comparison := (Morita.Bimodule.component () ()).map (Kernel.factor (P := K) (Q := H) u v d)
  comparison_toBalanced := Kernel.mapFiber_factor (P := K) (Q := H) u v d () () ()

lemma quasi_iff (au : WeakEq (Kernel.augment K H)) (wu : WeakEq u) (wv : WeakEq v) :
    d.barMap.QuasiIso ↔ IsQuasiPairing (right K) (left H)
      (fun x y => bi (d.pairing () () ()) (mapFiber u () () x) (mapFiber v () () y)) := by
  rw [(balancedPresentation (K := K) (H := H) u v d).quasiPairing_iff]
  have a : WeakEq (Kernel.factor (P := K) (Q := H) u v d) ↔ d.barMap.QuasiIso := by
    erw [← WeakEq.right au, Kernel.augment_factor (P := K) (Q := H) u v d,
        WeakEq.right (Morita.Bimodule.barMap_weakEquiv wu wv)]
    rfl
  rw [← a]
  exact ⟨fun w => w () (), fun w _ _ => w⟩

lemma right_kernel :
    right P.kernel = (fun b (x : BimoduleFiber P () ()) => Grassmann.rightAct P x b) := by
  funext b x
  exact (P.kernel_row ..).trans (by rw [unop_op (A := B.toCategory)])

lemma left_kernel :
    left Q.kernel = (fun b (x : BimoduleFiber Q () ()) => Grassmann.leftAct Q b x) := by
  funext b x
  exact Q.kernel_column ..

lemma mapFiber_inv (P : Morita.Bimodule A B) :
    mapFiber P.uncurrying.inv () () = fun x => x := by
  funext x
  exact map_id x

lemma quasi_iff_right (flat : H.Flat) (wv : WeakEq v) :
    d.barMap.QuasiIso ↔ IsQuasiPairing (fun b (x : BimoduleFiber P () ()) => Grassmann.rightAct P x
        b) (left H)
      (fun x y => bi (d.pairing () () ()) x (mapFiber v () () y)) := by
  rw [quasi_iff P.uncurrying.inv v d
    (flat.second.augment_weakEq P.kernel) (WeakEq.iso _) wv, right_kernel]
  erw [mapFiber_inv P]
  rfl

lemma quasi_iff_left (flat : K.Flat) (wu : WeakEq u) :
    d.barMap.QuasiIso ↔ IsQuasiPairing (fun b (x : BimoduleFiber Q () ()) => Grassmann.leftAct Q b
        x) (right K)
      (fun y x => bi (d.pairing () () ()) (mapFiber u () () x) y) := by
  rw [quasi_iff u Q.uncurrying.inv d
    (flat.first.augment_weakEq Q.kernel) wu (WeakEq.iso _), left_kernel]
  erw [mapFiber_inv Q]
  exact ⟨fun h => h.flip, fun h => h.flip⟩

lemma flat_exists (P : Morita.Bimodule A B) :
    ∃ (K : Kernel A.toCategory B.toCategory) (u : (K.bimodule : Morita.Bimodule A B) ⟶ P),
      K.Flat ∧ WeakEq u :=
  ⟨_, Kernel.bimoduleMap _ ≫ P.uncurrying.inv, Kernel.flat_resolve P.kernel,
    ((Kernel.bimoduleMap_weakEq _).mpr (weakEq_augment P.kernel)).comp (WeakEq.iso _)⟩

end BarPairing

namespace AlgebraPairing

open BigradedDG.Morita.DGAlgebra (asChain)
variable {A B C D : Morita.DGAlgebra}

def mapEnvelope (f : A ⟶ B) := map (asChain.map f)

def orderedMul (rev : Bool) (A : Morita.DGAlgebra) (x y : Grassmann A.complex) :=
  if rev then bi (mu A) y x else bi (mu A) x y

lemma mapEnvelope_comp (f : A ⟶ B) (g : B ⟶ C) (x) :
    mapEnvelope (f ≫ g) x = mapEnvelope g (mapEnvelope f x) := by rw [mapEnvelope, asChain.map_comp, map_comp]; rfl

lemma mapEnvelope_bi (f : A ⟶ B) (x y) :
    mapEnvelope f (bi (mu A) x y) = bi (mu B) (mapEnvelope f x) (mapEnvelope f y) :=
  (pair_naturality_iff ..).mpr (on_mu f) x y

lemma mapEnvelope_orderedMul (rev) (f : A ⟶ B) (x y) :
    mapEnvelope f (orderedMul rev A x y) = orderedMul rev B (mapEnvelope f x)
      (mapEnvelope f y) := by
  cases rev <;> simp [orderedMul, mapEnvelope_bi]

lemma evenLinear_orderedMul (rev) (y : Grassmann A.complex) :
    EvenLinear (fun x => orderedMul rev A x y) := by
  cases rev <;> simp [orderedMul, evenLinear_bi_left, evenLinear_bi_right]

variable {s : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {t : C ⟶ D}

lemma cograph_op (g : A ⟶ C) :
    (fun a (x : Grassmann C.complex) => Grassmann.rightAct (cograph g) x a) =
      (fun a x => orderedMul false C x (mapEnvelope g a)) := by
  funext a x
  rw [← map_id (Grassmann.rightAct ..)]
  exact (pair_naturality_iff_right ..).mpr (fun _ _ => rfl) x a

lemma graphModule_op (g : A ⟶ C) :
    (fun a (x : Grassmann C.complex) => Grassmann.leftAct (graphModule g) a x) =
      (fun a x => orderedMul true C x (mapEnvelope g a)) := by
  funext a x
  rw [← map_id (Grassmann.leftAct ..)]
  exact (pair_naturality_iff_left ..).mpr (fun _ _ => rfl) a x

lemma mul_bar (h : s ≫ i = g ≫ t) (x y) :
    bi ((barAugmentation h).pairing () () ()) x y = bi (mu D) (mapEnvelope t x)
      (mapEnvelope i y) := by
  rw [← map_id (bi ..)]
  exact (pair_naturality_iff ..).mpr (fun _ _ => rfl) x y

open BarPairing

lemma bar_quasiPairing (h : s ≫ i = g ≫ t)
    (H : Kernel A.toCategory B.toCategory) (v : (H.bimodule : Morita.Bimodule A B) ⟶ graphModule s)
    (flat : H.Flat) (wv : WeakEq v) :
    (barMap h).QuasiIso ↔
      IsQuasiPairing (fun a x => orderedMul false C x (mapEnvelope g a)) (left H)
        (fun x y => orderedMul false D (mapEnvelope t x) (mapEnvelope i (mapFiber v () () y))) := by
  erw [barMap, quasi_iff_right v (barAugmentation h) flat wv, cograph_op g]
  simp only [mul_bar]; rfl

lemma bar_quasiPairing_rev (h : s ≫ i = g ≫ t)
    (K : Kernel B.toCategory A.toCategory) (u : (K.bimodule : Morita.Bimodule B A) ⟶ cograph s)
    (flat : K.Flat) (wu : WeakEq u) :
    (barMap h.symm).QuasiIso ↔
      IsQuasiPairing (fun a x => orderedMul true C x (mapEnvelope g a)) (right K)
        (fun x y => orderedMul true D (mapEnvelope t x) (mapEnvelope i (mapFiber u () () y))) := by
  erw [barMap, quasi_iff_left u (barAugmentation h.symm) flat wu, graphModule_op g]
  simp only [mul_bar]; rfl

end AlgebraPairing

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Grassmann OAI.Algebra.BigradedComplex BigradedDG

open SimplicialTotal

namespace AlgebraPairing

open _root_.CategoryTheory.MonoidalCategory

section Heap
variable {A : Cochain} {X Y : SimplexOp ⥤ Cochain}
  (f : constDiagram.obj A ⟶ Y) (a : Grassmann A)
  {n : SimplexCategory} (w : Grassmann (standardChains.obj n))
    (x : Grassmann (X.obj (Opposite.op n)))

lemma totalPair_right :
    shuffleProduct (generator X w x) (map (realize.map f) (includeConstant a)) =
      generator (X ⊗ Y) w (pair x (map (f.app _) a)) := by
  rw [← map_μ, ← map_whiskerLeft, ← map_comp,
    Functor.LaxMonoidal.μ_natural_right, map_comp,
    map_μ, includeConstant_right, map_generator]
  congr 1
  exact map_whiskerLeft (f.app _) x a

lemma totalPair_left :
    shuffleProduct (map (realize.map f) (includeConstant a)) (generator X w x) =
      generator (Y ⊗ X) w (pair (map (f.app _) a) x) := by
  rw [← map_μ, ← map_whiskerRight, ← map_comp,
    Functor.LaxMonoidal.μ_natural_left, map_comp,
    map_μ, includeConstant_left, map_generator]
  congr 1
  exact map_whiskerRight (f.app _) a x

end Heap

open BigradedDG.Morita.DGAlgebra (asChain)
variable {A B : Morita.DGAlgebra} {C D : SimplexOp ⥤ Morita.DGAlgebra}
  (g : (Functor.const SimplexOp).obj A ⟶ C)

abbrev toTotalAlg : A ⟶ realizeAlg.obj C :=
  inv (constantAugAlg.app A) ≫ realizeAlg.map g

abbrev underlyingMap : constDiagram.obj A.complex ⟶ inChains C :=
  Functor.whiskerRight g asChain

lemma mapEnvelope_toTotalAlg (a) :
    mapEnvelope (toTotalAlg g) a = map (realize.map (underlyingMap g)) (includeConstant a) := by
  rw [toTotalAlg, mapEnvelope_comp, mapEnvelope, mapEnvelope, Functor.map_inv]
  rfl

lemma mul_totalAlg (C : SimplexOp ⥤ Morita.DGAlgebra) (x y : Grassmann (realize.obj (inChains C))) :
    bi (mu (realizeAlg.obj C)) x y =
      map (realize.map (realizeAlg.productDiagram C)) (shuffleProduct x y) := by
  rw [← map_μ, ← map_comp]
  change map (Morita.DGAlgebra.MonoidObject.productMap (realizeAlg.obj C)) _ = _
  rw [realizeAlg.product_obj]

lemma orderedMul_includeTerm (rev) (a) {n} (w : Grassmann (standardChains.obj n)) (x) :
    orderedMul rev (realizeAlg.obj C) (generator (inChains C) w x) (mapEnvelope (toTotalAlg g) a) =
      generator (inChains C) w (orderedMul rev (C.obj _) x (mapEnvelope (g.app _) a)) := by
  rw [mapEnvelope_toTotalAlg]
  cases rev
  · change bi (mu _) _ _ = _
    rw [mul_totalAlg, totalPair_right, map_generator]
    rfl
  · change bi (mu _) _ _ = _
    rw [mul_totalAlg, totalPair_left, map_generator]
    rfl

lemma mapEnvelope_includeTerm (t : C ⟶ D) {n} (w : Grassmann (standardChains.obj n)) (x) :
    mapEnvelope (realizeAlg.map t) (generator (inChains C) w x) =
      generator (inChains D) w (mapEnvelope (t.app _) x) :=
  map_generator (Functor.whiskerRight t asChain) w x

lemma mapEnvelope_action (rev) {j k} (u : j ⟶ k) (x a) :
    mapEnvelope (C.map u) (orderedMul rev (C.obj j) x (mapEnvelope (g.app j) a)) =
      orderedMul rev (C.obj k) (mapEnvelope (C.map u) x) (mapEnvelope (g.app k) a) := by
  rw [mapEnvelope_orderedMul, ← mapEnvelope_comp, ← g.naturality]
  rw [show ((Functor.const SimplexOp).obj A).map u ≫ g.app k = g.app k from Category.id_comp _]

def totalPairing (i : (Functor.const SimplexOp).obj B ⟶ D) (t : C ⟶ D)
    (rev : Bool) {Y : Cochain} (z : Grassmann Y → Grassmann B.complex) :
    DiagramPresentation (inChains C) (inChains D)
      (fun a x => orderedMul rev (realizeAlg.obj C) x (mapEnvelope (toTotalAlg g) a))
      (fun x y => orderedMul rev (realizeAlg.obj D) (mapEnvelope (realizeAlg.map t) x)
          (mapEnvelope (toTotalAlg i) (z y))) where
  action j a x := orderedMul rev (C.obj j) x (mapEnvelope (g.app j) a)
  pair j x y := orderedMul rev (D.obj j) (mapEnvelope (t.app j) x) (mapEnvelope (i.app j) (z y))
  action_map u a x := mapEnvelope_action g rev u x a
  pair_map u x y := by
    refine (mapEnvelope_action i rev u (mapEnvelope (t.app _) x) (z y)).trans ?_
    rw [← mapEnvelope_comp, ← t.naturality, mapEnvelope_comp]
    rfl
  evenLinear_r a := evenLinear_orderedMul rev (mapEnvelope (toTotalAlg g) a)
  evenLinear_p y := (evenLinear_orderedMul rev (mapEnvelope (toTotalAlg i) (z y))).comp (evenLinear_map (asChain.map (realizeAlg.map t)))
  action_includeTerm a w x := orderedMul_includeTerm g rev a w x
  pair_includeTerm w x y := by rw [mapEnvelope_includeTerm, orderedMul_includeTerm]

end AlgebraPairing

open AlgebraPairing

lemma baseChange_LAlg {A B : Morita.DGAlgebra} {C D : SimplexOp ⥤ Morita.DGAlgebra}
    (s : A ⟶ B)
    (g : (Functor.const SimplexOp).obj A ⟶ C)
    (i : (Functor.const SimplexOp).obj B ⟶ D)
    (t : C ⟶ D)
    (h : ∀ n, s ≫ i.app n = g.app n ≫ t.app n)
    (b : ∀ n, TwoSidedBaseChange (h n)) :
    ∃ e : s ≫ (inv (constantAugAlg.app B) ≫ realizeAlg.map i) =
      (inv (constantAugAlg.app A) ≫ realizeAlg.map g) ≫ realizeAlg.map t, TwoSidedBaseChange e := by
  have n : (Functor.const SimplexOp).map s ≫ i = g ≫ t := NatTrans.ext (funext h)
  have e : s ≫ toTotalAlg i = toTotalAlg g ≫ realizeAlg.map t := by
    rw [toTotalAlg, toTotalAlg, ← cancel_epi (constantAugAlg.app A),
      Category.assoc (inv (constantAugAlg.app A)), IsIso.hom_inv_id_assoc, ← Category.assoc]
    have q : realizeAlg.map ((Functor.const SimplexOp).map s) ≫ constantAugAlg.app B =
        constantAugAlg.app A ≫ s := constantAugAlg.naturality s
    rw [← q, Category.assoc, IsIso.hom_inv_id_assoc, ← realizeAlg.map_comp, n, realizeAlg.map_comp]
  refine ⟨e, ?_, ?_⟩
  · obtain ⟨H, v, flat, wv⟩ := BarPairing.flat_exists (graphModule s)
    exact (bar_quasiPairing e H v flat wv).mpr
      ((totalPairing g i t false (mapFiber v () ())).quasiPairing (l := BarPairing.left H)
        (fun n => (bar_quasiPairing (h n) H v flat wv).mp (b n).1))
  · obtain ⟨K, u, flat, wu⟩ := BarPairing.flat_exists (cograph s)
    exact (bar_quasiPairing_rev e K u flat wu).mpr
      ((totalPairing g i t true (mapFiber u () ())).quasiPairing (l := BarPairing.right K)
        (fun n => (bar_quasiPairing_rev (h n) K u flat wu).mp (b n).2))

end

end OAI.CategoryTheory.DG.DerivedBimodule
