import OAI.CategoryTheory.DG.BarBaseChange
import OAI.CategoryTheory.DG.BaseChange.Mates
import OAI.CategoryTheory.DG.Kernel.BarAugmentation

/-!
The bar comparison for a strictly commuting square of DG functors detects derived base change.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

variable {A B C D : DG.DGCat}

open _root_.OAI.CategoryTheory.DG.DGCat

namespace Kernel

open DGModule

private abbrev ev (a : A.Obj) (c : C.Obj) :=
  Morita.Bimodule.component (A := Morita.IndexedCategory.ofCategory A)
    (B := Morita.IndexedCategory.ofCategory C) a c

variable (P : Kernel A B) (Q : Kernel B C)
variable (a : A.Obj) (c : C.Obj)

/-- Kernel augmentation at a component. -/
def augmentFiber : (P.bimodule ⊚ Q.bimodule).c a c ⟶ balancedTensor (P.row a) (Q.column c) :=
  (Kernel.ev a c).map (Kernel.augment P Q)

private theorem square {R : Kernel B C} (v : R ⟶ Q) :
    augmentFiber P R a c ≫
      balancedTensor.map (𝟙 (P.row a)) ((columnFunctor (B := opp.obj C) B c).map v) =
        (Kernel.ev a c).map (Morita.Bimodule.barMap (𝟙 P.bimodule) (bimoduleMap v)) ≫
          augmentFiber P Q a c :=
  congrArg ((Kernel.ev a c).map) (augment_naturality (𝟙 P) v).symm

theorem isDerivedTensor_iff_bar {Z : Cochain} (f : balancedTensor (P.row a) (Q.column c) ⟶ Z) :
    balancedTensor.IsDerivedTensor f ↔ WeakEq (augmentFiber P Q a c ≫ f) := by
  let R := (cofibrantReplacement _).obj Q
  let v : R ⟶ Q := DG.augment.app Q
  have hp : ProjectivelyCofibrant R := projCof_resolve Q
  have wv : WeakEq v := weakEq_augment Q
  have wz : WeakEq (augmentFiber P R a c) := hp.flat.second.augment_weakEq P a c
  have wb : WeakEq ((Kernel.ev a c).map (Morita.Bimodule.barMap (𝟙 P.bimodule) (bimoduleMap v))) :=
    Morita.Bimodule.barMap_weakEquiv (WeakEq.id _) ((bimoduleMap_weakEq _).mpr wv) a c
  have wc : WeakEq ((columnFunctor (B := opp.obj C) B c).map v) := fun b => wv (b, c)
  rw [balancedTensor.isDerivedTensor_iff_map_second f wc (hp.column c),
    ← wz.right, ← Category.assoc, Kernel.square, Category.assoc, wb.right]

variable {P Q}
variable {M : Morita.Bimodule (Morita.IndexedCategory.ofCategory A)
    (Morita.IndexedCategory.ofCategory B)}
  {N : Morita.Bimodule (Morita.IndexedCategory.ofCategory B) (Morita.IndexedCategory.ofCategory C)}
  {S : Morita.Bimodule (Morita.IndexedCategory.ofCategory A) (Morita.IndexedCategory.ofCategory C)}
variable (u : P.bimodule ⟶ M) (v : Q.bimodule ⟶ N)
variable (d : Morita.BalancedPairing M N S)

def factorFiber : balancedTensor (P.row a) (Q.column c) ⟶ S.c a c :=
  (Kernel.ev a c).map (factor u v d)

theorem isDerivedTensor_factorFiber (p : WeakEq u) (q : WeakEq v) :
    balancedTensor.IsDerivedTensor (factorFiber a c u v d) ↔ (d.barMap.app a c).QuasiIso := by
  rw [isDerivedTensor_iff_bar]
  have w : WeakEq ((Kernel.ev a c).map (Morita.Bimodule.barMap u v)) :=
    Morita.Bimodule.barMap_weakEquiv p q a c
  change WeakEq (((Kernel.ev a c).map (Kernel.augment P Q)) ≫ (Kernel.ev a c).map (factor u v d)) ↔
    WeakEq ((Kernel.ev a c).map d.barMap.asHom)
  rw [← Functor.map_comp, augment_factor, Functor.map_comp, w.right]

open Grassmann

theorem balancedPair_factorFiber (b : B.Obj) (x y) :
    Grassmann.map (factorFiber a c u v d) (balancedPair (P.row a) (Q.column c) b x y) =
      bi (d.pairing a b c) (mapFiber u a b x) (mapFiber v b c y) :=
  mapFiber_factor u v d a b c x y

abbrev ofBimodule (M : Morita.Bimodule (Morita.IndexedCategory.ofCategory A)
      (Morita.IndexedCategory.ofCategory B)) :
    Kernel A B :=
  M.kernel

def bimoduleIso (M : Morita.Bimodule (Morita.IndexedCategory.ofCategory A)
      (Morita.IndexedCategory.ofCategory B)) :
    (ofBimodule M).bimodule ≅ M :=
  M.uncurrying.symm

lemma mapFiber_bimoduleIso (a b x) :
    mapFiber (bimoduleIso M).hom a b x = x := Grassmann.map_id x

def factorBimoduleFiber :
    balancedTensor ((ofBimodule M).row a) ((ofBimodule N).column c) ⟶ S.c a c :=
  factorFiber a c (bimoduleIso M).hom (bimoduleIso N).hom d

theorem isDerivedTensor_factorBimoduleFiber :
    balancedTensor.IsDerivedTensor (factorBimoduleFiber a c d) ↔ (d.barMap.app a c).QuasiIso :=
  isDerivedTensor_factorFiber a c _ _ d (WeakEq.iso _) (WeakEq.iso _)

theorem balancedPair_factorBimoduleFiber (b : B.Obj) (x y) :
    Grassmann.map (factorBimoduleFiber a c d)
      (balancedPair ((ofBimodule M).row a) ((ofBimodule N).column c) b x y) =
      bi (d.pairing a b c) x y := by
  rw [factorBimoduleFiber, balancedPair_factorFiber, mapFiber_bimoduleIso, mapFiber_bimoduleIso]

end Kernel

namespace GraphBaseChange

open DGModule Grassmann Kernel

private theorem pre_bi {U V X Y Z : Cochain} (p : Pairing X Y Z) (q : Pairing U V Z)
    (f : X ⟶ U) (g : Y ⟶ V)
    (h : ∀ x y, p.e x y = q.e (chainHom f x) (chainHom g y)) (x y) :
    bi p x y = bi q (Grassmann.map f x) (Grassmann.map g y) := by
  rw [← Grassmann.map_id (bi p x y)]
  exact (pair_naturality_iff p q f g (𝟙 Z)).mpr h x y

theorem rightAct_cograph (t : A ⟶ C) {c a a'}
    (x : GrassmannHom C (t.obj a) c) (y : GrassmannHom A a' a) :
    rightAct (cograph t) x y = x ⋄ₛ via t y := by
  have h := pre_bi ((cograph t).pairRight c a a') (C.comp _ _ _) (𝟙 _) (viaHom t a' a)
    (fun _ _ => rfl) x y
  rw [Grassmann.map_id] at h
  exact h

theorem leftAct_graphModule (s : A ⟶ B) {a a' b}
    (x : GrassmannHom A a a') (y : GrassmannHom B b (s.obj a)) :
    leftAct (graphModule s) x y = via s x ⋄ₛ y := by
  have h := pre_bi ((graphModule s).pairLeft a a' b) (B.comp _ _ _) (viaHom s a a') (𝟙 _)
    (fun _ _ => rfl) x y
  rw [Grassmann.map_id] at h
  exact h

private theorem act_ofBimodule_cograph (t : A ⟶ C) (c) {a a'}
    (y : GrassmannHom A a' a) (x : GrassmannHom C (t.obj a) c) :
    act ((ofBimodule (cograph t)).row c) (op y) x = x ⋄ₛ via t y := by
  refine ((cograph t).kernel_row c (op y) x).trans ?_
  erw [unop_op]
  exact rightAct_cograph t x y

private theorem act_compare (t : A ⟶ C) (c) {a a'}
    (y : GrassmannHom (opp.obj A) a a') (x : GrassmannHom C (t.obj a) c) :
    act ((ofBimodule (cograph t)).row c) y x = act ((DGModule.graph t).row c) y x := by
  obtain ⟨y, rfl⟩ := op_bijective.surjective y
  exact (act_ofBimodule_cograph t c y x).trans (graph_row t y x).symm

def rowCograph (t : A ⟶ C) (c : C.Obj) :
    (ofBimodule (cograph t)).row c ≅ (DGModule.graph t).row c :=
  assembleIso _ _ (fun a => Iso.refl (C.homComplex (t.obj a) c)) (by
    intro a a' y x
    erw [Iso.refl_hom, Iso.refl_hom, Grassmann.map_id, Grassmann.map_id]
    exact act_compare t c y x)

theorem send_rowCograph (t : A ⟶ C) (c a x) :
    send (rowCograph t c).hom a x = x := Grassmann.map_id x

def columnGraphModule (s : A ⟶ B) (b : B.Obj) :
    (ofBimodule (graphModule s)).column b ≅ restrict s (corep b) :=
  assembleIso _ _ (fun a => Iso.refl (B.homComplex b (s.obj a))) (by
    intro a a' x m
    erw [Iso.refl_hom, Iso.refl_hom, Grassmann.map_id, Grassmann.map_id,
      Morita.Bimodule.kernel_column (graphModule s), act_restrict, act_y]
    exact leftAct_graphModule s x m)

theorem send_columnGraphModule (s : A ⟶ B) (b a x) :
    send (columnGraphModule s b).hom a x = x := Grassmann.map_id x

variable {s : A ⟶ B} {t : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

private abbrev pointMap {k : A ⟶ D} (h : s ≫ i = k) (a b) :
    B.homComplex b (s.obj a) ⟶ D.homComplex (i.obj b) (k.obj a) :=
  (graphMap h).app a b

private theorem map_pointMap {k : A ⟶ D} (h : s ≫ i = k) (a b)
    (x : GrassmannHom B b (s.obj a)) :
    Grassmann.map (pointMap h a b) x = BaseChange.transportHom h a ⋄ₛ via i x := by
  cases h
  rw [BaseChange.transportHom_rfl]
  exact (ident_mul (via i x)).symm

theorem bi_pairing (w : CommSq s t i j) {c a b}
    (x : GrassmannHom C (t.obj a) c) (y : GrassmannHom B b (s.obj a)) :
    bi ((barBarAugmentation w.w).pairing c a b) x y =
      via j x ⋄ₛ BaseChange.squareHom w a ⋄ₛ via i y := by
  have h := pre_bi ((barBarAugmentation w.w).pairing c a b)
    (D.comp (i.obj b) (j.obj (t.obj a)) (j.obj c))
    (viaHom j (t.obj a) c) (pointMap w.w a b)
    (fun _ _ => rfl) x y
  exact h.trans (congrArg (fun z : GrassmannHom D (i.obj b) (j.obj (t.obj a)) =>
    via j x ⋄ₛ z) (map_pointMap w.w a b y))

private theorem balancedTensor_map_ext {U U' : DGModule (opp.obj A)} {V V' : DGModule A}
    {Z : Cochain}
    {f : balancedTensor U V ⟶ Z} {g : balancedTensor U' V' ⟶ Z} {r : U ⟶ U'} {s : V ⟶ V'}
    (h : ∀ a x y, Grassmann.map f (balancedPair U V a x y) =
      Grassmann.map g (balancedPair U' V' a (send r a x) (send s a y))) :
    f = balancedTensor.map r s ≫ g := by
  apply balancedTensor.ext
  intro a x y
  rw [Grassmann.map_comp, balancedTensor.map_balancedPair, h]

theorem factorBimoduleFiber_eq (w : CommSq s t i j) (c b) :
    factorBimoduleFiber c b (barBarAugmentation w.w) =
      balancedTensor.map (rowCograph t c).hom (columnGraphModule s b).hom ≫
        BaseChange.collapse w b c := by
  apply balancedTensor_map_ext
  intro a x y
  refine (balancedPair_factorBimoduleFiber c b _ a x y).trans
    (Eq.trans ?_ (BaseChange.collapse_balancedPair w b c a _ _).symm)
  erw [send_rowCograph, send_columnGraphModule]
  exact bi_pairing w x y

theorem isDerivedTensor_collapse (w : CommSq s t i j) (c b) :
    balancedTensor.IsDerivedTensor (BaseChange.collapse w b c) ↔
      ((barMap w.w).app c b).QuasiIso := by
  rw [← balancedTensor.isDerivedTensor_map_iff _ (WeakEq.iso (rowCograph t c).hom)
      (WeakEq.iso (columnGraphModule s b).hom),
    ← factorBimoduleFiber_eq]
  exact isDerivedTensor_factorBimoduleFiber c b _

instance barBaseChange : BarBaseChange where
  test h := by
    rw [BeckChevalley.iff_isDerivedTensor ⟨h⟩]
    constructor
    · exact fun q b c => (isDerivedTensor_collapse ⟨h⟩ c b).mpr (q c b)
    · exact fun k c b => (isDerivedTensor_collapse ⟨h⟩ c b).mp (k b c)

end GraphBaseChange

end

end OAI.CategoryTheory.DG
