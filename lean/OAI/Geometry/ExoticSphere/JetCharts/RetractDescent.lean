import OAI.CategoryTheory.DG.DerivedBimodule.BaseChange
import OAI.CategoryTheory.DG.MarkedComparison
import OAI.Geometry.ExoticSphere.JetCharts.LocalizedBounds
import OAI.Geometry.ExoticSphere.JetCharts.Saturation

/-!
Test properties invariant under equivalences and retracts by changing the coefficient algebra.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG _root_.CategoryTheory
  OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule Function

variable {A B C : Morita.DGAlgebra}

/-- Stable under equivalences and strict retracts. -/
structure RetractStable (p : Morita.RightModule A → Prop) : Prop where
  of_weakEquivalence {M N : Morita.RightModule A} (u : M ⟶ N) : WeakEq u → (p M ↔ p N)
  of_retract {M N : Morita.RightModule A} (u : M ⟶ N) (v : N ⟶ M) : u ≫ v = 𝟙 _ → p N → p M

lemma RetractStable.equiv {p : Morita.RightModule A → Prop} (h : RetractStable p)
    {M N : Morita.RightModule A} (z : Morita.DerivedEquivalence M N) : p M ↔ p N := by
  induction z with
  | forward u hu => exact h.of_weakEquivalence u.asHom (hu rfl)
  | backward v hv => exact (h.of_weakEquivalence v.asHom hv).symm
  | trans _ _ hu hv => exact hu.trans hv

abbrev pullModule (f : A ⟶ B) : Morita.RightModule B ⥤ Morita.RightModule A :=
  Morita.Bimodule.pull (.id _) f

lemma pullModule_we (f : A ⟶ B) {M N : Morita.RightModule B} {u : M ⟶ N} (h : WeakEq u) :
    WeakEq ((pullModule f).map u) :=
  Morita.Bimodule.pull_derives _ _ h

lemma RetractStable.right {p : Morita.RightModule A → Prop} (h : RetractStable p) (f : A ⟶ B) :
    RetractStable (fun M : Morita.RightModule B => p (M.resR f)) where
  of_weakEquivalence u hu := h.of_weakEquivalence _ (pullModule_we f hu)
  of_retract u v e := h.of_retract ((pullModule f).map u) ((pullModule f).map v)
    (by rw [← Functor.map_comp, e]; rfl)

def StableClosure (f : A ⟶ B) (s : Morita.RightModule A → Prop := fun _ => True) :=
  ∀ ⦃p⦄, RetractStable p → ∀ ⦃b : ℤ⦄,
    (∀ M : Morita.RightModule B, M.VanishesBelow b → p (M.resR f)) →
    ∀ M : Morita.RightModule A, s M → M.VanishesBelow b → p M

lemma StableClosure.tighten {s t} {f : A ⟶ B} (h : StableClosure f s) (e : ∀ M, t M → s M) :
    StableClosure f t := fun _ hp _ w M t => h hp w M (e M t)

lemma StableClosure.trans {s} {f : A ⟶ B} {g : B ⟶ C} (h : StableClosure f s)
    (k : StableClosure g) :
    StableClosure (f ≫ g) s :=
  fun _ hp _ w => h hp (fun M => k (hp.right f) w M trivial)

namespace ModuleDescent

variable {P Q R : Morita.Bimodule A B}

/-- Action on cohomology. -/
abbrev atH (f : P ⟶ Q) : Morita.CohomologyMap (P.c () ()) (Q.c () ()) := f.mapCohomology

lemma we (f : P ⟶ Q) : WeakEq f ↔ Bijective (atH f) :=
  ⟨fun h => f.bij h _ _, fun h _ _ => (quasi_iff_total _).mpr h⟩

lemma map_id (x : P.cohomology () ()) : atH (𝟙 P) x = x := Morita.BimoduleMap.id_h x

lemma map_comp (f : P ⟶ Q) (g : Q ⟶ R) (x) :
    atH (f ≫ g) x = atH g (atH f x) := by
  obtain ⟨_, _, rfl⟩ := (P.c () ()).surj x
  rfl

lemma split (f : P ⟶ Q) (g : Q ⟶ P) (e : f ≫ g = 𝟙 _) :
    Injective (atH f) :=
  LeftInverse.injective (g := atH g) (fun _ => by rw [← map_comp, e, map_id])

end ModuleDescent

namespace ModuleDescent

variable (P : Morita.LeftModule A) {M N : Morita.RightModule A}

abbrev tensorMap (u : M ⟶ N) := atH (Morita.Bimodule.barMap u (𝟙 P))

lemma tensorMap_bij {u : M ⟶ N} (h : WeakEq u) : Bijective (tensorMap P u) :=
  (we _).mp (Morita.Bimodule.barMap_weakEquiv h (WeakEq.id P))

lemma tensorMap_inj {u : M ⟶ N} {v : N ⟶ M} (e : u ≫ v = 𝟙 _) :
    Injective (tensorMap P u) :=
  split _ (Morita.Bimodule.barMap v (𝟙 P))
    (by rw [← Morita.Bimodule.barMap_comp, e, Category.id_comp, Morita.Bimodule.barMap_id])

end ModuleDescent

lemma retractStable_bound (P : Morita.LeftModule A) (d : ℤ) :
    RetractStable (fun M => (M ⊚ P).VanishesBelow d) where
  of_weakEquivalence _ w :=
    ⟨fun h _ _ => (Morita.ConeBound.of_bij (ModuleDescent.tensorMap_bij P w)).vanishesBelow (h ..),
     fun h _ _ => (h _ _).of_inj (ModuleDescent.tensorMap_bij P w).1⟩
  of_retract _ _ e h _ _ := (h _ _).of_inj (ModuleDescent.tensorMap_inj P e)

variable {X Y Z : AlgebraModule}

lemma map_bar_word {A' B' C' : Morita.DGAlgebra} {f : Morita.DGFunctor A A'}
    {g : Morita.DGFunctor B B'} {h : Morita.DGFunctor C C'}
    {P : Morita.Bimodule A B} {P' : Morita.Bimodule A' B'} {Q : Morita.Bimodule B C}
      {Q' : Morita.Bimodule B' C'}
    (p : BimoduleMapOver f g P P') (q : BimoduleMapOver g h Q Q') {n} {j j'}
    (s : BarWord B.semicategory n j' j) (x : P.c () j) (y : Q.c j' ()) :
    (p.horiz q).toBimoduleHom.app () () (P.word Q s x y) =
      P'.word Q' (mapIndex g s) (p.app _ _ x) (q.app _ _ y) :=
  p.horiz_word q s x y

lemma apply_word (f : X ⟶ Y) (M : Morita.RightModule Y.base)
    {n} {j j'} (s : BarWord X.base.semicategory n j' j)
    (x : (M.resR f.base).c () j) (y : (module X).c j' ()) :
    (barHom f M).app () () ((M.resR f.base).word (module X) s x y) =
      M.word (module Y) (mapIndex f.base s) x ((moduleMapOver f).app _ _ y) :=
  map_bar_word (BimoduleMapOver.res M (.id _) f.base) (moduleMapOver f) s x y

abbrev pullModuleMap (f : A ⟶ B) {M N : Morita.RightModule B} (u : M ⟶ N) : M.resR f ⟶ N.resR f :=
  (pullModule f).map u

lemma pullModuleMap_we (f : A ⟶ B) {M N : Morita.RightModule B} {u : M ⟶ N} (w : WeakEq u) :
    WeakEq (pullModuleMap f u) :=
  pullModule_we f w

lemma pullModuleMap_split (f : A ⟶ B) {M N : Morita.RightModule B} {u : M ⟶ N} {v : N ⟶ M}
    (e : u ≫ v = 𝟙 _) :
    pullModuleMap f u ≫ pullModuleMap f v = 𝟙 _ :=
  have r := congrArg (pullModule f).map e
  by rw [Functor.map_comp] at r; exact r

lemma apply_square (f : X ⟶ Y) {M N : Morita.RightModule Y.base} (u : M ⟶ N) :
    Morita.Bimodule.barMap (pullModuleMap f.base u) (𝟙 (module X)) ≫ (barHom f N).asHom =
      (barHom f M).asHom ≫ Morita.Bimodule.barMap u (𝟙 (module Y)) := by
  apply Morita.Bimodule.app_ext
  rintro ⟨⟩ ⟨⟩ x
  rw [Morita.Bimodule.comp_app, Morita.Bimodule.comp_app, Morita.Bimodule.arr_app (barHom f M),
      Morita.Bimodule.arr_app (barHom f N)]
  induction x using Morita.Bimodule.wordInduction (M.resR f.base) (module X) with
  | zero => simp
  | add => simp [*]
  | word =>
    rw [Morita.Bimodule.barMap_word, apply_word, apply_word, Morita.Bimodule.barMap_word]
    rfl

lemma audition_apply (f : X ⟶ Y) {M N : Morita.RightModule Y.base} (u : M ⟶ N)
    (x : (M.resR f.base ⊚ module X).cohomology () ()) :
    ModuleDescent.tensorMap (module Y) u (DerivedBimodule.mapBarH f M x) =
      DerivedBimodule.mapBarH f N (ModuleDescent.tensorMap (module X) (pullModuleMap f.base u)
          x) := by
  have h := congrArg (fun v => ModuleDescent.atH v x) (apply_square f u)
  rw [ModuleDescent.map_comp, ModuleDescent.map_comp] at h
  exact h.symm

namespace ModuleDescent

variable {ι : Type*} [Fintype ι] {W : ι → AlgebraModule}
  {f : ∀ i, W i ⟶ Y} {d : ℤ} {M N : Morita.RightModule Y.base}

lemma indie_pull (u : M ⟶ N)
    (k : ∀ i, Injective (tensorMap (module (W i)) (pullModuleMap (f i).base u)))
    (h : IndependentBelow f N d) :
    IndependentBelow f M d := by
  intro g low x gx z i
  refine k i ((h g low _ (fun j =>
    (tensorMap (module (W j)) (pullModuleMap (f j).base u)).map_degree (gx j)) ?_ i).trans (map_zero _).symm)
  simp only [← audition_apply, ← map_sum, z, map_zero]

lemma indie_we {u : M ⟶ N} (w : WeakEq u) :
    IndependentBelow f M d ↔ IndependentBelow f N d := by
  have k := fun i => tensorMap_bij (module (W i)) (pullModuleMap_we (f i).base w)
  refine ⟨?_, indie_pull u (fun i => (k i).1)⟩
  intro h g low x gx z i
  let F i := tensorMap (module (W i)) (pullModuleMap (f i).base u)
  let y i := (F i).inv (k i) (x i)
  have e i : tensorMap (module (W i)) (pullModuleMap (f i).base u) (y i) = x i :=
    (F i).apply_inv ..
  rw [← e i, h g low y (fun j => ((F j).inv (k j)).map_degree (gx j)) _ i, map_zero]
  apply (tensorMap_bij (module Y) w).1
  simp only [map_sum, map_zero, audition_apply, e, z]

end ModuleDescent

lemma retractStable_independent {ι : Type*} [Fintype ι] {W : ι → AlgebraModule}
    (f : ∀ i, W i ⟶ Y) (d : ℤ) : RetractStable (fun M => IndependentBelow f M d) where
  of_weakEquivalence _ := ModuleDescent.indie_we
  of_retract u _ e := ModuleDescent.indie_pull u (fun _ => ModuleDescent.tensorMap_inj _ (pullModuleMap_split _ e))

/-- Base change for a module. -/
def ActsBijectively (f : X ⟶ Y) := ∀ M, Bijective (DerivedBimodule.mapBarH f M)

lemma ActsBijectively.trans {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ActsBijectively f) (k : ActsBijectively g) : ActsBijectively (f ≫ g) := by
  intro M
  rw [funext (DerivedBimodule.mapBarH_comp f g M)]
  exact (k _).comp (h (M.resR g.base))

namespace ModuleDescent

variable {D : Morita.DGAlgebra}

def restrictRight (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (g : D ⟶ C) :
    P ⊚ Q.resR g ⟶ (P ⊚ Q).resR g :=
  ((BimoduleMapOver.id P).horiz (BimoduleMapOver.res Q (.id _) g)).toBimoduleHom.asHom

lemma restrictRight_word (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (g : D ⟶ C)
    {n} {j j'} (s : BarWord B.semicategory n j' j)
    (x : P.c () j) (y : (Q.resR g).c j' ()) :
    (restrictRight P Q g).app () () (P.word (Q.resR g) s x y) =
      P.word Q s x y := by
  have e := map_bar_word (BimoduleMapOver.id P) (BimoduleMapOver.res Q (.id _) g) s x y
  erw [mapIndex_id] at e
  exact e

lemma restrictRight_we (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (g : D ⟶ C) :
    WeakEq (restrictRight P Q g) := by
  change ((BimoduleMapOver.id P).horiz (BimoduleMapOver.res Q (.id _) g)).Quasi
  apply BimoduleMapOver.Quasi.horiz
  · exact Morita.BimoduleMap.quasiIso_id _
  · exact Morita.BimoduleMap.quasiIso_id _
  · exact bijective_id
  · intro _ _
    exact CochainMap.quasiIso_id _

abbrev restrictedDiagonal (f : X ⟶ Y) := Y.base.diagonal.resR f.base

/-- Lift of `apply` at the regular target module, retaining the target-algebra action. -/
def diagonalMap (f : X ⟶ Y) : restrictedDiagonal f ⊚ module X ⟶ Y.base.diagonal ⊚ module Y :=
  ((BimoduleMapOver.res Y.base.diagonal (.id _) f.base).horiz (moduleMapOver f)).cut.asHom

lemma diagonalMap_word (f : X ⟶ Y) {n} {j j'} (s : BarWord X.base.semicategory n j' j)
    (x : (restrictedDiagonal f).c () j) (y : (module X).c j' ()) :
    (diagonalMap f).app () () ((restrictedDiagonal f).word (module X) s x y) =
      Y.base.diagonal.word (module Y) (mapIndex f.base s) x ((moduleMapOver f).app _ _ y) :=
  map_bar_word (BimoduleMapOver.res Y.base.diagonal (.id _) f.base) (moduleMapOver f) s x y

lemma localizeCoordinates_atH {P Q : Morita.Bimodule A B}
    (p : BimoduleMapOver (.id _) (.id _) P Q) :
    atH p.cut.asHom = p.classMap (i := ()) (j := ()) := rfl

lemma enter_diagonalMap (f : X ⟶ Y)
    (x : (restrictedDiagonal f).cohomology () ()) (y : (module X).cohomology () ()) :
    atH (diagonalMap f) (x ⋈ y) = (show Y.base.diagonal.cohomology () () from x) ⋈
      (moduleMapOver f).classMap y := by
  let p := BimoduleMapOver.res Y.base.diagonal (.id _) f.base
  have e : p.classMap x = (show Y.base.diagonal.cohomology () () from x) :=
    Morita.BimoduleMap.id_h (P := Y.base.diagonal) (i := ()) (j := ()) x
  have m := p.horiz_barPair (moduleMapOver f) x y
  rw [e] at m
  rw [diagonalMap, localizeCoordinates_atH]
  exact m

lemma barHom_associator (f : X ⟶ Y) (M : Morita.RightModule Y.base) :
    (Morita.barAssociatorMap M (restrictedDiagonal f) (module X)).asHom ≫
      Morita.Bimodule.barMap (restrictRight M Y.base.diagonal f.base) (𝟙 (module X)) ≫
        (barHom f (M ⊚ Y.base.diagonal)).asHom =
    Morita.Bimodule.barMap (𝟙 M) (diagonalMap f) ≫
      (Morita.barAssociatorMap M Y.base.diagonal (module Y)).asHom := by
  apply Morita.Bimodule.app_ext
  rintro ⟨⟩ ⟨⟩ w
  simp only [Morita.Bimodule.comp_app, Morita.Bimodule.arr_app]
  induction w using Morita.Bimodule.wordInductionFirst M (restrictedDiagonal f ⊚ module X) with
  | zero => simp
  | add => simp [*]
  | @word n j j' d s hs x g hx u =>
    cases j; cases j'
    induction u using Morita.Bimodule.wordInduction (restrictedDiagonal f) (module X) with
    | zero => simp
    | add => simp [*]
    | @word m k k' t y z =>
      cases k; cases k'
      rw [Morita.Bimodule.associate_word _ _ _ hs t hx, CochainMap.map_smul, CochainMap.map_smul,
        Morita.Bimodule.barMap_word, Morita.Bimodule.id_app, apply_word, restrictRight_word,
        Morita.Bimodule.barMap_word, Morita.Bimodule.id_app, diagonalMap_word,
        Morita.Bimodule.associate_word _ _ _ hs _ hx]

lemma weakEq_barHom_diagonal {f : X ⟶ Y} (h : WeakEq (diagonalMap f)) (M : Morita.RightModule Y.base) :
    WeakEq (barHom f (M ⊚ Y.base.diagonal)).asHom := by
  apply (Morita.Bimodule.barMap_weakEquiv (restrictRight_we M Y.base.diagonal f.base)
      (WeakEq.id (module X))).right.mp
  apply (associate_weakEq M (restrictedDiagonal f) (module X)).right.mp
  rw [barHom_associator]
  exact (Morita.Bimodule.barMap_weakEquiv (WeakEq.id M) h).comp (associate_weakEq _ _ _)

lemma map_isWeakEquivalence {f : X ⟶ Y} (h : WeakEq (diagonalMap f))
    (M : Morita.RightModule Y.base) :
    WeakEq (barHom f M).asHom := by
  have w := M.rightAug_quasi.weakEquiv
  apply (Morita.Bimodule.barMap_weakEquiv (pullModuleMap_we f.base w)
      (WeakEq.id (module X))).right.mp
  rw [apply_square]
  exact (weakEq_barHom_diagonal h M).comp (Morita.Bimodule.barMap_weakEquiv w (WeakEq.id (module Y)))

end ModuleDescent

lemma actsBijectively_of_weakEq_diagonalMap {f : X ⟶ Y} (h : WeakEq (ModuleDescent.diagonalMap f)) :
    ActsBijectively f :=
  fun _ => (ModuleDescent.we _).mp (ModuleDescent.map_isWeakEquivalence h _)

namespace ModuleDescent

def augmentationMap (f : X ⟶ Y) : restrictedDiagonal f ⊚ module X ⟶ module Y :=
  diagonalMap f ≫ (module Y).leftAug.asHom

lemma entrance_augmentationMap (f : X ⟶ Y) (x : (restrictedDiagonal f).cohomology () ())
    (y : (module X).cohomology () ()) :
    atH (augmentationMap f) (x ⋈ y) = (show Y.base.cohomHom () () from x) ▷
      (moduleMapOver f).classMap y := by
  rw [augmentationMap, map_comp, enter_diagonalMap]
  exact (module Y).leftAug_barPairing ..

lemma actsBijectively {f : X ⟶ Y} (h : Bijective (atH (augmentationMap f))) : ActsBijectively f :=
  actsBijectively_of_weakEq_diagonalMap ((module Y).leftAug_quasi.weakEquiv.left.mp ((we _).mpr h))

end ModuleDescent

open ModuleDescent

namespace StableClosure

variable {f : A ⟶ B} {U : Morita.Bimodule A B}

lemma of_retract (i : A.diagonal ⟶ U.resR f) (r : U.resR f ⟶ A.diagonal)
    (e : i ≫ r = 𝟙 _) (low : U.ShiftsBound 0) :
    StableClosure f := by
  intro p hp b h M _ m
  have q := h _ (low.apply_zero m)
  have t := (hp.of_weakEquivalence _ (ModuleDescent.restrictRight_we M U f)).mpr q
  apply (hp.of_weakEquivalence _ M.rightAug_quasi.weakEquiv).mp
  apply hp.of_retract (Morita.Bimodule.barMap (𝟙 M) i) (Morita.Bimodule.barMap (𝟙 M) r) _ t
  rw [← Morita.Bimodule.barMap_comp, Category.id_comp, e, Morita.Bimodule.barMap_id]

lemma of_equivalence {s : Morita.RightModule A → Prop}
    (k : ∀ M, s M → ∃ N : Morita.RightModule B, Nonempty (Morita.DerivedEquivalence M (N.resR f))) :
    StableClosure f s := by
  intro p hp b h M t m
  obtain ⟨N, ⟨e⟩⟩ := k M t
  have q := m.equiv e
  exact (hp.equiv e).mpr (h N (fun _ _ => q () ()))

def centralLine (f : A ⟶ B) : A.diagonal ⟶ (Morita.toQuasiFunctor f).bimodule.resR f :=
  let p : BimoduleMapOver f f A.diagonal B.diagonal :=
    { app := fun _ _ => CategoryTheory.DGCat.DGFunctor.map f () ()
      left := fun _ _ => CategoryTheory.DGCat.DGFunctor.map_comp f _ _
      right := fun _ _ => CategoryTheory.DGCat.DGFunctor.map_comp f _ _ }
  p.toBimoduleHom

lemma we (w : WeakEq f) : StableClosure f := by
  apply of_equivalence
  intro M _
  refine ⟨M ⊚ (Morita.toQuasiFunctor f).bimodule, ⟨M.rightUnit.symm.trans ?_⟩⟩
  have i : WeakEq (centralLine f) := fun _ _ => w
  have j :=
    (Morita.Bimodule.barMap_weakEquiv (WeakEq.id M) i).comp (restrictRight_we M
        (Morita.toQuasiFunctor f).bimodule f)
  exact Morita.BimoduleMap.toDerivedIso _ j

end StableClosure

end JetCharts

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped Classical

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule _root_.CategoryTheory Function

variable {A B C : Morita.DGAlgebra} {I : Type}

/-- Stacked copies of a bimodule. -/
def MapBasis {P Q : Morita.Bimodule A B} (u : I → (P ⟶ Q)) :=
  DirectSumBasis (fun i => ((u i).app () ()).map)

namespace MapBasis

variable {P Q : Morita.Bimodule A B} {u : I → (P ⟶ Q)} (h : MapBasis u)

abbrev directSumBasis (h : MapBasis u) :
    DirectSumBasis (fun i => ((u i).app () ()).map) := h

def view (h : MapBasis u) (i : I) : Hom (Q.c () ()) (P.c () ()) where
  map := h.directSumBasis.proj i
  preservesDegree g x hx := by
    apply (P.c () ()).cx.mem_component.mpr
    rw [h.directSumBasis.comm _ ((Q.c () ()).cx.proj g)
      (fun j y => (hom_proj ((u j).app _ _) g y).symm), (Q.c () ()).cx.mem_component.mp hx]
  comm x := (h.directSumBasis.comm (P.c () ()).d (Q.c () ()).d
    (fun j y => (((u j).app _ _).comm y).symm) i x).symm

def projection (h : MapBasis u) (i : I) : Q ⟶ P :=
  let p : BimoduleMapOver (.id _) (.id _) Q P := {
    app := fun _ _ => h.view i
    left a y :=
      (h.directSumBasis.comm ((P.pairLeft () () ()).e a) ((Q.pairLeft () () ()).e a)
        (fun j _ => ((u j).underlying.left_natural ..).symm) i y).symm
    right y b :=
      (h.directSumBasis.comm ((P.pairRight () () ()).e.flip b) ((Q.pairRight () () ()).e.flip b)
        (fun j _ => ((u j).underlying.right_natural ..).symm) i y).symm }
  p.cut

lemma mapMatrix (i j : I) (x) :
    (h.projection i).app () () ((u j).app () () x) = if i = j then x else 0 :=
  h.directSumBasis.proj_apply ..

lemma split (i : I) : u i ≫ h.projection i = 𝟙 _ := by
  apply Morita.Bimodule.app_ext
  rintro ⟨⟩ ⟨⟩ x
  rw [Morita.Bimodule.comp_app, mapMatrix, ite_eq_left rfl, Morita.Bimodule.id_app]

lemma mapMatrix_more (R : Morita.Bimodule B C) (i j : I) (x) :
    (Morita.Bimodule.barMap (h.projection i) (𝟙 R)).app () ()
      ((Morita.Bimodule.barMap (u j) (𝟙 R)).app () () x) =
        if i = j then x else 0 := by
  induction x using Morita.Bimodule.wordInduction P R with
  | zero => simp
  | add => split <;> simp_all
  | @word n k k' s y z =>
    cases k; cases k'
    rw [Morita.Bimodule.barMap_word, Morita.Bimodule.barMap_word, mapMatrix, Morita.Bimodule.id_app,
        Morita.Bimodule.id_app]
    split <;> simp

include h

lemma more (R : Morita.Bimodule B C) : MapBasis (fun i => Morita.Bimodule.barMap (u i) (𝟙 R)) := by
  constructor
  · apply DirectSumBasis.inj_of_independent
    intro x s e i hi
    have m := congrArg ((Morita.Bimodule.barMap (h.projection i) (𝟙 R)).app () ()).map e
    rw [map_sum, map_zero] at m
    change (∑ j ∈ s, (Morita.Bimodule.barMap (h.projection i) (𝟙 R)).app () ()
      ((Morita.Bimodule.barMap (u j) (𝟙 R)).app () () (x j))) = 0 at m
    simpa [mapMatrix_more, hi] using m
  · intro x
    induction x using Morita.Bimodule.wordInduction Q R with
    | zero => exact ⟨0,map_zero _⟩
    | add _ _ j k =>
      obtain ⟨x, rfl⟩ := j; obtain ⟨y, rfl⟩ := k
      exact ⟨_, map_add _ x y⟩

    | @word n k k' s y z =>
      cases k'; cases k
      induction y using h.directSumBasis.induct with
      | zero => exact ⟨0,by simp⟩
      | add _ _ j l =>
        obtain ⟨x, hx⟩ := j; obtain ⟨x', hx'⟩ := l
        exact ⟨x+x', by rw [map_add, hx, hx', map_add]; rfl⟩
      | row i y =>
        refine ⟨Finsupp.single i (P.word R s y z), ?_⟩
        rw [Finsupp.lsum_single]
        change (Morita.Bimodule.barMap (u i) (𝟙 R)).app () () (P.word R s y z) = _
        rw [Morita.Bimodule.barMap_word, Morita.Bimodule.id_app]
        rfl

lemma coh : DirectSumBasis (fun i => (ModuleDescent.atH (u i)).toLinearMap) :=
  h.directSumBasis.coh fun _ => CohomologyAction.hom _

end MapBasis

def GradedBasis (A : Morita.DGAlgebra) (Q : CategoryTheory.BigradedDG.RightModule A.semicategory)
    (R : CategoryTheory.BigradedDG.LeftModule A.semicategory)
    (e : I → Morita.Cohomology (Q.C ())) :=
  DirectSumBasis (fun i => ((Q.barData R).at0 ()).H.e (e i))

lemma gradedBasis (Q : Morita.Bimodule C A) (R : Morita.Bimodule A B) (e : I → Q.cohomology () ()) :
    GradedBasis A (Q.underlying.right ()) (R.underlying.left ()) e ↔
    DirectSumBasis (fun i => Morita.barPairing (e i) : I → R.cohomology () () →ₗ[ℂ]
        (Q ⊚ R).cohomology () ()) := .rfl

/-- A row decomposition from the diagonal gives, after tensoring against `R`, rows by entrance
from `R`. -/
lemma MapBasis.arrivals {Q : Morita.Bimodule A A} {u : I → (A.diagonal ⟶ Q)}
    (h : MapBasis u) (R : Morita.Bimodule A B) :
    DirectSumBasis (fun i => Morita.barPairing
      (ModuleDescent.atH (u i) (A.one ())) : I → R.cohomology () () →ₗ[ℂ] (Q ⊚ R).cohomology () ()) := by
  -- Change source of rows by left unit.
  let e : R.cohomology () () →ₗ[ℂ] (A.diagonal ⊚ R).cohomology () () :=
    Morita.barPairing (show A.diagonal.cohomology () () from A.one ())
  have b : Bijective e := by
    have g := Morita.BimoduleMap.bij _ R.leftAug_quasi () ()
    have m : (R.leftAug.mapCohomology (i := ()) (j := ())) ∘ e = id := by
      funext x
      exact (R.leftAug_barPairing (A.one ()) x).trans (Morita.one_leftAction x)
    exact (g.of_comp_iff' e).mp (by rw [m]; exact bijective_id)
  let k := LinearEquiv.ofBijective e b
  refine (h.more R).coh.via (Equiv.refl _) k.symm (LinearEquiv.refl _ _) ?_
  intro i x
  obtain ⟨x, rfl⟩ := k.surjective x
  rw [LinearEquiv.symm_apply_apply]
  exact ((u i).barMap_barPairing (.id R) (A.one ()) x).trans (by rw [Morita.BimoduleMap.id_h]; rfl)

lemma rel_directSumBasis {P : Morita.Bimodule A B} {e : I → P.cohomology () ()} {w : I → Degree}
    (r : Morita.DerivedBasis P w e) {d : ℤ} (h : ∀ i, d ≤ totalDegree (w i)) :
    P.ShiftsBound d := by
  intro M b low _ _ g lt x gx
  obtain ⟨s, y, gy, rfl⟩ := r.spans M g x gx
  apply Finset.sum_eq_zero
  intro i _
  have n := h i
  have u : totalDegree (g - w i) < b := by simp [totalDegree] at *; omega
  rw [low () () u (gy i), map_zero, LinearMap.zero_apply]

namespace CentralCycleBasis

variable {g : A ⟶ B} {z : I → B.complex} (h : CentralCycleBasis g z)

def multiplyCycle (h : CentralCycleBasis g z) (i : I) : Hom B.complex B.complex where
  map := (B.compPair () () ()).e (z i)
  preservesDegree _ _ hx := by simpa only [zero_add] using (B.compPair ..).deg (h.degree i) hx
  comm y := by
    rw [(B.compPair ..).diff (h.degree i), h.cycle, map_zero]
    simp

def multiplicationMap (h : CentralCycleBasis g z) (i : I) :
    A.diagonal ⟶ (Morita.toQuasiFunctor g).bimodule.resR g :=
  let b := (B.compPair () () ()).e
  let t := Morita.DGAlgebra.chainMap g
  let p : BimoduleMapOver g g A.diagonal B.diagonal := {
    app := fun _ _ => (h.multiplyCycle i).comp t
    left a y := by
      change b (z i) (t ((A.compPair ..).e a y)) = b (t a) (b (z i) (t y))
      have m : t ((A.compPair ..).e a y) = b (t a) (t y) :=
        CategoryTheory.DGCat.DGFunctor.map_comp g _ _
      rw [m]
      exact (B.assoc ..).trans <| Eq.trans
        (congrArg (fun x => b x (t y)) (h.comm i (t a))) (B.assoc ..).symm
    right x a := by
      change b (z i) (t ((A.compPair ..).e x a)) = b (b (z i) (t x)) (t a)
      have m : t ((A.compPair ..).e x a) = b (t x) (t a) :=
        CategoryTheory.DGCat.DGFunctor.map_comp g _ _
      rw [m]; exact B.assoc ..
  }
  p.toBimoduleHom

lemma multiplicationMap_cycleClass (i : I) :
    ModuleDescent.atH (h.multiplicationMap i) (A.one ()) = (h.cycleClass i).val :=
  Cochain.cl_congr B.complex <| Eq.trans
    (congrArg ((B.compPair () () ()).e (z i)) (CategoryTheory.DGCat.DGFunctor.map_unit g ()))
      (B.comp_id ..)

lemma mapBasis : MapBasis h.multiplicationMap := h.directSumBasis

lemma stableClosure [Nonempty I] (h : CentralCycleBasis g z) : StableClosure g := by
  let i : I := Classical.arbitrary I
  exact StableClosure.of_retract (h.multiplicationMap i) (h.mapBasis.projection i)
    (h.mapBasis.split i)
    (rel_directSumBasis (basisExpansion h.multiplication_basis (d := fun _ => 0) h.gr).basis (by simp [totalDegree]))

end CentralCycleBasis

lemma DirectSumBasis.induced_bijective {U V W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {l : I → U →ₗ[ℂ] V} {k : I → U →ₗ[ℂ] W}
    (h : DirectSumBasis l) (h' : DirectSumBasis k) (m : V →ₗ[ℂ] W)
    (e : ∀ i x, m (l i x) = k i x) :
    Bijective m := by
  have a : CategoryTheory.HorizontalBar.DirectSumBasis (fun i x => l i x) :=
    ⟨h.independent, h.spans⟩
  have b : CategoryTheory.HorizontalBar.DirectSumBasis (fun i x => k i x) :=
    ⟨h'.independent, h'.spans⟩
  exact a.bijective b m e (fun _ => map_zero _)

variable {X Y : AlgebraModule}

lemma CentralCycleBasis.actsBijectively {f : X ⟶ Y} {z : I → Y.base.complex}
    (h : CentralCycleBasis f.base z) (k : CycleActionBasis f h.cycleClass) :
    ActsBijectively f := by
  have m : DirectSumBasis (fun i => Morita.barPairing
      (show (ModuleDescent.restrictedDiagonal f).cohomology () () from (h.cycleClass i).val) :
        I → (module X).cohomology () () →ₗ[ℂ] (ModuleDescent.restrictedDiagonal f ⊚ module X).cohomology () ()) := by
    have t := (gradedBasis _ (module X) _).mpr (h.mapBasis.arrivals (module X))
    simp only [h.multiplicationMap_cycleClass] at t
    exact (gradedBasis (ModuleDescent.restrictedDiagonal f) (module X) _).mp t
  apply ModuleDescent.actsBijectively
  exact m.induced_bijective k (ModuleDescent.atH (ModuleDescent.augmentationMap f)).toLinearMap
    (fun _ _ => ModuleDescent.entrance_augmentationMap ..)

end JetCharts

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule _root_.CategoryTheory Function

lemma bijective_of_fractionCriterion {D X Y Z : Type} [Zero X] [AddCommGroup Y] [AddCommGroup Z]
    {S : Set D} {a : D → X → X} {b : D → Y → Y} {c : D → Z → Z}
    {p : X → Y} {q : X → Z}
    (h : Morita.FractionCriterion S a b p) (k : Morita.FractionCriterion S a c q)
    (act : ∀ d x, p (a d x) = b d (p x))
    (b_zero : ∀ d, b d 0 = 0) (c_zero : ∀ d, c d 0 = 0)
    (p_zero : p 0 = 0)
    (m : Y →+ Z)
    (step : ∀ d y, m (b d y) = c d (m y))
    (move : ∀ x, m (p x) = q x) :
    Bijective m := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨d, hd, x, e⟩ := h.clearsDenominators y
    obtain ⟨r, hr, t⟩ := k.kernel_torsion x (by rw [←move, ←e, step, hy, c_zero])
    apply (h.action_bijective d hd).1
    apply (h.action_bijective r hr).1
    simp only [e]
    rw [←act, t, p_zero, b_zero, b_zero]

  · intro z
    obtain ⟨d, hd, x, e⟩ := k.clearsDenominators z
    obtain ⟨y, ey⟩ := (h.action_bijective d hd).2 (p x)
    refine ⟨y, (k.action_bijective d hd).1 ?_⟩
    rw [←step, ey, move, e]

variable {A B : Morita.DGAlgebra}

lemma lact_bijective {s : Morita.AlgebraCohomology A} (hs : IsUnit s) (P : Morita.Bimodule A B) :
    Bijective (fun x : P.cohomology () () => s.val ▷ x) := by
  obtain ⟨s, rfl⟩ := hs
  refine ⟨LeftInverse.injective (g := fun x => ((s.inv : Morita.AlgebraCohomology A).val) ▷ x) ?_,
      ?_⟩
  · intro x
    change _ ▷ _ ▷ x = x
    rw [←Morita.leftAction_assoc]
    change (s.inv * (s : Morita.AlgebraCohomology A)).val ▷ x = x
    rw [s.inv_val]
    exact Morita.one_leftAction x
  · intro x
    refine ⟨((s.inv : Morita.AlgebraCohomology A).val) ▷ x, ?_⟩
    change _ ▷ _ ▷ x = x
    rw [←Morita.leftAction_assoc]
    change ((s : Morita.AlgebraCohomology A) * s.inv).val ▷ x = x
    rw [s.val_inv]
    exact Morita.one_leftAction x

lemma StableClosure.localization (L : Morita.FractionCalculus) {g : A ⟶ B} {D}
    (loc : Morita.IsLocalization (Morita.generatedFamilies D) (Morita.toQuasiFunctor g)) :
    StableClosure g (LocalModule D) := by
  apply StableClosure.of_equivalence
  intro M t
  let N := M ⊚ (Morita.toQuasiFunctor g).bimodule
  let e :
      Morita.DerivedEquivalence (N ⊚ (MarkedDG.strictRight g).bimodule) ((N ⊚ B.diagonal).resR g) :=
    Morita.BimoduleMap.toDerivedIso (ModuleDescent.restrictRight N B.diagonal g) (ModuleDescent.restrictRight_we _ _ _)
  exact ⟨_, ⟨(t.descent L loc (MarkedDG.strictRight g)).trans e⟩⟩

lemma localized_bij (L : Morita.FractionCalculus) {F : Morita.AlgebraMorphism A B}
    {S : Set (Morita.EndFamily A)}
    (loc : Morita.IsLocalization S F) (r : Morita.RightAdjoint F)
    {P : Morita.LeftModule A} {Q : Morita.LeftModule B}
    (q : P.cohomology () () → Q.cohomology () ())
    (w : Morita.FractionCriterion S (fun s x => (s ()).val ▷ x)
      (fun s y => F.mapCohomology (s ()).val ▷ y) q)
    (v : r.bimodule ⊚ P ⟶ Q)
    (e : ∀ x, ModuleDescent.atH v (r.generator () ⋈ x) = q x) :
    Bijective (ModuleDescent.atH v) :=
  bijective_of_fractionCriterion ((L.bimoduleFractions loc).left P r () ()) w
    (fun s x => by rw [Morita.barPairing_leftAction, r.generator_turn, Morita.barPairing_balance])
    (fun _ => map_zero _)
    (fun _ => map_zero _)
    (map_zero _)
    (ModuleDescent.atH v).toLinearMap.toAddMonoidHom
    (fun _ _ => v.leftAction _ _) e

variable {X Y : AlgebraModule}

lemma LocalizesCohomology.actsBijectively (L : Morita.FractionCalculus) {f : X ⟶ Y} {D}
    (h : LocalizesCohomology f D)
    (loc : Morita.IsLocalization (Morita.generatedFamilies D) (Morita.toQuasiFunctor f.base)) :
    ActsBijectively f := by
  apply ModuleDescent.actsBijectively
  refine localized_bij L loc (MarkedDG.strictRight f.base)
    ((moduleMapOver f).classMap (i := ()) (j := ())) ?_ (ModuleDescent.augmentationMap f) ?_

  · constructor
    · intro s hs
      exact lact_bijective (loc.inverts s hs ()) _
    · intro x hx
      obtain ⟨a, ha, k⟩ := h.ker x hx
      exact ⟨fun _ => a, ha, k⟩
    · intro y
      obtain ⟨a, ha, x, k⟩ := h.sur y
      exact ⟨fun _ => a, ha, x, k⟩
  · intro x
    erw [ModuleDescent.entrance_augmentationMap, MarkedDG.strictRight_generator]
    exact Morita.one_leftAction _

end JetCharts

end

end OAI.Geometry.ExoticSphere
