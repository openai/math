import OAI.CategoryTheory.BigradedDG.Morita.Transposition
import OAI.CategoryTheory.DG.DerivedBimodule.Strictification

/-!
Bar multiplication detects base change for DG algebra squares. The condition respects pasting and
weak equivalences of squares.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}
  {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {R : Morita.Bimodule C D}
  {U : Morita.Bimodule A C} {V : Morita.Bimodule B D} {W : Morita.Bimodule A D}

structure AssocPairings (d : Morita.BalancedPairing P Q U) (e : Morita.BalancedPairing Q R V)
    (l : Morita.BalancedPairing U R W) (r : Morita.BalancedPairing P V W) : Prop where
  assoc (i j k z) (x : P.c i j) (y : Q.c j k) (w : R.c k z) :
    (l.pairing i k z).e ((d.pairing i j k).e x y) w =
      (r.pairing i j z).e x ((e.pairing j k z).e y w)

lemma associate_weakEq (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C)
    (R : Morita.Bimodule C D) :
    WeakEq (Morita.barAssociatorMap P Q R).asHom :=
  fun _ _ => Bimodule.Map.assoc_quasi (P := R.underlying) (Q := Q.underlying)
    (R := P.underlying) _ _

namespace AssocPairings
variable {d : Morita.BalancedPairing P Q U} {e : Morita.BalancedPairing Q R V}
  {l : Morita.BalancedPairing U R W} {r : Morita.BalancedPairing P V W}

lemma comm (h : AssocPairings d e l r) :
    (Morita.barAssociatorMap P Q R).asHom ≫ Morita.Bimodule.barMap d.barMap.asHom (𝟙 _) ≫
      l.barMap.asHom =
      Morita.Bimodule.barMap (𝟙 _) e.barMap.asHom ≫ r.barMap.asHom := by
  apply Morita.Bimodule.app_ext
  intro i z b
  simp only [Morita.Bimodule.comp_app, Morita.Bimodule.arr_app]
  induction b using Morita.Bimodule.wordInductionFirst P (Q ⊚ R) with
  | zero => simp
  | add => simp [*]
  | @word n j j' fee s hs x g hx b =>
    induction b using Morita.Bimodule.wordInduction Q R with
    | zero => simp
    | add => simp [*]
    | @word m k k' t y w =>
      rw [Morita.Bimodule.associate_word _ _ _ hs t hx, CochainMap.map_smul, CochainMap.map_smul,
        Morita.Bimodule.barMap_word, Morita.Bimodule.barMap_word, Morita.Bimodule.id_app, Morita.Bimodule.id_app,
        Morita.Bimodule.arr_app, Morita.Bimodule.arr_app]
      cases n with
      | succ => rw [r.barMap_vanishes_on_words,d.barMap_vanishes_on_words]; simp
      | zero =>
        cases m with
        | succ => rw [l.barMap_vanishes_on_words,e.barMap_vanishes_on_words]; simp
        | zero =>
          cases s; cases t
          simp only [Morita.Bimodule.word_nil, Morita.BalancedPairing.barMap_app]
          simp [Bimodule.Map.assocSign, DoubleBar.Double.twist, DoubleComplex.braid_zero, h.assoc]

lemma iff_weakEq (h : AssocPairings d e l r) (hd : d.barMap.QuasiIso) (he : e.barMap.QuasiIso) :
    l.barMap.QuasiIso ↔ r.barMap.QuasiIso := by
  have w := (associate_weakEq P Q R)
  have a := Morita.Bimodule.barMap_weakEquiv (f := d.barMap.asHom) hd (WeakEq.id R)
  have b := Morita.Bimodule.barMap_weakEquiv (WeakEq.id P) (g := e.barMap.asHom) he
  change WeakEq l.barMap.asHom ↔ WeakEq r.barMap.asHom
  rw [← a.right, ← w.right, h.comm, b.right]

end AssocPairings

variable {I' J' K' : Type} {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'}
  {C' : Morita.IndexedCategory K'}
  {P' : Morita.Bimodule A' B'} {Q' : Morita.Bimodule B' C'} {U' : Morita.Bimodule A' C'}

lemma augmentation_word_plus (d : Morita.BalancedPairing P Q U)
    {n i j j' k} (s : BarWord B.semicategory (n+1) j j') (x : P.c i j') (y : Q.c j k) :
    d.barMap.app i k (word s x y) = 0 :=
  d.barMap_vanishes_on_words s x y

lemma pairing_square {f : Morita.DGFunctor A A'} {g : Morita.DGFunctor B B'}
    {h : Morita.DGFunctor C C'}
    (d : Morita.BalancedPairing P Q U) (d' : Morita.BalancedPairing P' Q' U')
    (p : BimoduleMapOver f g P P') (q : BimoduleMapOver g h Q Q') (u : BimoduleMapOver f h U U')
    (hp : ∀ i j k x y,
      u.app i k ((d.pairing i j k).e x y) =
        (d'.pairing _ _ _).e (p.app i j x) (q.app j k y)) :
    ∀ i k z,
      u.app i k (d.barMap.app i k z) =
        d'.barMap.app _ _ ((p.horiz q).app i k z) := by
  intro i k z
  induction z using words with
  | zero => simp
  | add => simp [*]
  | raw n j j' s x y =>
    rw [BimoduleMapOver.horiz_word]
    cases n with
    | succ => rw [augmentation_word_plus,augmentation_word_plus]; simp
    | zero =>
      change B.semicategory.Obj at j j'
      cases s
      rw [mapIndex, word_nil, word_nil, d.barMap_app, d'.barMap_app, hp]

/-- Restrict external actions. -/
def pairing_res (d : Morita.BalancedPairing P Q U) (f : Morita.DGFunctor A' A)
    (g : Morita.DGFunctor C' C) :
    Morita.BalancedPairing (P.resL f) (Q.resR g) (U.res f g) where
  pairing _ _ _ := d.pairing _ _ _
  balance _ _ _ _ := d.balance _ _ _ _
  left i i' _ _ a := d.left _ _ _ _ (f.map i i' a)
  right _ _ k k' x y a := d.right _ _ _ _ x y (g.map k' k a)

lemma pairing_res_weakEq_iff (d : Morita.BalancedPairing P Q U) (f : Morita.DGFunctor A' A)
    (g : Morita.DGFunctor C' C)
    (hf : Function.Surjective f.obj) (hg : Function.Surjective g.obj) :
    (pairing_res d f g).barMap.QuasiIso ↔ d.barMap.QuasiIso := by
  constructor
  · intro h i k
    obtain ⟨i, rfl⟩ := hf i
    obtain ⟨k, rfl⟩ := hg k
    exact h i k
  exact fun h i k => h (f.obj i) (g.obj k)

end

end OAI.CategoryTheory.DG.DerivedBimodule

/-!
## Vertical `DerivedBaseChange` squares for DG algebras

For strict arrows.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {A B C D : Morita.DGAlgebra}

abbrev cograph (f : A ⟶ B) : Morita.Bimodule B A := B.diagonal.resR f

abbrev graphModule (f : A ⟶ B) : Morita.Bimodule A B := B.diagonal.resL f

abbrev restrictedDiag (f : A ⟶ C) (g : B ⟶ C) : Morita.Bimodule A B := C.diagonal.res f g

abbrev mu (A : Morita.DGAlgebra) := A.compPair () () ()

open BigradedDG.Morita.DGAlgebra (chainMap)

lemma on_mu (f : A ⟶ B) (x y) :
    chainMap f ((mu A).e x y) = (mu B).e (chainMap f x) (chainMap f y) :=
  DGCat.DGFunctor.map_comp f x y

lemma on_one (f : A ⟶ B) : chainMap f (A.id ()) = B.id () :=
  DGCat.DGFunctor.map_unit f ()

lemma on_comp (f : A ⟶ B) (g : B ⟶ C) (x) :
    chainMap (f ≫ g) x = chainMap g (chainMap f x) := rfl

lemma mu_assoc (x y z : A.complex) :
    (mu A).e x ((mu A).e y z) = (mu A).e ((mu A).e x y) z :=
  A.assoc x y z

section Bar
variable {s : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {t : C ⟶ D}

def barAugmentation (h : s ≫ i = g ≫ t) :
    Morita.BalancedPairing (cograph g) (graphModule s) (restrictedDiag t i) where
  pairing _ _ _ := ((mu D).arg₁ (chainMap t)).arg₂ (chainMap i)
  balance := by
    intro _ _ _ _ x a y
    change (mu D).e (chainMap t ((mu C).e x (chainMap g a))) (chainMap i y) =
      (mu D).e (chainMap t x) (chainMap i ((mu B).e (chainMap s a) y))
    rw [on_mu, on_mu, mu_assoc, ← on_comp, ← on_comp, h]
  left := by
    intro _ _ _ _ c x y
    change (mu D).e (chainMap t ((mu C).e c x)) (chainMap i y) =
      (mu D).e (chainMap t c) ((mu D).e (chainMap t x) (chainMap i y))
    rw [on_mu, mu_assoc]
  right := by
    intro _ _ _ _ x y b
    change (mu D).e (chainMap t x) (chainMap i ((mu B).e y b)) =
      (mu D).e ((mu D).e (chainMap t x) (chainMap i y)) (chainMap i b)
    rw [on_mu, mu_assoc]

def barMap (h : s ≫ i = g ≫ t) :
    Morita.BimoduleMap (cograph g ⊚ graphModule s) (restrictedDiag t i) :=
  (barAugmentation h).barMap

def TwoSidedBaseChange (h : s ≫ i = g ≫ t) : Prop :=
  (barMap h).QuasiIso ∧ (barMap h.symm).QuasiIso

end Bar

def ArrowBaseChange {s t : ArrowDiagram Morita.DGAlgebra} (d : DerivedHom s t) : Prop :=
  ∀ {r v : ArrowDiagram Morita.DGAlgebra} (k : r ⟶ v), ArrowIso d (ho k) → TwoSidedBaseChange
    (ArrowDiagram.comm k)

def DerivedBaseChange (s : DerivedHom A B) (g : DerivedHom A C) (i : DerivedHom B D)
    (t : DerivedHom C D) :
    Prop :=
  ∃ (r v : ArrowDiagram Morita.DGAlgebra) (d : DerivedHom r v), ArrowBaseChange d ∧
    Nonempty (SquarePresentation s g i t d)

lemma ArrowBaseChange.strict {s t : ArrowDiagram Morita.DGAlgebra} (k : s ⟶ t)
    (h : ArrowBaseChange (ho k)) :
    TwoSidedBaseChange (ArrowDiagram.comm k) :=
  h k (ArrowIso.refl _)

lemma ArrowBaseChange.congr {s t s' t' : ArrowDiagram Morita.DGAlgebra} {d : DerivedHom s t}
    {d' : DerivedHom s' t'}
    (e : ArrowIso d d') : ArrowBaseChange d ↔ ArrowBaseChange d' :=
  ⟨fun h _ _ k q => h k (e.trans q), fun h _ _ k q => h k (e.symm.trans q)⟩

lemma SquarePresentation.arrowBaseChange {s : DerivedHom A B} {g : DerivedHom A C}
    {i : DerivedHom B D} {t : DerivedHom C D}
    {r v : ArrowDiagram Morita.DGAlgebra} {d : DerivedHom r v}
    (e : SquarePresentation s g i t d) (h : ArrowBaseChange d) : DerivedBaseChange s g i t :=
  ⟨r, v, d, h, ⟨e⟩⟩

end

end OAI.CategoryTheory.DG.DerivedBimodule

/-!
## Pasting algebra squares

Pasting of squares on both sides.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

open BigradedDG.Morita.DGAlgebra (chainMap)

attribute [local irreducible] Morita.BalancedPairing.barMap
variable {A B C D : Morita.DGAlgebra}
variable {s : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {t : C ⟶ D}
variable {E F : Morita.DGAlgebra} {k : C ⟶ E} {l : D ⟶ F} {u : E ⟶ F}

def cographAugmentation (g : A ⟶ C) (k : C ⟶ E) :
    Morita.BalancedPairing (cograph k) (cograph g) (cograph (g ≫ k)) :=
  pairing_res (cograph k).rightBalancedPairing (.id _) g

private lemma surjective_unit (f : Unit → Unit) : Function.Surjective f := fun _ => ⟨(), rfl⟩

lemma cograph_quasi (g : A ⟶ C) (k : C ⟶ E) : (cographAugmentation g k).barMap.QuasiIso :=
  (pairing_res_weakEq_iff (cograph k).rightBalancedPairing (.id _) g (surjective_unit _)
      (surjective_unit _)).mpr
    (cograph k).rightAug_quasi

def graphModuleAugmentation (g : A ⟶ C) (k : C ⟶ E) :
    Morita.BalancedPairing (graphModule g) (graphModule k) (graphModule (g ≫ k)) :=
  pairing_res (graphModule k).leftBalancedPairing g (.id _)

lemma graphModule_quasi (g : A ⟶ C) (k : C ⟶ E) : (graphModuleAugmentation g k).barMap.QuasiIso :=
  (pairing_res_weakEq_iff (graphModule k).leftBalancedPairing g (.id _) (surjective_unit _)
      (surjective_unit _)).mpr
    (graphModule k).leftAug_quasi

variable (a : s ≫ i = g ≫ t) (b : t ≫ l = k ≫ u)
include a b

lemma paste_eq : s ≫ i ≫ l = (g ≫ k) ≫ u := by
  rw [← assoc, a, assoc, b, assoc]

lemma paste_quad :
    AssocPairings (cographAugmentation g k) (barAugmentation a) (barAugmentation (paste_eq a b))
      (pairing_res (barAugmentation b) (.id _) i) where
  assoc _ _ _ _ x y z := by
    change (mu F).e (chainMap u ((mu E).e x (chainMap k y))) (chainMap (i ≫ l) z) =
      (mu F).e (chainMap u x) (chainMap l ((mu D).e (chainMap t y) (chainMap i z)))
    rw [on_mu, on_mu, mu_assoc, ← on_comp k, ← on_comp t, ← on_comp i, b]

lemma paste_quad' :
    AssocPairings (barAugmentation a.symm) (graphModuleAugmentation g k)
      (pairing_res (barAugmentation b.symm) i (.id _)) (barAugmentation (paste_eq a b).symm) where
  assoc _ _ _ _ x y z := by
    change (mu F).e (chainMap l ((mu D).e (chainMap i x) (chainMap t y))) (chainMap u z) =
      (mu F).e (chainMap (i ≫ l) x) (chainMap u ((mu E).e (chainMap k y) z))
    rw [on_mu, on_mu, mu_assoc, ← on_comp k, ← on_comp t, ← on_comp i, b]

lemma baseChange_paste_iff (h : TwoSidedBaseChange a) :
    TwoSidedBaseChange (paste_eq a b) ↔ TwoSidedBaseChange b :=
  and_congr
    (((paste_quad a b).iff_weakEq (cograph_quasi g k) h.1).trans
      (pairing_res_weakEq_iff (barAugmentation b) (.id _) i (surjective_unit _) (surjective_unit _)))
    (((paste_quad' a b).iff_weakEq h.2 (graphModule_quasi g k)).symm.trans
      (pairing_res_weakEq_iff (barAugmentation b.symm) i (.id _) (surjective_unit _) (surjective_unit _)))

omit a b

lemma baseChange_comp_iff {s t u : ArrowDiagram Morita.DGAlgebra} (f : s ⟶ t) (g : t ⟶ u)
    (h : TwoSidedBaseChange (ArrowDiagram.comm f)) :
    TwoSidedBaseChange (ArrowDiagram.comm (f ≫ g)) ↔ TwoSidedBaseChange (ArrowDiagram.comm g) :=
  baseChange_paste_iff _ _ h

lemma TwoSidedBaseChange.flip {a : s ≫ i = g ≫ t} (h : TwoSidedBaseChange a) :
    TwoSidedBaseChange a.symm := ⟨h.2, h.1⟩

lemma baseChange_id (s : A ⟶ B) :
    TwoSidedBaseChange (show s ≫ 𝟙 _ = 𝟙 _ ≫ s from by simp) :=
  ⟨(graphModule s).leftAug_quasi, (cograph s).rightAug_quasi⟩

end

end OAI.CategoryTheory.DG.DerivedBimodule

/-! ## Vertical cubes -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

open BigradedDG.Morita.DGAlgebra (chainMap)

variable {A B C D : Morita.DGAlgebra}
variable {s : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {t : C ⟶ D}

variable {A' B' C' D' : Morita.DGAlgebra}
  {s' : A' ⟶ B'} {g' : A' ⟶ C'} {i' : B' ⟶ D'} {t' : C' ⟶ D'}
  {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {d : D ⟶ D'}

def restrictedDiag_mapOver (ht : t ≫ d = c ≫ t') (hi : i ≫ d = b ≫ i') :
    BimoduleMapOver c b (restrictedDiag t i) (restrictedDiag t' i') where
  app _ _ := chainMap d
  left x y := by
    change chainMap d ((mu D).e (chainMap t x) y) =
      (mu D').e (chainMap (c ≫ t') x) (chainMap d y)
    rw [on_mu, ← ht, on_comp]
  right x y := by
    change chainMap d ((mu D).e x (chainMap i y)) =
      (mu D').e (chainMap d x) (chainMap (b ≫ i') y)
    rw [on_mu, ← hi, on_comp]

def cograph_mapOver (hg : g ≫ c = a ≫ g') :
    BimoduleMapOver c a (cograph g) (cograph g') :=
  restrictedDiag_mapOver (t := 𝟙 C) (t' := 𝟙 C') (by simp) hg

def graphModule_mapOver (hs : s ≫ b = a ≫ s') :
    BimoduleMapOver a b (graphModule s) (graphModule s') :=
  restrictedDiag_mapOver hs (i := 𝟙 B) (i' := 𝟙 B') (by simp)

structure CommCube (k : s ≫ i = g ≫ t) (k' : s' ≫ i' = g' ≫ t')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D') : Prop where
  top : s ≫ b = a ≫ s'
  right : i ≫ d = b ≫ i'
  left : g ≫ c = a ≫ g'
  bottom : t ≫ d = c ≫ t'

namespace CommCube
variable {k : s ≫ i = g ≫ t} {k' : s' ≫ i' = g' ≫ t'}
variable (h : CommCube k k' a b c d)

include h

lemma flip : CommCube k.symm k'.symm a c b d :=
  ⟨h.left, h.bottom, h.top, h.right⟩

abbrev source := (cograph_mapOver h.left).horiz (graphModule_mapOver h.top)

abbrev target := restrictedDiag_mapOver h.bottom h.right

lemma commute :
    ∀ j l z,
      h.target.app j l ((barMap k).app j l z) =
        (barMap k').app _ _ (h.source.app j l z) :=
  pairing_square (barAugmentation k) (barAugmentation k') _ _ _ <| by
    intro _ _ _ x y
    change chainMap d ((mu D).e (chainMap t x) (chainMap i y)) =
      (mu D').e (chainMap (c ≫ t') x) (chainMap (b ≫ i') y)
    rw [on_mu, ← h.bottom, ← h.right, on_comp, on_comp]

lemma quasi_source (wa : WeakEq a) (wb : WeakEq b) (wc : WeakEq c) :
    h.source.Quasi :=
  BimoduleMapOver.Quasi.horiz (fun _ _ => wc) (fun _ _ => wb)
    ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩ (fun _ _ => wa)

lemma quasi_target (wd : WeakEq d) : h.target.Quasi :=
  fun _ _ => wd

omit h in
private lemma weakEqSq_iff {X Y Z W : Cochain} {a : X ⟶ Y} {b : X ⟶ Z} {c : Y ⟶ W} {d : Z ⟶ W}
    (h : ∀ x, c.map (a.map x) = d.map (b.map x)) (wb : WeakEq b) (wc : WeakEq c) :
    WeakEq a ↔ WeakEq d := by
  have e : a ≫ c = b ≫ d := CochainMap.eq_of_apply_eq h
  rw [← wc.left, e, wb.right]

lemma quasi_bar_iff (wa : WeakEq a) (wb : WeakEq b) (wc : WeakEq c) (wd : WeakEq d) :
    (barMap k).QuasiIso ↔ (barMap k').QuasiIso :=
  forall₂_congr fun j l =>
    weakEqSq_iff (a := (barMap k).app j l) (b := h.source.app j l) (c := h.target.app j l)
      (d := (barMap k').app _ _) (h.commute j l) (h.quasi_source wa wb wc j l)
        (h.quasi_target wd j l)

lemma baseChange_iff (wa : WeakEq a) (wb : WeakEq b) (wc : WeakEq c) (wd : WeakEq d) :
    TwoSidedBaseChange k ↔ TwoSidedBaseChange k' :=
  and_congr (h.quasi_bar_iff wa wb wc wd)
    (h.flip.quasi_bar_iff wa wc wb wd)

end CommCube

end

end OAI.CategoryTheory.DG.DerivedBimodule

namespace OAI.CategoryTheory.DG.DerivedBimodule.BimoduleMapOver

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L I' J' K' L' : Type}
variable {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}
variable {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'}
  {C' : Morita.IndexedCategory K'} {D' : Morita.IndexedCategory L'}
variable {e : Morita.DGFunctor A A'} {f : Morita.DGFunctor B B'} {g : Morita.DGFunctor C C'}
  {h : Morita.DGFunctor D D'}
variable {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {R : Morita.Bimodule C D}
variable {P' : Morita.Bimodule A' B'} {Q' : Morita.Bimodule B' C'} {R' : Morita.Bimodule C' D'}

lemma mapIndex_graded (f : Morita.DGFunctor B B') {n j j' r} {s : BarWord B.semicategory n j j'}
    (a : s.Homogeneous r) :
    (mapIndex f s).Homogeneous r := by
  induction a with
  | nil => rw [mapIndex]; exact .nil _
  | cons h _ ih => rw [mapIndex]; exact .cons ((f.map _ _).preservesDegree h) ih

lemma bimodule_word (p : BimoduleMapOver e f P P') (q : BimoduleMapOver f g Q Q')
    {i j j' k n} (s : BarWord B.semicategory n j j') (x : P.c i j') (y : Q.c j k) :
    (p.horiz q).app i k (P.word Q s x y) =
      P'.word Q' (mapIndex f s) (p.app i j' x) (q.app j k y) :=
  horiz_word p q s x y

attribute [local irreducible] Morita.Bimodule.word Morita.barAssociatorMap horiz

lemma associate (p : BimoduleMapOver e f P P') (q : BimoduleMapOver f g Q Q')
    (r : BimoduleMapOver g h R R') (i l x) :
    (Morita.barAssociatorMap P' Q' R').app _ _ ((p.horiz (q.horiz r)).app i l x) =
      ((p.horiz q).horiz r).app i l ((Morita.barAssociatorMap P Q R).app i l x) := by
  induction x using Morita.Bimodule.wordInductionFirst P (Q ⊚ R) with
  | zero => simp
  | add => simp [*]
  | @word n j j' fee s hs x d hx b =>
    induction b using Morita.Bimodule.wordInduction Q R with
    | zero => simp
    | add => simp [*]
    | @word m k k' t y z =>
      rw [bimodule_word, bimodule_word, Morita.Bimodule.associate_word _ _ _ hs t hx,
        CochainMap.map_smul, bimodule_word, bimodule_word]
      exact Morita.Bimodule.associate_word P' Q' R' (mapIndex_graded f hs) (mapIndex g t)
        (x := p.app i j' x) ((p.app i j').preservesDegree hx) (q.app j k' y) (r.app k l z)

variable {P'' : Morita.Bimodule A B'} {R'' : Morita.Bimodule C' D}

lemma associate_cut (p : BimoduleMapOver (.id _) f P P'') (q : BimoduleMapOver f g Q Q')
    (r : BimoduleMapOver g (.id _) R R'') :
    (p.horiz (q.horiz r)).cut.asHom ≫ (Morita.barAssociatorMap P'' Q' R'').asHom =
      (Morita.barAssociatorMap P Q R).asHom ≫ ((p.horiz q).horiz r).cut.asHom :=
  Morita.Bimodule.app_ext (associate p q r)

end

end OAI.CategoryTheory.DG.DerivedBimodule.BimoduleMapOver
