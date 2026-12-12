import OAI.CategoryTheory.BigradedDG.Morita.Excision
import OAI.CategoryTheory.DG.BarBaseChange
import OAI.CategoryTheory.DG.DerivedBimodule.BaseChange

/-!
We specialize the Beck–Chevalley comparison to pairs of orthogonal generators.
-/

/-! Consequences of `BeckChevalley` for orthogonal generators. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

section

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {S T : Morita.Bimodule A C}

private theorem quasi_comp {X Y Z : Cochain} (f : X ⟶ Y) (g : Y ⟶ Z)
    (u : f.QuasiIso) (v : WeakEq g) : (f ≫ g).QuasiIso := by
  change WeakEq (f ≫ g)
  exact WeakEq.comp u v

private theorem compare (d : Morita.BalancedPairing P Q S) (e : Morita.BalancedPairing P Q T)
    (evi : d.barMap.QuasiIso) (i k)
    (a : S.c i k ⟶ T.c i k) (wa : WeakEq a)
    (h : ∀ j x y, (e.pairing i j k).e x y = a.map ((d.pairing i j k).e x y)) :
    (e.barMap.app i k).QuasiIso := by
  have p : e.barMap.app i k = d.barMap.app i k ≫ a := by
    apply CochainMap.eq_of_apply_eq
    intro b
    change e.barMap.app i k b = a.map (d.barMap.app i k b)
    induction b using Morita.Bimodule.wordInduction P Q with
    | zero => simp
    | add => simp [*]
    | @word n j j' s x y =>
      cases n with
      | zero =>
        cases s
        rw [Morita.Bimodule.word_nil, e.barMap_app, d.barMap_app, h]
      | succ =>
        rw [e.barMap_vanishes_on_words, d.barMap_vanishes_on_words, map_zero]
  rw [p]
  apply quasi_comp
  · exact evi i k
  · exact wa

end

variable {A B C D : DG.DGCat}
variable {s : A ⟶ B} {t : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}

/-- Strict arrow at chosen points. -/
def GraphBaseChange.mapEndAlg (f : A ⟶ B) {a : A.Obj} {b : B.Obj} (p : f.obj a = b) :
    (Morita.IndexedCategory.ofCategory A).endAlgebra a ⟶
      (Morita.IndexedCategory.ofCategory B).endAlgebra b :=
  { obj := fun _ => ()
    map := fun _ _ => DGCat.on f p p
    map_comp := DGCat.on_mul f p p p
    map_unit := fun _ => DGCat.on_unit f p }

open GraphBaseChange

private abbrev barComparisonAt (h : s ≫ i = t ≫ j) (b : B.Obj) (c : C.Obj) :=
  (barBarAugmentation h).restrictOuter (fun _ : Unit => c) (fun _ : Unit => b)

private theorem graphMap_apply {k : A ⟶ D} (h : s ≫ i = k) (a b) :
    (graphMap h).app a b = DGCat.on i rfl (object_eq h a) := by
  cases h; rfl

private theorem to_alg (h : s ≫ i = t ≫ j)
    (a : A.Obj) {b : B.Obj} {c : C.Obj} {d : D.Obj}
    (hs : s.obj a = b) (ht : t.obj a = c) (hi : i.obj b = d) (hj : j.obj c = d)
    (v : ((barComparisonAt h b c).restrictMiddle (fun _ : Unit => a)).barMap.QuasiIso)
    (sq : mapEndAlg s hs ≫ mapEndAlg i hi = mapEndAlg t ht ≫ mapEndAlg j hj) :
    (DerivedBimodule.barMap sq).QuasiIso := by
  subst b; subst c; cases hj
  let tr := DGCat.on (𝟙 D) (a := i.obj (s.obj a)) hi
    (b := j.obj (t.obj a)) rfl
  rintro ⟨⟩ ⟨⟩
  apply compare ((barComparisonAt h _ _).restrictMiddle _) (DerivedBimodule.barAugmentation sq) v ()
    () tr (WeakEq.iso tr)
  rintro ⟨⟩ x y
  change (D.comp _ _ _).e (j.map (t.obj a) (t.obj a) x) ((DGCat.on i hi hi).map y)
    = tr.map (((barBarAugmentation h).pairing (t.obj a) a (s.obj a)).e x y)
  rw [barBarAugmentation_pairing, graphMap_apply]
  refine Eq.trans ?_ (DGCat.on_mul (𝟙 D) hi rfl rfl _ _).symm
  exact congrArg _ (DGCat.on_comp_map i (𝟙 D)
    (a := s.obj a) (b := s.obj a) rfl hi hi rfl y).symm

variable [BarBaseChange]

private theorem barComparisonAt_quasi (w : BeckChevalley s t i j) (b c) :
    (barComparisonAt w.sq.w b c).barMap.QuasiIso :=
  Morita.BalancedPairing.restrictOuter_quasi _ w.barMap_quasi _ _

namespace BeckChevalley

variable {M : Type}

theorem orth_vanish (w : BeckChevalley s t i j) (g : M → A.Obj)
    (gen : A.bundled.Generates g)
    (orth : Pairwise (fun x y => Subsingleton (A.bundled.cohomology (g x) (g y))))
    (b : B.Obj) (c : C.Obj)
    (h : ∀ x, Subsingleton (B.bundled.cohomology b (s.obj (g x))) ∨
      Subsingleton (C.bundled.cohomology (t.obj (g x)) c)) :
    Subsingleton (D.bundled.cohomology (i.obj b) (j.obj c)) :=
  (barComparisonAt w.sq.w b c).excision_all (barComparisonAt_quasi w b c) g gen orth
    (fun x => (h x).symm.imp (fun a _ => a) (fun a _ => a)) () ()

theorem orth_endAlgebra (w : BeckChevalley s t i j) (g : M → A.Obj)
    (gen : A.bundled.Generates g)
    (orth : Pairwise (fun x y => Subsingleton (A.bundled.cohomology (g x) (g y))))
    {a : A.Obj} (o : M) (e : g o = a)
    {b : B.Obj} {c : C.Obj} {d : D.Obj}
    (hs : s.obj a = b) (ht : t.obj a = c) (hi : i.obj b = d) (hj : j.obj c = d)
    (h : ∀ x, x ≠ o →
      Subsingleton (B.bundled.cohomology b (s.obj (g x))) ∨
      Subsingleton (C.bundled.cohomology (t.obj (g x)) c))
    (sq : mapEndAlg s hs ≫ mapEndAlg i hi = mapEndAlg t ht ≫ mapEndAlg j hj) :
    (DerivedBimodule.barMap sq).QuasiIso := by
  apply to_alg w.sq.w a hs ht hi hj _ sq
  rw [← e]
  exact ((barComparisonAt w.sq.w b c).excision g gen orth (fun _ : Unit => o)
    (fun x k => (h x (fun n => k ⟨(), n.symm⟩)).symm.imp
      (fun r _ => r) (fun r _ => r))).mp (barComparisonAt_quasi w b c)

end BeckChevalley

end

end OAI.CategoryTheory.DG
