import OAI.CategoryTheory.BigradedDG.Morita.BimoduleOperations

/-!
Bimodule maps over varying DG functors compose horizontally by acting on words in the two-sided bar
construction.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG
open scoped BigradedDG.Morita

variable {I J K I' J' K' I'' J'' K'' : Type}
variable {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable {A' : Morita.IndexedCategory I'} {B' : Morita.IndexedCategory J'}
  {C' : Morita.IndexedCategory K'}
variable {A'' : Morita.IndexedCategory I''} {B'' : Morita.IndexedCategory J''}
  {C'' : Morita.IndexedCategory K''}
variable {f : Morita.DGFunctor A A'} {g : Morita.DGFunctor B B'} {h : Morita.DGFunctor C C'}
variable {f' : Morita.DGFunctor A' A''} {g' : Morita.DGFunctor B' B''}
  {h' : Morita.DGFunctor C' C''}
variable {P : Morita.Bimodule A B} {P' : Morita.Bimodule A' B'} {P'' : Morita.Bimodule A'' B''}
variable {Q : Morita.Bimodule B C} {Q' : Morita.Bimodule B' C'} {Q'' : Morita.Bimodule B'' C''}
variable {i i' : I} {j j' : J} {k k' : K} {n : ℕ}

abbrev barStages (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (i k) :=
  Q.underlying.barData P.underlying k i

def word (s : BarWord B.semicategory n j' j) (x : P.c i j) (y : Q.c j' k) : (P ⊚ Q).c i k :=
  (barStages P Q i k).inc n ((barStages P Q i k).word s x y)

lemma word_nil (x : P.c i j) (y : Q.c j k) :
    word (.nil j) x y = (P.insertPair Q i j k).e x y := rfl

lemma word_r (s : BarWord B.semicategory n j' j) (x : P.c i j) (y : Q.c j' k)
    (c : C.homComplex k' k) :
    ((P ⊚ Q).pairRight _ _ _).e (word s x y) c = word s x ((Q.pairRight _ _ _).e y c) :=
  (Q.underlying.terminalAct k' k).total_word (P.underlying.right i) s x y c

lemma word_l (s : BarWord B.semicategory n j' j) (x : P.c i j) (y : Q.c j' k)
    {a : A.homComplex i i'} {d} (ha : a ∈ (A.homComplex i i').G d) :
    ((P ⊚ Q).pairLeft _ _ _).e a (word s x y) =
      DoubleComplex.braid d n • word s ((P.pairLeft _ _ _).e a x) y :=
  (P.underlying.initialAct i i').total_word (Q.underlying.left k) s ha x y

@[elab_as_elim]
lemma words (p : (P ⊚ Q).c i k → Prop) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (raw : ∀ (n : ℕ) (j' j : J) (s : BarWord B.semicategory n j' j)
      (x : P.c i j) (y : Q.c j' k), p (word s x y))
    (z) : p z :=
  (barStages P Q i k).bar_induction p zero add raw z

def mapIndex (g : Morita.DGFunctor B B') {n j' j} :
    BarWord B.semicategory n j' j → BarWord B'.semicategory n (g.obj j') (g.obj j)
  | .nil k => .nil (g.obj k)
  | .cons x s => .cons (g.map _ _ x) (mapIndex g s)

lemma mapIndex_id (s : BarWord B.semicategory n j' j) :
    mapIndex (B' := B) (.id _) s = s := by
  change B.semicategory.Obj at j j'
  induction s with
  | nil => rw [mapIndex]; rfl
  | cons x s ih => rw [mapIndex, ih]; rfl

structure BimoduleMapOver (f : Morita.DGFunctor A A') (g : Morita.DGFunctor B B')
    (P : Morita.Bimodule A B) (P' : Morita.Bimodule A' B') where
  app : ∀ i j, Hom (P.c i j) (P'.c (f.obj i) (g.obj j))
  left {i i' : I} {j : J} (a : _) (x : _) : app i' j ((P.pairLeft i i' j).e a x) =
    (P'.pairLeft _ _ _).e (f.map i i' a) (app i j x)
  right {i : I} {j j' : J} (x : _) (b : _) : app i j' ((P.pairRight i j j').e x b) =
    (P'.pairRight _ _ _).e (app i j x) (g.map j' j b)

namespace BimoduleMapOver
variable (p : BimoduleMapOver f g P P') (q : BimoduleMapOver g h Q Q')

lemma ext {p r : BimoduleMapOver f g P P'} (h : ∀ i j x, p.app i j x = r.app i j x) : p = r := by
  cases p; cases r; congr
  exact funext fun i => funext fun j => CochainMap.eq_of_apply_eq (h i j)

def toBimoduleHom : Morita.BimoduleMap P (P'.res f g) where
  underlying := ⟨fun j i => p.app i j, fun _ _ _ => p.right, fun _ _ _ => p.left⟩

def cut {S : Morita.Bimodule A B} (p : BimoduleMapOver (.id _) (.id _) P S) :
    Morita.BimoduleMap P S :=
  p.toBimoduleHom

def ofBimoduleHom (p : Morita.BimoduleMap P (P'.res f g)) : BimoduleMapOver f g P P' :=
  ⟨p.app, fun _ _ => p.underlying.left_natural _ _ _ _ _, fun _ _ => p.underlying.right_natural _ _
      _ _ _⟩

def pure {S : Morita.Bimodule A B} (p : Morita.BimoduleMap P S) :
    BimoduleMapOver (.id _) (.id _) P S :=
  ofBimoduleHom p

def id (P : Morita.Bimodule A B) : BimoduleMapOver (.id _) (.id _) P P := pure (.id P)

def res (P' : Morita.Bimodule A' B') (f : Morita.DGFunctor A A') (g : Morita.DGFunctor B B') :
    BimoduleMapOver f g (P'.res f g) P' := ofBimoduleHom (.id _)

def vert (p' : BimoduleMapOver f' g' P' P'') : BimoduleMapOver (f'.comp f) (g'.comp g) P P'' where
  app i j := (p'.app _ _).comp (p.app i j)
  left a x := by erw [CochainMap.comp_apply, left, left]; rfl
  right x b := by erw [CochainMap.comp_apply, right, right]; rfl

def Quasi : Prop := p.toBimoduleHom.QuasiIso

def stageMap (i k) : BarMap (barStages P Q i k) (barStages P' Q' (f.obj i) (h.obj k)) where
  obj := g.obj
  homComplex := g.map
  rhs j := p.app i j
  lhs j := q.app j k
  comp x y := g.map_comp x y
  right_natural x b := p.right x b
  left_natural b y := q.left b y

lemma stageMap_indices (i k) (s : BarWord B.semicategory n j' j) :
    BarWord.map (p.stageMap q i k) s = mapIndex g s := by
  change B.semicategory.Obj at j j'
  induction s with
  | nil => rw [BarWord.map, mapIndex]; rfl
  | cons x s ih => rw [BarWord.map, mapIndex, ih]; rfl

def mapRealization (i k) : Hom ((P ⊚ Q).c i k) ((P' ⊚ Q').c (f.obj i) (h.obj k)) :=
  (p.stageMap q i k).onBar

lemma mapRealization_word (s : BarWord B.semicategory n j' j) (x : P.c i j) (y : Q.c j' k) :
    p.mapRealization q i k (word s x y) = word (mapIndex g s) (p.app i j x) (q.app j' k y) := by
  erw [mapRealization, word, BarMap.onBar_inc, BarMap.onBar_word, stageMap_indices]
  rfl

def horiz : BimoduleMapOver f h (P ⊚ Q) (P' ⊚ Q') where
  app := p.mapRealization q
  left {i i' _} a z := by
    induction a using (A.homComplex i i').cx.toGrading.induction with
    | A => simp [*]
    | H d a ha =>
      induction z using words with
      | zero => simp
      | add => simp [*]
      | raw =>
        rw [word_l _ _ _ ha, CochainMap.map_smul, mapRealization_word, left,
          mapRealization_word]
        symm
        exact word_l _ _ _ ((f.map i i').preservesDegree ha)
  right z c := by
    induction z using words with
    | zero => simp
    | add => simp [*]
    | raw => rw [word_r, mapRealization_word, right, mapRealization_word, word_r]

lemma horiz_word (s : BarWord B.semicategory n j' j) (x : P.c i j) (y : Q.c j' k) :
    (p.horiz q).app i k (word s x y) =
      word (mapIndex g s) (p.app i j x) (q.app j' k y) :=
  p.mapRealization_word q s x y

lemma vert_horiz (p' : BimoduleMapOver f' g' P' P'') (q' : BimoduleMapOver g' h' Q' Q'') :
    (p.vert p').horiz (q.vert q') = (p.horiz q).vert (p'.horiz q') := by
  refine ext fun i k x => ?_
  have e := (p.stageMap q i k).compose_onBar (p'.stageMap q' _ _)
  exact congrArg (fun m => m x) e

lemma id_horiz : (id P).horiz (id Q) = id (P ⊚ Q) := by
  refine ext fun i k x => ?_
  exact congrArg (fun m => m x) (BarMap.id_onBar (barStages P Q i k))

def classMap : Morita.CohomologyMap (P.c i j) (P'.c (f.obj i) (g.obj j)) :=
  .ofMap (p.app i j)

lemma horiz_barPair (x : P.cohomology i j) (y : Q.cohomology j k) :
    (p.horiz q).classMap (x ⋈ y) = p.classMap x ⋈ q.classMap y :=
  (p.stageMap q i k).map_pairing j x y

lemma Quasi.horiz {p : BimoduleMapOver f g P P'} {q : BimoduleMapOver g h Q Q'}
    (hp : p.Quasi) (hq : q.Quasi) (hb : Function.Bijective g.obj)
    (hg : ∀ j j', (g.map j j').QuasiIso) :
    (p.horiz q).Quasi :=
  fun i k => (p.stageMap q i k).quasi ⟨hb, hg, hp i, fun j => hq j k⟩

end BimoduleMapOver

end

end OAI.CategoryTheory.DG.DerivedBimodule
