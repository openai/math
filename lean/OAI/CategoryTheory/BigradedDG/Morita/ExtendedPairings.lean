import OAI.CategoryTheory.DG.MoritaBicategory

/-!
A balanced pairing extends across a third bimodule and is compatible with the bar associator.
-/

/-! ## Composing strict bar pairings -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG

namespace BigradedDG.Morita.BalancedPairing
open Bimodule

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}
variable {P P' : Morita.Bimodule A B} {Q Q' : Morita.Bimodule B C} {U U' : Morita.Bimodule A C}
variable {i : I} {j j' : J} {k k' : K} {l : L} {n : ℕ}

abbrev arrow (d : BalancedPairing P Q U) : P ⊚ Q ⟶ U := d.barMap.asHom

def derived (d : BalancedPairing P Q U) : DerivedHom (P ⊚ Q) U := ho d.arrow

lemma arrow_insert (d : BalancedPairing P Q U) (x : P.c i j) (y : Q.c j k) :
    d.arrow.app i k ((P.insertPair Q i j k).e x y) = (d.pairing i j k).e x y :=
  d.barMap_app x y

lemma barMap_positiveLength (d : BalancedPairing P Q U) (s : BarWord B.semicategory (n+1) j' j)
    (x : P.c i j) (y : Q.c j' k) :
    d.arrow.app i k (P.word Q s x y) = 0 :=
  d.barMap_vanishes_on_words s x y

def Square (d : BalancedPairing P Q U) (e : BalancedPairing P' Q' U')
    (p : P ⟶ P') (q : Q ⟶ Q') (u : U ⟶ U') : Prop :=
  ∀ i j k x y, u.app i k ((d.pairing i j k).e x y) =
    (e.pairing i j k).e (p.app i j x) (q.app j k y)

lemma square_iff (d : BalancedPairing P Q U) (e : BalancedPairing P' Q' U')
    (p : P ⟶ P') (q : Q ⟶ Q') (u : U ⟶ U') :
    Square d e p q u ↔ d.arrow ≫ u = Bimodule.barMap p q ≫ e.arrow := by
  constructor
  · intro h
    refine app_ext fun i k z => ?_
    rw [comp_app, comp_app]
    induction z using wordInduction P Q with
    | zero => simp
    | add => simp [*]
    | @word n _ _ s x y =>
      rw [barMap_word]
      cases n with
      | zero =>
        cases s
        rw [word_nil, word_nil, arrow_insert, arrow_insert, h]
      | succ => rw [barMap_positiveLength, CochainMap.map_zero, barMap_positiveLength]
  · intro h i j k x y
    have r := congrArg (fun m => m.app i k (P.word Q (.nil j) x y)) h
    rw [comp_app, comp_app, barMap_word,
      word_nil, word_nil, arrow_insert, arrow_insert] at r
    exact r

variable (d : BalancedPairing P Q U) (R : Morita.Bimodule C D)

private def tensorMap : (P ⊚ Q ⊚ R) ⟶ U ⊚ R :=
  (barAssociatorMap P Q R).asHom ≫ Bimodule.barMap d.arrow (𝟙 R)
attribute [local irreducible] barAssociatorMap Morita.Bimodule.word tensorMap

private def extendedPair (i j l) : Pairing (P.c i j) ((Q ⊚ R).c j l) ((U ⊚ R).c i l) :=
  (P.insertPair (Q ⊚ R) i j l).post ((tensorMap d R).app i l)

private lemma extendedPair_word (s : BarWord C.semicategory n k' k)
    {x : P.c i j} {g} (hx : x ∈ (P.c i j).G g) (y : Q.c j k) (z : R.c k' l) :
    (extendedPair d R i j l).e x (Q.word R s y z) =
      DoubleComplex.braid g n • U.word R s ((d.pairing i j k).e x y) z := by
  rewrite [extendedPair, Pairing.e_post, ← word_nil]
  rw [tensorMap, comp_app, arr_app, associate_word _ _ _ (.nil _) s hx,
    CochainMap.map_smul, barMap_word, word_nil, arrow_insert, id_app]
  simp [Bimodule.Map.assocSign, DoubleBar.Double.twist]

def extend : BalancedPairing P (Q ⊚ R) (U ⊚ R) where
  pairing := extendedPair d R
  balance i j j' l x b t := by
    induction x using (P.c i j').cx.toGrading.induction with
    | A => simp [*]
    | H g x hx =>
      induction b using (B.homComplex j j').cx.toGrading.induction with
      | A => simp [*]
      | H h b hb =>
        induction t using wordInduction Q R with
        | zero => simp
        | add => simp [*]
        | word s y z =>
          rw [extendedPair_word d R s ((P.pairRight ..).deg hx hb),
            pairLeft_word _ _ hb, map_smul, extendedPair_word d R s hx,
            d.balance, DoubleComplex.braid_add, smul_smul]
          rw [mul_comm]
  left i i' j l a x t := by
    rewrite [extendedPair, extendedPair, Pairing.e_post, Pairing.e_post]
    rw [← insert_leftAction]
    exact (tensorMap d R).underlying.left_natural _ _ _ _ _
  right i j l l' x t b := by
    rewrite [extendedPair, extendedPair, Pairing.e_post, Pairing.e_post, ← word_nil, ← word_nil]
    rw [← pairRight_word]
    exact (tensorMap d R).underlying.right_natural _ _ _ _ _

lemma extend_word (s : BarWord C.semicategory n k' k)
    {x : P.c i j} {g} (hx : x ∈ (P.c i j).G g) (y : Q.c j k) (z : R.c k' l) :
    ((d.extend R).pairing i j l).e x (Q.word R s y z) =
      DoubleComplex.braid g n • U.word R s ((d.pairing i j k).e x y) z :=
  extendedPair_word d R s hx y z

lemma extend_arrow :
    (d.extend R).arrow = (barAssociatorMap P Q R).asHom ≫ Bimodule.barMap d.arrow (𝟙 R) := by
  refine app_ext fun i l t => ?_
  induction t using wordInductionFirst P (Q ⊚ R) with
  | zero => simp
  | add => simp [*]
  | @word n _ _ _ s hs x _ hx t =>
    cases n with
    | zero =>
      cases s
      rewrite [word_nil, arrow_insert]
      simp only [extend, extendedPair, Pairing.e_post]
      rw [tensorMap]
    | succ =>
      induction t using wordInduction Q R with
      | zero => simp
      | add => simp [*]
      | word =>
        rw [barMap_positiveLength, comp_app, arr_app, associate_word _ _ _ hs _ hx,
          CochainMap.map_smul, barMap_word, barMap_positiveLength]
        simp

end BigradedDG.Morita.BalancedPairing

namespace DG.DerivedBimodule

open BigradedDG.Morita.Bimodule MoritaObj.Coherence
variable {I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}
variable {P P' : Morita.Bimodule A B} {Q Q' : Morita.Bimodule B C} {U U' : Morita.Bimodule A C}
variable {i : I} {j j' : J} {k k' : K} {l : L} {n : ℕ}

lemma weakEq_assoc (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) (R : Morita.Bimodule C D) :
    WeakEq (Morita.barAssociatorMap P Q R).asHom :=
  fun _ _ => Bimodule.Map.assoc_quasi (P := R.underlying) (Q := Q.underlying)
    (R := P.underlying) _ _

abbrev collapse (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) :
    Morita.BalancedPairing P (B.diagonal ⊚ Q) (P ⊚ Q) :=
  P.rightBalancedPairing.extend Q

attribute [local irreducible] Morita.barAssociatorMap Morita.BalancedPairing.extend comp

lemma collapse_arrow :
    (collapse P Q).arrow =
      (Morita.barAssociatorMap P B.diagonal Q).asHom ≫ barMap P.rightAug.asHom (𝟙 Q) :=
  Morita.BalancedPairing.extend_arrow _ _

lemma collapse_weakEq : WeakEq (collapse P Q).arrow := by
  rw [collapse_arrow]
  exact WeakEq.comp (weakEq_assoc P B.diagonal Q)
    (barMap_weakEquiv P.rightAug_quasi.weakEquiv (WeakEq.id Q))

lemma collapse_derived :
    (collapse P Q).derived = DerivedHom.prepend P (ho Q.leftAug.asHom) := by
  rw [Morita.BalancedPairing.derived, collapse_arrow, ho_comp,
    ← α_inv, ← DerivedHom.append_ho, ← r_hom, triangle_inv, l_hom]

lemma collapse_word {o} (s : BarWord B.semicategory n j' j)
    {x : P.c i o} {g} (hx : x ∈ (P.c i o).G g)
    (y : B.diagonal.c o j) (z : Q.c j' k) :
    ((collapse P Q).pairing i o k).e x (B.diagonal.word Q s y z) =
      DoubleComplex.braid g n • P.word Q s ((P.pairRight ..).e x y) z :=
  P.rightBalancedPairing.extend_word Q s hx y z

attribute [local irreducible] word

lemma collapse_to (d : Morita.BalancedPairing P Q U) :
    (collapse P Q).Square d (𝟙 P) Q.leftAug.asHom d.arrow := by
  intro i o k x t
  rw [id_app, arr_app]
  induction x using (P.c i o).cx.toGrading.induction with
  | A => simp [*]
  | H g x hx =>
    induction t using wordInduction B.diagonal Q with
    | zero => simp
    | add => simp [*]
    | @word n _ _ s y z =>
      rw [collapse_word _ hx, CochainMap.map_smul]
      cases n with
      | zero =>
        cases s
        rw [DoubleComplex.braid_zero, one_smul, Morita.Bimodule.word_nil, Morita.Bimodule.word_nil,
          Morita.BalancedPairing.arrow_insert, leftAug_app, d.balance]
      | succ => rw [Morita.BalancedPairing.barMap_positiveLength, leftAug_plus]; simp

end DG.DerivedBimodule

end

end OAI.CategoryTheory
