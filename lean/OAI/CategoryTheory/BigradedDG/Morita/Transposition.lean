import OAI.CategoryTheory.BigradedDG.BarReversal
import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing
import OAI.CategoryTheory.DG.DerivedBimodules

/-!
Reversing bar words exchanges composition with its opposite and transports the diagonal and
corepresentable kernels.
-/

/-! Strict coherence in the category of matrices. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L M : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L} {E : IndexedCategory M}
variable {P P' P'' : Morita.Bimodule A B} {Q Q' Q'' : Morita.Bimodule B C}
  {R R' : Morita.Bimodule C D} {S : Morita.Bimodule D E}
variable {i i' : I} {j j' : J} {k k' : K} {l : L}

namespace Bimodule
variable (P Q)

/-- An elementary word in the two-sided bar. -/
def word {n : ℕ} (s : BarWord B.semicategory n j j') :
    P.c i j' →ₗ[ℂ] Q.c j k →ₗ[ℂ] (P ⊚ Q).c i k :=
  BigradedDG.Bimodule.word Q.underlying P.underlying k i s

lemma word_nil (x : P.c i j) (y : Q.c j k) :
    P.word Q (BarWord.nil j) x y = (P.insertPair Q i j k).e x y := rfl

@[elab_as_elim]
lemma wordInduction {U : (P ⊚ Q).c i k → Prop} (x : (P ⊚ Q).c i k)
    (zero : U 0)
    (add : ∀ x y, U x → U y → U (x + y))
    (word : ∀ {n j j'} (s : BarWord B.semicategory n j j') x y, U (P.word Q s x y)) :
    U x :=
  Bimodule.word_induction Q.underlying P.underlying k i x zero add (@word)

@[elab_as_elim]
lemma wordInductionFirst {U : (P ⊚ Q).c i k → Prop} (x : (P ⊚ Q).c i k)
    (zero : U 0)
    (add : ∀ x y, U x → U y → U (x + y))
    (word : ∀ {n j j' r} (s : BarWord B.semicategory n j j'), s.Homogeneous r →
      ∀ {x d}, x ∈ (P.c i j').G d → ∀ y, U (P.word Q s x y)) :
    U x :=
  Bimodule.wordInduction_first Q.underlying P.underlying k i x zero add (@word)

lemma pairLeft_word {n} {x d} (h : x ∈ (A.homComplex i i').G d) (s : BarWord B.semicategory n j j')
    (y : P.c i j') (z : Q.c j k) :
    ((P ⊚ Q).pairLeft i i' k).e x (P.word Q s y z) =
      DoubleComplex.braid d n • P.word Q s ((P.pairLeft i i' j').e x y) z :=
  Bimodule.leftAct_word Q.underlying P.underlying h s y z

lemma pairRight_word {n} (s : BarWord B.semicategory n j j')
    (x : P.c i j') (y : Q.c j k) (z : C.homComplex k' k) :
    ((P ⊚ Q).pairRight i k k').e (P.word Q s x y) z =
      P.word Q s x ((Q.pairRight j k k').e y z) :=
  Bimodule.rightAct_word Q.underlying P.underlying s z x y

private lemma associate_app' (R : Morita.Bimodule C D) :
    (barAssociatorMap P Q R).app i l =
    (BigradedDG.Bimodule.assoc R.underlying Q.underlying P.underlying).f l i := rfl

attribute [local irreducible] BigradedDG.Bimodule.assoc BigradedDG.Bimodule.word

lemma associate_word (R : Morita.Bimodule C D)
    {n m r} {s : BarWord B.semicategory n j j'} (hs : s.Homogeneous r)
      (t : BarWord C.semicategory m k k')
    {x d} (h : x ∈ (P.c i j').G d)
    (y : Q.c j k') (z : R.c k l) :
    (barAssociatorMap P Q R).app i l (P.word (Q ⊚ R) s x (Q.word R t y z)) =
      Bimodule.Map.assocSign m n (d + r) • (P ⊚ Q).word R t (P.word Q s x y) z := by
  rewrite [associate_app', word, word, word, word]
  exact Bimodule.Map.assoc_app (P := R.underlying) (Q := Q.underlying)
    (R := P.underlying) hs t h y z

end Bimodule

lemma BalancedPairing.barMap_vanishes_on_words {T : Morita.Bimodule A C} (d : BalancedPairing P Q T)
    {n} (s : BarWord B.semicategory (n+1) j j') (x : P.c i j') (y : Q.c j k) :
    d.barMap.app i k (P.word Q s x y) = 0 :=
  (d.pair i k).augment_plus n _

lemma Bimodule.leftAug_plus (P : Morita.Bimodule A B) {i'' : I}
    {n} (s : BarWord A.semicategory (n+1) i' i'') (x : A.diagonal.c i i'') (y : P.c i' j) :
    P.leftAug.app i j (A.diagonal.word P s x y) = 0 :=
  P.leftBalancedPairing.barMap_vanishes_on_words s x y

lemma Bimodule.rightAug_plus (P : Morita.Bimodule A B) {j'' : J}
    {n} (s : BarWord B.semicategory (n+1) j j') (x : P.c i j') (y : B.diagonal.c j j'') :
    P.rightAug.app i j'' (P.word B.diagonal s x y) = 0 :=
  P.rightBalancedPairing.barMap_vanishes_on_words s x y

namespace Bimodule

lemma raw_ext {f g : P ⟶ P'} (h : f.underlying = g.underlying) : f = g := by
  exact congrArg (BimoduleMap.mk (P := P) (Q := P')) h

lemma app_ext {f g : P ⟶ P'}
    (h : ∀ i j x, f.app i j x = g.app i j x) : f = g :=
  raw_ext (Bimodule.Map.ext_apply (fun _ _ _ => h ..))

lemma comp_app (f : P ⟶ P') (g : P' ⟶ P'') (i j x) :
    (f ≫ g).app i j x = g.app i j (f.app i j x) := rfl

lemma id_app (P : Morita.Bimodule A B) (i j x) : BimoduleMap.app (𝟙 P) i j x = x := rfl

def barMap (f : P ⟶ P') (g : Q ⟶ Q') : P ⊚ Q ⟶ P' ⊚ Q' :=
  f.barMap g

lemma barMap_word (f : P ⟶ P') (g : Q ⟶ Q')
    {n} (s : BarWord B.semicategory n j j') (x : P.c i j') (y : Q.c j k) :
    (barMap f g).app i k (P.word Q s x y) =
      P'.word Q' s (f.app i j' x) (g.app j k y) :=
  Bimodule.Map.horizontalComp_apply g.underlying f.underlying s x y

lemma barMap_id (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) :
    barMap (𝟙 P) (𝟙 Q) = 𝟙 _ :=
  raw_ext (Bimodule.Map.horizontalComp_id Q.underlying P.underlying)

@[reassoc]
lemma barMap_comp (f : P ⟶ P') (f' : P' ⟶ P'')
    (g : Q ⟶ Q') (g' : Q' ⟶ Q'') :
    barMap (f ≫ f') (g ≫ g') = barMap f g ≫ barMap f' g' :=
  raw_ext (Bimodule.Map.horizontalComp_compose g.underlying g'.underlying f.underlying
      f'.underlying)

lemma barMap_weakEquiv {f : P ⟶ P'} {g : Q ⟶ Q'} (hf : DG.WeakEq f) (hg : DG.WeakEq g) :
    DG.WeakEq (barMap f g) :=
  BimoduleMap.QuasiIso.barMap hf hg

lemma barMap_naturality (f : P ⟶ P') (g : Q ⟶ Q') (h : R ⟶ R') :
    barMap f (barMap g h) ≫ (barAssociatorMap P' Q' R').asHom =
      (barAssociatorMap P Q R).asHom ≫ barMap (barMap f g) h :=
  raw_ext (Bimodule.Map.assoc_natural h.underlying g.underlying f.underlying)

lemma leftAug_naturality (f : P ⟶ P') :
    barMap (𝟙 A.diagonal) f ≫ P'.leftAug.asHom = P.leftAug.asHom ≫ f :=
  app_ext (fun _ _ _ => DGCat.BarUnit.rightAugmentation_natural f.underlying ..)

lemma rightAug_naturality (f : P ⟶ P') :
    barMap f (𝟙 B.diagonal) ≫ P'.rightAug.asHom = P.rightAug.asHom ≫ f :=
  app_ext (fun _ _ _ => DGCat.BarUnit.leftAugmentation_natural f.underlying ..)

lemma aug_agree (A : IndexedCategory I) :
    A.diagonal.leftAug = A.diagonal.rightAug := rfl

private lemma pentagon_of_roll {L M N U V : Morita.Bimodule A E}
    (f : L ⟶ M) (g : M ⟶ N) (h : N ⟶ V) (r : L ⟶ U) (s : U ⟶ V)
    (e : (f.underlying.compose g.underlying).compose h.underlying =
        r.underlying.compose s.underlying) :
    f ≫ g ≫ h = r ≫ s := by
  rw [← Category.assoc]
  exact raw_ext e

lemma associate_pentagon (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C)
    (R : Morita.Bimodule C D) (S : Morita.Bimodule D E) :
    barMap (𝟙 P) (barAssociatorMap Q R S).asHom ≫
      (barAssociatorMap P (Q ⊚ R) S).asHom ≫
      barMap (barAssociatorMap P Q R).asHom (𝟙 S) =
    (barAssociatorMap P Q (R ⊚ S)).asHom ≫
      (barAssociatorMap (P ⊚ Q) R S).asHom := by
  apply pentagon_of_roll
  exact Bimodule.Map.pentagon S.underlying R.underlying Q.underlying P.underlying

lemma arr_app (f : BimoduleMap P P') (i j x) :
    f.asHom.app i j x = f.app i j x := rfl

private lemma leftAug_nil {i'} (P : Morita.Bimodule A B) (x : A.diagonal.c i i') (y : P.c i' j) :
    P.leftAug.app i j (A.diagonal.word P (BarWord.nil i') x y) = (P.pairLeft i' i j).e x y :=
  leftAug_app P x y

private lemma rightAug_nil {j'} (P : Morita.Bimodule A B) (x : P.c i j') (y : B.diagonal.c j' j) :
    P.rightAug.app i j (P.word B.diagonal (BarWord.nil j') x y) = (P.pairRight i j' j).e x y :=
  rightAug_app P x y

/-- Compare an arrow through the associator with a direct arrow on elementary words. -/
private lemma nested_ext {Z : Morita.Bimodule A D} {f : (P ⊚ Q) ⊚ R ⟶ Z} {g : P ⊚ (Q ⊚ R) ⟶ Z}
    (e : ∀ i l {n j₁ j₂ r} (s : BarWord B.semicategory n j₁ j₂), s.Homogeneous r →
      ∀ {x d}, x ∈ (P.c i j₂).G d → ∀ {m k₁ k₂} (t : BarWord C.semicategory m k₁ k₂) y z,
        Bimodule.Map.assocSign m n (d+r) • f.app i l ((P ⊚ Q).word R t (P.word Q s x y) z) =
        g.app i l (P.word (Q ⊚ R) s x (Q.word R t y z))) : (barAssociatorMap P Q R).asHom ≫ f = g := by
  apply app_ext
  intro i l x
  induction x using wordInductionFirst P (Q ⊚ R) with
  | zero => simp
  | add => simp [*]
  | @word n j₁ j₂ r s hs x d h y =>
    induction y using wordInduction Q R with
    | zero => simp
    | add => simp [*]
    | word t y z =>
      rw [comp_app, arr_app, associate_word P Q R hs t h, CochainMap.map_smul]
      exact e i l s hs h t y z

lemma leftAug_outer (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) :
    (barAssociatorMap A.diagonal P Q).asHom ≫ barMap P.leftAug.asHom (𝟙 Q) =
      (P ⊚ Q).leftAug.asHom := by
  apply nested_ext
  intro i k n j₁ j₂ r s hs x d h m k₁ k₂ t y z
  rw [barMap_word, id_app]
  cases n with
  | succ => rw [leftAug_plus, leftAug_plus]; simp
  | zero =>
    cases hs
    rw [leftAug_nil P, leftAug_nil (P ⊚ Q), pairLeft_word P Q h]
    simp [Bimodule.Map.assocSign, DoubleBar.Double.twist]

lemma rightAug_outer (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C) :
    (barAssociatorMap P Q C.diagonal).asHom ≫ (P ⊚ Q).rightAug.asHom =
      barMap (𝟙 P) Q.rightAug.asHom := by
  apply nested_ext
  intro i k n j₁ j₂ r s hs x d h m k₁ k₂ t y z
  rw [barMap_word, id_app]
  cases m with
  | succ => rw [rightAug_plus, rightAug_plus]; simp
  | zero =>
    cases t
    rw [rightAug_nil (P ⊚ Q), rightAug_nil Q, pairRight_word P Q s x y z]
    simp [Bimodule.Map.assocSign, DoubleBar.Double.twist, DoubleComplex.braid_zero]

end Bimodule

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! Strict opposite map on matrix composition. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}
  {i i' : I} {j j' : J} {k k' : K} {l : L}

def IndexedCategory.oppositeWord (B : IndexedCategory J) {n : ℕ}
    (s : BarWord B.semicategory n j j') :
    BarWord B.op.semicategory n j' j :=
  s.rev

namespace Bimodule
variable (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C)

@[elab_as_elim]
lemma wordInductionExposed {U : (P ⊚ Q).c i k → Prop} (x : (P ⊚ Q).c i k)
    (zero : U 0)
    (add : ∀ x y, U x → U y → U (x + y))
    (word : ∀ {n j j' r σ} (s : BarWord B.semicategory n j j'), s.HasReversalSign r σ →
      ∀ {x p}, x ∈ (P.c i j').G p →
      ∀ {y q}, y ∈ (Q.c j k).G q → U (P.word Q s x y)) :
    U x := by
  refine Bimodule.wordInduction_entry Q.underlying P.underlying k i x zero add ?_
  intro _ _ _ _ s hs _ _ hx _ _ hy
  obtain ⟨_, g⟩ := hs.hasReversalSign
  exact word s g hx hy

open BarReversal

def transposeSign (n : ℕ) (σ : ℂ) (p r q : Degree) :=
  lengthSign n * wordSign σ p r q

open DoubleComplex

variable {n : ℕ} {p r q : Degree} {s : BarWord B.semicategory n j j'} {σ : ℂ}

lemma word_degree (g : s.Homogeneous r) {x y} (hx : x ∈ (P.c i j').G p)
    (hy : y ∈ (Q.c j k).G q) :
    P.word Q s x y ∈ ((P ⊚ Q).c i k).G (p + (r + q) + degreeShift n) :=
  Bimodule.word_mem Q.underlying P.underlying k i g hx hy

lemma braid_def (d n) : braid d n = koszulSign d (degreeShift n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [braid_succ, ih,
      show degreeShift n = degreeShift (n+1) + step by rw [degreeShift_succ]; abel,
      koszulSign_add, koszulSign_step, mul_assoc, sign_sq, mul_one]

private def transferIso (k : K) (i : I) :
    Algebra.BigradedComplex.Iso (((P ⊚ Q).transpose).c k i).cx
      ((Q.transpose ⊚ P.transpose).c k i).cx :=
  transfer (Q.underlying.barData P.underlying k i)

private lemma transpose_word (g : s.HasReversalSign r σ) {x y}
    (hx : x ∈ (P.c i j').G p) (hy : y ∈ (Q.c j k).G q) :
    (transferIso P Q k i).hom ((P ⊚ Q).transposeC (P.word Q s x y)) =
      transposeSign n σ p r q •
        Q.transpose.word P.transpose (B.oppositeWord s) (Q.transposeC y) (P.transposeC x) :=
  transfer_word (Q.underlying.barData P.underlying k i) g hx hy

lemma pow_cross_two (d e) : koszulSign d e ^ 2 = 1 := by
  rw [pow_two, koszulSign_sq]

private lemma transpose_left (a : C.op.homComplex k k') (z : (P ⊚ Q).transpose.c k i) :
    (transferIso P Q k' i).hom (((P ⊚ Q).transpose.pairLeft k k' i).e a z) =
      ((Q.transpose ⊚ P.transpose).pairLeft k k' i).e a ((transferIso P Q k i).hom z) := by
  obtain ⟨a, rfl⟩ := C.oppositeMap_bijective.surjective a
  obtain ⟨z, rfl⟩ := (P ⊚ Q).transposeC_bijective.surjective z
  induction a using (C.homComplex k' k).cx.toGrading.induction with
  | A => simp [*]
  | H d a ha =>
    induction z using wordInductionExposed P Q with
    | zero => simp
    | add => simp [*]
    | @word n j j' r σ s g x p hx y q hy =>
      rw [transpose_pairLeft _ (P.word_degree Q g.homogeneous hx hy) ha, pairRight_word,
        CochainMap.map_smul, transpose_word _ _ g hx ((Q.pairRight ..).deg hy ha),
        transpose_word _ _ g hx hy, map_smul,
        pairLeft_word _ _ (chainMap_preserves_degree _ ha), transpose_pairLeft Q hy ha, map_smul,
        LinearMap.smul_apply]
      simp only [smul_smul]
      congr 1
      simp only [transposeSign, wordSign, braid_def, koszulSign_add, add_koszulSign]
      simp only [koszulSign_comm]
      ring_nf
      simp only [pow_cross_two]
      ring

private lemma transpose_right (z : (P ⊚ Q).transpose.c k i) (a : A.op.homComplex i' i) :
    (transferIso P Q k i').hom (((P ⊚ Q).transpose.pairRight k i i').e z a) =
      ((Q.transpose ⊚ P.transpose).pairRight k i i').e ((transferIso P Q k i).hom z) a := by
  obtain ⟨a, rfl⟩ := A.oppositeMap_bijective.surjective a
  obtain ⟨z, rfl⟩ := (P ⊚ Q).transposeC_bijective.surjective z
  induction a using (A.homComplex i i').cx.toGrading.induction with
  | A => simp [*]
  | H d a ha =>
    induction z using wordInductionExposed P Q with
    | zero => simp
    | add => simp [*]
    | @word n j j' r σ s g x p hx y q hy =>
      rw [transpose_pairRight _ ha (P.word_degree Q g.homogeneous hx hy),
        pairLeft_word _ _ ha, CochainMap.map_smul, CochainMap.map_smul, CochainMap.map_smul,
        transpose_word _ _ g ((P.pairLeft ..).deg ha hx) hy,
        transpose_word _ _ g hx hy, map_smul, LinearMap.smul_apply,
        pairRight_word, transpose_pairRight P ha hx, map_smul]
      simp only [smul_smul]
      congr 1
      simp only [transposeSign, wordSign, braid_def, koszulSign_add]
      simp only [koszulSign_comm]
      ring_nf
      simp only [pow_cross_two]
      ring

/-- Signed reversal is an actual bimodule isomorphism. -/
def transposeComp : BimoduleMap (P ⊚ Q).transpose (Q.transpose ⊚ P.transpose) :=
  BimoduleMap.ofComponents (fun k i => (transferIso P Q k i).hom) (fun _ _ _ => transpose_left P Q)
    (fun _ _ _ => transpose_right P Q)

lemma transposeComp_insert {x y}
    (hx : x ∈ (P.c i j).G p) (hy : y ∈ (Q.c j k).G q) :
    (P.transposeComp Q).app k i ((P ⊚ Q).transposeC ((P.insertPair Q i j k).e x y)) =
      koszulSign p q • (Q.transpose.insertPair P.transpose k j i).e (Q.transposeC y)
        (P.transposeC x) :=
  transfer_atZero (Q.underlying.barData P.underlying k i) hx hy

lemma transposeComp_quasi : (P.transposeComp Q).QuasiIso :=
  fun k i => (transferIso P Q k i).quasiIso

lemma transposeComp_barPairing {x : P.cohomology i j} {y : Q.cohomology j k}
    (hx : Homogeneous p x) (hy : Homogeneous q y) :
    (P.transposeComp Q).mapCohomology ((P ⊚ Q).transposeH (x ⋈ y)) =
      koszulSign p q • (Q.transposeH y ⋈ P.transposeH x) := by
  obtain ⟨x, hx', _, rfl⟩ := (P.c ..).surj_G hx
  obtain ⟨y, hy', _, rfl⟩ := (Q.c ..).surj_G hy
  simp only [barPairing, Pairing.H_cl, transposeH_cl, BimoduleMap.cl]
  rw [← Cochain.cl_smul]
  exact Cochain.cl_congr _ (P.transposeComp_insert Q hx' hy')

end Bimodule

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}
  {i i' : I} {j j' : J} {k k' : K} {l : L}

open Function

@[elab_as_elim]
lemma Cohomology.homogeneous_induction {X : Cochain} {W : Cohomology X → Prop} (x : Cohomology X)
    (gr : ∀ {x d}, Homogeneous d x → W x)
    (add : ∀ x y, W x → W y → W (x+y)) : W x := by
  induction x using X.coh.cx.toGrading.induction with
  | A => exact add _ _ ‹_› ‹_›
  | H _ _ h => exact gr h

lemma opposite_bijective (A : IndexedCategory I) :
    Bijective (opposite A (i := i) (j := i')) :=
  bijective_id

lemma opposite_mul {i'' : I} {x : A.cohomHom i' i''} {y : A.cohomHom i i'} {p q}
    (hx : Homogeneous p x) (hy : Homogeneous q y) :
    opposite A y ⋄ opposite A x = koszulSign p q • opposite A (x ⋄ y) :=
  (A.compPair ..).braided_H hx hy

namespace Bimodule
variable (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C)

lemma transpose_leftAction_zero {x : P.cohomology i j} (hx : Homogeneous 0 x)
    (y : B.cohomHom j' j) :
    opposite B y ▷ P.transposeH x = P.transposeH (x ◁ y) := by
  induction y using Cohomology.homogeneous_induction with
  | add => simp [*]
  | gr hy => simp [P.transpose_leftAction hx hy]

lemma transpose_rightAction_zero (x : A.cohomHom i i') {y : P.cohomology i j}
    (hy : Homogeneous 0 y) :
    P.transposeH y ◁ opposite A x = P.transposeH (x ▷ y) := by
  induction x using Cohomology.homogeneous_induction with
  | add => simp [*]
  | gr hx => simp [P.transpose_rightAction hx hy]

def transposeCompDerivedIso : DerivedEquivalence (P ⊚ Q).transpose (Q.transpose ⊚ P.transpose) :=
  (P.transposeComp Q).toDerivedIso (P.transposeComp_quasi Q)

lemma transposeCompDerivedIso_barPairing {x : P.cohomology i j} {y : Q.cohomology j k} {p q}
    (hx : Homogeneous p x) (hy : Homogeneous q y) :
    (P.transposeCompDerivedIso Q).cohomMap ((P ⊚ Q).transposeH (x ⋈ y)) =
      koszulSign p q • (Q.transposeH y ⋈ P.transposeH x) := by
  rw [transposeCompDerivedIso, BimoduleMap.toDerivedIso_h, P.transposeComp_barPairing Q hx hy]

end Bimodule

namespace PointedBimodule

def op_comp (P : PointedBimodule A B i j) (Q : PointedBimodule B C j k) :
    PointedEquivalence (P.comp Q).op (Q.op.comp P.op) where
  map := P.bimodule.transposeCompDerivedIso Q.bimodule
  map_point := by
    have h := P.bimodule.transposeCompDerivedIso_barPairing Q.bimodule P.point_degree Q.point_degree
    rw [zero_koszulSign, one_smul] at h
    exact h

end PointedBimodule

namespace PointedZigzag
variable {e} {P P' : PointedBimodule A B i j} (p : PointedZigzag e P P')

def op : PointedZigzag e P.op P'.op where
  map := p.map.op
  map_point := (p.map.op_cohomMap P.point).trans (congrArg P'.bimodule.transposeH p.map_point)

lemma op_cohomology {i₁ j₁} (x : P.bimodule.cohomology i₁ j₁) :
    p.op.map.cohomMap (P.bimodule.transposeH x) = P'.bimodule.transposeH (p.map.cohomMap x) :=
  p.map.op_cohomMap x

end PointedZigzag

namespace RightAdjoint

local notation "oppH" => Morita.opposite

variable {f : I → J} {F : QuasiFunctor A B f}
variable (r : RightAdjoint F)

/-- Turn the right adjoint to get a forward arrow on opposites. -/
def opposite : QuasiFunctor A.op B.op f where
  bimodule := r.bimodule.transpose
  mark i := r.bimodule.transposeH (r.generator i)
  degree_mark i := r.bimodule.transposeH.map_degree (r.generator_gr i)
  universal i j := by
    apply (Bijective.of_comp_iff _ (opposite_bijective B)).mp
    rw [Function.comp_def,
      funext (fun x => r.bimodule.transpose_rightAction_zero x (r.generator_gr i))]
    exact r.bimodule.transposeH_bijective.comp ((r.generator_corepresentable i).bij j)

lemma opposite_h (x : A.cohomHom i i') :
    r.opposite.mapCohomology (oppH A x) = oppH B (F.mapCohomology x) := by
  apply (r.opposite.universal _ _).injective
  dsimp only
  rw [r.opposite.lift_mark]
  change _ ▷ r.bimodule.transposeH (r.generator i') =
    r.bimodule.transposeH (r.generator i) ◁ oppH B (F.mapCohomology x)
  rw [r.bimodule.transpose_leftAction_zero (r.generator_gr _),
      r.bimodule.transpose_rightAction_zero _ (r.generator_gr _),
    r.generator_turn]

lemma opposite_ff : r.opposite.FullyFaithful ↔ F.FullyFaithful := by
  have e (i j : I) :
      Bijective (r.opposite.mapCohomology (i := j) (i' := i)) ↔ Bijective (F.mapCohomology (i := i) (i' := j)) := by
    rw [← Bijective.of_comp_iff _ (opposite_bijective A),
      Function.comp_def, funext r.opposite_h]
    exact Bijective.of_comp_iff' (opposite_bijective B) _
  exact ⟨fun h i j => (e i j).mp (h j i), fun h j i => (e i j).mpr (h i j)⟩

lemma bij_of_corepresentable {P : Morita.Bimodule B A} (c : DerivedMap (P ⊚ F.bimodule) B.diagonal)
    {i} {x : P.cohomology (f i) i} (h : Bimodule.RepresentsColumn x)
    (e : c.cohomMap (x ⋈ F.mark i) = B.diagonalUnit (f i)) (j) :
    Bijective fun w : P.cohomology j i => c.cohomMap (w ⋈ F.mark i) := by
  apply (Bijective.of_comp_iff _ (h.bij j)).mp
  have w (y : B.cohomHom (f i) j) : c.cohomMap ((y ▷ x) ⋈ F.mark i) = y := by
    rw [← barPairing_leftAction, Zigzag.leftAction, e]
    exact cohomComp_id y
  rw [Function.comp_def, funext w]
  exact bijective_id

lemma eq_generator {i} {x : r.bimodule.cohomology (f i) i}
    (h : r.counit.cohomMap (x ⋈ F.mark i) = B.diagonalUnit _) :
    x = r.generator i :=
  (r.counit_bijective i _).injective (h.trans (r.generator_contract i).symm)

end RightAdjoint

lemma QuasiFunctor.transpose_corep {f} (F : QuasiFunctor A B f) (i) :
    Bimodule.RepresentsColumn (F.bimodule.transposeH (F.mark i)) where
  gr := F.bimodule.transposeH.map_degree (F.degree_mark i)
  bij j := by
    apply (Bijective.of_comp_iff _ (opposite_bijective B)).mp
    rw [Function.comp_def, funext (F.bimodule.transpose_leftAction_zero (F.degree_mark i))]
    exact F.bimodule.transposeH_bijective.comp (F.universal i j)

namespace RightAdjoint
variable {f : I → J} {F : QuasiFunctor A B f}
variable (r : RightAdjoint F)

private def conjugateCounit :
    DerivedMap (F.bimodule.transpose ⊚ r.bimodule.transpose) B.diagonal.transpose :=
  (r.bimodule.transposeCompDerivedIso F.bimodule).symm.toDerivedMap.trans r.counit.op

private lemma conjugateCounit_generator (i) :
    r.conjugateCounit.cohomMap
      (F.bimodule.transposeH (F.mark i) ⋈ r.bimodule.transposeH (r.generator i)) =
      B.diagonal.transposeH (B.diagonalUnit (f i)) := by
  have h :=
    r.bimodule.transposeCompDerivedIso_barPairing F.bimodule (r.generator_gr i) (F.degree_mark i)
  rw [zero_koszulSign, one_smul] at h
  rw [← h, conjugateCounit, Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, Zigzag.symm_apply,
    Zigzag.op_cohomMap, generator_contract]

def conjugate : RightAdjoint r.opposite where
  bimodule := F.bimodule.transpose
  counit := r.conjugateCounit
  counit_bijective i := RightAdjoint.bij_of_corepresentable (F := r.opposite) r.conjugateCounit
    (F.transpose_corep i) (r.conjugateCounit_generator i)

lemma conjugate_generator (i) :
    r.conjugate.generator i = F.bimodule.transposeH (F.mark i) :=
  (r.conjugate.eq_generator (r.conjugateCounit_generator i)).symm

end RightAdjoint

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! Strict coherence of opposite reversal. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}
  {i i' : I} {j j' : J} {k k' : K} {l : L}

open _root_.CategoryTheory
variable {P P' : Morita.Bimodule A B} {Q Q' : Morita.Bimodule B C}

def IndexedCategory.oppositeDiagonal (A : IndexedCategory I) :
    A.diagonal.transpose ≅ A.op.diagonal :=
  CategoryTheory.Iso.refl _

end

end OAI.CategoryTheory.BigradedDG.Morita
