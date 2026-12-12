import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import OAI.CategoryTheory.BigradedDG.Morita.Transposition

/-!
The Morita bicategory has DG categories as objects, derived bimodules as arrows and the two-sided
bar as composition.
-/

namespace OAI.CategoryTheory.DG.MateSquare

noncomputable section

open _root_.CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
variable {a b c d : B} {s : a ⟶ b} {j : c ⟶ d} {t : a ⟶ c} {r : c ⟶ a}
  {i : b ⟶ d} {n : d ⟶ b}
variable (adj₁ : t ⊣ r) (adj₂ : i ⊣ n)

lemma mate_iff (x : s ≫ i ⟶ t ≫ j) (y : r ≫ s ⟶ j ≫ n) :
    mateEquiv adj₁ adj₂ x = y ↔
      (α_ r s i).hom ≫ r ◁ x ≫ (α_ r t j).inv ≫ adj₁.counit ▷ j ≫ (λ_ j).hom =
      y ▷ i ≫ (α_ j n i).hom ≫ j ◁ adj₂.counit ≫ (ρ_ j).hom := by
  change _ ↔ _ = adj₂.homEquiv₂.symm y
  rw [Equiv.eq_symm_apply, mateEquiv_apply', Adjunction.homEquiv₂_apply]
  suffices (𝟙 (r ≫ s) ⊗≫ r ◁ s ◁ adj₂.unit ⊗≫ r ◁ x ▷ n ⊗≫
      adj₁.counit ▷ j ▷ n ⊗≫ 𝟙 (j ≫ n)) = _ from by rw [this]
  bicategory

/-- Mate invertibility is independent of right adjunction choices. -/
lemma mate_iso_change {r' : c ⟶ a} {n' : d ⟶ b}
    (other₁ : t ⊣ r') (other₂ : i ⊣ n') (x : s ≫ i ⟶ t ≫ j) :
    IsIso (mateEquiv adj₁ adj₂ x) ↔ IsIso (mateEquiv other₁ other₂ x) := by
  have ht := conjugateEquiv_mateEquiv_vcomp adj₁ other₁ adj₂ (𝟙 t) x
  simp only [leftAdjointConjugateSquare.vcomp, rightAdjointConjugateSquare.vcomp,
    id_whiskerRight, Category.comp_id] at ht
  have hi := mateEquiv_conjugateEquiv_vcomp other₁ other₂ adj₂ x (𝟙 i)
  simp only [leftAdjointSquareConjugate.vcomp, rightAdjointSquareConjugate.vcomp,
    whiskerLeft_id, Category.id_comp] at hi
  rw [ht, isIso_comp_left_iff, hi, isIso_comp_right_iff]

end

end OAI.CategoryTheory.DG.MateSquare

/-! The Morita bicategory. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory

open DG

variable {I J K L M : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {C : BigradedDG.Morita.IndexedCategory K}
  {D : BigradedDG.Morita.IndexedCategory L} {E : BigradedDG.Morita.IndexedCategory M}
variable {P P' P'' : BigradedDG.Morita.Bimodule A B} {Q Q' Q'' : BigradedDG.Morita.Bimodule B C}
  {R R' : BigradedDG.Morita.Bimodule C D} {S : BigradedDG.Morita.Bimodule D E}

namespace BigradedDG.Morita.Bimodule

def postBar (Q : Morita.Bimodule B C) : Morita.Bimodule A B ⥤ Morita.Bimodule A C where
  obj P := P ⊚ Q
  map f := barMap f (𝟙 Q)
  map_id P := barMap_id P Q
  map_comp f g := barMap_comp f g (𝟙 Q) (𝟙 Q)

def preBar (P : Morita.Bimodule A B) : Morita.Bimodule B C ⥤ Morita.Bimodule A C where
  obj Q := P ⊚ Q
  map g := barMap (𝟙 P) g
  map_id Q := barMap_id P Q
  map_comp f g := barMap_comp (𝟙 P) (𝟙 P) f g

lemma postBar_derives (Q : Morita.Bimodule B C) : Homotopical (postBar (A := A) Q) :=
  fun _ _ _ w => barMap_weakEquiv w (WeakEq.id _)

lemma preBar_derives (P : Morita.Bimodule A B) : Homotopical (preBar (C := C) P) :=
  fun _ _ _ w => barMap_weakEquiv (WeakEq.id _) w

end BigradedDG.Morita.Bimodule

namespace DG.DerivedHom

def append (f : DerivedHom P P') (Q : BigradedDG.Morita.Bimodule B C) :
    DerivedHom (P ⊚ Q) (P' ⊚ Q) :=
  (BigradedDG.Morita.Bimodule.postBar_derives Q).map f

def prepend (P : BigradedDG.Morita.Bimodule A B) (g : DerivedHom Q Q') :
    DerivedHom (P ⊚ Q) (P ⊚ Q') :=
  (BigradedDG.Morita.Bimodule.preBar_derives P).map g

lemma append_ho (f : P ⟶ P') (Q : BigradedDG.Morita.Bimodule B C) :
    append (ho f) Q = ho (BigradedDG.Morita.Bimodule.barMap f (𝟙 Q)) :=
  (BigradedDG.Morita.Bimodule.postBar_derives Q).map_ho f

lemma prepend_ho (P : BigradedDG.Morita.Bimodule A B) (g : Q ⟶ Q') :
    prepend P (ho g) = ho (BigradedDG.Morita.Bimodule.barMap (𝟙 P) g) :=
  (BigradedDG.Morita.Bimodule.preBar_derives P).map_ho g

lemma append_id (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C) :
    append (𝟙 (Ho.of P)) Q = 𝟙 _ :=
  (BigradedDG.Morita.Bimodule.postBar_derives Q).map_id P

lemma prepend_id (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C) :
    prepend P (𝟙 (Ho.of Q)) = 𝟙 _ :=
  (BigradedDG.Morita.Bimodule.preBar_derives P).map_id Q

@[reassoc]
lemma append_comp (f : DerivedHom P P') (g : DerivedHom P' P'')
    (Q : BigradedDG.Morita.Bimodule B C) :
    append (f ≫ g) Q = append f Q ≫ append g Q :=
  (BigradedDG.Morita.Bimodule.postBar_derives Q).map_comp f g

@[reassoc]
lemma prepend_comp (P : BigradedDG.Morita.Bimodule A B) (f : DerivedHom Q Q')
    (g : DerivedHom Q' Q'') :
    prepend P (f ≫ g) = prepend P f ≫ prepend P g :=
  (BigradedDG.Morita.Bimodule.preBar_derives P).map_comp f g

instance (f : DerivedHom P P') [IsIso f] (Q : BigradedDG.Morita.Bimodule B C) :
    IsIso (append f Q) :=
  inferInstanceAs (IsIso ((BigradedDG.Morita.Bimodule.postBar_derives Q).lift.map f))

instance (P : BigradedDG.Morita.Bimodule A B) (g : DerivedHom Q Q') [IsIso g] :
    IsIso (prepend P g) :=
  inferInstanceAs (IsIso ((BigradedDG.Morita.Bimodule.preBar_derives P).lift.map g))

lemma inv_append (f : DerivedHom P P') [IsIso f] (Q : BigradedDG.Morita.Bimodule B C) :
    inv (append f Q) = append (inv f) Q :=
  ((BigradedDG.Morita.Bimodule.postBar_derives Q).lift.map_inv f).symm

lemma inv_prepend (P : BigradedDG.Morita.Bimodule A B) (g : DerivedHom Q Q') [IsIso g] :
    inv (prepend P g) = prepend P (inv g) :=
  ((BigradedDG.Morita.Bimodule.preBar_derives P).lift.map_inv g).symm

def appending (Q : BigradedDG.Morita.Bimodule B C) :
    Ho (BigradedDG.Morita.Bimodule A B) ⥤ Ho (BigradedDG.Morita.Bimodule A C) where
  obj P := .of (P.obj ⊚ Q)
  map f := append f Q
  map_id _ := append_id _ Q
  map_comp _ _ := append_comp _ _ Q

def prepending (P : BigradedDG.Morita.Bimodule A B) :
    Ho (BigradedDG.Morita.Bimodule B C) ⥤ Ho (BigradedDG.Morita.Bimodule A C) where
  obj Q := .of (P ⊚ Q.obj)
  map g := prepend P g
  map_id _ := prepend_id P _
  map_comp _ _ := prepend_comp P _ _

@[reassoc]
lemma exchange (f : DerivedHom P P') (g : DerivedHom Q Q') :
    prepend P g ≫ append f Q' = append f Q ≫ prepend P' g := by
  refine Ho.naturality (prepending P) (prepending P') (append f) ?_ g
  intro T T' g'
  symm
  refine Ho.naturality (appending T) (appending T') (prepend · (ho g')) ?_ f
  intro U U' f'
  change append (ho f') T ≫ prepend U' (ho g') =
    prepend U (ho g') ≫ append (ho f') T'
  rw [append_ho, prepend_ho, prepend_ho, append_ho, ← ho_comp, ← ho_comp,
    ← BigradedDG.Morita.Bimodule.barMap_comp, ← BigradedDG.Morita.Bimodule.barMap_comp]
  simp only [Category.id_comp, Category.comp_id]

end DG.DerivedHom

namespace BigradedDG.Morita.Zigzag

variable {e : Bool}

lemma append_derivedHom (z : Zigzag e P P') (Q : Morita.Bimodule B C) :
    (append Q z).derivedHom = DerivedHom.append z.derivedHom Q := by
  induction z with
  | forward => rw [append,forward_derivedHom,forward_derivedHom,DerivedHom.append_ho]; rfl
  | backward f h =>
    rw [append, backward_derivedHom, backward_derivedHom]
    rw [← cancel_epi (DerivedHom.append h.weakEquiv.isoHo.hom Q), ← DerivedHom.append_comp,
      Iso.hom_inv_id, DerivedHom.append_id, WeakEq.isoHo_hom, DerivedHom.append_ho]
    exact (h.barMap (BimoduleMap.quasiIso_id Q)).weakEquiv.isoHo.hom_inv_id
  | trans _ _ ih ih' => rw [append,trans_derivedHom,ih,ih',trans_derivedHom,DerivedHom.append_comp]

lemma prepend_derivedHom (P : Morita.Bimodule A B) (z : Zigzag e Q Q') :
    (prepend P z).derivedHom = DerivedHom.prepend P z.derivedHom := by
  induction z with
  | forward => rw [prepend,forward_derivedHom,forward_derivedHom,DerivedHom.prepend_ho]; rfl
  | backward g h =>
    rw [prepend, backward_derivedHom, backward_derivedHom]
    rw [← cancel_epi (DerivedHom.prepend P h.weakEquiv.isoHo.hom), ← DerivedHom.prepend_comp,
      Iso.hom_inv_id, DerivedHom.prepend_id, WeakEq.isoHo_hom, DerivedHom.prepend_ho]
    exact ((BimoduleMap.quasiIso_id P).barMap h).weakEquiv.isoHo.hom_inv_id
  | trans _ _ ih ih' => rw [prepend,trans_derivedHom,ih,ih',trans_derivedHom,DerivedHom.prepend_comp]

end BigradedDG.Morita.Zigzag

namespace DG.DerivedHom

lemma append_barPair (f : DerivedHom P P') {i j k} (x : P.cohomology i j) (y : Q.cohomology j k) :
    fiberH (append f Q) (x ⋈ y) = fiberH f x ⋈ y := by
  obtain ⟨z, rfl⟩ := exists_zigzag f
  rw [← BigradedDG.Morita.Zigzag.append_derivedHom, BigradedDG.Morita.Zigzag.derivedHom_cohomology,
      BigradedDG.Morita.Zigzag.append_barPairing, BigradedDG.Morita.Zigzag.derivedHom_cohomology]

lemma prepend_barPair (g : DerivedHom Q Q') {i j k} (x : P.cohomology i j) (y : Q.cohomology j k) :
    fiberH (prepend P g) (x ⋈ y) = x ⋈ fiberH g y := by
  obtain ⟨z, rfl⟩ := exists_zigzag g
  rw [← BigradedDG.Morita.Zigzag.prepend_derivedHom, BigradedDG.Morita.Zigzag.derivedHom_cohomology,
      BigradedDG.Morita.Zigzag.prepend_barPairing, BigradedDG.Morita.Zigzag.derivedHom_cohomology]

end DG.DerivedHom

namespace DG

namespace MoritaObj.Coherence

open DerivedHom

def α (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C)
    (R : BigradedDG.Morita.Bimodule C D) :
    Ho.of ((P ⊚ Q) ⊚ R) ≅ Ho.of (P ⊚ Q ⊚ R) :=
  (BigradedDG.Morita.barAssociator P Q R).derivedIso.symm

def l (P : BigradedDG.Morita.Bimodule A B) : Ho.of (A.diagonal ⊚ P) ≅ Ho.of P :=
  P.leftUnit.derivedIso

def r (P : BigradedDG.Morita.Bimodule A B) : Ho.of (P ⊚ B.diagonal) ≅ Ho.of P :=
  P.rightUnit.derivedIso

lemma α_inv (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C)
    (R : BigradedDG.Morita.Bimodule C D) :
    (α P Q R).inv = ho (BigradedDG.Morita.barAssociatorMap P Q R).asHom := by
  change (BigradedDG.Morita.barAssociator ..).derivedHom = _
  rw [BigradedDG.Morita.barAssociator, BigradedDG.Morita.BimoduleMap.toDerivedIso,
      BigradedDG.Morita.Zigzag.forward_derivedHom]

lemma l_hom (P : BigradedDG.Morita.Bimodule A B) :
    (l P).hom = ho P.leftAug.asHom := by
  change P.leftUnit.derivedHom = _
  rw [BigradedDG.Morita.Bimodule.leftUnit, BigradedDG.Morita.BimoduleMap.toDerivedIso,
      BigradedDG.Morita.Zigzag.forward_derivedHom]

lemma r_hom (P : BigradedDG.Morita.Bimodule A B) :
    (r P).hom = ho P.rightAug.asHom := by
  change P.rightUnit.derivedHom = _
  rw [BigradedDG.Morita.Bimodule.rightUnit, BigradedDG.Morita.BimoduleMap.toDerivedIso,
      BigradedDG.Morita.Zigzag.forward_derivedHom]

attribute [local irreducible] BigradedDG.Morita.Bimodule.comp BigradedDG.Morita.Bimodule.barMap α l
  r DerivedHom.prepend DerivedHom.append

@[reassoc]
lemma α_left (f : DerivedHom P P') (Q : BigradedDG.Morita.Bimodule B C)
    (R : BigradedDG.Morita.Bimodule C D) :
    append f (Q ⊚ R) ≫ (α P' Q R).inv = (α P Q R).inv ≫ append (append f Q) R := by
  refine Ho.naturality (appending (Q ⊚ R)) (appending Q ⋙ appending R)
    (fun T => (α T Q R).inv) ?_ f
  intro T T' h
  change append (ho h) (Q ⊚ R) ≫ (α T' Q R).inv = (α T Q R).inv ≫ append (append (ho h) Q) R
  rw [α_inv, α_inv, append_ho, append_ho, append_ho, ← ho_comp, ← ho_comp,
    ← BigradedDG.Morita.Bimodule.barMap_id Q R, BigradedDG.Morita.Bimodule.barMap_naturality]

@[reassoc]
lemma α_middle (P : BigradedDG.Morita.Bimodule A B) (g : DerivedHom Q Q')
    (R : BigradedDG.Morita.Bimodule C D) :
    prepend P (append g R) ≫ (α P Q' R).inv = (α P Q R).inv ≫ append (prepend P g) R := by
  refine Ho.naturality (appending R ⋙ prepending P) (prepending P ⋙ appending R)
    (fun T => (α P T R).inv) ?_ g
  intro T T' h
  change prepend P (append (ho h) R) ≫ (α P T' R).inv = (α P T R).inv ≫ append (prepend P (ho h)) R
  rw [α_inv, α_inv, append_ho, prepend_ho, prepend_ho, append_ho, ← ho_comp, ← ho_comp,
    BigradedDG.Morita.Bimodule.barMap_naturality]

@[reassoc]
lemma α_right (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C)
    (h : DerivedHom R R') :
    prepend P (prepend Q h) ≫ (α P Q R').inv = (α P Q R).inv ≫ prepend (P ⊚ Q) h := by
  refine Ho.naturality (prepending Q ⋙ prepending P) (prepending (P ⊚ Q))
    (fun T => (α P Q T).inv) ?_ h
  intro T T' f
  change prepend P (prepend Q (ho f)) ≫ (α P Q T').inv = (α P Q T).inv ≫ prepend (P ⊚ Q) (ho f)
  rw [α_inv, α_inv, prepend_ho, prepend_ho, prepend_ho, ← ho_comp, ← ho_comp,
    BigradedDG.Morita.Bimodule.barMap_naturality, BigradedDG.Morita.Bimodule.barMap_id]

@[reassoc]
lemma l_nat (f : DerivedHom P P') :
    prepend A.diagonal f ≫ (l P').hom = (l P).hom ≫ f := by
  refine Ho.naturality (prepending A.diagonal) (𝟭 _) (fun T => (l T).hom) ?_ f
  intro T T' h
  change prepend A.diagonal (ho h) ≫ (l T').hom = (l T).hom ≫ ho h
  rw [l_hom, l_hom, prepend_ho, ← ho_comp, ← ho_comp, BigradedDG.Morita.Bimodule.leftAug_naturality]

@[reassoc]
lemma r_nat (f : DerivedHom P P') :
    append f B.diagonal ≫ (r P').hom = (r P).hom ≫ f := by
  refine Ho.naturality (appending B.diagonal) (𝟭 _) (fun T => (r T).hom) ?_ f
  intro T T' h
  change append (ho h) B.diagonal ≫ (r T').hom = (r T).hom ≫ ho h
  rw [r_hom, r_hom, append_ho, ← ho_comp, ← ho_comp, BigradedDG.Morita.Bimodule.rightAug_naturality]

@[reassoc]
lemma pentagon_inv (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C)
    (R : BigradedDG.Morita.Bimodule C D) (S : BigradedDG.Morita.Bimodule D E) :
    prepend P (α Q R S).inv ≫ (α P (Q ⊚ R) S).inv ≫ append (α P Q R).inv S =
      (α P Q (R ⊚ S)).inv ≫ (α (P ⊚ Q) R S).inv := by
  simp only [α_inv, prepend_ho, append_ho, ← ho_comp, BigradedDG.Morita.Bimodule.associate_pentagon]

lemma pentagon (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C)
    (R : BigradedDG.Morita.Bimodule C D) (S : BigradedDG.Morita.Bimodule D E) :
    append (α P Q R).hom S ≫ (α P (Q ⊚ R) S).hom ≫ prepend P (α Q R S).hom =
      (α (P ⊚ Q) R S).hom ≫ (α P Q (R ⊚ S)).hom :=
  eq_of_inv_eq_inv (by simp [inv_append, inv_prepend, pentagon_inv])

lemma l_outer (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C) :
    (l (P ⊚ Q)).hom = (α A.diagonal P Q).inv ≫ append (l P).hom Q := by
  rw [l_hom, l_hom, α_inv, append_ho, ← ho_comp, BigradedDG.Morita.Bimodule.leftAug_outer]

lemma r_outer (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C) :
    prepend P (r Q).hom = (α P Q C.diagonal).inv ≫ (r (P ⊚ Q)).hom := by
  rw [r_hom, r_hom, α_inv, prepend_ho, ← ho_comp, BigradedDG.Morita.Bimodule.rightAug_outer]

lemma agree (A : BigradedDG.Morita.IndexedCategory I) :
    (l A.diagonal).hom = (r A.diagonal).hom := by
  rw [l_hom, r_hom, BigradedDG.Morita.Bimodule.aug_agree]

lemma l_repeat (P : BigradedDG.Morita.Bimodule A B) :
    (l (A.diagonal ⊚ P)).hom = prepend A.diagonal (l P).hom := by
  rw [← cancel_mono (l P).hom, l_nat]

lemma r_repeat (P : BigradedDG.Morita.Bimodule A B) :
    (r (P ⊚ B.diagonal)).hom = append (r P).hom B.diagonal := by
  rw [← cancel_mono (r P).hom, r_nat]

private lemma two_middle (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C) :
    prepend P (l (B.diagonal ⊚ Q)).hom =
      (α P B.diagonal (B.diagonal ⊚ Q)).inv ≫ append (r P).hom (B.diagonal ⊚ Q) := by
  rw [← cancel_mono (α P B.diagonal Q).inv, l_outer, agree,
    prepend_comp_assoc, α_middle, r_outer P, r_repeat P, append_comp,
    pentagon_inv_assoc, Category.assoc, ← α_left]

lemma triangle_inv (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C) :
    (α P B.diagonal Q).inv ≫ append (r P).hom Q = prepend P (l Q).hom := by
  rw [← cancel_epi (prepend P (prepend B.diagonal (l Q).hom)), α_right_assoc, exchange,
    ← Category.assoc, ← two_middle P Q, l_repeat Q]

lemma triangle (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C) :
    (α P B.diagonal Q).hom ≫ prepend P (l Q).hom = append (r P).hom Q := by
  rw [← triangle_inv, Iso.hom_inv_id_assoc]

lemma id_left (f : DerivedHom P P') :
    prepend A.diagonal f = (l P).hom ≫ f ≫ (l P').inv := by
  rw [← Category.assoc, ← l_nat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma id_right (f : DerivedHom P P') :
    append f B.diagonal = (r P).hom ≫ f ≫ (r P').inv := by
  rw [← Category.assoc, ← r_nat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma left_two (P : BigradedDG.Morita.Bimodule A B) (Q : BigradedDG.Morita.Bimodule B C)
    (f : DerivedHom R R') :
    prepend (P ⊚ Q) f =
      (α P Q R).hom ≫ prepend P (prepend Q f) ≫ (α P Q R').inv := by
  rw [α_right, Iso.hom_inv_id_assoc]

lemma right_two (f : DerivedHom P P') (Q : BigradedDG.Morita.Bimodule B C)
    (R : BigradedDG.Morita.Bimodule C D) :
    append f (Q ⊚ R) =
      (α P Q R).inv ≫ append (append f Q) R ≫ (α P' Q R).hom := by
  rw [← Category.assoc, ← α_left, Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma sandwich (P : BigradedDG.Morita.Bimodule A B) (f : DerivedHom Q Q')
    (R : BigradedDG.Morita.Bimodule C D) :
    append (prepend P f) R =
      (α P Q R).hom ≫ prepend P (append f R) ≫ (α P Q' R).inv := by
  rw [α_middle, Iso.hom_inv_id_assoc]

end MoritaObj.Coherence

/-- Objects of the bicategory of dg categories and derived bimodules. -/
structure MoritaObj where
  of ::
  cat : DG.DGCat

namespace MoritaObj

abbrev dg (X : MoritaObj) := BigradedDG.Morita.IndexedCategory.ofCategory X.cat

open DerivedHom Coherence

instance : Bicategory MoritaObj where
  Hom X Y := Ho (BigradedDG.Morita.Bimodule X.dg Y.dg)
  id X := Ho.of X.dg.diagonal
  comp f g := Ho.of (f.obj ⊚ g.obj)
  homCategory X Y := inferInstanceAs (Category (Ho (BigradedDG.Morita.Bimodule X.dg Y.dg)))
  whiskerLeft f _ _ g := prepend f.obj g
  whiskerRight f g := append f g.obj
  associator f g h := α f.obj g.obj h.obj
  leftUnitor f := l f.obj
  rightUnitor f := r f.obj
  whiskerLeft_id f g := prepend_id f.obj g.obj
  whiskerLeft_comp f _ _ _ _ _ := prepend_comp f.obj _ _
  id_whiskerLeft _ := id_left _
  comp_whiskerLeft f g _ _ _ := left_two f.obj g.obj _
  id_whiskerRight f g := append_id f.obj g.obj
  comp_whiskerRight _ _ g := append_comp _ _ g.obj
  whiskerRight_id _ := id_right _
  whiskerRight_comp _ g h := right_two _ g.obj h.obj
  whisker_assoc f _ _ _ h := sandwich f.obj _ h.obj
  whisker_exchange f g := exchange f g
  pentagon f g h i := pentagon f.obj g.obj h.obj i.obj
  triangle f g := triangle f.obj g.obj

end MoritaObj
end DG

/-- Object in the Morita bicategory. -/
abbrev BigradedDG.Morita.IndexedCategory.morita (A : BigradedDG.Morita.IndexedCategory I) :
    MoritaObj :=
  MoritaObj.of A.toCategory

/-- Horizontal morphism in the Morita bicategory. -/
abbrev BigradedDG.Morita.Bimodule.morita (P : BigradedDG.Morita.Bimodule A B) :
    A.morita ⟶ B.morita := Ho.of P

/-- 2-cell in the Morita bicategory. -/
abbrev DG.DerivedHom.morita (f : DerivedHom P P') : P.morita ⟶ P'.morita := f

end

end OAI.CategoryTheory

/-! Mate characterization, in kernel notation. -/

namespace OAI.CategoryTheory.DG.DerivedHom

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory Bicategory MoritaObj.Coherence

variable {I J K L : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {C : BigradedDG.Morita.IndexedCategory K}
  {D : BigradedDG.Morita.IndexedCategory L}
  {s : BigradedDG.Morita.Bimodule A B} {j : BigradedDG.Morita.Bimodule C D}
    {t : BigradedDG.Morita.Bimodule A C} {p : BigradedDG.Morita.Bimodule C A}
    {i : BigradedDG.Morita.Bimodule B D} {n : BigradedDG.Morita.Bimodule D B}

abbrev counit (adj : t.morita ⊣ p.morita) : DerivedHom (p ⊚ t) C.diagonal := adj.counit

variable (adj₁ : t.morita ⊣ p.morita) (adj₂ : i.morita ⊣ n.morita)

def moritaMate (x : DerivedHom (s ⊚ i) (t ⊚ j)) : DerivedHom (p ⊚ s) (j ⊚ n) :=
  mateEquiv (g := s.morita) (h := j.morita) adj₁ adj₂ x

lemma moritaMate_iff (x : DerivedHom (s ⊚ i) (t ⊚ j)) (y : DerivedHom (p ⊚ s) (j ⊚ n)) :
    moritaMate adj₁ adj₂ x = y ↔
      (α p s i).hom ≫ prepend p x ≫ (α p t j).inv ≫ append (counit adj₁) j ≫ (l j).hom =
        append y i ≫ (α j n i).hom ≫ prepend j (counit adj₂) ≫ (r j).hom :=
  MateSquare.mate_iff (s := s.morita) (j := j.morita) adj₁ adj₂ x y

lemma moritaMate_iso_change {p' : BigradedDG.Morita.Bimodule C A}
    {n' : BigradedDG.Morita.Bimodule D B}
    (other₁ : t.morita ⊣ p'.morita) (other₂ : i.morita ⊣ n'.morita)
    (x : DerivedHom (s ⊚ i) (t ⊚ j)) :
    IsIso (moritaMate adj₁ adj₂ x) ↔ IsIso (moritaMate other₁ other₂ x) :=
  MateSquare.mate_iso_change (s := s.morita) (j := j.morita) adj₁ adj₂ other₁ other₂ x

end

end OAI.CategoryTheory.DG.DerivedHom
