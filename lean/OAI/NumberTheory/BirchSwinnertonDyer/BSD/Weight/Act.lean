module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Str
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom.GalRel

/-!
Step actions on cohomology.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Plate BSD.Plate.QP
open BSD.Plate.Sing

namespace BSD.Weight

section

variable {R : Type} [CommRing R] {σ : R →+* R}

abbrev Step.qiso (X : QP R) (s : Step X.space σ) : X.bc σ ≅ X :=
  QP.isoMk s.iso

variable {X Y : QP R} {s : Step X.space σ} {t : Step Y.space σ}

theorem qiso_sq (u v : X ⟶ Y) (h : s.Square t u.hom v.hom) :
    u.bc σ ≫ (t.qiso Y).hom = (s.qiso X).hom ≫ v :=
  QP.hom_ext h.comm.symm

theorem inv_sq (u v : X ⟶ Y) (h : s.Square t u.hom v.hom) :
    v ≫ (t.qiso Y).inv = (s.qiso X).inv ≫ u.bc σ := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← qiso_sq u v h]
  simp

end

variable (A : Type) [CommRing A] [GalTag A] {σ : K →+* K}

def move (X : QP K) (σ : K →+* K) : (X.B cx A).Hom ((X.bc σ).B cx A) :=
  X.gal A (.id K) cx (cx.comp σ)

def act (X : QP K) (s : Step X.space σ) : (X.B cx A).Hom (X.B cx A) :=
  ((s.qiso X).inv.B cx A).comp (move A X σ)

section

variable (X : QP K) (s : Step X.space σ)

lemma move_linear : (move A X σ).Linear A :=
  X.gal_linear (.id K) cx (cx.comp σ) A

lemma move_bijective : Function.Bijective (move A X σ) :=
  X.gal_bijective (.id K) cx (cx.comp σ) A

lemma move_bCnst (a) : move A X σ (bCnst _ A a) = bCnst _ A a :=
  X.gal_bCnst (.id K) cx (cx.comp σ) A a

lemma move_bCup (x y) :
    move A X σ (bCup _ A x y) = bCup _ A (move A X σ x) (move A X σ y) :=
  X.gal_bCup (.id K) cx (cx.comp σ) A x y

lemma bCoeff_move {A B : Type} [CommRing A] [CommRing B] [GalTag A] [GalTag B]
    (v : A →+* B) (x) :
    bCoeff _ v.toAddMonoidHom (move A X σ x) =
      move B X σ (bCoeff _ v.toAddMonoidHom x) :=
  X.bCoeff_gal (.id K) cx (cx.comp σ) v x

lemma move_B {X Y : QP K} (u : X ⟶ Y) (x) :
    move A X σ (u.B cx A x) = (u.bc σ).B cx A (move A Y σ x) :=
  QP.gal_B (.id K) cx (cx.comp σ) A u x

lemma act_apply (x) :
    act A X s x = (s.qiso X).inv.B cx A (move A X σ x) := rfl

lemma act_linear : (act A X s).Linear A :=
  ((s.qiso X).inv.B_linear cx A A).comp (move_linear A X)

lemma act_bijective : Function.Bijective (act A X s) :=
  ((s.qiso X).inv.B_bijective cx A).comp (move_bijective A X)

@[simp]
lemma act_bCnst (a) : act A X s (bCnst _ A a) = bCnst _ A a := by
  rw [act_apply, move_bCnst, Hom.B_bCnst]

lemma act_bCup (x y) :
    act A X s (bCup _ A x y) = bCup _ A (act A X s x) (act A X s y) := by
  rw [act_apply, move_bCup, Hom.B_bCup]
  rfl

lemma bCoeff_act {A B : Type} [CommRing A] [CommRing B] [GalTag A] [GalTag B]
    (v : A →+* B) (x) :
    bCoeff _ v.toAddMonoidHom (act A X s x) =
      act B X s (bCoeff _ v.toAddMonoidHom x) := by
  rw [act_apply, ← Hom.B_bCoeff, bCoeff_move]
  rfl

variable {X} {s} {Y : QP K} {t : Step Y.space σ}

lemma act_square (u v : X ⟶ Y) (h : s.Square t u.hom v.hom) (x) :
    act A X s (u.B cx A x) = v.B cx A (act A Y t x) := by
  rw [act_apply, move_B, Hom.B_B, ← inv_sq u v h, ← Hom.B_B]
  rfl

lemma act_B (u : X ⟶ Y) (h : s.Over t u.hom) (x) :
    act A X s (u.B cx A x) = u.B cx A (act A Y t x) :=
  act_square A u u h x

end

variable {X Y X' Y' : QP K} {s : Step X.space σ} {t : Step Y.space σ}
variable (u : X ⟶ Y)

def relMove (σ : K →+* K) : (u.relB cx A).Hom ((u.bc σ).relB cx A) :=
  u.relGal A (.id K) cx (cx.comp σ)

def relAct (h : s.Over t u.hom) : (u.relB cx A).Hom (u.relB cx A) :=
  (relBMap (inv_sq u u h) cx A).comp (relMove A u σ)

lemma relMove_linear : (relMove A u σ).Linear A :=
  u.relGal_linear (.id K) cx (cx.comp σ) A

lemma relMove_bijective : Function.Bijective (relMove A u σ) :=
  u.relGal_bijective (.id K) cx (cx.comp σ) A

lemma relMove_bRelIn (x) :
    relMove A u σ (bRelIn _ A x) = bRelIn _ A (move A X σ x) :=
  u.relGal_bRelIn (.id K) cx (cx.comp σ) A x

lemma move_bRelOut (x) :
    move A Y σ (bRelOut (u.cont _) A x) = bRelOut _ A (relMove A u σ x) :=
  u.gal_bRelOut (.id K) cx (cx.comp σ) A x

lemma bRelCoeff_relMove {A B : Type} [CommRing A] [CommRing B] [GalTag A] [GalTag B]
    (v : A →+* B) (x) :
    bRelCoeff _ v.toAddMonoidHom (relMove A u σ x) =
      relMove B u σ (bRelCoeff _ v.toAddMonoidHom x) :=
  u.bRelCoeff_relGal (.id K) cx (cx.comp σ) v x

lemma relMove_relBMap {u' : X' ⟶ Y'} {i : X ⟶ X'} {j : Y ⟶ Y'}
    (sq : u ≫ j = i ≫ u') (x) :
    relMove A u σ (relBMap sq cx A x) =
      relBMap (show u.bc σ ≫ j.bc σ = i.bc σ ≫ u'.bc σ from
        congrArg (fun z : X ⟶ Y' => z.bc σ) sq) cx A (relMove A u' σ x) :=
  u.relGal_relBMap (.id K) cx (cx.comp σ) A sq x

variable (h : s.Over t u.hom)

lemma relAct_apply (x) :
    relAct A u h x =
      relBMap (inv_sq u u h) cx A (relMove A u σ x) := rfl

lemma relAct_linear : (relAct A u h).Linear A :=
  (relBMap_linear cx A _ A).comp (relMove_linear A u)

lemma relAct_bRelIn (x) :
    relAct A u h (bRelIn _ A x) = bRelIn _ A (act A X s x) := by
  rw [relAct_apply, relMove_bRelIn, relBMap_in]
  rfl

lemma act_bRelOut (x) :
    act A Y t (bRelOut (u.cont _) A x) = bRelOut _ A (relAct A u h x) := by
  rw [act_apply, move_bRelOut, relAct_apply, out_relBMap]

lemma bRelCoeff_relAct {A B : Type} [CommRing A] [CommRing B] [GalTag A] [GalTag B]
    (v : A →+* B) (x) :
    bRelCoeff _ v.toAddMonoidHom (relAct A u h x) =
      relAct B u h (bRelCoeff _ v.toAddMonoidHom x) := by
  rw [relAct_apply, ← relBMap_bRelCoeff, bRelCoeff_relMove]
  rfl

variable {u} {u' : X' ⟶ Y'} {i i' : X ⟶ X'} {j j' : Y ⟶ Y'}

lemma relBMap_congr (sq : u ≫ j = i ≫ u') (sq' : u ≫ j' = i' ≫ u')
    (A : Type) [AddCommGroup A] (hi : i = i') (hj : j = j') :
    relBMap sq cx A = relBMap sq' cx A := by
  subst i'; subst j'; rfl

lemma relBMap_leftInverse (sq : u ≫ j = i ≫ u')
    {k : X' ⟶ X} {l : Y' ⟶ Y} (sq' : u' ≫ l = k ≫ u)
    (A : Type) [AddCommGroup A] (hi : i ≫ k = 𝟙 X) (hj : j ≫ l = 𝟙 Y) :
    Function.LeftInverse (relBMap sq cx A) (relBMap sq' cx A) := by
  intro x
  rw [relBMap_relBMap, relBMap_congr _ (show u ≫ 𝟙 Y = 𝟙 X ≫ u by simp) _ hi hj, relBMap_id]
  rfl

lemma relBMap_bijective (sq : u ≫ j = i ≫ u') [IsIso i] [IsIso j]
    (A : Type) [AddCommGroup A] :
    Function.Bijective (relBMap sq cx A) := by
  have d : u' ≫ inv j = inv i ≫ u := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← sq]
    simp
  exact ⟨(relBMap_leftInverse d sq A (by simp) (by simp)).injective,
    Function.RightInverse.surjective (relBMap_leftInverse sq d A (by simp) (by simp))⟩

variable (u)

lemma relAct_bijective : Function.Bijective (relAct A u h) :=
  (relBMap_bijective (inv_sq u u h) A).comp (relMove_bijective A u)

variable {u} {s' : Step X'.space σ} {t' : Step Y'.space σ}
variable (h' : s'.Over t' u'.hom)

lemma relAct_square (sq : u ≫ j = i ≫ u') (sq' : u ≫ j' = i' ≫ u')
    (hi : s.Square s' i.hom i'.hom) (hj : t.Square t' j.hom j'.hom) (x) :
    relAct A u h (relBMap sq cx A x) = relBMap sq' cx A (relAct A u' h' x) := by
  rw [relAct_apply, relAct_apply, relMove_relBMap, relBMap_relBMap, relBMap_relBMap]
  congr 1
  exact relBMap_congr _ _ _ (inv_sq i i' hi).symm (inv_sq j j' hj).symm

lemma relAct_relBMap (sq : u ≫ j = i ≫ u')
    (hi : s.Over s' i.hom) (hj : t.Over t' j.hom) (x) :
    relAct A u h (relBMap sq cx A x) = relBMap sq cx A (relAct A u' h' x) :=
  relAct_square A h h' sq sq hi hj x

def χ (ℓ : ℕ) [Fact ℓ.Prime] (X : QP K) (s : Step X.space σ) : ℚ_[ℓ] :=
  str ℚ_[ℓ] (act ℚ_[ℓ] X s)

lemma χ_of_bijective (ℓ : ℕ) [Fact ℓ.Prime] (u : X ⟶ Y) (hu : s.Over t u.hom)
    (bij : Function.Bijective (u.B cx ℚ_[ℓ])) :
    χ ℓ X s = χ ℓ Y t :=
  (str_iso (act_linear _ Y t) (act_linear _ X s)
    (u.B_linear _ _ _) bij (fun x => (act_B _ u hu x).symm)).symm

lemma χ_iso (ℓ : ℕ) [Fact ℓ.Prime] (u : X ⟶ Y) [IsIso u] (hu : s.Over t u.hom) :
    χ ℓ X s = χ ℓ Y t :=
  χ_of_bijective ℓ u hu (u.B_bijective _ _)

end BSD.Weight

end OAI.NumberTheory.BirchSwinnertonDyer
