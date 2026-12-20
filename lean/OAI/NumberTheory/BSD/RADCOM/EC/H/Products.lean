module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Atlas
import OAI.NumberTheory.BSD.RADCOM.EC.AG.AffineOps

/-! # Admissibility under base change and products -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}

namespace Space

lemma ChartAffine.base (X : Space A) (φ : A →+* B) : ChartAffine (𝟙 (X.base φ)) :=
  fun _ h => h.affine.base φ

lemma Sub.IsChart.base {U : X.Sub} (h : U.IsChart) (φ : A →+* B) :
    (U.base φ).IsChart :=
  ⟨h.basic.base φ, h.affine.base φ⟩

lemma Atlas.base {T : ι → X.Sub} (h : Atlas T) (φ : A →+* B) :
    Atlas (fun i => (T i).base φ) :=
  h.pre (ChartAffine.base X φ)

instance Admissible.base [X.Admissible] (φ : A →+* B) :
    (X.base φ).Admissible :=
  (ChartAffine.base X φ).admissible

namespace Sub

def box (U : X.Sub) (V : Y.Sub) : (X.prod Y).Sub :=
  U.pull (fst X Y) ⊓ V.pull (snd X Y)

@[simp] lemma box_apply (U : X.Sub) (V : Y.Sub) {R} (z : X.prod Y R) :
    box U V z ↔ U z.1 ∧ V z.2 := Iff.rfl

def boxIso (U : X.Sub) (V : Y.Sub) : U.space.prod V.space ≅ (U.box V).space where
  hom := (U.box V).lift (U.ι.prod V.ι) (fun z => ⟨z.1.2,z.2.2⟩)
  inv := (U.lift ((U.box V).ι ≫ fst _ _) (fun z => z.2.1)).pair
    (V.lift ((U.box V).ι ≫ snd _ _) (fun z => z.2.2))
  hom_inv_id := rfl
  inv_hom_id := rfl

def prodLeftIso (U : X.Sub) (Y : Space A) :
    U.space.prod Y ≅ (U.pull (fst X Y)).space where
  hom := (U.pull (fst X Y)).lift (U.ι.prod (𝟙 Y)) (fun z => z.1.2)
  inv := (U.pullHom (fst X Y)).pair ((U.pull (fst X Y)).ι ≫ snd X Y)
  hom_inv_id := rfl
  inv_hom_id := rfl

def prodRightIso (X : Space A) (V : Y.Sub) :
    X.prod V.space ≅ (V.pull (snd X Y)).space where
  hom := (V.pull (snd X Y)).lift (Hom.prod (𝟙 X) V.ι) (fun z => z.2.2)
  inv := ((V.pull (snd X Y)).ι ≫ fst X Y).pair (V.pullHom (snd X Y))
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma Basic.box {U : X.Sub} {V : Y.Sub} (h : U.Basic) (k : V.Basic) :
    (U.box V).Basic :=
  (h.pull _).inf (k.pull _)

lemma IsChart.box {U : X.Sub} {V : Y.Sub} (h : U.IsChart) (k : V.IsChart) :
    (U.box V).IsChart :=
  ⟨h.basic.box k.basic,(h.affine.prod k.affine).of_iso (boxIso _ _)⟩
end Sub

lemma Atlas.box {S : ι → X.Sub} {T : κ → Y.Sub} (h : Atlas S) (k : Atlas T) :
    Atlas (fun ij : ι × κ => (S ij.1).box (T ij.2)) :=
  ⟨(h.toBasicCover.pull _).inf (k.toBasicCover.pull _),
    fun _ => ((h.chart _).box (k.chart _)).affine⟩

lemma ChartAffine'.fst (X : Space A) (h : Y.IsAffine) : ChartAffine' (fst X Y) :=
  fun U hU => (hU.affine.prod h).of_iso (U.prodLeftIso Y)

lemma ChartAffine'.snd (h : X.IsAffine) (Y : Space A) : ChartAffine' (snd X Y) :=
  fun V hV => (h.prod hV.affine).of_iso (V.prodRightIso X)

instance Admissible.prod [h : X.Admissible] [k : Y.Admissible] : (X.prod Y).Admissible := by
  obtain ⟨_,_,hs⟩ := h.exists_atlas
  obtain ⟨_,_,ht⟩ := k.exists_atlas
  exact (hs.box ht).admissible

instance Admissible.pi [Finite ι] (F : ι → Space A) [h : ∀ i, (F i).Admissible] :
    (Space.pi F).Admissible := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have := @ih (fun i => F (e i)) (fun i => h (e i))
    exact of_iso (piIndexIso e F).symm
  | h_empty => exact of_iso (piEmptyIso F).symm
  | h_option ih =>
    have := @ih (fun i => F (some i)) (fun i => h (some i))
    exact of_iso (piOptionIso F).symm

end Space

namespace Line

lemma AmpleCover.base {L : Line X} (h : L.AmpleCover) (φ : A →+* B) :
    (L.base φ).AmpleCover := by
  obtain ⟨_,_,hs,ht⟩ := h
  exact ⟨_,_,hs.base φ,fun i => (ht i).base φ⟩

lemma AmpleCover.external {L : Line X} {M : Line Y} (h : L.AmpleCover) (k : M.AmpleCover) :
    (L.pull (fst X Y) + M.pull (snd X Y)).AmpleCover := by
  obtain ⟨_,_,hs,hs'⟩ := h
  obtain ⟨_,_,ht,ht'⟩ := k
  exact ⟨_,_,hs.box ht, fun _ => ((hs' _).pull _).add ((ht' _).pull _)⟩

end Line
end OAI.NumberTheory.BSD.RADCOM.AG
