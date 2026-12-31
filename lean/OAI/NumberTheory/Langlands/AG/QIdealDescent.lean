module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Basic
public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.AG.QIdealFlat

/-! # Fpqc descent for quasi-coherent ideals -/

public section

open CategoryTheory Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X : Space k} {A B : CommAlgCat.{0} k}

lemma idealMap_comp {C : CommAlgCat.{0} k} (φ : A ⟶ B) (ψ : B ⟶ C) (I : Ideal A) :
    I.map (φ ≫ ψ).hom = (I.map φ.hom).map ψ.hom :=
  (Ideal.map_map _ _).symm

/-- Glue ideals via a relation which holds fpqc locally. -/
lemma QIdeal.exists_ideal (P : ∀ {A}, X A → Ideal A → Prop)
    (map : ∀ {A B} (φ : A ⟶ B) {x : X A} {J}, P x J → P (X.map φ x) (J.map φ.hom))
    (uniq : ∀ {A} {x : X A} {I J}, P x I → P x J → I = J)
    (loc : ∀ {A} (x : X A), FLocal A fun φ => ∃ J, P (X.map φ x) J) :
    ∃ I : QIdeal X, ∀ {A} (x : X A) J, P x J → I.val x = J := by
  have aux {A} (x : X A) : ∃ J : Ideal A, ∀ {B} (φ : A ⟶ B) I, P (X.map φ x) I →
      J.map φ.hom = I := by
    obtain ⟨d,hd⟩ := (loc x).exists_cover
    choose J hJ using hd

    obtain ⟨K,hK⟩ := d.exists_ideal J (by
      intro i j D a b hw
      exact uniq (map a (hJ i)) (by rw [← X.map_comp, hw, X.map_comp]; exact map b (hJ j)))
    refine ⟨K, fun {B} φ I h => (d.base φ).eq_ideal ?_⟩
    intro i
    let a := pushout.inl (d.f i) φ
    let b := pushout.inr (d.f i) φ
    have hw : d.f i ≫ a = φ ≫ b := pushout.condition
    change (K.map φ.hom).map b.hom = I.map b.hom
    erw [← idealMap_comp, ← hw, idealMap_comp, hK]
    exact uniq (map a (hJ i)) (by rw [← X.map_comp, hw, X.map_comp]; exact map b h)
  choose J hJ using @aux
  refine ⟨⟨J, ?_⟩, ?_⟩
  · intro A B φ x
    obtain ⟨d,hd⟩ := (loc (X.map φ x)).exists_cover
    refine d.eq_ideal fun i => ?_
    obtain ⟨I,h⟩ := hd i
    rw [hJ _ _ _ h, ← idealMap_comp]
    exact (hJ _ _ _ (by rw [X.map_comp]; exact h)).symm
  · intro A x I h
    have eq := hJ x (𝟙 A) I (by rwa [X.map_id])
    change (J x).map (AlgHom.id k A) = I at eq
    simpa using eq

namespace FpqcJoint

variable {ι : Type*} {Y : ι → Space k} {f : ∀ i, Y i ⟶ X}
variable (h : FpqcJoint f) {I J : QIdeal X}

include h

lemma ideal_le (g : ∀ i, I.pull (f i) ≤ J.pull (f i)) : I ≤ J := by
  intro A x
  obtain ⟨d,hd⟩ := (h x).exists_cover
  apply d.le_ideal
  intro a
  obtain ⟨i,y,e⟩ := hd a
  rw [← I.naturality, ← J.naturality, ← e]
  exact g i y

lemma ideal_ext (g : ∀ i, I.pull (f i) = J.pull (f i)) : I = J :=
  (h.ideal_le (fun i => (g i).le)).antisymm (h.ideal_le (fun i => (g i).ge))

lemma ideal_fg (g : ∀ i, (I.pull (f i)).FG) : I.FG := by
  intro A x
  obtain ⟨d,hd⟩ := (h x).exists_cover
  apply d.fg_ideal
  intro a
  obtain ⟨i,y,e⟩ := hd a
  rw [← I.naturality, ← e]
  exact g i y

lemma exists_ideal (K : ∀ i, QIdeal (Y i))
    (g : ∀ i j {A} (y : Y i A) (z : Y j A), (f i).app y = (f j).app z →
      (K i).val y = (K j).val z) :
    ∃ I : QIdeal X, ∀ i, I.pull (f i) = K i := by
  let P := fun {A} (x : X A) (J : Ideal A) => ∃ i y, (f i).app y = x ∧ (K i).val y = J
  have aux : ∃ I : QIdeal X, ∀ {A} (x : X A) J, P x J → I.val x = J := by
    apply QIdeal.exists_ideal
    · rintro _ _ φ _ _ ⟨i,y,rfl,rfl⟩
      exact ⟨i,_,(f i).naturality ..,(K i).naturality ..⟩
    · rintro _ _ _ _ ⟨i,y,rfl,rfl⟩ ⟨j,z,e,rfl⟩
      exact g i j y z e.symm
    · intro A x
      refine (h x).mono ?_
      rintro _ φ ⟨i,y,e⟩
      exact ⟨_,i,y,e,rfl⟩
  obtain ⟨I,hI⟩ := aux
  exact ⟨I, fun i => QIdeal.ext fun y => hI ((f i).app y) _ ⟨i,y,rfl,rfl⟩⟩

lemma exists_ideal_pb (K : ∀ i, QIdeal (Y i))
    (g : ∀ i j, (K i).pull (Space.pb.fst (f i) (f j)) =
      (K j).pull (Space.pb.snd (f i) (f j))) :
    ∃ I : QIdeal X, ∀ i, I.pull (f i) = K i :=
  h.exists_ideal K fun i j A y z e =>
    let x : (Space.pb (f i) (f j)).obj A := ⟨(y,z),e⟩
    congrArg (fun M : QIdeal (Space.pb (f i) (f j)) => M.val x) (g i j)

end FpqcJoint
end OAI.NumberTheory.Langlands.AG
