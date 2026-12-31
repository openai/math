module

public import OAI.NumberTheory.Langlands.AG.VDivBasic
import OAI.NumberTheory.Langlands.AG.Away
import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame

/-! # Rational height formula -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.VLine

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}

variable (L : VLine t) {A B C : CommAlgCat.{0} k} {x : X A} {y : X B} {z : X C}

theorem lyric_frame_map (φ : A ⟶ B) (h : X.map φ x = y) (hx hy) :
    (L.frame x hx).map φ h = L.frame y hy :=
  QC.Line.Frame.ext _ _ (by rw [QC.Line.Frame.vec_map]; exact L.map φ h hx hy)

private theorem lyric_fraction (v : L.line.val.sheaf.obj x) :
    ∃ b c : A, ∀ {B} (φ : A ⟶ B) {y} (h : X.map φ x = y) (hy),
      IsUnit (φ c) ∧
      (L.frame y hy).coeff (L.line.val.sheaf.map φ h v) * φ c = φ b := by
  let T := t.val x
  let j := toAway T
  have hj : IsUnit (t.val (X.map j x)) := by rw [← t.map]; exact isUnit_toAway T
  let e := L.frame _ hj
  obtain ⟨⟨b,c⟩,hbc⟩ := IsLocalization.surj (Submonoid.powers T)
    (e.coeff (L.line.val.sheaf.map j rfl v))
  refine ⟨b,c,?_⟩
  intro B φ y h hy
  obtain ⟨ψ,rfl⟩ := exists_liftAway T φ (by unfold T; rw [t.map,h]; exact hy)
  have yo : X.map ψ (X.map j x) = y := by rwa [← X.map_comp]
  refine ⟨(isUnit_toLoc _ c).map ψ.hom, ?_⟩
  rw [← lyric_frame_map L ψ yo hj, ← QC.map_map _ j ψ rfl yo,
    QC.Line.Frame.coeff_map]
  simpa only [map_mul] using! congrArg ψ.hom hbc

/-- Near any prime, height is valuation of c/b. Cleared form, for arbitrary pairs
of algebras not necessarily real-valued. -/
theorem lyric_ratio (x : X A) (I : Ideal A) (hI : I ≠ ⊤) :
    ∃ d ∉ I, ∃ b c : A, ∀ {B C} (φ : A ⟶ B) (_ : IsUnit (φ d))
      {y} (_ : X.map φ x = y) (ι : B ⟶ C) {z} (hz : X.map ι y = z)
      (e : L.line.val.Frame y) (ht),
      IsUnit (ι (φ c)) ∧ IsUnit (ι (φ b)) ∧
      ∃ a, IsUnit a ∧
        (e.map ι hz).coeff (L.frame z ht).vec * ι (φ b) = ι a * ι (φ c) := by
  obtain ⟨v,p,hp⟩ := L.line.val.exists_pair_notMem x I hI
  obtain ⟨b,c,h⟩ := lyric_fraction L v
  refine ⟨_,hp,b,c,?_⟩
  intro B C φ u y hy ι z hz e ht
  obtain ⟨uc,eq⟩ := h (φ ≫ ι) (by rw [X.map_comp,hy,hz]) ht
  obtain ⟨f,hf⟩ := L.line.val.isFrame_map_of_pair v p φ hy u
  rw [← QC.map_map _ φ ι hy hz, ← hf, ← QC.Line.Frame.vec_map] at eq
  change _ * ι (φ c) = ι (φ b) at eq
  rw [← eq]
  refine ⟨uc, (QC.Line.Frame.ratio _ _).isUnit.mul uc,_,(e.ratio f).isUnit,?_⟩
  rw [← mul_assoc]
  rw [mul_comm ((e.map ι hz).coeff _), ← QC.Line.Frame.coeff_smul,
    QC.Line.Frame.coeff_smul_vec, QC.Line.Frame.vec_map, QC.Line.Frame.coeff_map]
  rfl

end OAI.NumberTheory.Langlands.AG.VLine
