module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Iso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Combine

/-!
# Extending a pure class

Intended for extending a hyperplane class on projective line to higher projective
spaces. The input endomorphism can be obtained from the coordinate-squaring
map in the example.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M

open Function

variable {X Y : Obj} {a b : ℤ}

private lemma plus_detect {x y : (X.plus Y).BQ}
    (l : (X.inl Y).BQ x = (X.inl Y).BQ y)
    (r : (X.inr Y).BQ x = (X.inr Y).BQ y) :
    x = y := by
  suffices (X.plus Y).id.BQ x = (X.plus Y).id.BQ y by
    simpa [Dia.Hom.BQ_id] using this
  rw [← X.plus_total Y, Dia.Hom.BQ_add, Dia.Hom.BQ_post, Dia.Hom.BQ_post]
  simp [l,r]

private lemma plus_zero (hx : X.BQ.Vanishes a) (hy : Y.BQ.Vanishes a) :
    (X.plus Y).BQ.Vanishes a := by
  intro x h
  apply plus_detect
  · rw [map_zero]; exact hx ((X.inl Y).BQ.deg₀ h)
  · rw [map_zero]; exact hy ((X.inr Y).BQ.deg₀ h)

/-- Extend a class through an arrow invertible on Betti in the relevant degree.

Extra hypotheses: immediately preceding degree vanishes, and availability
of a diagram endomorphism which acts on the relevant degree as zero, but on all
other degrees invertibly.
-/
theorem extend_class (v : X ⟶ᵈ Y) (p : Y ⟶ᵈ Y)
    (hv : Bijective (v.BQ.slice a))
    (hx : X.BQ.Vanishes (a-1)) (hy : Y.BQ.Vanishes (a-1))
    (hp : ∀ y, Y.BQ.Deg a y → p.BQ y = 0)
    (good : ∀ i, i ≠ a → Bijective (p.BQ.slice i))
    (x : M X point) (px : x.Pure a b) :
    ∃ y : M Y point, y.Pure a b ∧ v.m ≫ᵐ y = x := by
  let s := Dia.plusDesc v p
  have sl : X.inl Y ≫ᵈ s = v := Dia.inl_desc ..
  have sr : X.inr Y ≫ᵈ s = p := Dia.inr_desc ..
  have hs : Split s := by
    intro i _
    by_cases h : i=a
    · subst i
      exact ⟨X,X.inl Y,by rw [sl]; exact hv⟩
    exact ⟨Y,X.inr Y,by rw [sr]; exact good i h⟩
  let c := (X.plusFst Y).m ≫ᵐ x
  have pc : c.Pure a b :=
    ((X.plusFst Y).pure_m.comp px).rez (zero_add _)
  have cl : (X.inl Y).m ≫ᵐ c = x := by
    rw [← assoc, ← Dia.Hom.m_post, Dia.inl_fst, Dia.Hom.m_id, id_comp]

  have cr : (X.inr Y).m ≫ᵐ c = 0 := by
    rw [← assoc, ← Dia.Hom.m_post, Dia.inr_fst, Dia.Hom.m_zero, zero_comp]
  have span (z) : ∃ y, s.BQ y = c.pull z := by
    have : X.BQ.Deg a (x.pull z) :=
      (px.pull_deg (QP.single_trivialBQ z)).cast (zero_add _)
    obtain ⟨y,ey⟩ := hv.2 ⟨_,this⟩
    refine ⟨y.val,plus_detect ?_ ?_⟩
    · rw [← pull_m _ (c.pull z), ← pull_comp, cl,
          ← DG.Hom.composeRight_apply, ← Dia.Hom.BQ_post, sl]
      exact congrArg Subtype.val ey
    · rw [← pull_m _ (c.pull z), ← pull_comp, cr, pull_zero,
          ← DG.Hom.composeRight_apply, ← Dia.Hom.BQ_post, sr]
      exact hp y.val y.property
  have surj : ∀ i, ¬ point.BQ.Vanishes i → ∀ x, (X.plus Y).BQ.Deg (i+a-1) x →
      ∃ y, s.BQ y = x := by
    intro i hi z hz
    have : i = 0 := by
      by_contra h
      exact hi (QP.single_trivialBQ.vanishes h)
    subst i
    exact ⟨0,by rw [map_zero]; exact (plus_zero hx hy (by simpa using hz)).symm⟩
  obtain ⟨y,py,eq⟩ := hs.descend pc span surj
  exact ⟨y,py,by rw [← sl, Dia.Hom.m_post, assoc,eq,cl]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M
