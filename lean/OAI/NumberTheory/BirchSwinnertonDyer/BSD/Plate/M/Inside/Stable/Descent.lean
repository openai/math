module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Realize

/-!
# Descent through covers

`Split` criterion gives a cover. Descend in the stable category
using the `Fits` tests: image test on realization,
degree-range test for edge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

variable {X Y Z W : Obj} {p q r u v : Pad}
variable {A : Obj}

/-! ## Split criterion -/

def piece (s : A ⟶ᵈ X) (i) : X.cordNQ i ⇒ᶜ A.cordNQ i :=
  ⟨_,s.cordBQPiece i i (add_zero _)⟩

def toPiece (X : Obj) (i) : H X ⇒ᶜ X.cordNQ i := ⟨_,X.projQ i⟩
def inPiece (X : Obj) (i) : X.cordNQ i ⇒ᶜ H X := ⟨_,X.inclQ i⟩

lemma toPiece_square (s : A ⟶ᵈ X) (i) :
    toPiece A i ⊚ see (put s) = piece s i ⊚ toPiece X i := by
  ext x
  rw [see_put]
  exact s.BQ.graded.part i x

lemma split_piece (s : A ⟶ᵈ X) (i) (h : Bijective (s.BQ.slice i)) :
    ∃ m, m ⊚ see (put s) = proj X i := by
  obtain ⟨r,e⟩ := CM.sect_bij (show Bijective (piece s i) from h)
  exact ⟨inPiece X i ⊚ r ⊚ toPiece A i, by
    rw [CM.assoc,CM.assoc,toPiece_square,← CM.assoc r,e]
    rfl⟩

lemma split_strong {s : A ⟶ᵈ X} (h : Split s) : Strong (put s) := by
  have localSect (i) : ∃ m, m ⊚ see (put s) = proj X i := by
    by_cases v : X.BQ.Vanishes i
    · exact ⟨0,by rw [CM.zero_comp,proj_zero v]⟩
    obtain ⟨_,t,k⟩ := h i v
    obtain ⟨m,e⟩ := split_piece _ _ k
    exact ⟨m ⊚ see (put t),by rw [CM.assoc,← see_comp,← put_post,e]⟩
  choose m hm using localSect
  obtain ⟨a,e⟩ := finite_proj X
  refine ⟨∑ i ∈ a, m i, ?_⟩
  rw [← e]
  ext x
  simp only [CM.sum_apply, ← hm,CM.comp_apply]

lemma eff_epi {s : A ⟶ X} (h : Strong s) {d} {x : X ⟶ˢ Y}
    (k : Pure d x) (z : eff s ≫ˢ x = 0) : x = 0 := by
  obtain ⟨p,q,f,-,rfl⟩ := repr k
  rw [eff_eq s p,stamp_seq] at z
  rw [(h.left (L p)).cancel ((stamp_eq_zero z).trans (by simp : 0 = _ ≫ 0)),map_zero]

/-! ## Effective fit criterion -/

lemma descend_eff {s : A ⟶ᵈ X} (h : Strong (put s)) (f : A ⟶ Y)
    (span : ∀ y, ∃ x, see (put s) x = see f y)
    (range : ∀ i, ¬ Y.BQ.Vanishes i → ∀ z, A.BQ.Deg (i-1) z → ∃ x, see (put s) x = z) :
    ∃ g, put s ≫ g = f := by
  rw [Strong,see_put] at h
  have b : CM.Back (see (put s)) (see (put (Raw.cut s))) := by
    rw [see_put,see_put]
    exact Raw.cut_back h
  suffices put (Raw.cut s) ≫ f = 0 from Eff.descent f h this
  apply gap
  · rw [see_comp]
    exact CM.ext fun y => (b.ex _).mpr (span y)
  intro i hi x hx
  obtain ⟨z,rfl⟩ := b.surj x
  change proj _ (i-1) _ = _ at hx
  rw [← hx,← CM.comp_apply,see_part,CM.comp_apply]
  exact (b.ex _).mpr (range i hi _ (DG.deg_part ..))

lemma descendS {s : A ⟶ᵈ X} (h : Split s) {d} {x : A ⟶ˢ Y}
    (k : Pure d x) (fit : Fits s d.1 Y (pull x)) :
    ∃ y, Pure d y ∧ carry s ≫ˢ y = x := by
  obtain ⟨p,q,f,rfl,rfl⟩ := repr k
  let u : A ⟦ᵖ p⟧ ⟶ᵈ X ⟦ᵖ p⟧ := s.tensorLeft (L p)
  have e : put u = L p ◁ put s := put_left ..
  have pad_surj z : (∃ x, s.BQ x = z) → ∃ x, see (put u) x = addPad p A z := by
    rintro ⟨x,rfl⟩
    exact ⟨addPad p X x, by rw [e,see_addPad,see_put]; rfl⟩
  have strong : Strong (put u) := by rw [e]; exact (split_strong h).left _
  obtain ⟨g,eg⟩ := descend_eff strong f (by
    intro y
    obtain ⟨y,rfl⟩ := (addPad_bij q Y).2 y
    rw [← pull_stamp]
    exact pad_surj _ (fit.1 y)) (by
    intro j hj z hz
    obtain ⟨z,rfl⟩ := (addPad_bij p A).2 z
    apply pad_surj
    apply fit.2 (j-q.d) (mt (pad_vanish rfl) hj)
    exact (deg_addPad (by rw [Prod.fst_sub]; unfold Pad.d; omega)).mp hz)
  exact ⟨stamp g,pure _,by rw [carry_eff,eff_eq _ p,← e,stamp_seq,eg]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
