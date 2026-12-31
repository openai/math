module

public import OAI.NumberTheory.Langlands.DG.Quot
public import OAI.NumberTheory.Langlands.DG.DGCat.Equiv
public import OAI.NumberTheory.Langlands.Roofs

@[expose] public section

noncomputable section

/-!
An enhanced functor exhibiting the ordinary localization already
exhibits the enhanced one.
-/

namespace OAI.NumberTheory.Langlands.Fractions

open DG CategoryTheory Limits

theorem thick {A B : TriCat} {neg : A → Prop} {q : A ⥤ B}
    (h : Fractions neg q) (ex : TriCat.Exact q) : A.Thick neg := by
  have e : neg = fun X => IsZero (q.obj X) :=
    funext fun X => propext (h.isZero_iff (X := X)).symm
  rw [e]
  exact B.thick_zero.comap ex

variable [RoofLaw] {A B : DGCat.{0}} [Stable A] [Stable B]
  {neg : A.Obj → Prop} {q : Enh A B}

/-- Comparison equivalence. -/
theorem quotient_equiv (h : Fractions neg q.h) :
    ∃ F : Enh (A.quot neg) B, F.comp (A.quotient neg) = q ∧ F.h.IsEquivalence := by
  obtain ⟨F,rfl⟩ := A.quotient_desc neg q (fun X => (h.isZero_iff (X := X)).mpr)
  have v := A.quotient_verdier neg (h.thick (F.comp (A.quotient neg)).exact)
  rw [F.comp_h] at h
  exact ⟨F,rfl,v.toFractions.equivalence (A := A.triCat)
    (B := (A.quot neg).triCat) (C := B.triCat) F.h F.exact h⟩

theorem pre_qff (h : Fractions neg q.h) (T : DGCat) [Stable T] :
    (q.pre T).QFF := by
  obtain ⟨F,rfl,_⟩ := h.quotient_equiv
  rw [F.comp_pre]
  exact (A.quotient_qff neg T).comp F.pre_of_isEquivalence.1


theorem desc_iso (h : Fractions neg q.h) {T : DGCat} [Stable T] (G : Enh A T)
    (k : ∀ X, neg X → IsZero (G.ob X)) :
    ∃ H : Enh B T, Nonempty (H.comp q ≅ G) := by
  obtain ⟨F,rfl,_⟩ := h.quotient_equiv
  obtain ⟨G,rfl⟩ := A.quotient_desc neg G k
  obtain ⟨H,⟨i⟩⟩ := F.pre_of_isEquivalence.2.mem_essImage G
  refine ⟨H,?_⟩
  rw [← H.comp_assoc]
  exact ⟨((A.quotient neg).pre T).h.mapIso i⟩

theorem desc_eq (h : Fractions neg q.h) (m : q.barMap.Mono)
    {T : DGCat} [Stable T] (G : Enh A T)
    (k : ∀ X, neg X → IsZero (G.ob X)) :
    ∃ H : Enh B T, H.comp q = G := by
  obtain ⟨H,⟨i⟩⟩ := h.desc_iso G k
  obtain ⟨H',_,_,e,_⟩ := (q.barMap.pull_fib m T).lift_h (X := H) i.hom (by infer_instance)
  exact ⟨H',e⟩

theorem isVerdier (h : Fractions neg q.h) : IsVerdier neg q where
  toFractions := h
  full T := (h.pre_qff T).full
  faithful T := (h.pre_qff T).faithful
  desc := by intro T _ G; exact h.desc_iso G

end OAI.NumberTheory.Langlands.Fractions
