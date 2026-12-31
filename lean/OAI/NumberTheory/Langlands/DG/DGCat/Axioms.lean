module

public import OAI.NumberTheory.Langlands.DG.DGCat.Oct

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory Limits

variable {C : DGCat}

open scoped ZeroObject

/-!
Strict cones give all triangulated axioms, with the connecting map
convention `FullTri` and suspension equivalence `S`:

* T1: `FullTri.of_iso'`, `FullTri.id_triangle`, `exists_fullTri`.
* T2: `rotate_iff`.
* T3: `FullTri.complete'`.
* T4: `FullTri.octahedral`.
* `S` auto-equivalence: `shiftF_equivalence` at n=1.
-/

attribute [local instance] shiftF_equivalence

variable [Stable C] {X Y T X' Y' T' : C.Obj}
  {f : X ⟶ Y} {g : Y ⟶ T} {h : T ⟶ C.S.obj X}
  {f' : X' ⟶ Y'} {g' : Y' ⟶ T'} {h' : T' ⟶ C.S.obj X'}

theorem exists_fullTri (f : X ⟶ Y) : ∃ T, ∃ g : Y ⟶ T, ∃ h, C.FullTri f g h := by
  obtain ⟨_,_,t⟩ := Tri.cone_exists f
  exact ⟨_,_,t.full⟩

theorem FullTri.id_triangle (X : C.Obj) :
    C.FullTri (𝟙 X) (0 : X ⟶ 0) 0 := by
  obtain ⟨_,g,_,t⟩ := exists_fullTri (0 : 0 ⟶ X)
  have := t.tri.iso₂ (isZero_zero _)
  let z := C.S.map_isZero (isZero_zero _)
  apply t.rotate'.of_iso' (.refl _) (asIso g).symm (z.iso (isZero_zero _))
  · simp
  · exact Subsingleton.elim ..
  · exact z.eq_of_src ..

theorem rotate_iff : C.FullTri f g h ↔ C.FullTri g h (- C.S.map f) := by
  refine ⟨FullTri.rotate',fun t => ?_⟩
  obtain ⟨_,f',t'⟩ := Tri.fiber_exists g
  obtain ⟨_,t'⟩ := t'.full
  obtain ⟨e,l,r⟩ := t'.rotate'.compare t
  apply t'.of_iso' (C.S.preimageIso e) (.refl _) (.refl _)
  · exact C.S.map_injective (by simpa using r.symm)
  · simp
  · simpa using l

end DGCat
end OAI.NumberTheory.Langlands.DG
