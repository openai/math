module

import OAI.NumberTheory.Langlands.Cube.Excision
public import OAI.NumberTheory.Langlands.Cube.Total
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.DG.Eval
import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.TriCat.StableOrth
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube


open _root_.CategoryTheory DG cpx


/-!
A cube raises complexes. If a cube of additive functors has totals null
on each cell, its initial vertex is approximated modulo null objects
by objects built from all other vertices.
-/

variable {n : ℕ} {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    {D : Type*} [Category.{0} D] [Preadditive D] [Linear ℚ D]
    [MoritaLaw]

theorem raise (X : (cpx C).Obj) (K : Vtx n ⥤ (C ⥤ D)) [∀ v, (K.obj v).Additive]
    {N P : (cpx D).Obj → Prop} (s : (cpx D).triCat.Stable N) (t : (cpx D).triCat.Stable P)
    (total : ∀ i, N (tot (K ⋙ (evaluation C D).obj (X.cell i))))
    (other : ∀ v ≠ ⊥, P ((map (K.obj v)).obj X)) :

    ∃ Y Z : (cpx D).Obj, (cpx D).triCat.ext ((map (K.obj ⊥)).obj X) Y Z ∧ P Y ∧ N Z := by
  let : Category.{0} (cpx D).triCat.Obj := inferInstanceAs (Category (cpx D).Obj)
  let K' : Vtx n ⥤ AFun C D := FullDom.lift K (fun v => by infer_instance)
  obtain ⟨B,cells,f,c,eq⟩ := excision K'
  obtain ⟨v,ex,iso,p⟩ := exact_eval D X
  refine ⟨v.obj B, v.obj c.obj, (ex c.tri).ext.of_iso
    (iso (K'.obj ⊥)).some (.refl _) (.refl _), ?_, ?_⟩
  · apply tw.stable_of_terms (t.comap ex) B
    intro i
    change P (v.obj (single _ (B.cell i)))
    obtain ⟨r,h,e⟩ := cells i
    rw [e]
    exact t.via_iso (iso _).some.symm (other r h)
  · rw [eq]
    have u := s.comap ex
    apply ((tw.shift _ _).stable_iff u).mpr
    apply p s
    intro i
    rw [map_tot]
    exact total i

theorem of_others (X : (cpx C).Obj) (K : Vtx n ⥤ (C ⥤ D)) [∀ v, (K.obj v).Additive]
    {N : (cpx D).Obj → Prop} (s : (cpx D).triCat.Stable N)
    (total : ∀ i, N (tot (K ⋙ (evaluation C D).obj (X.cell i))))
    (other : ∀ v ≠ ⊥, N ((map (K.obj v)).obj X)) :
    N ((map (K.obj ⊥)).obj X) := by
  obtain ⟨_,_,t,y,z⟩ := raise X K s s total other
  exact s.left t y z

end OAI.NumberTheory.Langlands.Cube
