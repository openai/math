module

public import OAI.NumberTheory.Langlands.DG.Curry.Witness

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Curry

open Shape Shape.Box Diag

variable {K L : Shape} {D : DGCat} {f g h : K.Obj → Diag L D}


abbrev slices (X : Diag (K.tensor L) D) (i : K.Obj) : Diag L D := ((L.inr i).pull D).obj X

abbrev out (X : Diag (K.tensor L) D) : OutD (slices X) := asData X

theorem cur_match (X : Diag (K.tensor L) D) : ∃ x, Matches x (out X) := by
  apply exists_in
  intro i j l b
  have e := (L.inr i).pull_on X b
  rw [Shape.inr_map] at e
  exact e.symm


theorem fromOut (v : (x : Diag K (L ⤇ D)) → OutD x.ob)
    (h : OutSpec (fun x => x) (fun x => (v x).out)) :
    ∃ r : Unc K L D, r.Laws := by
  obtain ⟨p,q,w,e⟩ := h
  refine ⟨⟨v, ⟨w.map _ _,w.id,w.comp _ _ _⟩⟩, ?_, ?_, ?_⟩
  · intro x _ _ _ _ a h b; exact eq_of_heq (p x a h b)
  · intro x i _ _ b; exact eq_of_heq (q x i b)
  · intro x y p _ _ _ _ a b; exact eq_of_heq (e x y p a b)

theorem fromIn (u : (x : Diag (K.tensor L) D) → InD (slices x))
    (h : InSpec (fun x => (u x).out) (fun x => x)) :
    ∃ r : Cur K L D, r.Laws := by
  obtain ⟨p,w,e⟩ := h
  refine ⟨⟨u, ⟨w.map _ _,w.id,w.comp _ _ _⟩⟩, ?_, ?_⟩
  · intro x _ _ _ _ a h b; exact eq_of_heq (p x a h b)
  · intro x y p _ _ _ _ a b; exact eq_of_heq (e x y p a b)


theorem spec' (K L : Shape) (D : DGCat) : Spec K L D := by
  constructor
  · choose u hu using cur_match (K := K) (L := L) (D := D)
    exact fromIn u (inSpec slices u out hu)
  · have h (x : Diag K (L ⤇ D)) := exists_out (asData x)
    choose v hv using h
    exact fromOut v (outSpec _ asData v hv)

end Curry
end OAI.NumberTheory.Langlands.DG
