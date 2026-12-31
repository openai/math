module

public import OAI.NumberTheory.Langlands.DG.EdgeRead
public import OAI.NumberTheory.Langlands.DG.IsComma.CommaAPI

/-!
# Proving comma axioms using an ambient arrow category
-/

public section

namespace OAI.NumberTheory.Langlands.DG.IsComma

open CategoryTheory

-- Through multiple strict compositions.
set_option backward.isDefEq.lazyProjDelta false

variable {C : DGCat} {D : DGCat} {E : DGCat} {T : DGCat}
    {F : Strict C E} {G : Strict D E} {p : Strict T C} {q : Strict T D}
    {a : ∀ X, F.obj (p.obj X) ⟶ G.obj (q.obj X)}

private lemma square {u : Diag arrow E} {x x' y y'} {f : x ⟶ y} {g : x' ⟶ y'}
    (r : ReadsEdge u f) (s : ReadsEdge u g) :
    ∃ (i : x ≅ x') (j : y ≅ y'), f ≫ j.hom = i.hom ≫ g := by
  cases r.src; cases r.tgt; cases s.src; cases s.tgt
  cases r.eq s
  exact ⟨.refl _, .refl _, by simp⟩

theorem of_embedded (R : Strict T (arrow ⤇ E))
    [R.h.Full] [R.h.Faithful] [F.h.Full] [F.h.Faithful] [G.h.Full] [G.h.Faithful]
    (h : EdgeRead R (F.comp p) (G.comp q) a)
    (reach : ∀ x y (f : F.obj x ⟶ G.obj y), ∃ X, R.obj X = arrow.mk f) :
    IsComma F G p q a where
  natural f := by rw [← Strict.comp_h_map, ← Strict.comp_h_map]; exact h.natural f
  full _ _ w := by
    obtain ⟨f,l,r⟩ := h.full _ _ w
    rw [Strict.comp_h_map] at l r
    exact ⟨f, F.h.map_injective l, G.h.map_injective r⟩
  iso f l r := h.iso f (by rw [Strict.comp_h_map]; infer_instance)
    (by rw [Strict.comp_h_map]; infer_instance)
  essSurj f := by
    obtain ⟨X,r⟩ := reach _ _ f
    obtain ⟨i,j,w⟩ := square (h.reads X) (r.symm ▸ reads_edge_mk f)
    refine ⟨X,F.h.preimageIso i,G.h.preimageIso j, ?_⟩
    simpa using! w

variable {A : DGCat} (H : Strict E A)

theorem change_target (h : IsComma F G p q a)
    (bij : ∀ x y, Function.Bijective (fun f : F.obj x ⟶ G.obj y => H.h.map f))
    {L : Strict C A} {R : Strict D A} (l : H.comp F = L) (r : H.comp G = R) :
    ∃ b, IsComma L R p q b ∧ ∀ X, H.h.map (a X) ≍ b X := by
  cases l; cases r
  refine ⟨fun X => H.h.map (a X), ⟨?_, ?_, ?_, h.iso⟩, fun _ => .refl _⟩
  · intro X Y f
    rw [Strict.comp_h_map,Strict.comp_h_map,← H.h.map_comp,h.natural,H.h.map_comp]
  · intro x y f
    obtain ⟨e,rfl⟩ := (bij x y).surjective f
    obtain ⟨X,i,j,w⟩ := h.essSurj e
    exact ⟨X,i,j, by rw [Strict.comp_h_map,Strict.comp_h_map,← H.h.map_comp,w,H.h.map_comp]⟩
  · intro X Y s t w
    rw [Strict.comp_h_map, Strict.comp_h_map, ← H.h.map_comp, ← H.h.map_comp] at w
    exact h.full s t ((bij _ _).injective w)


theorem change_read (h : IsComma F G p q a) (S : Strict T (arrow ⤇ E))
    (s : ∀ X, ReadsEdge (S.obj X) (a X))
    (bij : ∀ x y, Function.Bijective (fun f : F.obj x ⟶ G.obj y => H.h.map f))
    {L : Strict C A} {R : Strict D A} (l : H.comp F = L) (r : H.comp G = R) :
    ∃ b, IsComma L R p q b ∧ ∀ X, ReadsEdge (((H.post arrow).comp S).obj X) (b X) := by
  cases l; cases r
  obtain ⟨b,o,e⟩ := h.change_target H bij rfl rfl
  exact ⟨b,o,fun X => (eq_of_heq (e X)) ▸ (s X).map H⟩

end OAI.NumberTheory.Langlands.DG.IsComma
