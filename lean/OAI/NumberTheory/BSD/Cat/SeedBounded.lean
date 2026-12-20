module

public import OAI.NumberTheory.BSD.Cat.Seed
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Generation by spans, and boundedness
-/

public section

namespace OAI.NumberTheory.ShaFiniteness

open Stage Stage.Obj

namespace Stage.Obj

variable {G : Stage} {X Y Z : G.Obj}

/-- Subquotients are intervals. -/
theorem interval_of_span (i : Z ⟶ₒ X) (p : Z ⟶ₒ Y)
    (hi : Function.Injective i) (hp : Function.Surjective p) :
    ∃ D N : X.Cut, D ≤ N ∧ Nonempty (D.interval N ≅ₒ Y) := by
  let D := i.map p.ker
  let N := i.range
  refine ⟨D,N,i.map_mono le_top, ?_⟩
  let g := D.cls N ∘ₒ i.toRange
  have hg : Function.Surjective g := (D.cls_surjective N).comp i.toRange_surjective
  have e : g.ker = p.ker := by
    ext x
    rw [Hom.mem_ker, Hom.comp_apply, Cut.cls_eq_zero]
    change x ∈ i.comap (i.map p.ker) ↔ _
    rw [Hom.comap_map_of_injective hi]
  exact ⟨(g.quotIso hg e).symm.trans (p.quotIso hp rfl)⟩

end Stage.Obj

namespace AddSeed.Model

variable {S : AddSeed} {G : Stage} (M : S.Model G)

theorem generates_of_span (h : ∀ X : G.Obj,
    ∃ (a : S.Obj) (Z : G.Obj) (i : Z ⟶ₒ M.obj a) (p : Z ⟶ₒ X),
      Function.Injective i ∧ Function.Surjective p) : M.Generates := by
  intro X
  obtain ⟨a,Z,i,p,hi,hp⟩ := h X
  exact ⟨a, interval_of_span i p hi hp⟩

variable {M}

theorem Generates.span (h : M.Generates) (X : G.Obj) :
    ∃ (a : S.Obj) (Z : G.Obj) (i : Z ⟶ₒ M.obj a) (p : Z ⟶ₒ X),
      Function.Injective i ∧ Function.Surjective p := by
  obtain ⟨a,D,N,_,⟨e⟩⟩ := h X
  exact ⟨a,N.sub,N.incl,e.hom ∘ₒ D.cls N, N.incl_injective,
    e.surjective.comp (D.cls_surjective N)⟩

theorem Covers.generates (h : M.Covers) : M.Generates := by
  apply M.generates_of_span
  intro X
  obtain ⟨a,p,hp⟩ := h X
  exact ⟨a,M.obj a,(M.obj a).id,p,Function.injective_id,hp⟩

theorem Generates.bounded (h : M.Generates) (hs : S.EssSmall) : G.Bounded := by
  obtain ⟨ι,B,hb⟩ := hs
  let J := Σ j, (M.obj (B j)).Cut × (M.obj (B j)).Cut
  refine ⟨J, fun t => t.2.1.interval t.2.2, fun X => ?_⟩
  obtain ⟨a,Z,i,p,hi,hp⟩ := h.span X
  obtain ⟨j,⟨e⟩⟩ := hb a
  obtain ⟨D,N,_,⟨f⟩⟩ := interval_of_span ((M.mapIso e).hom ∘ₒ i) p
    ((M.mapIso e).injective.comp hi) hp
  exact ⟨⟨j,D,N⟩,⟨f.symm⟩⟩

end AddSeed.Model
end OAI.NumberTheory.ShaFiniteness
