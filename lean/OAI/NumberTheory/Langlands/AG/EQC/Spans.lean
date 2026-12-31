module

public import OAI.NumberTheory.Langlands.AG.EQC.Tensor

/-! # Equivariant generators -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

namespace EQC

def Spans (M : EQC G) (n : ℕ) : Prop :=
  ∃ s : Fin n → (unit G ⟶ M),
    ∀ ⦃A⦄ (x : X A), Submodule.span A
      (Set.range (fun i => (s i).hom.app x (1 : A))) = ⊤

lemma Spans.pull {M : EQC G} {n} (h : M.Spans n) {f : Y ⟶ X} (a : H.Map G f) :
    ((EQC.pull a).obj M).Spans n := by
  obtain ⟨s,hs⟩ := h
  exact ⟨fun i => (EQC.pull a).map (s i),fun _ x => hs (f.app x)⟩

lemma Spans.iso {M N : EQC G} {n} (h : M.Spans n) (e : M ≅ N) : N.Spans n := by
  obtain ⟨s,hs⟩ := h
  refine ⟨fun i => s i ≫ e.hom, fun A x => ?_⟩
  let g : M.val ≅ N.val := (forget G).mapIso e
  change Submodule.span A (Set.range (g.hom.appL x ∘ _)) = _
  rw [Set.range_comp,← Submodule.map_span,hs,Submodule.map_top,
    LinearMap.range_eq_top]
  intro v
  exact ⟨g.inv.app x v, congrArg (fun f : N.val ⟶ N.val => f.app x v) g.inv_hom_id⟩

end EQC
end OAI.NumberTheory.Langlands.AG
