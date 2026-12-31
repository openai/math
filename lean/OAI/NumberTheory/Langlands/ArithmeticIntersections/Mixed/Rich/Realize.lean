module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Rich.Intermediate
public import OAI.NumberTheory.Langlands.WireRealization
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Realize intermediate collection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Rich

open Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor]

private theorem backward {C : Ac} [Tensor C] {S T : WireSys C} (e : S.Emb T)
    (hs : e.Surjective) : ∃ f : T.Emb S, ∀ {X} (p : S.pred X), f (e p) = p := by
  have hi : e.Injective := fun _ => e.injective
  refine ⟨⟨e.inv hi hs, ?_, ?_⟩, fun p => e.inv_app hi hs p⟩
  · intro Y X t
    obtain ⟨p,rfl⟩ := hs t
    rw [← e.app_cyl, e.inv_app, e.inv_app]
  · intro X t
    obtain ⟨p,rfl⟩ := hs t
    rw [e.inv_app, e.rk_app]

theorem realize [HasWireRealizations.{0}] [HasWireExtensions.{0}] (S : Collection R) :
    Nonempty (Midpoint S) := by
  obtain ⟨K, _,_,_,_, F,e, hd,he⟩ := WireSys.exists_wire_realization S.sys
  obtain ⟨f,hf⟩ := backward e he
  obtain ⟨G,i,hg,hi⟩ := hd.exists_wire_extension (G := R.nGenT) (S.incl.comp f)
  have hw (X) : len K (F X) = len R.N X :=
    (hg.len_eq _).symm.trans ((len R.G).iso (i.app X))
  refine ⟨⟨⟨K, F, hw⟩, hd, G, hg, i, ?_⟩⟩
  intro V s
  constructor
  · intro h
    let p : S.sys.pred V := ⟨s,h⟩
    refine ⟨e p, (hi _).trans ?_⟩
    change S.incl (f (e p)) = s
    rw [hf]; rfl
  · rintro ⟨t,rfl⟩
    rw [hi]
    exact (f t).property

end Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
