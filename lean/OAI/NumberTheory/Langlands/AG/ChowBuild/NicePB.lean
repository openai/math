module

public import OAI.NumberTheory.Langlands.AG.BuildModel
public import OAI.NumberTheory.Langlands.AG.SheafBasic

/-!
# Models of pullbacks
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Langlands

open Space

variable {k : Type} [Field k] [ChowField k]

local notation "p" => ringChar k

variable {X Y Z S T U : Space k}

variable {W : Space k} {f : X ⟶ Z} {g : Y ⟶ Z} {a : W ⟶ X} {b : W ⟶ Y}

lemma modelArrow_pe
    {M : Model X} {N : Model Y} {O : Model Z}
    {f' : M.S ⟶ O.S} {g' : N.S ⟶ O.S} {a' : S ⟶ M.S} {b' : S ⟶ N.S}
    (hf : ModelArrow M O f f') (hg : ModelArrow N O g g')
    (s : IsPullback a b f g) (t : IsPullback a' b' f' g') :
    ∃ i : S.perfection p ⟶ W, PerfectEquiv p i ∧
      i ≫ a = a'.perfection p ≫ M.m ∧ i ≫ b = b'.perfection p ≫ N.m := by
  unfold ModelArrow at hf hg
  have r := t.perfection p
  obtain ⟨i,ha,hb⟩ := s.exists_lift (a'.perfection p ≫ M.m) (b'.perfection p ≫ N.m)
    (by simp only [Category.assoc, hf, hg]; exact r.w_assoc _)
  refine ⟨i,?_,ha,hb⟩
  intro A _
  constructor
  · intro x y he
    apply r.app_ext
    · apply (M.pe A).1
      rw [← comp_app, ← comp_app, ← ha, comp_app, comp_app, he]
    · apply (N.pe A).1
      rw [← comp_app, ← comp_app, ← hb, comp_app, comp_app, he]
  · intro w
    obtain ⟨x,hx⟩ := (M.pe A).2 (a.app w)
    obtain ⟨y,hy⟩ := (N.pe A).2 (b.app w)
    obtain ⟨u,rfl,rfl⟩ := r.exists_app x y ((O.pe A).1 (by
      rw [← comp_app, ← comp_app, ← hf, ← hg, comp_app, comp_app, hx, hy, s.w_app]))
    refine ⟨u,s.app_ext ?_ ?_⟩
    · rw [← comp_app,ha]; exact hx
    · rw [← comp_app,hb]; exact hy

lemma Nice.pullback [Refinement k] (hx : Nice X) (hy : Nice Y) (hz : Nice Z)
    (s : IsPullback a b f g) : Nice W := by
  have := hx.1
  have := hy.1
  have := hz.1
  obtain ⟨O⟩ := hz.2
  obtain ⟨M,f',hf⟩ := ModelArrow.exists_lift hx O f
  obtain ⟨N,g',hg⟩ := ModelArrow.exists_lift hy O g
  obtain ⟨S,a',b',t⟩ := obtain_pb f' g'
  obtain ⟨i,h,-⟩ := modelArrow_pe hf hg s t
  exact ⟨Zariski.of_isPullback s,⟨S,Refinement.pullback t,i,h⟩⟩

end ChowBuild
end OAI.NumberTheory.Langlands.AG
