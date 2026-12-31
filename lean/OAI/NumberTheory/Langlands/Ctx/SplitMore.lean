module

public import OAI.NumberTheory.Langlands.Ctx.ShapeSplit

/-! More on splitting embeddings; uniqueness of complements. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Ctx

open Emb

variable {α : Type*} {X Y Z : Ctx α}

@[elab_as_elim]
theorem Emb.induction {motive : {X Y : Ctx α} → Emb X Y → Prop} (e : Emb X Y)
    (inl : ∀ X Y, motive (.inl X Y))
    (iso : ∀ {X Y} (e : Iso X Y), motive e.emb)
    (trans : ∀ {X Y Z} (e : Emb X Y) (f : Emb Y Z), motive e → motive f →
      motive (e.trans f)) :
    motive e := by
  have h : (Emb.inl X e.split.rest).trans e.split.iso.emb = e := Emb.ext e.split.spec
  rw [← h]
  exact trans _ _ (inl ..) (iso _)

theorem Iso.pair_of_inl (e : Iso (X.pair Y) (X.pair Z))
    (h : ∀ i, e (.inl i) = .inl i) :
    ∃ f : Iso Y Z, e = (Iso.refl X).pair f := by
  let g := (inr X Y).trans e.emb
  have hd : (inl X Z).Disjoint g := fun i _ hij =>
    Sum.inl_ne_inr (e.equiv.injective ((h i).trans hij))
  let f := g.factor (inr X Z) (sub_inr_of_disjoint hd)
  have hf (j) : Sum.inr (f j) = e (.inr j) :=
    factor_apply g _ (sub_inr_of_disjoint hd) j
  have surj : Function.Surjective f := by
    intro k
    obtain ⟨i | j, hij⟩ := e.equiv.surjective (.inr k)
    · rw [h] at hij; cases hij
    · exact ⟨j, Sum.inr.inj ((hf j).trans hij)⟩
  refine ⟨f.iso surj, Iso.ext ?_⟩
  rintro (i | j)
  · exact h i
  · exact (hf j).symm

namespace Emb.Split

theorem compare {e : Emb X Y} (s t : e.Split) :
    ∃ f : Iso s.rest t.rest, s.iso = ((Iso.refl X).pair f).trans t.iso := by
  obtain ⟨f, hf⟩ := (s.iso.trans t.iso.symm).pair_of_inl (by
    intro i
    rw [Iso.trans_apply, s.spec, ← t.spec, Iso.symm_apply_apply])
  exact ⟨f, by rw [← hf, Iso.trans_assoc, Iso.symm_trans, Iso.trans_refl]⟩

abbrev trans {e : Emb X Y} {f : Emb Y Z} (s : e.Split) (t : f.Split) :
    (e.trans f).Split where
  rest := s.rest.pair t.rest
  iso := (Iso.assoc X s.rest t.rest).symm.trans
    ((s.iso.pair (.refl _)).trans t.iso)
  spec i := by
    change t.iso (.inl (s.iso (.inl i))) = _
    rw [s.spec, t.spec, trans_apply]

end Emb.Split
end OAI.NumberTheory.Langlands.Ctx
