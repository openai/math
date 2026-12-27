module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Absolute


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits Preadditive
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]

variable {K L : CochainComplex C ℤ} {f : K ⟶ L} {n : ℤ}

private lemma prev {A B B' C' A' : C} {v : B ⟶ B'} {d : B ⟶ C'} {e' : A' ⟶ B'}
    (h : WeakNull v d e') (u : A ⟶ A') [IsIso u] [IsIso v]
    {e : A ⟶ B} (w : u ≫ e' = e ≫ v) : WeakNull (𝟙 B) d e := by
  rw [← IsIso.hom_inv_id v]
  exact h.post _ (inv u) (by rw [IsIso.eq_inv_comp, ← Category.assoc, w]; simp)

private lemma succ {B B' C' C'' A' : C} {v : B ⟶ B'} {d : B ⟶ C'} {e' : A' ⟶ B'}
    (h : WeakNull v d e') (u : C' ⟶ C'') [IsIso u] [IsIso v]
    {d' : B' ⟶ C''} (w : v ≫ d' = d ≫ u) : WeakNull (𝟙 B') d' e' := by
  rw [← IsIso.inv_hom_id v]
  exact h.pre _ (inv u) (by rw [IsIso.inv_comp_eq, ← Category.assoc, w]; simp)

lemma WeakNullAt.prev_unit (h : WeakNullAt f n)
    (prev_iso : IsIso (f.f (n-1))) (here : IsIso (f.f n)) : AbsoluteExactAt K n :=
  ⟨K.d_comp_d .., prev h _ (f.comm ..)⟩

lemma WeakNullAt.next_unit (h : WeakNullAt f n)
    (here : IsIso (f.f n)) (next_iso : IsIso (f.f (n+1))) : AbsoluteExactAt L n :=
  ⟨L.d_comp_d .., succ h _ (f.comm ..)⟩

section
variable {X Y Z W : C} {d : X ⟶ Y} {e : Y ⟶ Z} {g : Z ⟶ W}

lemma AbsExact.pair_witness (h : AbsExact d e) (h' : AbsExact e g) :
    ∃ a b c, a ≫ d + e ≫ b = 𝟙 Y ∧ b ≫ e + g ≫ c = 𝟙 Z := by
  obtain ⟨z,a,b,u⟩ := h
  obtain ⟨z',b',c,v⟩ := h'
  have eb : e ≫ b ≫ e = e := by
    simpa [add_comp,z] using congrArg (· ≫ e) u.symm
  have eb' : e ≫ b' ≫ e = e := by
    simpa [comp_add, ←Category.assoc, z'] using congrArg (e ≫ ·) v.symm
  refine ⟨a,b+b'-b ≫ e ≫ b',c,?_,?_⟩
  · rw [comp_sub,comp_add,← Category.assoc b,← Category.assoc,eb,
      add_sub_cancel_right,← u]
  · rw [sub_comp,add_comp, Category.assoc, Category.assoc, eb', add_sub_cancel_left, ← v]

lemma AbsExact.reflect_pair (F : C ⥤ D) [F.Additive] [F.Full] [F.ReflectsIsomorphisms]
    (z : d ≫ e = 0) (z' : e ≫ g = 0)
    (h : AbsExact (F.map d) (F.map e)) (h' : AbsExact (F.map e) (F.map g)) :
    AbsExact d e ∧ AbsExact e g := by
  obtain ⟨a,b,c,l,r⟩ := h.pair_witness h'
  obtain ⟨a,rfl⟩ := F.map_surjective a
  obtain ⟨b,rfl⟩ := F.map_surjective b
  obtain ⟨c,rfl⟩ := F.map_surjective c
  let u := a ≫ d + e ≫ b
  let v := b ≫ e + g ≫ c
  have : IsIso (F.map u) := by simp [u,l]; infer_instance
  have : IsIso (F.map v) := by simp [v,r]; infer_instance
  have : IsIso u := isIso_of_reflects_iso _ F
  have : IsIso v := isIso_of_reflects_iso _ F
  have w : u ≫ e = e ≫ v := by
    unfold u v
    rw [add_comp,comp_add,← Category.assoc e g,z']; simp [z]
  exact ⟨⟨z,succ ⟨a,b,rfl⟩ _ w⟩,⟨z',prev ⟨b,c,rfl⟩ _ w⟩⟩

end

lemma AbsoluteExactAt.reflect_pair (F : C ⥤ D) [F.Additive] [F.Full] [F.ReflectsIsomorphisms]
    (h : AbsoluteExactAt ((F.mapHomologicalComplex _).obj K) n)
    (h' : AbsoluteExactAt ((F.mapHomologicalComplex _).obj K) (n+1)) :
    AbsoluteExactAt K n ∧ AbsoluteExactAt K (n+1) := by
  unfold AbsoluteExactAt at *
  rw [add_sub_cancel_right] at h' ⊢
  exact AbsExact.reflect_pair F (K.d_comp_d ..) (K.d_comp_d ..) h h'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
