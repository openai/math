module

public import OAI.NumberTheory.Langlands.Ctx.ShapeBasic

/-!
# Generation of position isomorphisms; splitting embeddings

Every position isomorphism is synthesized from associator, unitors and braiding.
We give a direct proof: given any embedding, synthesize a rearrangement exhibiting
its source as the left subtree.

See `Ctx.Iso.induction`, `Ctx.Emb.split`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ctx

variable {α : Type*} {W X Y Z : Ctx α}

namespace Iso

private inductive Gen : {X Y : Ctx α} → Iso X Y → Prop
  | refl (X : Ctx α) : Gen (.refl X)
  | trans {X Y Z : Ctx α} {e : Iso X Y} {f : Iso Y Z} : Gen e → Gen f → Gen (e.trans f)
  | symm {X Y : Ctx α} {e : Iso X Y} : Gen e → Gen e.symm
  | pair {W X Y Z : Ctx α} {e : Iso W Y} {f : Iso X Z} : Gen e → Gen f → Gen (e.pair f)
  | assoc (X Y Z : Ctx α) : Gen (.assoc X Y Z)
  | braid (X Y : Ctx α) : Gen (.braid X Y)
  | lunit (X : Ctx α) : Gen (.lunit X)
  | runit (X : Ctx α) : Gen (.runit X)

private theorem gen_empty (X : Ctx α) (h : X.pos → False) :
    ∃ e : Iso .one X, Gen e := by
  induction X using Ctx.induction with
  | one => exact ⟨_, .refl _⟩
  | leaf a => exact (h ()).elim
  | pair _ _ u v =>
    obtain ⟨_, d⟩ := u (fun i => h (.inl i))
    obtain ⟨_, d'⟩ := v (fun i => h (.inr i))
    exact ⟨_, .trans (.symm (.lunit _)) (.pair d d')⟩

private theorem gen_leaf (a : α) (X : Ctx α) (i : X.pos) (h : X.lab i = a) :
    ∃ Z, ∃ e : Iso ((leaf a).pair Z) X, Gen e ∧ e (.inl ()) = i := by
  induction X using Ctx.induction with
  | one => exact Empty.elim i
  | leaf b =>
    change b = a at h
    subst b
    exact ⟨_, _, .runit _, rfl⟩
  | pair X Y u v =>
    cases i with
    | inl i =>
      obtain ⟨W, e, d, he⟩ := u i h
      exact ⟨_, _, .trans (.symm (.assoc ..)) (.pair d (.refl Y)), congrArg Sum.inl he⟩
    | inr i =>
      obtain ⟨W, e, d, he⟩ := v i h
      -- Go via Y⊗X.
      refine ⟨_, _, .trans (.trans (.symm (.assoc ..)) (.pair d (.refl X))) (.braid ..), ?_⟩
      -- swap-left reduces through constructor source.
      exact congrArg Sum.inr he

private theorem gen_split (e : Emb X Y) :
    ∃ Z, ∃ f : Iso (X.pair Z) Y, Gen f ∧ ∀ i, f (.inl i) = e i := by
  induction X using Ctx.induction generalizing Y with
  | one => exact ⟨_, _, .lunit Y, fun i => Empty.elim i⟩
  | leaf a =>
    obtain ⟨_, _, d, h⟩ := gen_leaf a Y (e ()) (e.lab ())
    exact ⟨_, _, d, fun _ => h⟩
  | pair U V u v =>
    obtain ⟨W, f, df, hf⟩ := u ((Emb.inl U V).trans e)
    -- find the induced embedding V ↪ W.
    let j := (Emb.inr U V).trans (e.trans f.symm.emb)
    have hj (i : V.pos) : f (j i) = e (.inr i) := f.apply_symm_apply _
    have dj : (Emb.inl U W).Disjoint j := by
      intro i k h
      have hh : e (.inl i) = e (.inr k) :=
        (hf i).symm.trans <| (congrArg f h).trans (hj k)
      exact Sum.inl_ne_inr (e.injective hh)
    obtain ⟨Z, g, dg, hg⟩ := v (j.factor (Emb.inr U W) (Emb.sub_inr_of_disjoint dj))
    refine ⟨Z, _, .trans (.assoc ..) (.trans (.pair (.refl U) dg) df), ?_⟩
    rintro (i | i)
    · exact hf i
    · change f (Emb.inr U W (g (.inl i))) = _
      rw [hg, Emb.factor_apply, hj]

private theorem gen_all (e : Iso X Y) : Gen e := by
  obtain ⟨Z, f, df, hf⟩ := gen_split e.emb
  obtain ⟨g, dg⟩ := gen_empty Z (by
    intro i
    obtain ⟨j, hj⟩ := e.equiv.surjective (f (.inr i))
    exact Sum.inl_ne_inr (f.equiv.injective ((hf j).trans hj)))
  have h : e = (runit X).symm.trans (((refl X).pair g).trans f) :=
    ext fun j => (hf j).symm
  rw [h]
  exact .trans (.symm (.runit X)) (.trans (.pair (.refl X) dg) df)

@[elab_as_elim]
theorem induction {motive : {X Y : Ctx α} → Iso X Y → Prop}
    (e : Iso X Y)
    (refl : ∀ X, motive (.refl X))
    (trans : ∀ {X Y Z} (e : Iso X Y) (f : Iso Y Z), motive e → motive f → motive (e.trans f))
    (symm : ∀ {X Y} (e : Iso X Y), motive e → motive e.symm)
    (pair : ∀ {W X Y Z} (e : Iso W Y) (f : Iso X Z), motive e → motive f → motive (e.pair f))
    (assoc : ∀ X Y Z, motive (.assoc X Y Z))
    (braid : ∀ X Y, motive (.braid X Y))
    (lunit : ∀ X, motive (.lunit X))
    (runit : ∀ X, motive (.runit X)) :
    motive e := by
  induction gen_all e with
  | refl X => exact refl X
  | trans _ _ x y => exact trans _ _ x y
  | symm _ x => exact symm _ x
  | pair _ _ x y => exact pair _ _ x y
  | assoc => exact assoc ..
  | braid => exact braid ..
  | lunit _ => exact lunit _
  | runit _ => exact runit _

end Iso

namespace Emb

/-- Exhibit an embedding as the left inclusion. -/
structure Split (e : Emb X Y) where
  rest : Ctx α
  iso : Iso (X.pair rest) Y
  spec : ∀ i, iso (.inl i) = e i

theorem nonempty_split (e : Emb X Y) : Nonempty (Split e) := by
  obtain ⟨Z, f, _, hf⟩ := Iso.gen_split e
  exact ⟨⟨Z, f, hf⟩⟩

/-- A choice of splitting. -/
def split (e : Emb X Y) : Split e :=
  Classical.choice (nonempty_split e)

end Emb

end OAI.NumberTheory.Langlands.Ctx
