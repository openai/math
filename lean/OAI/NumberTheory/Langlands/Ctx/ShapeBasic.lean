module

public import OAI.NumberTheory.Langlands.Shape

/-! Basic operations on contexts, position embeddings and bijections. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ctx

variable {α β : Type*} {V W X Y Z : Ctx α}

@[elab_as_elim]
theorem induction {motive : Ctx α → Prop} (X : Ctx α) (one : motive .one)
    (leaf : ∀ a, motive (.leaf a))
    (pair : ∀ X Y : Ctx α, motive X → motive Y → motive (.pair X Y)) :
    motive X := by
  obtain ⟨s, f⟩ := X
  induction s with
  | one =>
    have h : (⟨.one, f⟩ : Ctx α) = Ctx.one :=
      congrArg (Ctx.mk .one) (funext fun i => Empty.elim i)
    rw [h]
    exact one
  | leaf => exact leaf (f ())
  | pair s t ls rs =>
    let X : Ctx α := ⟨s, fun i => f (.inl i)⟩
    let Y : Ctx α := ⟨t, fun i => f (.inr i)⟩
    have h : (⟨.pair s t, f⟩ : Ctx α) = X.pair Y :=
      congrArg (Ctx.mk (.pair s t)) (funext (by rintro (_ | _) <;> rfl))
    rw [h]
    exact pair X Y (ls _) (rs _)

-- Keep explicit context arguments in the reduction lemmas; unlike `simp` unfolding
-- `Ctx.pos` etc. they also aid rewrite.

namespace Emb

@[simp] theorem refl_apply (X : Ctx α) (i : X.pos) : refl X i = i := rfl
@[simp] theorem trans_apply (e : Emb X Y) (f : Emb Y Z) (i : X.pos) :
    (e.trans f) i = f (e i) := rfl

@[simp] theorem trans_refl (e : Emb X Y) : e.trans (.refl _) = e := rfl
@[simp] theorem refl_trans (e : Emb X Y) : (refl X).trans e = e := rfl
@[simp] theorem trans_assoc (e : Emb X Y) (f : Emb Y Z) (g : Emb Z W) :
    (e.trans f).trans g = e.trans (f.trans g) := rfl

@[simp] theorem inl_apply (X Y : Ctx α) (i : X.pos) : inl X Y i = Sum.inl i := rfl
@[simp] theorem inr_apply (X Y : Ctx α) (i : Y.pos) : inr X Y i = Sum.inr i := rfl

@[simp] theorem pair_inl (e : Emb X W) (f : Emb Y Z) (i : X.pos) :
    e.pair f (.inl i) = Sum.inl (e i) := rfl
@[simp] theorem pair_inr (e : Emb X W) (f : Emb Y Z) (i : Y.pos) :
    e.pair f (.inr i) = Sum.inr (f i) := rfl

/-- Initial embedding. -/
def one (Y : Ctx α) : Emb .one Y :=
  ⟨Empty.elim, fun i => Empty.elim i, fun i => Empty.elim i⟩

theorem eq_one (e : Emb Ctx.one Y) : e = one Y := ext fun i => Empty.elim i

/-- Embedding at a position. -/
def leaf (Y : Ctx α) (i : Y.pos) : Emb (.leaf (Y.lab i)) Y :=
  ⟨fun _ => i, fun _ _ _ => rfl, fun _ => rfl⟩

@[simp] theorem leaf_apply (Y : Ctx α) (i : Y.pos) : leaf Y i () = i := rfl

/-- Image containment. -/
def Sub (e : Emb X Z) (f : Emb Y Z) : Prop := ∀ i, ∃ j, f j = e i

theorem Sub.refl (e : Emb X Z) : e.Sub e := fun i => ⟨i, rfl⟩

theorem Sub.trans {e : Emb X Z} {f : Emb Y Z} {g : Emb W Z} (h : e.Sub f) (h' : f.Sub g) :
    e.Sub g := by
  intro i
  obtain ⟨j, hj⟩ := h i
  obtain ⟨k, hk⟩ := h' j
  exact ⟨k, hk.trans hj⟩

theorem sub_trans (e : Emb X Y) (f : Emb Y Z) : (e.trans f).Sub f :=
  fun i => ⟨e i, rfl⟩

/-- Restrict to an intermediate context. -/
def factor (e : Emb X Z) (f : Emb Y Z) (h : e.Sub f) : Emb X Y where
  toFun i := (h i).choose
  injective := by
    intro i j hij
    exact e.injective <| (h i).choose_spec.symm.trans ((congrArg f hij).trans (h j).choose_spec)
  lab i := (f.lab _).symm.trans ((congrArg Z.lab (h i).choose_spec).trans (e.lab i))

@[simp] theorem factor_apply (e : Emb X Z) (f : Emb Y Z) (h : e.Sub f) (i : X.pos) :
    f (e.factor f h i) = e i := (h i).choose_spec

@[simp] theorem factor_trans (e : Emb X Z) (f : Emb Y Z) (h : e.Sub f) :
    (e.factor f h).trans f = e := ext (factor_apply e f h)

/-- Images disjoint. -/
def Disjoint (e : Emb X Z) (f : Emb Y Z) : Prop := ∀ i j, e i ≠ f j

theorem Disjoint.symm {e : Emb X Z} {f : Emb Y Z} (h : e.Disjoint f) :
    f.Disjoint e := fun i j => Ne.symm (h j i)

theorem Disjoint.trans_right {e : Emb X Z} {f : Emb Y Z} (h : e.Disjoint f) (g : Emb W Y) :
    e.Disjoint (g.trans f) := fun i j => h i (g j)

theorem Disjoint.trans_left {e : Emb X Z} {f : Emb Y Z} (h : e.Disjoint f) (g : Emb W X) :
    (g.trans e).Disjoint f := fun i j => h (g i) j

theorem Disjoint.trans {e : Emb X Z} {f : Emb Y Z} (h : e.Disjoint f) (g : Emb Z W) :
    (e.trans g).Disjoint (f.trans g) := fun i j hij => h i j (g.injective hij)

theorem disjoint_inl_inr (X Y : Ctx α) : (inl X Y).Disjoint (inr X Y) :=
  fun _ _ => Sum.inl_ne_inr

theorem sub_inr_of_disjoint {e : Emb X (Y.pair Z)} (h : (inl Y Z).Disjoint e) :
    e.Sub (inr Y Z) := by
  intro i
  cases hi : e i with
  | inl j => exact (h j i hi.symm).elim
  | inr j => exact ⟨j, rfl⟩

theorem sub_inl_of_disjoint {e : Emb X (Y.pair Z)} (h : (inr Y Z).Disjoint e) :
    e.Sub (inl Y Z) := by
  intro i
  cases hi : e i with
  | inr j => exact (h j i hi.symm).elim
  | inl j => exact ⟨j, rfl⟩

/-- Assemble disjoint embeddings. -/
def join (e : Emb X Z) (f : Emb Y Z) (h : e.Disjoint f) : Emb (X.pair Y) Z where
  toFun := Sum.elim e f
  injective := by
    rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (e.injective hij)
    · exact (h i j hij).elim
    · exact (h j i hij.symm).elim
    · exact congrArg Sum.inr (f.injective hij)
  lab := by
    rintro (i | i)
    · exact e.lab i
    · exact f.lab i

@[simp] theorem join_inl (e : Emb X Z) (f : Emb Y Z) (h : e.Disjoint f) (i : X.pos) :
    e.join f h (.inl i) = e i := rfl
@[simp] theorem join_inr (e : Emb X Z) (f : Emb Y Z) (h : e.Disjoint f) (i : Y.pos) :
    e.join f h (.inr i) = f i := rfl

def iso (e : Emb X Y) (h : Function.Surjective e) : Iso X Y :=
  ⟨Equiv.ofBijective _ ⟨e.injective, h⟩, e.lab⟩

end Emb

namespace Iso

@[simp] theorem refl_apply (X : Ctx α) (i : X.pos) : refl X i = i := rfl
@[simp] theorem trans_apply (e : Iso X Y) (f : Iso Y Z) (i : X.pos) :
    (e.trans f) i = f (e i) := rfl

@[simp] theorem trans_refl (e : Iso X Y) : e.trans (.refl _) = e := rfl
@[simp] theorem refl_trans (e : Iso X Y) : (refl X).trans e = e := rfl
@[simp] theorem trans_assoc (e : Iso X Y) (f : Iso Y Z) (g : Iso Z W) :
    (e.trans f).trans g = e.trans (f.trans g) := rfl

@[simp] theorem pair_inl (e : Iso X W) (f : Iso Y Z) (i : X.pos) :
    e.pair f (.inl i) = Sum.inl (e i) := rfl
@[simp] theorem pair_inr (e : Iso X W) (f : Iso Y Z) (i : Y.pos) :
    e.pair f (.inr i) = Sum.inr (f i) := rfl

@[simp] theorem apply_symm_apply (e : Iso X Y) (i : Y.pos) : e (e.symm i) = i :=
  e.equiv.apply_symm_apply i

@[simp] theorem symm_apply_apply (e : Iso X Y) (i : X.pos) : e.symm (e i) = i :=
  e.equiv.symm_apply_apply i

@[simp] theorem trans_symm (e : Iso X Y) : e.trans e.symm = refl X :=
  ext e.symm_apply_apply

@[simp] theorem symm_trans (e : Iso X Y) : e.symm.trans e = refl Y :=
  ext e.apply_symm_apply

@[simp] theorem symm_symm (e : Iso X Y) : e.symm.symm = e := rfl

theorem symm_trans_eq (e : Iso X Y) (f : Iso Y Z) :
    (e.trans f).symm = f.symm.trans e.symm := rfl

@[simp] theorem braid_symm (X Y : Ctx α) : (braid X Y).symm = braid Y X := rfl

@[simp] theorem emb_apply (e : Iso X Y) (i : X.pos) : e.emb i = e i := rfl

end Iso

end OAI.NumberTheory.Langlands.Ctx
