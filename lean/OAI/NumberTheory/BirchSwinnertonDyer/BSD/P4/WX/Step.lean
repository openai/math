module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellWindow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight

/-!
# Reindexing of windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2

open Log

namespace WX

variable {C : Context} (W V : WX C)

/-- Reindexing plus an enlargement of axes, support and budget. -/
@[ext] structure Step where
  r : V.α → W.α
  e : W.I ↪ V.I
  sub : ∀ j, (W.B (r j)).Sub e (V.B j)
  linLe : (W.b.comp r).LinLe V.b

namespace Step

@[instance_reducible] def refl : W.Step W :=
  ⟨id, .refl _, fun _ => .refl _, .rfl⟩

@[simp] theorem refl_r : (refl W).r = id := rfl

@[simp] theorem refl_e : (refl W).e = .refl _ := rfl

variable {W V} {U T : WX C} (s : W.Step V) (t : V.Step U)

@[instance_reducible] def trans : W.Step U :=
  ⟨s.r ∘ t.r, s.e.trans t.e, fun k => (s.sub (t.r k)).trans (t.sub k),
    s.linLe.then t.linLe⟩

@[simp] theorem trans_r : (s.trans t).r = s.r ∘ t.r := rfl

@[simp] theorem trans_e : (s.trans t).e = s.e.trans t.e := rfl

@[simp] theorem refl_trans : (refl W).trans s = s := rfl

@[simp] theorem trans_refl : s.trans (refl V) = s := rfl

theorem trans_assoc (u : U.Step T) : (s.trans t).trans u = s.trans (t.trans u) := rfl

variable (j : V.α)

theorem support : W.support (s.r j) ⊆ V.support j := (s.sub j).subset

@[simp] theorem eq (i : W.I) : V.k j (s.e i) = W.k (s.r j) i := (s.sub j).eq i


@[simp] theorem e_trans : s.e.trans (V.k j) = W.k (s.r j) :=
  Function.Embedding.ext fun i => s.eq j i

theorem subset : W.range (s.r j) ⊆ V.range j := by
  rintro _ ⟨i,rfl⟩
  exact ⟨_, s.eq j i⟩

theorem extendsAt [Subsingleton V.α] : V.Extends j W (s.r j) :=
  ⟨⟨inferInstance, s.subset j⟩, s.support j⟩

theorem unique (s' : W.Step V) (h : s.r j = s'.r j) : s.e = s'.e := by
  apply (s.sub j).unique
  rw [h]; exact s'.sub j

theorem ext_at [Subsingleton V.α] (s' : W.Step V) (h : s.r j = s'.r j) : s = s' :=
  Step.ext (funext fun k => Subsingleton.elim j k ▸ h) (s.unique j s' h)

end Step

/-- Reindex only the plot parameter. -/
@[instance_reducible] def pullStep {β : Type} (r : β → W.α) (b : Budget β)
    (h : (W.b.comp r).LinLe b) : W.Step (W.pull r b) :=
  ⟨r, .refl _, fun _ => .refl _, h⟩

/-- Specialize to a point. -/
@[instance_reducible] def spotStep (i : W.α) : W.Step (W.spot i) :=
  W.pullStep _ _ (Budget.linLe_finite _ _)

/-- Enlarge to full support. -/
@[instance_reducible] def fullStep : W.Step W.fullSupport :=
  ⟨id, .refl _, fun _ => ⟨Set.subset_univ _, fun _ => rfl⟩, .rfl⟩


variable {W V} {i : W.α} {j : V.α}

theorem embedding_of_extends (h : V.Extends j W i) :
    ∃ e : W.I ↪ V.I, (W.B i).Sub e (V.B j) := by
  choose f hf using Set.range_subset_iff.mp h.covers.subset
  have hinj : Function.Injective f := by
    intro a b e
    apply (W.k i).injective
    rw [← hf, ← hf, e]
  exact ⟨⟨f, hinj⟩, h.support, hf⟩

/-- The reindexing step to an extending singleton window. -/
def Extends.step (h : V.Extends j W i) : W.Step V where
  r _ := i
  e := (embedding_of_extends h).choose
  sub j' := by
    obtain rfl := h.covers.one.elim j j'
    exact (embedding_of_extends h).choose_spec
  linLe := by
    have := h.covers.one
    apply Budget.linLe_finite

@[simp] theorem Extends.step_r (h : V.Extends j W i) (j') : h.step.r j' = i := rfl

theorem Extends.step_eq (h : V.Extends j W i) (s : W.Step V) (e : s.r j = i) :
    h.step = s :=
  let _ := h.covers.one; Step.ext_at _ j _ e.symm

@[simp] theorem Extends.step_trans {U : WX C} {k : U.α}
    (h : U.Extends k V j) (h' : V.Extends j W i) :
    h'.step.trans h.step = (h.trans h').step :=
  ((h.trans h').step_eq _ rfl).symm

end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
