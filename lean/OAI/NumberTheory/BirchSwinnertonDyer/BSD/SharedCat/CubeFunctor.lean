module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Finset.Card

/-!
# Cube diagrams from commuting insertion squares

* `Adds j I J`: an edge of the Finset cube (no DecidableEq needed)
* `CubeInserts`: a diagram specified on edges, automatically extended to
  the whole poset.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.SharedCat

variable {ι : Type*} {i j : ι} {I J K L : Finset ι}

/-- Adding `j` is a directed edge from `I` to `J`; i.e.,
`j ∉ I` and `J` is `I` with `j` inserted. -/
structure Adds (j : ι) (I J : Finset ι) : Prop where
  notMem : j ∉ I
  mem_iff {x} : x ∈ J ↔ x = j ∨ x ∈ I

namespace Adds

lemma mem (h : Adds j I J) : j ∈ J := h.mem_iff.mpr (.inl rfl)

lemma subset (h : Adds j I J) : I ⊆ J := fun _ hx => h.mem_iff.mpr (.inr hx)

lemma ssubset (h : Adds j I J) : I ⊂ J :=
  ⟨h.subset, fun h' => h.notMem (h' h.mem)⟩

lemma pred_mem_iff (h : Adds j I J) {x} : x ∈ I ↔ x ≠ j ∧ x ∈ J :=
  ⟨fun hx => ⟨fun e => h.notMem (e ▸ hx), h.subset hx⟩,
    fun ⟨ne, hx⟩ => (h.mem_iff.mp hx).resolve_left ne⟩

lemma src_unique (h : Adds j I J) (h' : Adds j K J) : I = K := by
  ext
  rw [h.pred_mem_iff, h'.pred_mem_iff]

lemma tgt_unique (h : Adds j I J) (h' : Adds j I K) : J = K := by
  ext
  rw [h.mem_iff, h'.mem_iff]

lemma index_unique (h : Adds j I J) (h' : Adds i I J) : j = i :=
  (h'.mem_iff.mp h.mem).resolve_right h.notMem

lemma cons (h : j ∉ I) : Adds j I (I.cons j h) := ⟨h, Finset.mem_cons⟩

lemma card_eq (h : Adds j I J) : J.card = I.card + 1 := by
  rw [h.tgt_unique (cons h.notMem), Finset.card_cons]

section
variable [DecidableEq ι]

lemma of_notMem (h : j ∉ I) : Adds j I (insert j I) := ⟨h, Finset.mem_insert⟩

lemma of_mem (h : j ∈ J) : Adds j (J.erase j) J := by
  refine ⟨Finset.notMem_erase _ _, fun {x} => ?_⟩
  by_cases e : x = j
  · subst x
    simp [h]
  · simp [e]

lemma insert_eq (h : Adds j I J) : insert j I = J :=
  (of_notMem h.notMem).tgt_unique h

lemma erase_eq (h : Adds j I J) : J.erase j = I :=
  (of_mem h.mem).src_unique h

end

lemma swap_ne (h : Adds i I J) (h' : Adds j J L) : i ≠ j :=
  fun e => h'.notMem (e ▸ h.mem)


lemma swap (h : Adds i I J) (h' : Adds j J L) : ∃ K, Adds j I K ∧ Adds i K L := by
  classical
  refine ⟨_, of_notMem (fun hx => h'.notMem (h.subset hx)), ?_⟩
  rw [← h'.insert_eq, ← h.insert_eq, Finset.insert_comm]
  exact of_notMem (by simp [h.swap_ne h', h.notMem])

lemma meet (h : Adds i J L) (h' : Adds j K L) (ne : i ≠ j) :
    ∃ I, Adds i I K ∧ Adds j I J := by
  classical
  have hik := h'.pred_mem_iff.mpr ⟨ne, h.mem⟩
  obtain ⟨J', h₁, h₂⟩ := (of_mem hik).swap h'
  obtain rfl := h.src_unique h₂
  exact ⟨_, of_mem hik, h₁⟩

lemma join (h : Adds i I J) (h' : Adds j I K) (ne : i ≠ j) :
    ∃ L, Adds i K L ∧ Adds j J L := by
  classical
  have hik : i ∉ K := fun hx => h.notMem ((h'.mem_iff.mp hx).resolve_left ne)
  obtain ⟨J', h₁, h₂⟩ := h'.swap (of_notMem hik)
  obtain rfl := h.tgt_unique h₁
  exact ⟨_, of_notMem hik, h₂⟩

lemma subset_pred (h : Adds j K L) (hs : I ⊆ L) (hn : j ∉ I) : I ⊆ K :=
  fun _ hx => h.pred_mem_iff.mpr ⟨fun e => hn (e ▸ hx), hs hx⟩


lemma pred_of_subset (hs : I ⊆ L) (ne : I ≠ L) :
    ∃ K j, I ⊆ K ∧ Adds j K L := by
  classical
  obtain ⟨j, hj, hn⟩ := (Finset.ssubset_iff_of_subset hs).mp (lt_of_le_of_ne hs ne)
  exact ⟨_, _, (of_mem hj).subset_pred hs hn, of_mem hj⟩

/-- Induction on growing the target vertex along edges, starting at `I`. -/
lemma ind {P : (J : Finset ι) → I ⊆ J → Prop}
    (refl : P I (le_refl I))
    (step : ∀ {K L j} (h : I ⊆ K) (e : Adds j K L), P K h → P L (le_trans h e.subset))
    (hs : I ⊆ J) : P J hs := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases e : I = J
    · obtain rfl := e
      exact refl
    · obtain ⟨K, j, h, e⟩ := pred_of_subset hs e
      exact step h e (ih K e.ssubset h)

abbrev hom (h : Adds j I J) : I ⟶ J := homOfLE h.subset

end Adds

variable {C : Type*} [Category* C] {X Y : Finset ι → C}

/-- Data for a functor from the cube order by edges only. -/
structure CubeInserts (X : Finset ι → C) where
  map : ∀ {j I J}, Adds j I J → (X I ⟶ X J)
  square : ∀ {i j I J K L}
    (e : Adds i I J) (e' : Adds j J L)
    (f : Adds j I K) (f' : Adds i K L),
    map e ≫ map e' = map f ≫ map f'


namespace CubeInserts

/-- Is the composite of edge maps on some increasing path. -/
inductive Composite (S : CubeInserts X) : {I J : Finset ι} → (X I ⟶ X J) → Prop
  | nil {I : Finset ι} : Composite S (𝟙 (X I))
  | step {I J K : Finset ι} {j : ι} {f : X I ⟶ X J} (hf : Composite S f) (e : Adds j J K) :
      Composite S (f ≫ S.map e)

variable {S : CubeInserts X}

lemma Composite.subset {f : X I ⟶ X J} (hf : S.Composite f) : I ⊆ J := by
  induction hf with
  | nil => exact le_refl _
  | step _ e ih => exact le_trans ih e.subset

lemma Composite.factor {f : X I ⟶ X L} (hf : S.Composite f)
    (h : I ⊆ K) (e : Adds i K L) :
    ∃ g, S.Composite g ∧ f = g ≫ S.map e := by
  induction hf generalizing K with
  | nil => exact (e.notMem (h e.mem)).elim
  | @step J L j f hf e' ih =>
    by_cases eq : i = j
    · subst i
      obtain rfl := e.src_unique e'
      exact ⟨f, hf, rfl⟩
    · obtain ⟨V, ev, ev'⟩ := e.meet e' eq
      have : i ∉ I := fun hx => e.notMem (h hx)
      obtain ⟨g, hg, rfl⟩ := ih (ev.subset_pred hf.subset this) ev
      exact ⟨_, hg.step ev', by rw [Category.assoc, S.square ev e' ev' e, Category.assoc]⟩


lemma Composite.unique {f g : X I ⟶ X J} (hf : S.Composite f) (hg : S.Composite g) :
    f = g := by
  induction hf with
  | nil =>
    cases hg with
    | nil => rfl
    | step hf e => exact (e.notMem (hf.subset e.mem)).elim
  | step hf e ih =>
    obtain ⟨_, h, rfl⟩ := hg.factor hf.subset e
    rw [ih h]

lemma Composite.trans {f : X I ⟶ X J} {g : X J ⟶ X K}
    (hf : S.Composite f) (hg : S.Composite g) : S.Composite (f ≫ g) := by
  induction hg with
  | nil => simpa using hf
  | step _ e ih =>
    rw [← Category.assoc]
    exact ih.step e

lemma exists_composite (S : CubeInserts X) (h : I ⊆ J) :
    ∃ f : X I ⟶ X J, S.Composite f := by
  induction h using Adds.ind with
  | refl => exact ⟨_, .nil⟩
  | step _ e ih =>
    obtain ⟨_, hf⟩ := ih
    exact ⟨_, hf.step e⟩


/-- The functor associated to the cube data. -/
@[instance_reducible] noncomputable def functor (S : CubeInserts X) : Finset ι ⥤ C where
  obj := X
  map h := (S.exists_composite (leOfHom h)).choose
  map_id I := (S.exists_composite (le_refl I)).choose_spec.unique .nil
  map_comp f g := (S.exists_composite (leOfHom (f ≫ g))).choose_spec.unique
    ((S.exists_composite (leOfHom f)).choose_spec.trans (S.exists_composite (leOfHom g)).choose_spec)

lemma composite_map (S : CubeInserts X) (h : I ⟶ J) :
    S.Composite (S.functor.map h) :=
  (S.exists_composite (leOfHom h)).choose_spec

lemma functor_map (S : CubeInserts X) (e : Adds j I J) :
    S.functor.map e.hom = S.map e := by
  have := (S.composite_map e.hom).unique (Composite.nil.step e)
  rwa [Category.id_comp] at this

/-- Naturality of candidate morphisms of cube data can be checked on edges. -/
lemma naturality {F G : Finset ι ⥤ C}
    (a : ∀ I, F.obj I ⟶ G.obj I)
    (h : ∀ {I J j} (e : Adds j I J),
       F.map e.hom ≫ a J = a I ≫ G.map e.hom)
    (e : I ⟶ J) :
    F.map e ≫ a J = a I ≫ G.map e := by
  induction leOfHom e using Adds.ind with
  | refl =>
    rw [show e = 𝟙 _ from Subsingleton.elim .., F.map_id, G.map_id,
      Category.id_comp, Category.comp_id]
  | step hik edge ih =>
    rw [show e = homOfLE hik ≫ edge.hom from Subsingleton.elim ..,
      F.map_comp, G.map_comp, Category.assoc, h edge,
      ← Category.assoc, ih, Category.assoc]

end CubeInserts
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
