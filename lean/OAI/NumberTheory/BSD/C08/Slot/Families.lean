module

public import OAI.NumberTheory.BSD.C08.Slot.JointDefs

/-!
# Joint slot families: operations on supports

Basic substitution, reindexing and subfamily operations, independent of
tensor axioms beyond definitions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
variable {C : Stage} [C.Tensor] {A : C.Obj}
variable {ι κ : Type*} {X : ι → C.Obj} {Y : κ → C.Obj}
variable {s : ∀ i, Slot (X i) A} {t : ∀ i, Slot (Y i) A}
variable {U V : Set ι}
variable {P : C.Obj} {p : Slot P A}

/-- Combine two families with common target, indexed by the disjoint union. -/
@[implicit_reducible] def sum (s : ∀ i, Slot (X i) A) (t : ∀ i, Slot (Y i) A) :
    ∀ i, Slot (Sum.elim X Y i) A
  | .inl i => s i
  | .inr i => t i

@[simp] theorem sum_inl (s : ∀ i, Slot (X i) A) (t : ∀ i, Slot (Y i) A) (i) :
    sum s t (.inl i) = s i := rfl

@[simp] theorem sum_inr (s : ∀ i, Slot (X i) A) (t : ∀ i, Slot (Y i) A) (i) :
    sum s t (.inr i) = t i := rfl

private theorem disjoint_subst {d : ι → Set κ}
    (h : Pairwise fun i j => Disjoint (d i) (d j)) (e : Disjoint U V) :
    Disjoint (⋃ i ∈ U, d i) (⋃ i ∈ V, d i) := by
  simp only [Set.disjoint_iUnion_left]
  intro i hi
  simp only [Set.disjoint_iUnion_right]
  intro j hj
  exact h fun eq => Set.disjoint_left.mp e hi (eq ▸ hj)

/-- Substitute a supported family in a supported slot. -/
theorem Supported.subst (hp : Supported s U p) (d : ι → Set κ)
    (hd : Pairwise fun i j => Disjoint (d i) (d j))
    (h : ∀ i ∈ U, Supported t (d i) (s i)) :
    Supported t (⋃ i ∈ U, d i) p := by
  induction hp with
  | leaf i =>
    simpa using h i rfl
  | unit =>
    simpa using (Supported.unit (s := t))
  | mono _ sub ih =>
    exact (ih (fun i hi => h i (sub hi))).mono (Set.biUnion_subset_biUnion_left sub)
  | pre _ g ih =>
    exact (ih h).pre g
  | pair _ _ e a ip iq =>
    rw [Set.biUnion_union]
    exact (ip (fun i hi => h i (.inl hi))).pair (iq (fun i hi => h i (.inr hi)))
      (disjoint_subst hd e) a

/-- In a joint family, any family of slots on pairwise disjoint supports is joint. -/
theorem Joint.of_supported (ht : Joint t) (d : ι → Set κ)
    (hd : Pairwise fun i j => Disjoint (d i) (d j))
    (h : ∀ i, Supported t (d i) (s i)) :
    Joint s :=
  fun _ _ _ _ _ _ hp hq e => ht (hp.subst d hd fun i _ => h i)
    (hq.subst d hd fun i _ => h i) (disjoint_subst hd e)

/-- Jointness passes to (possibly dependent) reindexings of slots
identified on singleton support. Useful when source/target families
are definitionally different. -/
theorem Joint.of_supported_singleton (ht : Joint t)
    (f : ι → κ) (hf : Function.Injective f)
    (h : ∀ i, Supported t {f i} (s i)) :
    Joint s :=
  ht.of_supported _ (by
    intro i j e
    simpa using hf.ne e) h

theorem Joint.reindex (hs : Joint s) (f : κ → ι) (hf : Function.Injective f) :
    Joint (fun i => s (f i)) :=
  hs.of_supported_singleton f hf fun i => supported_singleton _ (f i)

theorem Joint.restrict (hs : Joint s) (U : Set ι) :
    Joint (fun i : U => s i) :=
  hs.reindex _ Subtype.val_injective

theorem Joint.pre (hs : Joint s) {X' : ι → C.Obj} (f : ∀ i, Slot (X' i) (X i)) :
    Joint (fun i => (s i).comp (f i)) :=
  hs.of_supported_singleton _ Function.injective_id
    fun i => (supported_singleton s i).pre (f i)

theorem Joint.unsum_left (h : Joint (sum s t)) : Joint s :=
  h.reindex _ Sum.inl_injective

theorem Joint.unsum_right (h : Joint (sum s t)) : Joint t :=
  h.reindex _ Sum.inr_injective

theorem Supported.reindex (hp : Supported s U p) (f : κ → ι)
    (h : U ⊆ Set.range f) :
    Supported (fun i => s (f i)) (f ⁻¹' U) p := by
  rw [← Set.biUnion_preimage_singleton]
  apply hp.subst
  · intro i j e
    exact Disjoint.preimage _ (by simpa using e)
  · intro i hi
    obtain ⟨j, rfl⟩ := h hi
    exact Supported.of_mem (i := j) rfl

theorem Supported.image {T : Set κ} (f : κ → ι) (hf : Function.Injective f)
    (hp : Supported (fun i => s (f i)) T p) :
    Supported s (f '' T) p := by
  rw [Set.image_eq_iUnion]
  exact hp.subst _ (fun _ _ e => by simpa using hf.ne e)
    (fun i _ => supported_singleton s (f i))

theorem Joint.of_reindex (f : κ → ι) (hf : Function.Surjective f)
    (h : Joint fun i => s (f i)) : Joint s :=
  fun _ _ _ _ _ _ hp hq e =>
    h (hp.reindex f fun i _ => hf i) (hq.reindex f fun i _ => hf i)
      (e.preimage f)

theorem Supported.exists_finset (hp : Supported s U p) :
    ∃ I : Finset ι, (I : Set ι) ⊆ U ∧ Supported s (I : Set ι) p := by
  classical
  induction hp with
  | leaf i =>
    exact ⟨{i}, by simp, by simpa using supported_singleton s i⟩
  | unit =>
    exact ⟨∅, by simp, by simpa using (Supported.unit (s := s))⟩
  | mono _ sub ih =>
    obtain ⟨I, hI, w⟩ := ih
    exact ⟨I, hI.trans sub, w⟩
  | pre _ g ih =>
    obtain ⟨I, hI, w⟩ := ih
    exact ⟨I, hI, w.pre g⟩
  | pair _ _ e a ip iq =>
    obtain ⟨I, hI, w⟩ := ip
    obtain ⟨J, hJ, z⟩ := iq
    refine ⟨I ∪ J, ?_⟩
    rw [Finset.coe_union]
    exact ⟨Set.union_subset_union hI hJ, w.pair z (e.mono hI hJ) a⟩

/-- Finite character of jointness. -/
theorem joint_of_finset
    (h : ∀ I : Finset ι, Joint (fun i : I => s i)) : Joint s := by
  classical
  intro U V P Q p q hp hq e
  obtain ⟨I, hI, w⟩ := hp.exists_finset
  obtain ⟨J, hJ, z⟩ := hq.exists_finset
  let f : ↥(I ∪ J) → ι := Subtype.val
  refine h (I ∪ J) (w.reindex f ?_) (z.reindex f ?_) ((e.mono hI hJ).preimage f)
  · exact fun i hi => ⟨⟨i, Finset.mem_union_left _ hi⟩, rfl⟩
  · exact fun i hi => ⟨⟨i, Finset.mem_union_right _ hi⟩, rfl⟩

theorem joint_of_fin
    (h : ∀ n (f : Fin n → ι), Function.Injective f → Joint (fun i => s (f i))) :
    Joint s := by
  apply joint_of_finset
  intro I
  let e := BSD.Cat.enumFin I
  exact Joint.of_reindex e e.surjective (h _ (Subtype.val ∘ e)
    (Subtype.val_injective.comp e.injective))

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
