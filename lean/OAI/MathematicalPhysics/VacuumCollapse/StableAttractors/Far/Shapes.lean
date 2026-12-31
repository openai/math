module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarTemplates

/-! # Gate shape API

Star and grid shapes give well-formed recipes. In the star case this is
either "sum" form (disjoint or sharing output) or "split" form (shared
input). Grid is split.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far

set_option autoImplicit false

open Finset

variable {n : ℕ} {a : Addr}

namespace StarGate

variable (s : StarGate n) {i i' : Addr} {h h' : RayId n} {j j' : Fin n}

lemma recipe_keys : s.recipe.keys = s.keys := rfl
lemma recipe_row : s.recipe.row = s.row := rfl

lemma split_iff : s.recipe.isSum = false ↔ ∃ j, s.share = some (some j) := by
  unfold recipe
  rcases s.share with _ | (_ | j) <;> simp

lemma port_hub : s.port i h = [] ↔ s.share = some h := by
  cases h <;> simp [port, out, leaf]

lemma leaf_ne_out : s.leaf i j ≠ s.out i' := by
  rw [leaf, out]
  split <;> rename_i he
  · simp [he]
  split <;> simp

lemma leaf_eq : s.leaf i j = s.leaf i' j' ↔ j = j' ∧ (i = i' ∨ s.share = some (some j)) := by
  by_cases e : j = j'
  · subst j'
    rw [leaf, leaf]
    split <;> rename_i he <;> simp [he]
  rw [leaf, leaf]
  split
  · rename_i he; simp [he, e]
  split
  · simp [e]
  · simp [Fin.val_ne_of_ne e, e]

lemma out_eq : s.out i = s.out i' ↔ i = i' ∨ s.share = some none := by
  rw [out, out]
  split <;> rename_i he <;> simp [he]

lemma port_eq : s.port i h = s.port i' h' ↔ h = h' ∧ (i = i' ∨ s.share = some h) := by
  cases h <;> cases h'
  · simpa [port] using (s.out_eq (i := i) (i' := i'))
  · simp [port, s.leaf_ne_out.symm]
  · simp [port, s.leaf_ne_out]
  · rw [port, port, leaf_eq, Option.some.injEq]

lemma leaf_inj (i : Addr) : Function.Injective (s.leaf i) :=
  fun _ _ e => (s.leaf_eq.mp e).1

lemma port_inj (i : Addr) : Function.Injective (s.port i) :=
  fun _ _ e => (s.port_eq.mp e).1

lemma out_inj (e : s.share ≠ some none) : Function.Injective s.out :=
  fun _ _ eq => (s.out_eq.mp eq).resolve_right e

lemma mem_ins : a ∈ s.ins ↔ ∃ i ∈ s.keys, ∃ j, s.leaf i j = a := by simp [ins]
lemma mem_outs : a ∈ s.outs ↔ ∃ i ∈ s.keys, s.out i = a := mem_image

lemma leaf_mem (hi : i ∈ s.keys) (j : Fin n) : s.leaf i j ∈ s.ins :=
  s.mem_ins.mpr ⟨i, hi, j, rfl⟩
lemma out_mem (hi : i ∈ s.keys) : s.out i ∈ s.outs := s.mem_outs.mpr ⟨i, hi, rfl⟩
lemma port_mem (hi : i ∈ s.keys) (h : RayId n) : s.port i h ∈ s.ins ∪ s.outs := by
  cases h
  · exact mem_union_right _ (s.out_mem hi)
  · exact mem_union_left _ (s.leaf_mem hi _)

lemma mem_union_iff : a ∈ s.ins ∪ s.outs ↔ ∃ i ∈ s.keys, ∃ h, s.port i h = a := by
  constructor
  · intro ha
    rw [mem_union, mem_ins, mem_outs] at ha
    rcases ha with ⟨i, hi, j, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨i, hi, some j, rfl⟩
    · exact ⟨i, hi, none, rfl⟩
  · rintro ⟨i, hi, h, rfl⟩
    exact s.port_mem hi h

lemma disjoint : Disjoint s.ins s.outs := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨i, _, j, rfl⟩ := s.mem_ins.mp ha
  obtain ⟨_, _, e⟩ := s.mem_outs.mp hb
  exact s.leaf_ne_out e.symm

lemma card_outs : s.outs.card ≤ s.keys.card := card_image_le
lemma card_ins : s.ins.card ≤ s.keys.card * n :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans (by simp)

lemma card_union_bound : (s.ins ∪ s.outs).card ≤ s.keys.card * (n + 1) := by
  rw [Nat.mul_succ]
  exact (card_union_le ..).trans (Nat.add_le_add s.card_ins s.card_outs)

lemma uniform : s.recipe.Uniform := fun _ _ _ _ => rfl

lemma wf (hn : n = 3 ∨ n = 4) : s.recipe.WF s.ins s.outs where
  disjoint := s.disjoint
  row i hi := ⟨hn, s.leaf_mem hi, s.out_mem hi, s.leaf_inj i⟩
  sumIn hs _ _ _ _ j _ e := (s.leaf_eq.mp e).2.resolve_right fun he =>
    Bool.noConfusion (hs.symm.trans (s.split_iff.mpr ⟨j, he⟩))
  splitOut hs _ _ _ _ e := by
    obtain ⟨j, hj⟩ := s.split_iff.mp hs
    exact s.out_inj (by simp [hj]) e
  splitDiff hs i _ i' _ e := by
    obtain ⟨j, hj⟩ := s.split_iff.mp hs
    have : Nontrivial (Fin n) := by rcases hn with rfl | rfl <;> infer_instance
    obtain ⟨k, ne⟩ := exists_ne j
    change Set.range (s.leaf i) = Set.range (s.leaf i') at e
    obtain ⟨_, hk⟩ := e.subset (Set.mem_range_self k)
    exact (s.leaf_eq.mp hk.symm).2.resolve_right (by simp [hj, Ne.symm ne])

lemma collision_leaf (L : Addr → Label) : (s.collision L i).leaf j = L (s.leaf i j) := rfl
lemma collision_out (L : Addr → Label) : (s.collision L i).out = L (s.out i) := rfl
lemma collision_atLeg (L : Addr → Label) : (s.collision L i).atLeg h = L (s.port i h) := by
  cases h <;> rfl

lemma resonant {L : Addr → Label} (ok : ∀ i ∈ s.keys, (s.collision L i).Ok) :
    s.recipe.Resonant L :=
  fun i hi => (ok i hi).resonance

section Assemble
variable {α : Type*} [Nonempty α]

/-- Assemble assignments on each row, assuming compatibility at the hub. -/
def assemble (F : Addr → RayId n → α) (a : Addr) : α :=
  Classical.epsilon fun x => ∀ i ∈ s.keys, ∀ h, s.port i h = a → F i h = x

lemma assemble_spec {F : Addr → RayId n → α}
    (coh : ∀ h, s.share = some h → ∀ i ∈ s.keys, ∀ i' ∈ s.keys, F i h = F i' h)
    (hi : i ∈ s.keys) (h : RayId n) :
    s.assemble F (s.port i h) = F i h := by
  have H : ∀ i' ∈ s.keys, ∀ h', s.port i' h' = s.port i h →
      F i' h' = s.assemble F (s.port i h) := by
    apply Classical.epsilon_spec (p := fun x => ∀ j ∈ s.keys, ∀ k,
      s.port j k = s.port i h → F j k = x)
    refine ⟨F i h, ?_⟩
    intro j hj k e
    rcases s.port_eq.mp e with ⟨rfl, rfl | he⟩
    · rfl
    · exact coh _ he _ hj _ hi
  exact (H _ hi _ rfl).symm

end Assemble

end StarGate

namespace Grid

variable (s : Finset ℕ) {i j i' j' : ℕ}

lemma xPort_inj : Function.Injective xPort := by intro _ _ e; simpa [xPort] using e
lemma yPort_inj : Function.Injective yPort := by intro _ _ e; simpa [yPort] using e

lemma out_eq : out i j = out i' j' ↔ i = i' ∧ j = j' := by simp [out]
lemma key_eq : key i j = key i' j' ↔ i = i' ∧ j = j' := by simp [key]

lemma mem_ins : a ∈ ins s ↔
    a = [] ∨ (∃ i ∈ s, xPort i = a) ∨ (∃ j ∈ s, yPort j = a) := by simp [ins]

lemma mem_outs : a ∈ outs s ↔ ∃ i ∈ s, ∃ j ∈ s, out i j = a := by simp [outs]
lemma mem_keys : a ∈ keys s ↔ ∃ i ∈ s, ∃ j ∈ s, key i j = a := by simp [keys]

lemma hub_mem : [] ∈ ins s := mem_insert_self ..
lemma x_mem (hi : i ∈ s) : xPort i ∈ ins s :=
  (mem_ins s).mpr (.inr (.inl ⟨_, hi, rfl⟩))
lemma y_mem (hj : j ∈ s) : yPort j ∈ ins s :=
  (mem_ins s).mpr (.inr (.inr ⟨_, hj, rfl⟩))

lemma out_mem (hi : i ∈ s) (hj : j ∈ s) : out i j ∈ outs s :=
  (mem_outs s).mpr ⟨_, hi, _, hj, rfl⟩

lemma key_mem (hi : i ∈ s) (hj : j ∈ s) : key i j ∈ keys s :=
  (mem_keys s).mpr ⟨_, hi, _, hj, rfl⟩

lemma disjoint : Disjoint (ins s) (outs s) := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨i, _, j, _, rfl⟩ := (mem_outs s).mp hb
  simp [mem_ins, out, xPort, yPort] at ha

lemma card_ins : (ins s).card ≤ s.card + s.card + 1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)) 1)

lemma card_outs : (outs s).card ≤ s.card * s.card :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le
lemma card_keys : (keys s).card ≤ s.card * s.card :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le

lemma card_union_bound : (ins s ∪ outs s).card ≤ (s.card + 1) * (s.card + 1) :=
  (card_union_le ..).trans ((Nat.add_le_add (card_ins s) (card_outs s)).trans (by
    rw [Nat.mul_succ, Nat.succ_mul]; omega))

lemma recipe_keys : (recipe s).keys = keys s := rfl
lemma recipe_row : (recipe s).row (key i j) = row i j := rfl

lemma uniform : (recipe s).Uniform := fun _ _ _ _ => rfl

private lemma leaf_index {k l : Fin 3} (e : (row i j).leaf k = (row i' j').leaf l) : k = l := by
  fin_cases k <;> fin_cases l <;> first | rfl | cases e

lemma leaf_inj : Function.Injective (row i j).leaf :=
  fun _ _ e => leaf_index e

lemma range_leaf_unique (e : Set.range (row i j).leaf = Set.range (row i' j').leaf) :
    i = i' ∧ j = j' := by
  have h (k : Fin 3) : (row i j).leaf k = (row i' j').leaf k := by
    obtain ⟨l, hl⟩ := e.subset (Set.mem_range_self k)
    obtain rfl := leaf_index hl
    exact hl.symm
  exact ⟨xPort_inj (h 0), yPort_inj (h 1)⟩

lemma wf : (recipe s).WF (ins s) (outs s) where
  disjoint := disjoint s
  row k hk := by
    obtain ⟨i, hi, j, hj, rfl⟩ := (mem_keys s).mp hk
    rw [recipe_row]
    refine ⟨.inl rfl, ?_, out_mem s hi hj, leaf_inj⟩
    intro k
    change Fin 3 at k
    fin_cases k
    · exact x_mem s hi
    · exact y_mem s hj
    · exact hub_mem s
  sumIn e := by cases e
  splitOut _ k hk l hl e := by
    obtain ⟨i, _, j, _, rfl⟩ := (mem_keys s).mp hk
    obtain ⟨i', _, j', _, rfl⟩ := (mem_keys s).mp hl
    exact key_eq.mpr (out_eq.mp e)
  splitDiff _ k hk l hl e := by
    obtain ⟨i, _, j, _, rfl⟩ := (mem_keys s).mp hk
    obtain ⟨i', _, j', _, rfl⟩ := (mem_keys s).mp hl
    exact key_eq.mpr (range_leaf_unique e)

end Grid

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far
