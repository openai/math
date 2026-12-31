module

public import OAI.NumberTheory.Langlands.LayoutBipro
public import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Direct sums of relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


variable [Finite ι] {F G H : ι → C}

namespace bipro

open scoped Classical

@[simp] theorem proj_split_apply (s : Set ι) (x) (i) :
    proj F i ((split F).proj s x) = if i ∈ s then proj F i x else 0 := by
  rw [← Mor.seq_apply, split_proj]
  split
  · rfl
  · simp

theorem stable_prodPi (A : ∀ i, Sb (F i)) :
    (split F).Stable (Sb.prodPi A) := by
  intro s x h i
  rw [proj_split_apply]
  split
  · exact h i
  · exact (A i).zero_mem

theorem inf_block_prodPi (A : ∀ i, Sb (F i)) (i) :
    Sb.prodPi A ⊓ (split F).block i = (incl F i).push (A i) := by
  rw [Split.block, ← (stable_prodPi A).push, split_proj_singleton, Mor.seq_push,
    Sb.push_proj_prodPi]

theorem stable_eq_prodPi {A : Sb (bipro F)} (ha : (split F).Stable A) :
    A = Sb.prodPi fun i => (proj F i).push A := by
  refine ha.eq_of_block (stable_prodPi _) (fun i => ?_)
  rw [inf_block_prodPi, Split.block, ← ha.push, split_proj_singleton, Mor.seq_push]

end bipro

namespace Split

@[simp] theorem part_pi (S : ∀ i, Split (F i) κ) (s : Set κ) :
    (pi S).part s = Sb.prodPi fun i => (S i).part s := by
  simp only [part, proj_pi, bipro.range_map]

@[simp] theorem block_pi (S : ∀ i, Split (F i) κ) (j) :
    (pi S).block j = Sb.prodPi fun i => (S i).block j := part_pi S _

end Split

namespace RelA

open bipro

variable (R : ∀ i, RelA (F i) (G i))

theorem blockwise_pi : (pi R).Blockwise (split F) (split G) := by
  intro s x y hr i
  rw [proj_split_apply, proj_split_apply]
  split
  · exact hr i
  · exact (R i).zero

theorem pi_blockwise {S : ∀ i, Split (F i) κ} {T : ∀ i, Split (G i) κ}
    {R : ∀ i, RelA (F i) (G i)} (h : ∀ i, (R i).Blockwise (S i) (T i)) :
    (pi R).Blockwise (.pi S) (.pi T) := by
  intro s x y hr i
  simp only [Split.proj_pi, proj_map_apply]
  exact h i s (hr i)

theorem pi_mono : Monotone (pi (F := F) (G := G)) := fun _ _ h _ _ hr i => h i (hr i)

@[simp] theorem flip_pi : (pi R).flip = pi fun i => (R i).flip := rfl

theorem pi_inf (S : ∀ i, RelA (F i) (G i)) :
    pi (fun i => R i ⊓ S i) = pi R ⊓ pi S := by ext; simp [forall_and]

theorem pi_seq (S : ∀ i, RelA (G i) (H i)) :
    pi (fun i => R i ≫ᵣ S i) = pi R ≫ᵣ pi S := by
  apply le_antisymm
  · intro x z h
    obtain ⟨y, hy⟩ := Classical.axiomOfChoice (fun i => seq_rel.mp (h i))
    refine ⟨tuple y, fun i => ?_, fun i => ?_⟩
    · rw [proj_tuple]; exact (hy i).1
    · rw [proj_tuple]; exact (hy i).2
  · exact fun _ _ ⟨_, hr, hs⟩ i => ⟨_, hr i, hs i⟩

@[simp] theorem pi_refl : pi (fun i => refl (F i)) = refl (bipro F) :=
  ext fun _ _ => ⟨fun h => bipro.el_ext h, by rintro rfl i; rfl⟩

theorem asRel_map (f : ∀ i, Mor (F i) (G i)) :
    (map f).asRel = pi (fun i => (f i).asRel) := by
  ext
  simp only [asRel_rel, pi_rel, ← proj_map_apply]
  exact ⟨fun h _ => congrArg _ h, bipro.el_ext⟩

theorem pi_push (A : ∀ i, Sb (F i)) :
    (pi R).push (Sb.prodPi A) = Sb.prodPi fun i => (R i).push (A i) := by
  apply le_antisymm
  · exact fun _ ⟨_, ha, hr⟩ i => ⟨_, ha i, hr i⟩
  · intro y h
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice (fun i => mem_push.mp (h i))
    refine ⟨tuple x, fun i => ?_, fun i => ?_⟩
    · rw [proj_tuple]; exact (hx i).1
    · rw [proj_tuple]; exact (hx i).2

@[simp] theorem range_pi : (pi R).range = Sb.prodPi fun i => (R i).range := by
  simpa using pi_push R (fun _ => ⊤)

@[simp] theorem mulVal_pi : (pi R).mulVal = Sb.prodPi fun i => (R i).mulVal := by
  simpa using pi_push R (fun _ => ⊥)

@[simp] theorem dom_pi : (pi R).dom = Sb.prodPi fun i => (R i).dom :=
  range_pi fun i => (R i).flip

@[simp] theorem ker_pi : (pi R).ker = Sb.prodPi fun i => (R i).ker :=
  mulVal_pi fun i => (R i).flip

theorem maps_incl_pi (i) : (R i).Maps (pi R) (incl F i) (incl G i) := by
  intro x y h j
  by_cases hij : j = i
  · subst j; simpa
  · rw [proj_incl_apply_ne _ hij, proj_incl_apply_ne _ hij]
    exact (R j).zero

theorem maps_proj_pi (i) : (pi R).Maps (R i) (proj F i) (proj G i) :=
  fun _ _ h => h i

theorem pi_rel_incl (i) (x y) : pi R (incl F i x) (incl G i y) ↔ R i x y :=
  ⟨fun h => by simpa using h i, fun h => maps_incl_pi R i h⟩

theorem pi_injective : Function.Injective (pi (F := F) (G := G)) :=
  fun R S h => funext fun i => ext fun x y => by rw [← pi_rel_incl, h, pi_rel_incl]

theorem le_pi_iff {S : RelA (bipro F) (bipro G)} :
    S ≤ pi R ↔ ∀ i, S.Maps (R i) (proj F i) (proj G i) :=
  ⟨fun h i _ _ hs => h hs i, fun h _ _ hs i => h i hs⟩

theorem pi_le_iff {S : RelA (bipro F) (bipro G)} :
    pi R ≤ S ↔ ∀ i, (R i).Maps S (incl F i) (incl G i) := by
  refine ⟨fun h i _ _ hr => h (maps_incl_pi _ i hr), fun h x y hr => ?_⟩
  rw [← pair_mem_sb]
  apply ((split F).prod (split G)).mem_of_proj
  intro i
  simpa using h i (hr i)

theorem eq_pi {S : RelA (bipro F) (bipro G)}
    (hin : ∀ i, (R i).Maps S (incl F i) (incl G i))
    (hout : ∀ i, S.Maps (R i) (proj F i) (proj G i)) :
    S = pi R :=
  le_antisymm ((le_pi_iff _).mpr hout) ((pi_le_iff _).mpr hin)

theorem pi_sup (S : ∀ i, RelA (F i) (G i)) :
    pi (fun i => R i ⊔ S i) = pi R ⊔ pi S := by
  apply le_antisymm
  · rw [pi_le_iff]
    intro i x y h
    obtain ⟨_, _, hr, _, _, hs, rfl, rfl⟩ := sup_rel.mp h
    exact sup_rel.mpr ⟨_, _, maps_incl_pi R i hr, _, _, maps_incl_pi S i hs,
      (Mor.map_add ..).symm, (Mor.map_add ..).symm⟩
  · exact sup_le (pi_mono fun _ => le_sup_left) (pi_mono fun _ => le_sup_right)

@[simp] theorem pi_bot : pi (fun i => (⊥ : RelA (F i) (G i))) = ⊥ := by
  rw [eq_bot_iff, pi_le_iff]
  rintro i _ _ ⟨rfl, rfl⟩
  simp

@[simp] theorem pi_top : pi (fun i => (⊤ : RelA (F i) (G i))) = ⊤ := by ext; simp

end RelA

namespace Layout

theorem pi_post (L : ∀ i, Layout (F i) κ) (R : ∀ i, RelA (F i) (G i)) :
    pi (fun i => (L i).post (R i)) = (pi L).post (RelA.pi R) := by
  simp [post, pi, RelA.pi_seq]

@[simp] theorem pi_layout (S : ∀ i, Split (F i) κ) :
    pi (fun i => (S i).layout) = (Split.pi S).layout := by
  simp [pi, Split.layout]

end Layout
end OAI.NumberTheory.Langlands
