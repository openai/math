module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Table

/-!
# Deck tensors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print
open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.HeckeWeil.G Stamp Filter
open scoped Classical

section
variable {K : Type} [Field K] {R S I : Type}

lemma concat_prod_iso [Finite I] (x : I → Gen K R)
    {z : Gen K S} {s} (iz : z.In s) :
    Gen.Iso ((Gen.concat s x).prod z) (Gen.concat s (fun i => (x i).prod z))
      (Equiv.sigmaProdDistrib ..) := by
  refine ⟨?_, fun _ => rfl, fun _ _ => rfl⟩
  rintro a ⟨⟨i, b⟩, u⟩ ⟨⟨j, c⟩, w⟩
  let v := u
  have pour : z.supp ⊆ Gen.tags s x := fun _ h => (iz h).imp_right Or.inl
  let y i := (x i).prod z
  have t : Gen.tags s y = Gen.tags s x := by
    apply Set.Subset.antisymm
    · unfold Gen.tags
      refine Set.insert_subset (.inl rfl) (Set.union_subset (fun _ h => .inr (.inl h))
        (Set.iUnion_subset (fun i => ?_)))
      rintro a ⟨b, c, h⟩
      rcases not_and_or.mp h with e | e
      · exact .inr (.inr (Set.mem_iUnion.mpr ⟨i, _, _, e⟩))
      · exact pour ⟨_, _, e⟩
    · exact Set.insert_subset_insert (Set.union_subset_union (le_refl _) (Set.iUnion_mono (by
        rintro i a ⟨b, c, h⟩; exact ⟨(b, v), (c, v), fun k => h k.1⟩)))
  change ((a ∈ Gen.tags s x → ∃ he : j = i, _) ∧ z.view.rel a u w) ↔
    (a ∈ Gen.tags s y → ∃ he : j = i, _)
  rw [t]
  by_cases ja : j = i
  · subst j
    simp only [exists_prop_of_true]
    constructor
    · rintro ⟨h, k⟩ ha
      exact ⟨h ha, k⟩
    · intro h
      refine ⟨fun ha => (h ha).1, ?_⟩
      by_contra k
      exact k (h (pour ⟨_, _, k⟩)).2
  · suffices (a ∉ Gen.tags s x → z.view.rel a u w) by simpa [ja] using this
    exact fun h => Classical.byContradiction fun k => h (pour ⟨_, _, k⟩)


end

lemma prod_wire_iso (K R S : Type) [Field K] [Finite R] [Finite S] (a) :
    Gen.Iso ((Gen.wire K R a).prod (Gen.wire K S a)) (Gen.wire K (R × S) a) (.refl _) where
  rel := by
    rintro t ⟨x, y⟩ ⟨u, v⟩
    change ((t = a → x = u) ∧ (t = a → y = v)) ↔ (t = a → (x, y) = (u, v))
    simp [imp_and]
  s _ := add_zero _
  tensor := by
    classical
    change ∀ i j : R × S, (Gen.wire K R a).T i.1 j.1 * (Gen.wire K S a).T i.2 j.2 =
      (Gen.wire K (R × S) a).T i j
    rintro ⟨x, y⟩ ⟨u, v⟩
    simp [Gen.wire, Matrix.one_apply, ite_and]
    split_ifs <;> rfl


variable {I : Type 1} {K : Type} [Field K] [CharZero K] {S : Setup K I}

namespace Table
variable (T : Table S) {A B C D : Rows I}

theorem prod_o :
    T.prod (T.X A).o (T.X B).o = (T.X (A.prod B)).o := by
  rw [← T.deck_wire, ← T.deck_wire, ← T.deck_prod .wire .wire, ← T.deck_wire]
  exact T.deck_iso (.prod .wire .wire) (.of_forall fun _ => ⟨_, prod_wire_iso ..⟩)

theorem prod_perm (g : A.Gate C) (h : B.Gate D) (x : T.X A) (y : T.X B) :
    T.prod (T.perm g x) (T.perm h y) = T.perm (g.prod h) (T.prod x y) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [← T.deck_perm g hx, ← T.deck_perm h hy, ← T.deck_prod (hx.rows _) (hy.rows _),
    ← T.deck_prod hx hy, ← T.deck_perm _ (hx.prod hy)]
  rfl

theorem prod_swap (x : T.X A) (y : T.X B) :
    T.perm (.swap A B) (T.prod x y) = T.prod y x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [← T.deck_prod hx hy, ← T.deck_prod hy hx, ← T.deck_perm _ (hx.prod hy)]
  exact T.deck_iso ((hx.prod hy).rows _) (.of_forall fun _ =>
    ⟨Equiv.prodComm .., fun _ _ _ => and_comm, fun _ => add_comm .., fun _ _ => mul_comm ..⟩)


theorem prod_assoc (x : T.X A) (y : T.X B) (z : T.X C) :
    T.perm (.assoc A B C) (T.prod (T.prod x y) z) = T.prod x (T.prod y z) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  obtain ⟨z, hz, rfl⟩ := T.repr z
  rw [← T.deck_prod hx hy, ← T.deck_prod (hx.prod hy) hz, ← T.deck_prod hy hz,
    ← T.deck_prod hx (hy.prod hz), ← T.deck_perm _ ((hx.prod hy).prod hz)]
  exact T.deck_iso (((hx.prod hy).prod hz).rows _) (.of_forall fun _ =>
    ⟨Equiv.prodAssoc .., fun _ _ _ => and_assoc, fun _ => add_assoc .., fun _ _ => mul_assoc ..⟩)

theorem prod_runit (x : T.X A) : T.perm (.runit A) (T.prod x (T.X _).o) = x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_wire, ← T.deck_prod hx .wire, ← T.deck_perm _ (hx.prod .wire)]
  refine T.deck_iso ((hx.prod .wire).rows _) (.of_forall fun i =>
    ⟨Equiv.prodPUnit _, ?_, fun _ => add_zero _, ?_⟩)
  · exact fun _ _ _ => and_iff_left (fun _ => rfl)
  · intro r a
    change (x i).T r a.1 * (Gen.wire K Unit 0).T () () = (x i).T r a.1
    simp [Gen.wire]


theorem prod_exchange (x : T.X A) (y : T.X B) (z : T.X C) (w : T.X D) :
    T.perm (fun _ => Equiv.prodProdProdComm ..) (T.prod (T.prod x y) (T.prod z w)) =
      T.prod (T.prod x z) (T.prod y w) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  obtain ⟨z, hz, rfl⟩ := T.repr z
  obtain ⟨w, hw, rfl⟩ := T.repr w
  rw [← T.deck_prod hx hy, ← T.deck_prod hz hw, ← T.deck_prod hx hz, ← T.deck_prod hy hw,
    ← T.deck_prod (hx.prod hy) (hz.prod hw), ← T.deck_prod (hx.prod hz) (hy.prod hw),
    ← T.deck_perm _ ((hx.prod hy).prod (hz.prod hw))]
  exact T.deck_iso (((hx.prod hy).prod (hz.prod hw)).rows _) (.of_forall fun _ =>
    ⟨Equiv.prodProdProdComm .., fun _ _ _ => and_and_and_comm,
      fun _ => add_add_add_comm .., fun _ _ => mul_mul_mul_comm ..⟩)


theorem lift_prod (x : T.X A) (y : T.X B) (r : ℝ) :
    T.prod ((T.X A).lift x r) y = (T.X _).lift (T.prod x y) r := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [← T.deck_shift hx, ← T.deck_prod (hx.shift _) hy,
    ← T.deck_prod hx hy, ← T.deck_shift (hx.prod hy)]
  exact T.deck_iso ((hx.shift _).prod hy) (.of_forall fun _ =>
    ⟨Equiv.refl _, fun _ _ _ => .rfl, fun _ => add_right_comm .., fun _ _ => rfl⟩)

theorem prod_lift (x : T.X A) (y : T.X B) (r : ℝ) :
    T.prod x ((T.X B).lift y r) = (T.X _).lift (T.prod x y) r := by
  apply T.perm_injective (.swap A B)
  rw [T.prod_swap, T.perm_lift, T.prod_swap, T.lift_prod]

theorem sup_prod (x x' : T.X A) (y : T.X B) :
    T.prod (x ⊔ x') y = T.prod x y ⊔ T.prod x' y := by
  obtain ⟨x, hx, rfl, rfl⟩ := T.repr_two x x'
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [← T.deck_concat_bool x hx hy.uses_close,
    ← T.deck_prod (.concat hx hy.uses_close) hy,
    ← T.deck_prod (hx _) hy, ← T.deck_prod (hx _) hy,
    ← T.deck_concat_bool (A := A.prod B) (fun j i => (x j i).prod (y i))
      (fun j => (hx j).prod hy) hy.uses_close]
  exact T.deck_iso ((Near.concat hx hy.uses_close).prod hy)
    (.of_forall fun _ => ⟨_, concat_prod_iso _ (in_uses _)⟩)

theorem prod_sup (x : T.X A) (y y' : T.X B) :
    T.prod x (y ⊔ y') = T.prod x y ⊔ T.prod x y' := by
  apply T.perm_injective (.swap A B)
  rw [T.prod_swap, T.perm_sup, T.prod_swap, T.prod_swap, T.sup_prod]

theorem prod_mono {x x' : T.X A} {y y' : T.X B} (hx : x ≤ x') (hy : y ≤ y') :
    T.prod x y ≤ T.prod x' y' := by
  refine le_trans (b := T.prod x y') ?_ ?_
  · rw [← sup_eq_right, ← T.prod_sup, sup_eq_right.mpr hy]
  · rw [← sup_eq_right, ← T.sup_prod, sup_eq_right.mpr hx]

open scoped Kronecker

def _root_.OAI.NumberTheory.BSD.RADCOM.Print.RowsMat.prod (m : RowsMat K A C) (n : RowsMat K B D) :
    RowsMat K (A.prod B) (C.prod D) := fun i => m i ⊗ₖ n i

theorem prod_push (m : RowsMat K A C) (n : RowsMat K B D) (x : T.X A) (y : T.X B) :
    T.prod (T.push m x) (T.push n y) = T.push (m.prod n) (T.prod x y) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [T.push_deck m hx, T.push_deck n hy, ← T.deck_prod hx hy,
    ← T.deck_prod (hx.left m) (hy.left n), T.push_deck _ (hx.prod hy)]
  congr 1
  funext i
  simp [Gen.prod, Gen.left, RowsMat.prod, Matrix.mul_kronecker_mul]


theorem push_prod (m : RowsMat K A C) (x : T.X A) (y : T.X B) :
    T.prod (T.push m x) y = T.push (m.prod (fun _ => 1)) (T.prod x y) := by
  rw [← T.prod_push, T.push_id]

end Table
end OAI.NumberTheory.BSD.RADCOM.Print
