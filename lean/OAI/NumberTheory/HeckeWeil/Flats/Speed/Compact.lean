module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.RadixSpec

/-!
# Color pairing and compaction
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

open scoped Classical

/-- Count a mask. -/
def pop {I : Type} (p : I → Prop) := Nat.card {i // p i}

variable {I C α : Type} [Finite I]

@[oom_hint] lemma pop_le (p : I → Prop) : pop p ≤ Nat.card I :=
  Nat.card_le_card_of_injective _ Subtype.val_injective

lemma pop_eq {I : Type} [Fintype I] (p : I → Prop) :
    pop p = ∑ i, if p i then 1 else 0 := by
  rw [pop, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma pop_fin (n k : ℕ) (le : k ≤ n) : pop (fun i : Fin n => i.val < k) = k := by
  let e : {i : Fin n // i.val < k} ≃ Fin k :=
    ⟨fun i => ⟨_, i.2⟩, fun i => ⟨⟨i, by omega⟩, i.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [pop, Nat.card_congr e, Nat.card_fin]

@[wire_rule] lemma pop_gates :
    Gates (@pop I) (4096 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) := by
  let := Fintype.ofFinite I
  rw [funext pop_eq]
  wire
  oom

variable [PairAPI]
variable [Bus α] [Finite (Pin α)]

section Color
variable [Bus C] [Finite (Pin C)]

def matchColor : (I → C) → (I → C) → Equiv.Perm I := (PairAPI.pair I C).choose

lemma matchColor_eq (a b : I → C)
    (h : ∀ z, pop (fun i => a i = z) = pop (fun i => b i = z)) (i : I) :
    b (matchColor a b i) = a i :=
  (PairAPI.pair I C).choose_spec.1 a b h i

def scatterColor (a b : I → C) (x : I → α) : I → α :=
  fun i => x ((matchColor a b).symm i)

def gatherColor (a b : I → C) (x : I → α) : I → α :=
  fun i => x (matchColor a b i)

@[wire_rule] lemma scatterColor_gates :
    Gates (fun p : (I → C) × (I → C) × (I → α) =>
      scatterColor p.1 p.2.1 p.2.2) (pairCost I C α) :=
  ((PairAPI.pair I C).choose_spec.2 α).2

@[wire_rule] lemma gatherColor_gates :
    Gates (fun p : (I → C) × (I → C) × (I → α) =>
      gatherColor p.1 p.2.1 p.2.2) (pairCost I C α) :=
  ((PairAPI.pair I C).choose_spec.2 α).1

end Color

lemma matchColor_prop (a b : I → Prop) (h : pop a = pop b) (i : I) :
    b (matchColor a b i) ↔ a i := by
  apply Iff.of_eq
  apply matchColor_eq
  intro z
  by_cases hz : z
  · simpa [hz] using h
  · simp only [hz, eq_iff_iff, iff_false]
    let := Fintype.ofFinite I
    unfold pop at *
    simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h]

@[oom_hint] def compactCost (I α : Type) [Bus α] :=
  2 ^ shield 1000100 * (1 + Nat.card I) *
  (1 + width α + Nat.clog 2 (Nat.card I))

/-- Send mask to a prefix. Order within mask or complement unspecified. -/
def compact (p : I → Prop) : I ≃ Fin (Nat.card I) :=
  (matchColor p (fun i => (Finite.equivFin I i).val < pop p)).trans (Finite.equivFin I)

lemma compact_lt (p : I → Prop) (i : I) : (compact p i).val < pop p ↔ p i := by
  refine matchColor_prop p (fun j => (Finite.equivFin I j).val < pop p) ?_ i
  symm
  conv => rhs; rw [← pop_fin _ _ (pop_le p)]
  exact Nat.card_congr ((Finite.equivFin I).subtypeEquiv (fun _ => Iff.rfl))

lemma compact_symm (p : I → Prop) (i : Fin (Nat.card I)) :
    p ((compact p).symm i) ↔ i.val < pop p := by
  rw [← compact_lt p, Equiv.apply_symm_apply]

def pack (p : I → Prop) (x : I → α) : Fin (Nat.card I) → α :=
  fun i => x ((compact p).symm i)

def unpack (p : I → Prop) (x : Fin (Nat.card I) → α) : I → α :=
  fun i => x (compact p i)

omit [PairAPI] in
private lemma prop_size : Nat.card Prop = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prop]

@[wire_rule] lemma pack_gates :
    Gates (fun p : (I → Prop) × (I → α) => pack p.1 p.2) (compactCost I α) := by
  let := Bus.finite α
  change Gates (fun p : (I → Prop) × (I → α) =>
    let n := pop p.1
    let y := scatterColor p.1 (fun i => (Finite.equivFin I i).val < n) p.2
    fun i => y ((Finite.equivFin I).symm i)) _
  wire
  oom [prop_size]

@[wire_rule] lemma unpack_gates :
    Gates (fun p : (I → Prop) × (Fin (Nat.card I) → α) => unpack p.1 p.2)
      (compactCost I α) := by
  let := Bus.finite α
  change Gates (fun p : (I → Prop) × (Fin (Nat.card I) → α) =>
    let n := pop p.1
    gatherColor p.1 (fun i => (Finite.equivFin I i).val < n)
      (fun i => p.2 (Finite.equivFin I i))) _
  wire
  oom [prop_size]

end OAI.NumberTheory.HeckeWeil.Flats.Speed
