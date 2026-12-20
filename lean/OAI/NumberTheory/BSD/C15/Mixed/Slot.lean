module

public import OAI.NumberTheory.BSD.Case
public import OAI.NumberTheory.BSD.C15.Mixed.Shape

/-!
# Standard slots for translated lines

Countably many pairwise disjoint pairs (marker, auxiliary variable) for each
`i : Fin X.a`; auxiliary labels `(i, 0)`. Plus spare auxiliary variables, also
countably many for each label, disjoint from all slots.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.Mixed

open Function

variable (X : Case)

private abbrev Idxs :=
  (Fin X.a × ℕ × Bool) ⊕ (Fin X.a × Fin 4 × ℕ)

private def indexAxis (k : Idxs X) : Axis :=
  ⟨.E, true, Infinite.natEmbedding ℝ (Encodable.encode k)⟩

private lemma axis_inj : Injective (indexAxis X) :=
  fun _ _ h => Encodable.encode_injective
    ((Infinite.natEmbedding ℝ).injective (congrArg Axis.tag h))

public def slot (i : Fin X.a) (n : ℕ) : Pair where
  z := indexAxis X (.inl (i, n, false))
  u := indexAxis X (.inl (i, n, true))

public def spare (k : Fin X.a × Fin 4 × ℕ) : Axis :=
  indexAxis X (.inr k)

private def tag : Idxs X → Fin X.a × Fin 4 :=
  Sum.elim (fun t => (t.1, 0)) fun t => (t.1, t.2.1)

public def label : Axis → Fin X.a × Fin 4 :=
  extend (indexAxis X) (tag X) (fun _ => (⟨0, X.pos⟩, 0))

private lemma label_eq (k : Idxs X) :
    label X (indexAxis X k) = tag X k :=
  (axis_inj X).extend_apply _ _ _

public section

variable (i : Fin X.a) (n : ℕ) (k : Fin X.a × Fin 4 × ℕ)

@[simp] lemma label_slot_u : label X (slot X i n).u = (i, 0) :=
  label_eq X (.inl (i, n, true))

@[simp] lemma label_slot_z : label X (slot X i n).z = (i, 0) :=
  label_eq X (.inl (i, n, false))

@[simp] lemma label_spare : label X (spare X k) = (k.1, k.2.1) :=
  label_eq X (.inr k)

lemma slot_valid : (slot X i n).Valid where
  disj := by
    rw [Finset.disjoint_singleton]
    intro h
    cases axis_inj X h
  unif := by
    constructor <;>
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx <;>
          rw [Finset.mem_singleton.mp hx] <;> rfl

lemma spare_injective : Injective (spare X) :=
  fun _ _ h => Sum.inr.inj (axis_inj X h)

@[simp] lemma color_spare : (spare X k).color = .E := by rfl
@[simp] lemma div_spare : (spare X k).div = true := by rfl

private lemma mem_slot {a : Axis} (ha : a ∈ (slot X i n).scope) :
    ∃ b : Bool, a = indexAxis X (.inl (i, n, b)) := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact ⟨false, Finset.mem_singleton.mp ha⟩
  · exact ⟨true, Finset.mem_singleton.mp ha⟩

@[simp] lemma spare_notMem_slot : spare X k ∉ (slot X i n).scope := by
  intro h
  obtain ⟨b, hb⟩ := mem_slot X i n h
  cases axis_inj X hb

lemma exists_fresh_spare (j : Fin 4) (avoid : Scope) :
    ∃ m, spare X (i, j, m) ∉ avoid := by
  have inj : Injective fun m => spare X (i, j, m) :=
    fun _ _ h => congrArg (fun t => t.2.2) (spare_injective X h)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finset avoid
  exact ⟨m, hm⟩

variable {X i n} {i' : Fin X.a} {n' : ℕ}

lemma slot_apart (h : (i, n) ≠ (i', n')) :
    (slot X i n).Apart (slot X i' n') := by
  refine Finset.disjoint_left.mpr fun a ha ha' => ?_
  obtain ⟨b, rfl⟩ := mem_slot X i n ha
  obtain ⟨b', hb'⟩ := mem_slot X i' n' ha'
  cases axis_inj X hb'
  exact h rfl

lemma slot_apart_i (h : i ≠ i') : (slot X i n).Apart (slot X i' n') :=
  slot_apart (fun e => h (congrArg Prod.fst e))

lemma slot_apart_n (h : n ≠ n') : (slot X i n).Apart (slot X i' n') :=
  slot_apart (fun e => h (congrArg Prod.snd e))

end

end OAI.NumberTheory.BSD.Mixed
