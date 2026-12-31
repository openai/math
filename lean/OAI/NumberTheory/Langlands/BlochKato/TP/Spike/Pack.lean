module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Poles.ScriptPoles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Frame

/-!
# Extending local boxes

We first work on the finite stage: arithmetic axes (where extending
ordinary boxes to arbitrary poles is needed) and marker axes (already plain).
These are coordinate conventions for extension of the budgets, and a
meet reduction principle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Pack

open Pad Spec

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P] {n : ℕ}

abbrev Flat (n : ℕ) := Plain (Axes n)

/-- Plain boxes as costs. -/
def box : Flat n →ₗ[ℝ] Local P n where
  toFun b := (fun i => Poles.box (b (.inl i)), fun k => b (.inr k))
  map_add' _ _ := Prod.ext (funext fun _ => map_add ..) rfl
  map_smul' r b := Prod.ext (funext fun i => map_smul (Poles.rect P) r (b (.inl i))) rfl

/-- Least plain upper bound. -/
def cover (p : Local P n) : Flat n
  | .inl i => Poles.cover (p.1 i)
  | .inr k => p.2 k

/-- Pure arithmetic part of width zero. -/
def offset : Local P n →ₗ[ℝ] Local P n where
  toFun p := (fun i => Poles.offset (p.1 i), 0)
  map_add' _ _ := Prod.ext (funext fun _ => map_add ..) (add_zero _).symm
  map_smul' _ _ := Prod.ext (funext fun _ => map_smul ..) (smul_zero _).symm

/-- Plain coordinates after removing offset. -/
def strip : Local P n →ₗ[ℝ] Flat n where
  toFun p := Sum.elim (fun i => (Poles.width (p.1 i), 0)) p.2
  map_add' _ _ := funext <| Sum.rec (fun _ => Prod.ext (map_add ..) (add_zero _).symm) (fun _ => rfl)
  map_smul' _ _ := funext <| Sum.rec (fun _ => Prod.ext (map_smul ..) (smul_zero _).symm) (fun _ => rfl)

variable (p q : Local P n) (b c : Flat n)

lemma split : offset p + box (strip p) = p :=
  Prod.ext (funext fun i => Poles.offset_add_strip (p.1 i)) (zero_add _)

@[simp] lemma strip_offset : strip (offset p) = 0 :=
  funext <| Sum.rec (fun i => Prod.ext (Poles.width_offset (p.1 i)) rfl) (fun _ => rfl)

@[simp] lemma offset_offset : offset (offset p) = offset p :=
  Prod.ext (funext fun i => Poles.offset_offset (p.1 i)) rfl

lemma cover_le : cover p ≤ b ↔ p ≤ box b :=
  ⟨fun h => ⟨fun i => (Poles.cover_le ..).mp (h (.inl i)), fun k => h (.inr k)⟩,
    fun h => Sum.rec (fun i => (Poles.cover_le ..).mpr (h.1 i)) h.2⟩

lemma le_cover : p ≤ box (cover p) := (cover_le ..).mp le_rfl

lemma cover_mono : Monotone (cover (P:=P) (n:=n)) :=
  fun _ _ h => (cover_le ..).mpr (h.trans (le_cover _))

@[simp] lemma cover_box : cover (box (P:=P) b) = b :=
  funext <| Sum.rec (fun _ => Poles.cover_box (P:=P) _) (fun _ => rfl)

lemma cover_add [IsOrderedAddMonoid P] :
    cover (p + box b) = cover p + b :=
  funext <| Sum.rec (fun i => Poles.cover_add_box (p.1 i) _) (fun _ => rfl)

lemma box_le : box (P:=P) b ≤ box c ↔ b ≤ c := by rw [←cover_le, cover_box]

lemma box_inf : box (P:=P) (b ⊓ c) = box b ⊓ box c :=
  Prod.ext (funext fun _ => Poles.box_inf ..) rfl

/-- Insert one arithmetic axis on a plain background. -/
def slot (i : Fin n) (x : P) (b : Flat n) : Local P n :=
  (Function.update (box (P:=P) b).1 i x, (box (P:=P) b).2)

variable {R : Type} [AddCommGroup R]

private lemma slot_le (i : Fin n) (hp : p ≤ box b) :
    p ≤ slot i (p.1 i) b := by
  refine ⟨fun j => ?_, hp.2⟩
  obtain rfl | h := eq_or_ne j i
  · simp [slot]
  · simpa [slot, h] using hp.1 j

private lemma slot_box (i : Fin n) :
    slot i ((box (P:=P) b).1 i) c =
    box (Function.update c (.inl i) (b (.inl i))) := by
  apply Prod.ext
  · funext j
    obtain rfl | h := eq_or_ne j i
    · simp [box, slot]
    · simp [box, slot, h]
  · funext k
    simp [box, slot]

def SlotInf (W : Local P n → AddSubgroup R) : Prop :=
  (∀ (i : Fin n) b x y, W (slot i (x ⊓ y) b) = W (slot i x b) ⊓ W (slot i y b))

private lemma meet_plain (W : Local P n → AddSubgroup R)
    (hm : Monotone W) (hi : ∀ a c, W (box (a ⊓ c)) = W (box a) ⊓ W (box c))
    (hs : SlotInf W)
    (e : p ⊓ q = box b) {z} (hp : z ∈ W p) (hq : z ∈ W q) :
    z ∈ W (p ⊓ q) := by
  let c := cover (p ⊔ q)
  have pc : p ≤ box c := le_sup_left.trans (le_cover _)
  have qc : q ≤ box c := le_sup_right.trans (le_cover _)
  rw [e]
  have each (j : Axes n) : ∃ t : Flat n, z ∈ W (box t) ∧ t j ≤ b j := by
    rcases j with i|k
    · refine ⟨Function.update c (.inl i) (b (.inl i)), ?_, ?_⟩
      · rw [← slot_box b c i, ←e]
        change z ∈ W (slot i (p.1 i ⊓ q.1 i) c)
        rw [hs]
        exact ⟨hm (slot_le _ _ _ pc) hp, hm (slot_le _ _ _ qc) hq⟩
      · exact (Function.update_self ..).le
    · refine ⟨cover p ⊓ cover q, ?_, ?_⟩
      · rw [hi]
        exact ⟨hm (le_cover p) hp, hm (le_cover q) hq⟩
      · exact e.le.2 k
  have all (s : Finset (Axes n)) : ∃ t : Flat n, z ∈ W (box t) ∧ ∀ j ∈ s, t j ≤ b j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, hm pc hp, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨a, ha, h₁⟩ := each j
      obtain ⟨d, hd, h₂⟩ := ih
      refine ⟨a ⊓ d, by rw [hi]; exact ⟨ha, hd⟩, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact inf_le_left.trans h₁
      · exact inf_le_right.trans (h₂ k hk)
  obtain ⟨_, ht, h⟩ := all Finset.univ
  exact hm ((box_le ..).mpr fun j => h j (Finset.mem_univ _)) ht

variable [IsOrderedAddMonoid P]

theorem meet (W : Local P n → AddSubgroup R)
    (hm : Monotone W) (hi : ∀ a c, W (box (a ⊓ c)) = W (box a) ⊓ W (box c))
    (hs : SlotInf W)
    (shift : ∀ r, ∃ f : R → R, ∀ p x, x ∈ W p ↔ f x ∈ W (offset r + p)) :
    W (p ⊓ q) = W p ⊓ W q := by
  refine le_antisymm (le_inf (hm inf_le_left) (hm inf_le_right)) ?_
  rintro x ⟨hp, hq⟩
  obtain ⟨f, hf⟩ := shift (-(p ⊓ q))
  rw [hf, add_inf]
  exact meet_plain _ _ _ W hm hi hs
    (by rw [← add_inf, map_neg, neg_add_eq_iff_eq_add]; exact (split _).symm)
    ((hf p x).mp hp) ((hf q x).mp hq)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Pack
