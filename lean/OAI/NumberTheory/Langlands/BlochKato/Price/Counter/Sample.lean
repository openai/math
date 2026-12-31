module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Ladder
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Probe
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Mix

/-!
# Independent probes from a ladder

Reading powers via mixed difference.
-/

@[expose] public section

noncomputable section

/-!
## Reading powers homogeneously
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

namespace Ladder
open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
variable [Finite s] {C : Pre (o k) k s} {A : ℕ → Type} (L : Ladder C A)

lemma label (m d x) :
    L.D.label m (L.embed d x) = L.embed d (fun n i => C.label m (x n i)) := by
  rw [Pre.label, ← L.marks, ← L.const, L.tensor, zero_add]
  rfl

lemma eval (P : Pencil k I) (z : (n : ℕ) → A n → ℕ → C.V) :
    L.D.eval P (fun j => L.embed 1 (fun n i => z n i j)) =
      L.embed 1 (fun n i => C.eval P (z n i)) := by
  unfold Pre.eval Finsupp.sum
  simp only [← map_smul, ← map_sum, label]
  congr 1
  funext n i
  simp only [Finset.sum_apply, Pi.smul_apply]

lemma power (x : (n : ℕ) → A n → C.V) (m) :
    L.D.power (L.embed 1 x) m = L.embed m (fun n i => C.power (x n i) m) := by
  induction m with
  | zero =>
    simp only [Pre.power, L.const, L.inc.u]
  | succ m ih => simp only [Pre.power, ih, L.tensor]

lemma read_eval (P : Pencil k I) (z : (n : ℕ) → A n → ℕ → C.V)
    (m n : ℕ) (x : C.Doc Unit) :
    L.read n (L.D.bill (L.D.eval P (fun j => L.embed 1 (fun n i => z n i j))) ^ m *
      push L.inc x) =
    if m = n then C.note (fun i => C.eval P (z n i)) ^ m * fan C _ x else 0 := by
  obtain ⟨x, rfl⟩ := C.bill_surjective x
  rw [eval, ← Pre.bill_power, power, push_bill, ← L.const x, ← Pre.bill_t, L.tensor,
    Nat.add_zero, L.coeff, C.note_t, Pre.note_power, fan_bill]

end Ladder

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

/-!
## Switch probes
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

namespace Switch

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}
variable (C : Pre (o k) k (p : Set I))

/-- Choices in the finite footprint at level n. -/
abbrev Calls (s : Finset ℕ) (n : ℕ) := Fin n → Option s

def rhythm (s : Finset ℕ) (n) (a : Calls s n) (j : ℕ) : C.V :=
  ∑ i : Fin n, if (a i).map Subtype.val = some j then
    C.mark (.tag p i) else 0

abbrev Row (n : ℕ) := Jobs n × Finset (Fin n)

def clip (s : Finset ℕ) {n} (r : Row n) : Calls s n := fun i =>
  if h : i ∉ r.2 ∧ r.1 i ∈ s then some ⟨r.1 i, h.2⟩ else none

variable (P : Pencil k I) (s : Finset ℕ)

lemma row_eval (sub : footprint P ⊆ s) {n} (r : Row n) (m : Mark I) :
    ((P m).sum fun j a => a • rhythm C s n (clip s r) j) =
    ∑ i : Fin n, (if Disjoint {i} r.2 then P m (r.1 i) else 0) • C.mark (.tag p i) := by
  simp only [rhythm, Finsupp.sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ r.2
  · simp [clip, h]
  by_cases k : r.1 i ∈ s
  · simp [clip, h, k]
    intro z
    rw [z, zero_smul]
  have z := footprint_outside P m (fun h => k (sub h))
  simp [clip, h, k, z]

def line {n} (r : Row n) (i : Fin n) :=
  screen C {i} (fun j : Jobs n => col C P (j i)) r

lemma expand (sub : footprint P ⊆ s) {n} (r : Row n) :
    C.eval P (rhythm C s n (clip s r)) =
    ∑ i : Fin n, C.t (line C P r i) (C.mark (.tag p i)) := by
  rw [Pre.eval, Finsupp.sum]
  simp only [row_eval C P s sub, map_sum, map_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold line screen
  split
  · simp only [col, Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Pre.label]
  · simp

lemma row_packet (sub : footprint P ⊆ s) (n) :
    C.note (fun r : Row n => C.eval P (rhythm C s n (clip s r))) =
      ∑ i : Fin n, packet C {i} (C.note (fun j : Jobs n => col C P (j i))) := by
  simp only [packet_note]
  refine Eq.trans ?_ (C.note_sum_tag rfl Finset.univ _ Fin.val_injective.injOn
    (line C P (n := n)))
  have e : C.note (fun i : Row n × Fin n =>
      C.t (line C P i.1 i.2) (C.mark (.tag p i.2))) =
      C.note (fun i => C.tag p i.2 (line C P i.1 i.2)) := by
    simp only [Pre.tag, Pre.label, C.note_t]
    exact mul_comm _ _
  apply Pre.note_lin e
  intro _ _ _ f g h r
  rw [expand C P s sub, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => h (r, i))

end Switch

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter

/-!
## Probes from a ladder
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open Switch

private theorem Draws.combination
    {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
    {C D : Pre O K s} [Finite s] {α β ι : Type} [Fintype ι]
    {r : D.Doc Unit → C.Doc β} (hr : Draws C D r) (g : α × Finset ι → β) :
    Draws C D (fun d => mix C (pullback C g (r d))) := by
  obtain ⟨f, read, label⟩ := hr
  refine ⟨fun i => ∑ m : Finset ι, ((-1 : ℤ) ^ m.card) • f (g (i,m)), ?_, ?_⟩
  · intro x
    dsimp only
    rw [read, pullback_note, mix_note]
    congr 1
    funext i
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, diff]
  intro i m x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, label, map_sum, map_zsmul]

theorem probes (api : LadderAPI) : ProbeAPI := by
  intro k I _ _ p _ C t _
  let s := footprint t.P ∪ footprint t.Q
  obtain ⟨L⟩ := api C (Calls s)
  let z j := L.embed 1 (fun n a => rhythm C s n a j)
  refine ⟨L.D, L.inc, z, fun n => ?_⟩
  let read := (mix C).comp (((pullback C (clip s (n := n))).toAddMonoidHom).comp (L.read n))
  have key (P) (sub : footprint P ⊆ s) :
      Reads C L.D L.inc z n (copies (Fin n)) read P := by
    intro m x
    change mix C (pullback C (clip s) (L.read n _)) = _
    unfold z
    rw [L.read_eval]
    by_cases h : m = n
    · rw [ite_eq_left h, ite_eq_left h, h, map_mul, map_pow, pullback_note, pullback_fan,
        row_packet C P s sub]
      let f (i : Fin n) := C.note (fun j : Jobs n => col C P (j i))
      have e := mix_power C f (fan C _ x)
      rw [Fintype.card_fin, pullback_fan] at e
      exact e
    · rw [ite_eq_right h, ite_eq_right h, map_zero, map_zero]
  exact ⟨copies (Fin n), read, copies_pos,
    (mix_mono _).comp ((pullback_mono _).comp (L.mono _)),
    key _ Finset.subset_union_left, key _ Finset.subset_union_right,
    (L.draws n).combination (clip s)⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
