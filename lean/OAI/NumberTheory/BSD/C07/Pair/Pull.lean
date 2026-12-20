module
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs

/-!
# Pulling meets past joins

A utility predicate in the paired-cone proof: `PullsOn R P` says that
for inputs satisfying `P`, meeting `R` preserves arbitrary joins.
Encoded via a partial right adjoint, convenient for nested joins.
-/

public section
namespace OAI.NumberTheory.BSD.C07
variable {L : Type*} [CompleteLattice L]

/-- A partial right adjoint for the meet map. -/
@[expose]
def PullsOn (R : L) (P : L → Prop) : Prop :=
  ∀ y, ∃ z, R ⊓ z ≤ y ∧ ∀ x, P x → R ⊓ x ≤ y → x ≤ z

namespace PullsOn
variable {R S : L} {P Q T : L → Prop}

lemma apply {Y : L} (h : PullsOn R P) {X : L}
    (step : ∀ z, (∀ x, P x → R ⊓ x ≤ Y → x ≤ z) → X ≤ z) :
    R ⊓ X ≤ Y := by
  obtain ⟨z, hz, hz'⟩ := h Y
  exact (inf_le_inf le_rfl (step z hz')).trans hz

lemma mono (h : PullsOn R P) (h' : ∀ x, Q x → P x) : PullsOn R Q := by
  intro y
  obtain ⟨z, hz, hz'⟩ := h y
  exact ⟨z, hz, fun x hx => hz' x (h' x hx)⟩

lemma top : PullsOn (⊤ : L) P := by
  intro y
  exact ⟨y, inf_le_right, fun _ _ h => by simpa using h⟩

lemma inf (hR : PullsOn R P) (hS : PullsOn S Q)
    (hQ : ∀ x, T x → Q x)
    (hP : ∀ x, T x → P (S ⊓ x)) :
    PullsOn (R ⊓ S) T := by
  intro y
  obtain ⟨z, hz, hz'⟩ := hR y
  obtain ⟨w, hw, hw'⟩ := hS z
  simp only [inf_assoc]
  exact ⟨w, (inf_le_inf le_rfl hw).trans hz,
    fun x hx h => hw' x (hQ x hx) (hz' _ (hP x hx) h)⟩

lemma inf_sup (h : PullsOn R P) {x y : L} (hx : P x) (hy : P y) :
    R ⊓ (x ⊔ y) = (R ⊓ x) ⊔ (R ⊓ y) := by
  obtain ⟨z, hz, hz'⟩ := h ((R ⊓ x) ⊔ (R ⊓ y))
  refine le_antisymm ((inf_le_inf le_rfl (sup_le
    (hz' x hx le_sup_left) (hz' y hy le_sup_right))).trans hz) ?_
  exact sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)

lemma inf_iSup (h : PullsOn R P) {ι : Sort*} {x : ι → L} (hx : ∀ i, P (x i)) :
    R ⊓ (⨆ i, x i) = ⨆ i, R ⊓ x i := by
  obtain ⟨z, hz, hz'⟩ := h (⨆ i, R ⊓ x i)
  exact le_antisymm
    ((inf_le_inf le_rfl (iSup_le fun i => hz' _ (hx i) (le_iSup (fun i => R ⊓ x i) i))).trans hz)
    (iSup_le fun i => inf_le_inf le_rfl (le_iSup _ i))

lemma of_iSup
    (h : ∀ (A : Set L), (∀ i : A, P i) →
      R ⊓ (⨆ i : A, (i : L)) = ⨆ i : A, R ⊓ (i : L)) :
    PullsOn R P := by
  intro y
  let A : Set L := {x | P x ∧ R ⊓ x ≤ y}
  refine ⟨⨆ i : A, (i : L), ?_, fun x hx hxy =>
    le_iSup (fun i : A => (i : L)) ⟨x, hx, hxy⟩⟩
  rw [h A (fun i => i.property.1)]
  exact iSup_le fun i => i.property.2

/-- Many commuting meet maps, each preserving the domains of the others. -/
lemma iInf {ι : Type*} [Fintype ι] {p : ι → L → Prop} {r : ι → L}
    (h : ∀ i, PullsOn (r i) (p i))
    (hcompat : ∀ i j, i ≠ j → ∀ x, p i x → p i (r j ⊓ x)) :
    PullsOn (⨅ i, r i) (fun x => ∀ i, p i x) := by
  classical
  suffices main : ∀ s : Finset ι, PullsOn (s.inf r) (fun x => ∀ i ∈ s, p i x) by
    simpa [Finset.inf_eq_iInf] using main Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact top
  | @insert j s hj ih =>
    rw [Finset.inf_insert, inf_comm]
    refine ih.inf (h j) (fun _ hx => hx j (Finset.mem_insert_self ..)) ?_
    intro x hx i hi
    exact hcompat i j (by rintro rfl; contradiction) x (hx i (Finset.mem_insert_of_mem hi))

end PullsOn
end OAI.NumberTheory.BSD.C07
