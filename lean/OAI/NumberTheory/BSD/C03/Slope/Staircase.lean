module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
import Mathlib.Data.Finset.Max

/-!
# Staircase induction

To propagate predicates to a staircase, i.e. join of pairwise meets
of two chains against one another, one can use a simple induction:
add one meet at a time, in order. Its overlap with the current join
is again a single meet. No distributivity assumption.
-/

public section

namespace OAI.NumberTheory.BSD.Staircase

open Filter

variable {ι L : Type*} [LinearOrder ι]

/-- Staircase induction. `P`: target. `Q`: overlap predicate. -/
theorem finset [Lattice L] [OrderBot L]
    (P Q : L → Prop) {a b : ι → L} (ha : Antitone a) (hb : Monotone b)
    (bot : P ⊥)
    (one : ∀ i, P (a i ⊓ b i))
    (overlap : ∀ i j, j < i → Q (a i ⊓ b j))
    (step : ∀ x y, P x → P y → Q (x ⊓ y) → P (x ⊔ y))
    (s : Finset ι) :
    P (s.sup fun i => a i ⊓ b i) := by
  induction s using Finset.induction_on_max with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sup_insert]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using one i
    apply step _ _ (one i) ih
    let j := s.max' hs
    have hj : j ∈ s := s.max'_mem hs
    have hji := hi j hj
    have h : a i ⊓ b i ⊓ s.sup (fun k => a k ⊓ b k) = a i ⊓ b j := by
      apply le_antisymm
      · refine le_inf (inf_le_left.trans inf_le_left)
          (inf_le_right.trans (Finset.sup_le fun k hk => ?_))
        exact inf_le_right.trans (hb (s.le_max' k hk))
      · exact le_inf (inf_le_inf le_rfl (hb hji.le))
          ((inf_le_inf (ha hji.le) le_rfl).trans (Finset.le_sup (f := fun k => a k ⊓ b k) hj))
    exact h.symm ▸ overlap i j hji

theorem iSup [CompleteLattice L]
    (P Q : L → Prop) {a b : ι → L} (ha : Antitone a) (hb : Monotone b)
    (bot : P ⊥)
    (one : ∀ i, P (a i ⊓ b i))
    (overlap : ∀ i j, j < i → Q (a i ⊓ b j))
    (step : ∀ x y, P x → P y → Q (x ⊓ y) → P (x ⊔ y))
    (limit : ∀ x : Finset ι → L, Monotone x → (∀ s, P (x s)) → P (⨆ s, x s)) :
    P (⨆ i, a i ⊓ b i) := by
  have mono : Monotone (fun s : Finset ι => s.sup (fun i => a i ⊓ b i)) :=
    fun _ _ h => Finset.sup_mono h
  rw [iSup_eq_iSup_finset]
  simpa only [Finset.sup_eq_iSup] using
    limit _ mono (finset P Q ha hb bot one overlap step)

theorem closed [TopologicalSpace L] [CompleteLattice L] [SupConvergenceClass L]
    (P Q : L → Prop) {a b : ι → L} (ha : Antitone a) (hb : Monotone b)
    (bot : P ⊥)
    (one : ∀ i, P (a i ⊓ b i))
    (overlap : ∀ i j, j < i → Q (a i ⊓ b j))
    (step : ∀ x y, P x → P y → Q (x ⊓ y) → P (x ⊔ y))
    (cl : IsClosed {x | P x}) :
    P (⨆ i, a i ⊓ b i) :=
  iSup P Q ha hb bot one overlap step fun _ hm hp =>
    cl.mem_of_tendsto (tendsto_atTop_iSup hm) (.of_forall hp)

end OAI.NumberTheory.BSD.Staircase
