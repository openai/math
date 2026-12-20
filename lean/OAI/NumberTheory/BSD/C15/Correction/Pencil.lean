module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generic mono in a commuting pencil

For a pencil of jointly monic maps on a chain of objects, commuting in
successive steps, at each step all but countably many members are injective
(at finite length and with no length-zero subobjects). For example,
start with two maps giving a column mono at each step. Then use the
family of linear combinations with coefficients different by units.
-/

public section
noncomputable section

open Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj

variable {C : Stage} {I T : Type*}

/-- Pairwise jointly monic pencil. -/
structure MonoPencil (X : I → C.Obj) (d : I → I)
    (f : T → ∀ i, X i ⟶ₒ X (d i)) : Prop where
  comm (s t : T) (i : I) (x : X i) :
    f s (d i) (f t i x) = f t (d i) (f s i x)
  mono {s t : T} (hne : s ≠ t) (i : I) (x : X i) :
    f s i x = 0 → f t i x = 0 → x = 0

variable {X : I → C.Obj} {d : I → I}

namespace MonoPencil

variable {f : T → ∀ i, X i ⟶ₒ X (d i)} (h : MonoPencil X d f)
include h

lemma map_ker (s t : T) (i : I) :
    (f s i).ker ≤ (f t i).comap (f s (d i)).ker := by
  intro x hx
  rw [Hom.mem_comap, Hom.mem_ker, h.comm, Hom.mem_ker.mp hx, map_zero]

/-- Any kernel has zero intersection with any finite sum of the others. -/
lemma ker_inf (i : I) {s : T} {a : Finset T} (hs : s ∉ a) :
    (f s i).ker ⊓ a.sup (fun t => (f t i).ker) = ⊥ := by
  classical
  induction a using Finset.induction_on generalizing i with
  | empty => simp
  | @insert t a _ ih =>
    obtain ⟨hst, hsa⟩ : s ≠ t ∧ s ∉ a := by simpa using hs
    rw [Finset.sup_insert]
    let K (i : I) := a.sup (fun u => (f u i).ker)
    have hi : (f t i).ker ⊔ K i ≤ (f t i).comap (K (d i)) := by
      apply sup_le
      · exact (f t i).comap_mono bot_le
      · refine Finset.sup_le fun u hu => (h.map_ker u t i).trans
          ((f t i).comap_mono ?_)
        exact Finset.le_sup (f := fun u => (f u (d i)).ker) hu
    apply bot_unique
    intro x hx
    obtain ⟨hx, hx'⟩ := Cut.mem_inf.mp hx
    have hh : f t i x ∈ (f s (d i)).ker ⊓ K (d i) :=
      Cut.mem_inf.mpr ⟨Hom.mem_comap.mp (h.map_ker _ _ _ hx), Hom.mem_comap.mp (hi hx')⟩
    have e : (f s (d i)).ker ⊓ K (d i) = ⊥ := ih (d i) hsa
    rw [e] at hh
    exact Cut.mem_bot.mpr (h.mono hst i x (Hom.mem_ker.mp hx) (Cut.mem_bot.mp hh))

lemma sum_len_ker (i : I) (a : Finset T) :
    ∑ t ∈ a, len (f t i).ker = len (a.sup (fun t => (f t i).ker)) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert t a ht ih =>
    rw [Finset.sum_insert ht, ih, Finset.sup_insert, ← len_val,
      h.ker_inf i ht, Cut.len_bot, zero_add]

lemma sum_len_ker_le (i : I) (a : Finset T) :
    ∑ t ∈ a, len (f t i).ker ≤ (X i).vol := by
  rw [h.sum_len_ker i]
  exact Cut.len_le_vol _

lemma summable_len_ker (i : I) : Summable (fun t => len (f t i).ker) :=
  summable_of_sum_le (fun _ => Cut.len_nonneg _) (h.sum_len_ker_le i)

lemma countable_bad_of_free (i : I)
    (hi : ∀ U : (X i).Cut, len U = 0 → U = ⊥) :
    Set.Countable {t | ¬ Injective (f t i)} :=
  (h.summable_len_ker i).countable_support.mono
    fun _ ht he => ht (Hom.ker_eq_bot.mp (hi _ he))

lemma countable_bad [C.Strict] (i : I) :
    Set.Countable {t | ¬ Injective (f t i)} := by
  apply h.countable_bad_of_free
  intro U hu
  by_contra hne
  have hlt := strictMono_len (bot_lt_iff_ne_bot.mpr hne)
  rw [Cut.len_bot, hu] at hlt
  exact lt_irrefl _ hlt

lemma exists_good_of_free [Countable I] [Uncountable T]
    (hfree : ∀ i, ∀ U : (X i).Cut, len U = 0 → U = ⊥) :
    ∃ t, ∀ i, Injective (f t i) := by
  by_contra! hh
  have hb := (Set.countable_iUnion (fun i =>
    h.countable_bad_of_free i (hfree i)))
  exact Set.not_countable_univ (hb.mono fun t _ => Set.mem_iUnion.mpr (hh t))

lemma exists_good [Countable I] [Uncountable T] [C.Strict] :
    ∃ t, ∀ i, Injective (f t i) := by
  by_contra! hh
  have hb := (Set.countable_iUnion h.countable_bad)
  exact Set.not_countable_univ (hb.mono fun t _ => Set.mem_iUnion.mpr (hh t))

end MonoPencil

lemma MonoPencil.of_scalars
    (g k : ∀ i, X i ⟶ₒ X (d i))
    (comm : ∀ i x, g (d i) (k i x) = k (d i) (g i x))
    (joint : ∀ i x, g i x = 0 → k i x = 0 → x = 0)
    (c : T → ∀ i, X i ⟶ₒ X i)
    (natural : ∀ t i j (m : X i ⟶ₒ X j) x, m (c t i x) = c t j (m x))
    (diff : Pairwise fun s t => ∀ i, Injective (c s i - c t i)) :
    MonoPencil X d (fun t i => g i + (c t (d i)).comp (k i)) where
  comm s t i x := by
    simp only [Hom.add_apply, Hom.comp_apply, map_add]
    simp only [natural _ _ _ (g (d i)), natural _ _ _ (k (d i)), comm]
    rw [natural t _ _ (c s _)]
    abel
  mono {s t} hne i x hx hy := by
    simp only [Hom.add_apply, Hom.comp_apply] at hx hy
    have hk : k i x = 0 := by
      apply diff hne
      rw [map_zero, Hom.sub_apply, sub_eq_zero]
      exact add_left_cancel (hx.trans hy.symm)
    rw [hk, map_zero, add_zero] at hx
    exact joint _ _ hx hk

end OAI.NumberTheory.ShaFiniteness.Stage
