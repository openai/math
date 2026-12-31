module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Linarith

/-!
# Multiple intersection in a distributive length lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter

namespace ManyMeet

variable {L ι : Type*} [DistribLattice L] [OrderBot L] [Ranked L]

/-- Weak form needed from P1 stabilization:many. -/
theorem exists_common (hbot : rk (⊥ : L) = 0) {s : Set ι} (hs : s.Infinite)
    (a : ι → L) {b : L} (hb : ∀ i ∈ s, a i ≤ b)
    {c : ℝ} (hc : 0 < c) (ha : ∀ i ∈ s, c ≤ rk (a i)) (n : ℕ) :
    ∃ t : Finset ι, t.card = n ∧ ↑t ⊆ s ∧ ∃ x, 0 < rk x ∧ ∀ i ∈ t, x ≤ a i := by
  classical
  let l : Filter ι := cofinite ⊓ principal s
  have hmem : ∀ᶠ i in l, i ∈ s := mem_inf_of_right (mem_principal_self s)
  have : l.NeBot := hs.cofinite_inf_principal_neBot
  -- Call x rare when its intersection ranks tend to zero.
  let rare (x : L) := ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, rk (x ⊓ a i) < ε
  have rbot : rare ⊥ :=
    fun _ h => Eventually.of_forall fun _ => by simpa [hbot]
  have nonneg (x : L) : 0 ≤ rk x := hbot ▸ rk_mono bot_le
  have rsup {x y : L} (rx : rare x) (ry : rare y) : rare (x ⊔ y) := by
    intro ε hε
    filter_upwards [rx _ (half_pos hε), ry _ (half_pos hε)] with i hi hi'
    rw [inf_sup_right]
    linarith only [hi, hi', rk_sup_add_rk_inf (x ⊓ a i) (y ⊓ a i),
      nonneg ((x ⊓ a i) ⊓ (y ⊓ a i))]
  have rb : ¬ rare b := by
    intro h
    obtain ⟨i, hi, hi'⟩ := (hmem.and (h c hc)).exists
    rw [inf_eq_right.mpr (hb i hi)] at hi'
    exact hi'.not_ge (ha i hi)
  let D := rk '' {x | rare x ∧ x ≤ b}
  have hne : D.Nonempty := ⟨_, ⊥, ⟨rbot, bot_le⟩, rfl⟩
  have hbd : BddAbove D := ⟨rk b, by rintro _ ⟨y, ⟨_, h⟩, rfl⟩; exact rk_mono h⟩
  -- A non-rare x can be intersected with a fresh a_i and stay non-rare.
  -- Else for most i the intersection lies essentially in a fixed rare y,
  -- by choosing y of nearly maximal rank.
  have pick (t : Finset ι) {x} (rx : ¬ rare x) :
      ∃ i ∈ s, i ∉ t ∧ ¬ rare (x ⊓ a i) := by
    by_contra! hbad
    apply rx
    intro ε h
    obtain ⟨_, ⟨y, ⟨ry, hy⟩, rfl⟩, hy'⟩ :=
      exists_lt_of_lt_csSup hne (sub_lt_self _ (half_pos h))
    have hf : ∀ᶠ i in l, i ∉ t :=
      mem_inf_of_left (t.finite_toSet.compl_mem_cofinite)
    filter_upwards [hmem, hf, ry _ (half_pos h)] with i hi hi' hi''
    have r := rsup ry (hbad i hi hi')
    have b' : y ⊔ x ⊓ a i ≤ b := sup_le hy (inf_le_right.trans (hb i hi))
    have r' : rk (y ⊔ x ⊓ a i) ≤ sSup D := le_csSup hbd ⟨_, ⟨r, b'⟩, rfl⟩
    have : rk (y ⊓ (x ⊓ a i)) ≤ rk (y ⊓ a i) :=
      rk_mono (inf_le_inf le_rfl inf_le_right)
    linarith only [hy', hi'', r', this, rk_sup_add_rk_inf y (x ⊓ a i)]
  suffices ∃ t : Finset ι, t.card = n ∧ ↑t ⊆ s ∧ ∃ x, ¬ rare x ∧ ∀ i ∈ t, x ≤ a i by
    obtain ⟨t, ht, ht', x, rx, hx⟩ := this
    have : ⊥ < x := lt_of_le_of_ne bot_le (by rintro rfl; exact rx rbot)
    exact ⟨t, ht, ht', x, hbot ▸ rk_strictMono this, hx⟩
  induction n with
  | zero => exact ⟨∅, rfl, by simp, b, rb, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, ht', x, rx, hx⟩ := ih
    obtain ⟨i, hi, hi', hi''⟩ := pick t rx
    refine ⟨insert i t, by rw [Finset.card_insert_of_notMem hi', ht], ?_, _, hi'', ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hi ht'
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_right
      · exact inf_le_left.trans (hx j hj)

end ManyMeet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
