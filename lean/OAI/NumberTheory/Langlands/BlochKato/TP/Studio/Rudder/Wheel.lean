module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cue
import Mathlib.NumberTheory.Bertrand

/-!
# Primes near contact

To a time gap d associate all outside primes nearly dividing d in period.
This finite set becomes nonempty for large d by Bertrand (even if actual
contacts are absent). Thus idle probes can carry valid frequencies too.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open Real (exp log)

namespace Rudder

abbrev pv (q : Nat.Primes) : Place ℚ := (FinPlace.ratEquiv.symm q).toPlace

lemma pv_injective : Function.Injective pv :=
  fun _ _ h => FinPlace.ratEquiv.symm.injective (Place.finite.inj h)

def Near (d : ℝ) (q : Nat.Primes) (j : ℕ) : Prop :=
  |d - j * log q.val| ≤ 0.5

lemma Near.bound {d : ℝ} {q : Nat.Primes} {j : ℕ} (h : Near d q j) (hj : 0 < j) :
    (q.val : ℝ) ≤ exp (d+0.5) := by
  have hq : 1 < (q.val : ℝ) := by exact_mod_cast q.property.one_lt
  rw [← Real.log_le_iff_le_exp (by linarith : (0 : ℝ) < q.val)]
  exact (le_mul_of_one_le_left (Real.log_pos hq).le (by exact_mod_cast hj : (1:ℝ) ≤ j)).trans
    (by linarith [(abs_le.mp h).1])

open scoped Classical in
def wheel (S : Finset (Place ℚ)) (d : ℝ) : Finset Nat.Primes :=
  ((Finset.Ioc 0 ⌊exp (d+0.5)⌋₊).subtype Nat.Prime).filter
    fun q => pv q ∉ S ∧ ∃ j, 0 < j ∧ Near d q j

variable {S : Finset (Place ℚ)} {d : ℝ} {q : Nat.Primes}

lemma mem_wheel : q ∈ wheel S d ↔ pv q ∉ S ∧ ∃ j, 0 < j ∧ Near d q j := by
  classical
  erw [wheel, Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,j,hj,h⟩
  exact Finset.mem_subtype.mpr (Finset.mem_Ioc.mpr ⟨q.property.pos, Nat.le_floor (h.bound hj)⟩)

lemma wheel_bound (hq : q ∈ wheel S d) : (q.val : ℝ) ≤ exp (d+0.5) := by
  obtain ⟨_,_,hj,h⟩ := mem_wheel.mp hq
  exact h.bound hj

lemma wheel_int (hd : 0.5 < d) (hq : pv q ∉ S) {j : ℤ}
    (hj : |d - j * log q.val| ≤ 0.5) : q ∈ wheel S d := by
  have hp : 0 < (j : ℝ) := by
    have hl := Real.log_pos (by exact_mod_cast q.property.one_lt : 1 < (q.val : ℝ))
    exact pos_of_mul_pos_left (by linarith [(abs_le.mp hj).2]) hl.le
  have hp' : 0 < j := by exact_mod_cast hp
  refine mem_wheel.mpr ⟨hq, j.toNat, by omega, ?_⟩
  unfold Near
  rwa [show (j.toNat : ℝ) = (j : ℝ) by exact_mod_cast (show (j.toNat : ℤ) = j by omega)]

lemma wheel_card (S : Finset (Place ℚ)) (d : ℝ) :
    ((wheel S d).card : ℝ) ≤ exp (d+0.5) := by
  have h : (wheel S d).card ≤ (Finset.Ioc 0 ⌊exp (d+0.5)⌋₊).card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun q hq => Finset.mem_Ioc.mpr ⟨q.property.pos, Nat.le_floor (wheel_bound hq)⟩)
      Subtype.val_injective.injOn
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (Nat.le_floor_iff (Real.exp_pos _).le).mp h

lemma log_pv_bound (S : Finset (Place ℚ)) :
    ∃ C : ℝ, ∀ q : Nat.Primes, pv q ∈ S → log q.val ≤ C := by
  obtain ⟨C,h⟩ := ((S.finite_toSet.preimage pv_injective.injOn).image
    (fun q => log q.val)).bddAbove
  exact ⟨C, fun q hq => h ⟨q,hq,rfl⟩⟩

lemma wheel_nonempty (S : Finset (Place ℚ)) :
    ∃ D : ℝ, ∀ d ≥ D, (wheel S d).Nonempty := by
  obtain ⟨C,hC⟩ := log_pv_bound S
  refine ⟨max C 0 + 1, fun d hd => ?_⟩
  have h : 1 ≤ exp (d-0.5) := Real.one_le_exp_iff.mpr (by linarith [le_max_right C 0])
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊exp (d-0.5)⌋₊
    (Nat.ne_zero_of_lt (Nat.floor_pos.mpr h))
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hl : d-0.5 < log p := (Real.lt_log_iff_exp_lt pp).mpr
    (lt_of_not_ge fun z => (Nat.le_floor z).not_gt lo)
  have hu : log p ≤ d+0.5 := by
    apply (Real.log_le_iff_le_exp pp).mpr
    have e : exp (d+0.5) = exp 1 * exp (d-0.5) := by rw [← Real.exp_add]; ring_nf
    rw [e]
    exact (show (p : ℝ) ≤ 2 * (⌊exp (d-0.5)⌋₊ : ℝ) by exact_mod_cast hi).trans
      (mul_le_mul (by linarith [Real.add_one_le_exp 1]) (Nat.floor_le (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le)
  refine ⟨⟨p,hp⟩, mem_wheel.mpr ⟨fun hz => ?_, 1, one_pos, ?_⟩⟩
  · have : log p ≤ C := hC _ hz
    linarith [le_max_left C 0]
  · simpa [Near] using abs_le.mpr (show -0.5 ≤ d-log p ∧ _ by constructor <;> linarith)

def spokes (S : Finset (Place ℚ)) (d : ℝ) : Finset (Place ℚ) :=
  (wheel S d).map ⟨pv, pv_injective⟩

lemma mem_spokes {v : Place ℚ} :
    v ∈ spokes S d ↔ ∃ q ∈ wheel S d, pv q = v := Finset.mem_map

@[simp] lemma spokes_card : (spokes S d).card = (wheel S d).card := Finset.card_map _

lemma spokes_disjoint : Disjoint S (spokes S d) := by
  refine Finset.disjoint_left.mpr (fun v hv hw => ?_)
  obtain ⟨q,hq,rfl⟩ := mem_spokes.mp hw
  exact (mem_wheel.mp hq).1 hv

end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
