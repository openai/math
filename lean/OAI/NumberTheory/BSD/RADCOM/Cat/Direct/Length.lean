module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-! Length characterizations of direct sums. -/

open OAI.NumberTheory.HeckeWeil.AR
open Finset (univ)

@[expose] public section

namespace Finset

variable {ι L : Type*} [Lattice L] [OrderBot L]
variable {s : Finset ι} {U : ι → L}

lemma SupIndep.val_below (h : s.SupIndep U) {x : L}
    (v : L → ℝ) (hx : s.sup U ≤ x) (h0 : v ⊥ = 0)
    (hval : ∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b) :
    v (s.sup U) = ∑ i ∈ s, v (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih =>
    rw [sup_insert, _root_.sup_le_iff] at hx
    rw [sup_insert, sum_insert hi, ← ih (h.subset (subset_insert ..)) hx.2,
      ← hval _ _ hx.1 hx.2, (h (subset_insert ..) (mem_insert_self ..) hi).eq_bot,
      h0, zero_add]

lemma val_sup_le_below {x : L}
    (v : L → ℝ) (hx : s.sup U ≤ x) (h0 : v ⊥ = 0)
    (hval : ∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b)
    (hnn : ∀ a, a ≤ x → 0 ≤ v a) :
    v (s.sup U) ≤ ∑ i ∈ s, v (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih =>
    rw [sup_insert, _root_.sup_le_iff] at hx
    rw [sup_insert, sum_insert hi]
    refine (le_add_of_nonneg_left (hnn (_ ⊓ s.sup U) (inf_le_left.trans hx.1))).trans ?_
    rw [hval _ _ hx.1 hx.2]
    gcongr
    exact ih hx.2

lemma supIndep_of_val_le_below {x : L}
    (v : L → ℝ) (hx : s.sup U ≤ x) (h0 : v ⊥ = 0)
    (hval : ∀ a b, a ≤ x → b ≤ x → v (a ⊓ b) + v (a ⊔ b) = v a + v b)
    (hpos : ∀ a, a ≤ x → a ≠ ⊥ → 0 < v a)
    (h : ∑ i ∈ s, v (U i) ≤ v (s.sup U)) :
    s.SupIndep U := by
  classical
  apply supIndep_iff_disjoint_erase.mpr
  intro i hi
  rw [← insert_erase hi, sup_insert, _root_.sup_le_iff] at hx
  rw [← insert_erase hi, sum_insert (notMem_erase _ _), sup_insert] at h
  rw [disjoint_iff]
  by_contra hn
  have hnn a (ha : a ≤ x) : 0 ≤ v a := by
    by_cases ha0 : a = ⊥
    · rw [ha0, h0]
    · exact (hpos _ ha ha0).le
  have k := hpos _ (inf_le_left.trans hx.1) hn
  have z := val_sup_le_below v hx.2 h0 hval hnn
  have bad := add_lt_add_left k (v (U i ⊔ (s.erase i).sup U))
  rw [zero_add, hval _ _ hx.1 hx.2] at bad
  exact (h.trans_lt bad).not_ge (add_le_add_right z _)

end Finset

namespace Finset
variable {ι L : Type*} [ValLat L] [OrderBot L] {s : Finset ι} {U : ι → L}

lemma SupIndep.len_sup_of_bot (h : s.SupIndep U) (h0 : len (⊥ : L) = 0) :
    len (s.sup U) = ∑ i ∈ s, len (U i) :=
  h.val_below len le_rfl h0 (fun _ _ _ _ => len_val ..)

lemma len_sup_le_of_bot (h0 : len (⊥ : L) = 0) (s : Finset ι) (U : ι → L) :
    len (s.sup U) ≤ ∑ i ∈ s, len (U i) :=
  val_sup_le_below len le_rfl h0 (fun _ _ _ _ => len_val ..)
    (fun _ _ => h0.ge.trans (len_mono bot_le))

lemma supIndep_of_len_le_of_bot [Strict L] (h0 : len (⊥ : L) = 0)
    (h : ∑ i ∈ s, len (U i) ≤ len (s.sup U)) : s.SupIndep U :=
  supIndep_of_val_le_below len le_rfl h0 (fun _ _ _ _ => len_val ..)
    (fun _ _ ha => h0.ge.trans_lt (strictMono_len (bot_lt_iff_ne_bot.mpr ha))) h

end Finset

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι : Type*} {s : Finset ι} {U A B : ι → C.Cut}

lemma _root_.Finset.SupIndep.charge_sup (h : s.SupIndep U) (q : C.Charge) :
    q (s.sup U) = ∑ i ∈ s, q (U i) :=
  h.val_below q le_rfl q.zero (fun _ _ _ _ => q.val ..)

variable [C.Length]

lemma _root_.Finset.SupIndep.len_sup (h : s.SupIndep U) :
    len (s.sup U) = ∑ i ∈ s, len (U i) :=
  h.charge_sup (Length.charge C)

lemma _root_.Finset.SupIndep.gap_sup (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    gap (s.sup A) (s.sup B) = ∑ i ∈ s, gap (A i) (B i) := by
  have hab : s.SupIndep (fun i => A i ⊓ B i) :=
    h.mono (fun i hi => inf_le_left.trans (ha i hi))
  unfold gap
  rw [h.sup_inf_sup ha hb, (h.mono ha).len_sup, hab.len_sup, Finset.sum_sub_distrib]

lemma _root_.Finset.SupIndep.d1_sup (h : s.SupIndep U)
    (ha : ∀ i ∈ s, A i ≤ U i) (hb : ∀ i ∈ s, B i ≤ U i) :
    d1 (s.sup A) (s.sup B) = ∑ i ∈ s, d1 (A i) (B i) := by
  unfold d1
  rw [h.gap_sup ha hb, h.gap_sup hb ha, Finset.sum_add_distrib]

lemma _root_.Finset.len_sup_le (s : Finset ι) (U : ι → C.Cut) :
    len (s.sup U) ≤ ∑ i ∈ s, len (U i) :=
  Finset.len_sup_le_of_bot (Length.charge C).zero s U

lemma _root_.Finset.supIndep_of_len_le [C.Ranked]
    (h : ∑ i ∈ s, len (U i) ≤ len (s.sup U)) : s.SupIndep U :=
  Finset.supIndep_of_len_le_of_bot (Length.charge C).zero h

lemma _root_.Finset.supIndep_iff_len_sup [C.Ranked] :
    s.SupIndep U ↔ len (s.sup U) = ∑ i ∈ s, len (U i) :=
  ⟨fun h => h.len_sup, fun h => Finset.supIndep_of_len_le h.ge⟩

namespace Direct
variable [Fintype ι] {X : C.Ob}

lemma rk_eq (h : Direct X U) : X.rk = ∑ i, len (U i) := by
  rw [← h.indep.len_sup, h.sup_eq]
  rfl

lemma len_sup (h : Direct X U) (ha : ∀ i, A i ≤ U i) :
    len (univ.sup A) = ∑ i, len (A i) :=
  (h.indep_sub ha).len_sup

lemma gap_sup (h : Direct X U)
    (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    gap (univ.sup A) (univ.sup B) = ∑ i, gap (A i) (B i) :=
  h.indep.gap_sup (fun i _ => ha i) (fun i _ => hb i)

lemma d1_sup (h : Direct X U)
    (ha : ∀ i, A i ≤ U i) (hb : ∀ i, B i ≤ U i) :
    d1 (univ.sup A) (univ.sup B) = ∑ i, d1 (A i) (B i) :=
  h.indep.d1_sup (fun i _ => ha i) (fun i _ => hb i)

variable [C.Ranked]

/-- If spanning and sum-rank at most ambient rank, the sum is direct. -/
lemma of_sup (hs : univ.sup U = X.full) (hl : ∑ i, len (U i) ≤ X.rk) :
    Direct X U :=
  ⟨Finset.supIndep_of_len_le (by rw [hs]; exact hl), hs⟩

/-- If independent and sum-rank at least ambient rank, spanning. -/
lemma of_indep (hi : univ.SupIndep U) (ht : ∀ i, U i ≤ X.full)
    (hl : X.rk ≤ ∑ i, len (U i)) : Direct X U := by
  refine ⟨hi, ?_⟩
  rw [← hi.len_sup] at hl
  by_contra ne
  exact (strictMono_len ((Finset.sup_le (fun i _ => ht i)).lt_of_ne ne)).not_ge hl

end Direct
end OAI.NumberTheory.BSD.RADCOM.Sheet
