module

public import OAI.NumberTheory.BSD.C08.Split.Gadget.Blocks

import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Algebra.BigOperators.Fin

/-!
# Joint readout estimate

Joint compatible cells for a short list of measurements. On a subobject, we charge
missing mass to leakage and intersection with an exceptional "spike" cut. The spike
is small given nearly full readout on the ambient. It is intrinsically defined by
the measurements; in particular it will have the same small support as those
measurements. This is essential for using entropy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof
open Finset
open scoped BigOperators

open HeckeWeil.AR ShaFiniteness Stage Stage.Obj

namespace Readout

variable {C : Stage} [C.Full] {X Z : C.Obj} {L k : ℕ}

abbrev Assignment (L k : ℕ) := Fin k → Fin L

variable (t : Fin k → Test X (Fin L))

def cell (U : X.Cut) (y : Assignment L k) : X.Cut :=
  U ⊓ ⨅ i, (t i).block (y i)

lemma cell_le (U : X.Cut) (y : Assignment L k) : cell t U y ≤ U := inf_le_left

lemma cell_le_block (U : X.Cut) (y : Assignment L k) (i : Fin k) :
    cell t U y ≤ (t i).block (y i) :=
  inf_le_right.trans (iInf_le _ i)

variable (good : Assignment L k → Prop)

def span (U : X.Cut) : X.Cut := ⨆ y : {y // good y}, cell t U y

def miss (U : X.Cut) : ℝ := gap U (span t good U)

def leakage (U : X.Cut) : ℝ := ∑ i, ∑ l, leak U ((t i).p l)

def coeff (L k : ℕ) : ℝ := ((L:ℝ)^k + 1) * (2*k + 1)

lemma coeff_pos (L k : ℕ) : 0 < coeff L k := by unfold coeff; positivity

def probe : {k : ℕ} → (Fin k → Test X (Fin L)) → Assignment L k → (X ⟶ₒ X)
  | 0, _, _ => 1
  | _+1, t, y => (t 0).p (y 0) * probe (fun i => t i.succ) (fun i => y i.succ)

def reject (y : Assignment L k) (i : Fin k) : X ⟶ₒ X := by
  classical
  exact if good y then (1 - (t i).p (y i)) * probe t y else probe t y

/-- Sum of ranges of the rejection operators. -/
def spike : X.Cut :=
  ⨆ a : Assignment L k × Fin k, (reject t good a.1 a.2).range

omit [C.Full] in
private lemma probe_map (F : (X ⟶ₒ X) →+* (Z ⟶ₒ Z)) (y : Assignment L k) :
    F (probe t y) = probe (fun i => (t i).via F) y := by
  induction k with
  | zero => simp [probe]
  | succ k ih => rw [probe, probe, map_mul, ih, Test.via_p]

omit [C.Full] in
lemma reject_map (F : (X ⟶ₒ X) →+* (Z ⟶ₒ Z)) (y : Assignment L k) (i) :
    F (reject t good y i) = reject (fun j => (t j).via F) good y i := by
  unfold reject
  split
  · rw [map_mul, map_sub, map_one, Test.via_p, probe_map]
  · rw [probe_map]

omit [C.Full] in
private lemma probe_sum : ∑ y, probe t y = 1 := by
  induction k with
  | zero => simp [probe, Assignment]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin L)).sum_comp, Fintype.sum_prod_type]
    simp only [probe, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
      ← mul_sum, ih, mul_one, Test.total]

private lemma probe_acts (y z : Assignment L k) (x : X)
    (h : ∀ i, x ∈ (t i).block (z i)) :
    probe t y x = if y = z then x else 0 := by
  induction k with
  | zero => simp [probe, Subsingleton.elim y z]
  | succ k ih =>
    rw [probe, Hom.mul_apply, ih _ _ (fun i => z i.succ) (fun i => h i.succ)]
    split
    · rename_i he
      rw [(t 0).acts (h 0)]
      have iff : y = z ↔ y 0 = z 0 := by
        rw [funext_iff, Fin.forall_fin_succ]
        exact and_iff_left (congrFun he)
      simp only [iff]
    · rename_i he
      rw [map_zero, ite_eq_right (by rintro rfl; contradiction)]

lemma spike_bound : len (spike t good) ≤ coeff L k * miss t good ⊤ := by
  have kills (y : Assignment L k) (i : Fin k) :
      span t good ⊤ ≤ (reject t good y i).ker := by
    refine iSup_le ?_
    rintro ⟨z, gz⟩ x hx
    have h (j) : x ∈ (t j).block (z j) := cell_le_block t ⊤ z j hx
    rw [Hom.mem_ker]
    unfold reject
    split
    · rw [Hom.mul_apply, probe_acts t y z x h]
      split
      · subst y
        simp [(t i).block_iff.mp (h i)]
      · rw [map_zero]
    · rw [probe_acts t y z x h, ite_eq_right (by rintro rfl; contradiction)]
  calc
    _ = gap (spike t good) ⊥ := by simp [gap_eq]
    _ ≤ ∑ _a : Assignment L k × Fin k, miss t good ⊤ := by
      unfold spike
      refine (gap_span ..).trans (sum_le_sum ?_)
      rintro ⟨y, i⟩ _
      rw [← Hom.map_top, Hom.gap_map, Hom.comap_bot]
      exact gap_anti_right _ (kills y i)
    _ ≤ _ := by
      simp only [sum_const, card_univ, Fintype.card_prod, Assignment, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
      apply mul_le_mul_of_nonneg_right _ (gap_nonneg ..)
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (by cash) (by positivity)
        (by positivity)

variable (U : X.Cut)

omit [C.Full] in
lemma leakage_nonneg : 0 ≤ leakage t U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => leak_nonneg ..

omit [C.Full] in
private lemma probe_leak (y : Assignment L k) : leak U (probe t y) ≤ leakage t U := by
  induction k with
  | zero => simp [probe, leakage]
  | succ k ih =>
    rw [probe, leakage, Fin.sum_univ_succ]
    exact (leak_mul ..).trans (add_le_add
      (single_le_sum (fun _ _ => leak_nonneg ..) (mem_univ (y 0))) (ih ..))

omit [C.Full] in
private lemma reject_leak (y : Assignment L k) (i) :
    leak U (reject t good y i) ≤ leakage t U + leakage t U := by
  unfold reject
  split
  · refine (leak_mul ..).trans (add_le_add ((leak_one_sub ..).trans ?_) (probe_leak ..))
    unfold leakage
    refine le_trans ?_ (single_le_sum
      (fun _ _ => sum_nonneg (fun _ _ => leak_nonneg ..)) (mem_univ i))
    exact single_le_sum (fun _ _ => leak_nonneg ..) (mem_univ (y i))
  · exact (probe_leak ..).trans (le_add_of_nonneg_right (leakage_nonneg ..))

private lemma probe_gap [NeZero k] (y : Assignment L k) :
    gap ((probe t y).map U) (span t good U) ≤
      (2*k + 1) * (leakage t U + len (spike t good ⊓ U)) := by
  have hL := leakage_nonneg t U
  have hn := len_nonneg (spike t good ⊓ U)
  let cost := leakage t U + len (spike t good ⊓ U)
  have reject_cost (i) : len ((reject t good y i).map U) ≤ 2*cost := by
    have h : (reject t good y i).map U ≤ spike t good :=
      le_iSup_of_le (y,i) ((reject t good y i).map_le_range U)
    have hr := reject_leak t good U y i
    rw [leak, gap_eq] at hr
    cash only [hr, len_mono (inf_le_inf h (le_refl U)), hn]
  by_cases hy : good y
  · apply le_trans (gap_anti_right _ (show cell t U y ≤ span t good U from
      le_iSup_of_le (⟨y,hy⟩ : {z // good z}) le_rfl))
    calc
      _ ≤ gap ((probe t y).map U) U +
          ∑ i, gap ((probe t y).map U) ((t i).block (y i)) :=
        (gap_add_target ..).trans (add_le_add le_rfl (gap_infMany ..))
      _ ≤ cost + ∑ _i : Fin k, 2*cost := by
        refine add_le_add ((probe_leak t U y).trans (le_add_of_nonneg_right hn))
          (sum_le_sum fun i _ => ?_)
        rw [Test.block_ker, ← Hom.len_map, ← Hom.mul_map]
        simpa [reject, hy] using reject_cost i
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, cost]
        ring
  · have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
    refine (gap_le_len ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ 2*k+1 by cash) (add_nonneg hL hn)))
    simpa [reject, hy] using reject_cost 0

/-- Control missing joint readout on the cut U. -/
lemma miss_bound [NeZero k] :
    miss t good U ≤ coeff L k * (leakage t U + len (spike t good ⊓ U)) := by
  have h : U ≤ ⨆ y, (probe t y).map U :=
    Ortho.le_of_map_le (probe_sum t) (fun y => le_iSup (fun y => (probe t y).map U) y)
  refine (gap_mono_left h _).trans ((gap_span ..).trans
    ((sum_le_sum (fun y _ => probe_gap t good U y)).trans ?_))
  rw [sum_const, card_univ, show Fintype.card (Assignment L k) = L^k by
    simp [Assignment], nsmul_eq_mul, Nat.cast_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (leakage_nonneg ..) (len_nonneg _))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

lemma span_le : span t good U ≤ U :=
  iSup_le fun _ => cell_le ..

lemma len_span : len (span t good U) = len U - miss t good U := by
  rw [miss, gap_of_ge (span_le ..), sub_sub_cancel]

/-- If U sits close to some prescribed outcome, may require it in the joint cells. -/
lemma miss_prescribe (i) (a : Fin L) :
    miss t (fun y => good y ∧ y i = a) U ≤
      miss t good U + gap U ((t i).block a) := by
  have h : (t i).blocks.mask {a} = (t i).block a := (t i).blocks.mask_singleton a
  rw [← h, add_comm]
  refine (gap_triangle _ ((t i).blocks.mask {a} ⊓ U) _).trans
    (add_le_add (gap_inf' ..).le ?_)
  refine gap_mask (t i).blocks {a} U
    (fun y : {y // good y} => cell t U y) (fun y => y.val i)
    (fun _ => cell_le_block ..) _ ?_
  rintro ⟨y, gy⟩ hy
  exact le_iSup_of_le (⟨y,gy,hy⟩ : {y // good y ∧ y i = a}) le_rfl

end Readout

end OAI.NumberTheory.BSD.C08.Split.GadgetProof
