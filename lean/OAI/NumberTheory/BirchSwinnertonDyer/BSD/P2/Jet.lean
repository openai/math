module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecBasic

/-!
# Taylor expansion in one factor
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open scoped PowerSeries
local notation "𝕂" => AlgebraicClosure ℚ

namespace Sec

variable {ι : Type} (P : ι → Pencil)

section

variable [Finite ι] (i : ι) (p : (P i).Point)

open Classical

private def jetEval : ∀ j, (P j).Mon → (Sec P)⟦X⟧ :=
  Function.update (fun j m => PowerSeries.C (ofMon P (MMon.solo P j m))) i
    (fun m => PowerSeries.map (algebraMap 𝕂 (Sec P)) ((P i).term p m))

private lemma jetEval_isEval (j) : (P j).IsEval (jetEval P i p j) := by
  unfold jetEval
  rcases eq_or_ne j i with rfl | h
  · rw [Function.update_self]
    exact ((P j).isEval_term p).comp (PowerSeries.mapAlgHom (Algebra.ofId 𝕂 (Sec P)))
  · rw [Function.update_of_ne h]
    exact (isEval_solo P j).comp ({ PowerSeries.C with
      commutes' := by intro r; exact PowerSeries.algebraMap_apply.symm })

def jet : Sec P →ₐ[𝕂] (Sec P)⟦X⟧ := evalHom P _ (jetEval_isEval P i p)

lemma jet_solo (m) :
    jet P i p (ofMon P (MMon.solo P i m)) =
    PowerSeries.map (algebraMap 𝕂 (Sec P)) ((P i).term p m) := by
  rw [jet, evalHom_apply, eval_solo _ _ (jetEval_isEval P i p), jetEval,
    Function.update_self]

lemma jet_solo_of_ne {j} (h : j ≠ i) (m) :
    jet P i p (ofMon P (MMon.solo P j m)) = PowerSeries.C (ofMon P (MMon.solo P j m)) := by
  rw [jet, evalHom_apply, eval_solo _ _ (jetEval_isEval P i p), jetEval,
    Function.update_of_ne h]

lemma jet_ofMon (m) :
    jet P i p (ofMon P m) =
    PowerSeries.map (algebraMap 𝕂 (Sec P)) ((P i).term p (m i)) *
      PowerSeries.C (ofMon P (MMon.put P m i (P i).mOne)) := by
  let := Fintype.ofFinite ι
  rw [ofMon_eq_prod P m, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    jet_solo, ofMon_eq_prod P (MMon.put P m i _), map_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), MMon.put_apply_self,
    MMon.solo_mOne, ← one_def, map_one, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have h := (Finset.mem_erase.mp hj).1
  rw [jet_solo_of_ne _ _ _ h, MMon.put_apply_of_ne _ _ h]

lemma coeff_jet_ofMon (m k) :
    PowerSeries.coeff k (jet P i p (ofMon P m)) =
    single P (MMon.put P m i (P i).mOne) (PowerSeries.coeff k ((P i).term p (m i))) := by
  rw [jet_ofMon, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, ← Algebra.smul_def,
    single_eq_smul]

end

section Slice

variable {P} (s t : Sec P) (i : ι) (m : MMon P)

variable (P) in
@[simp] lemma slice_zero : (0 : Sec P).slice i m = 0 := by ext; simp

@[simp] lemma slice_add : (s + t).slice i m = s.slice i m + t.slice i m := by ext; simp

@[simp] lemma slice_neg : (-s).slice i m = -(s.slice i m) := by ext; simp

@[simp] lemma slice_sub : (s - t).slice i m = s.slice i m - t.slice i m := by ext; simp

@[simp] lemma slice_smul (a : 𝕂) : (a • s).slice i m = a • s.slice i m := by ext; simp

end Slice

section

variable [Finite ι] (i : ι) (p : (P i).Point)

lemma coeff_coeff_jet (s k m) :
    (PowerSeries.coeff k (jet P i p s)).coeff (MMon.put P m i (P i).mOne) =
    PowerSeries.coeff k ((P i).expansion p (s.slice i m)) := by
  induction s using induction_on with
  | zero => simp
  | add _ _ h h' => simp [h, h']
  | smul _ _ h => simp [h]
  | mon n =>
    classical
    rw [coeff_jet_ofMon, coeff_single, Finsupp.single_apply]
    split
    next he =>
      have hs : (ofMon P n).slice i m = Finsupp.single (n i) 1 := by
        rw [← slice_put _ _ _ (P i).mOne, ← he, slice_put]
        ext u
        have h : n = MMon.put P n i u ↔ n i = u :=
          ⟨fun h => by simpa using congrFun h i, fun h => by simp [← h]⟩
        simp [Finsupp.single_apply, h]
      rw [hs, (P i).expansion_single, one_smul]
    next he =>
      have hs : (ofMon P n).slice i m = 0 := by
        ext u
        have h : n ≠ MMon.put P m i u := by
          intro hn
          apply he
          rw [hn, MMon.put_put]
        simp [h]
      rw [hs, map_zero, map_zero]

lemma coeff_coeff_jet_zero (s k m) (hm : m i ≠ (P i).mOne) :
    (PowerSeries.coeff k (jet P i p s)).coeff m = 0 := by
  induction s using induction_on with
  | zero => simp
  | add _ _ h h' => simp [h, h']
  | smul _ _ h => simp [h]
  | mon n =>
    have h : m ≠ MMon.put P n i (P i).mOne := fun he => hm (by rw [he, MMon.put_apply_self])
    rw [coeff_jet_ofMon, coeff_single, Finsupp.single_eq_of_ne h]

lemma order_jet (s) : (jet P i p s).order = s.order i p := by
  apply le_antisymm
  · rw [le_order]
    intro m
    apply PowerSeries.le_order
    intro k hk
    rw [← coeff_coeff_jet, PowerSeries.coeff_of_lt_order k hk, coeff_zero,
      Finsupp.zero_apply]
  · apply PowerSeries.le_order
    intro k hk
    ext m
    rw [coeff_zero, Finsupp.zero_apply]
    by_cases h : m i = (P i).mOne
    · rw [← MMon.put_self P m i, h, coeff_coeff_jet]
      exact PowerSeries.coeff_of_lt_order k
        (hk.trans_le ((s.le_order (i := i)).mp le_rfl m))
    · exact coeff_coeff_jet_zero P i p s k m h

end

variable {P} (s t : Sec P)

lemma Pure.order_le {s : Sec P} {d} (hs : s.Pure d) (hne : s ≠ 0) (i p) :
    s.order i p ≤ ((d i * (P i).deg : ℕ) : ℕ∞) := by
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hne
  apply le_trans ((s.le_order (i := i)).mp le_rfl m)
  apply (P i).order_expansion_le (hs.slice i m)
  intro h
  exact hm (by rw [s.coeff_eq_slice m i, h]; rfl)

section

variable [Finite ι]

@[simp] lemma order_mul (i p) : (s * t).order i p = s.order i p + t.order i p := by
  rw [← order_jet, map_mul, PowerSeries.order_mul, order_jet, order_jet]

@[simp] lemma order_pow (n : ℕ) (i p) : (s ^ n).order i p = n • s.order i p := by
  rw [← order_jet, map_pow, PowerSeries.order_pow, order_jet]

variable (P) in
@[simp] lemma order_one (i p) : (1 : Sec P).order i p = 0 := by
  rw [← order_jet, map_one, PowerSeries.order_one]

end

variable (P) in
@[simp] lemma order_zero (i p) : (0 : Sec P).order i p = ⊤ := by simp [order]

lemma min_order_le_order_add (i p) :
    min (s.order i p) (t.order i p) ≤ (s + t).order i p := by
  rw [le_order]
  intro m
  rw [slice_add, map_add]
  exact le_trans (min_le_min ((s.le_order (i := i)).mp le_rfl m)
      ((t.le_order (i := i)).mp le_rfl m))
    (PowerSeries.min_order_le_order_add ..)

@[simp] lemma order_neg (i p) : (-s).order i p = s.order i p := by
  simp [order, PowerSeries.order_neg]

lemma le_order_smul (a : 𝕂) (i p) : s.order i p ≤ (a • s).order i p := by
  rw [le_order]
  intro m
  rw [slice_smul, map_smul]
  exact le_trans ((s.le_order (i := i)).mp le_rfl m) PowerSeries.le_order_smul

lemma order_smul {a : 𝕂} (ha : a ≠ 0) (i p) : (a • s).order i p = s.order i p :=
  le_antisymm (by simpa [ha] using (a • s).le_order_smul a⁻¹ i p) (s.le_order_smul ..)

section

variable (P) [Finite ι]

lemma order_ofMon (m i p) :
    (ofMon P m).order i p = ((P i).term p (m i)).order := by
  rw [← order_jet]
  apply le_antisymm <;> apply PowerSeries.le_order <;> intro k hk
  · have h := PowerSeries.coeff_of_lt_order k hk
    rw [coeff_jet_ofMon, ← coeff_eq_zero, coeff_single] at h
    simpa using h
  · rw [coeff_jet_ofMon, PowerSeries.coeff_of_lt_order k hk, single_eq_smul, zero_smul]

@[simp] lemma order_X (i p) : (X P i).order i p = ((P i).tX p).order := by
  rw [X, order_ofMon, MMon.solo_apply_self, (P i).term_mX]

@[simp] lemma order_Y (i p) : (Y P i).order i p = ((P i).tY p).order := by
  rw [Y, order_ofMon, MMon.solo_apply_self, (P i).term_mY]

lemma order_X_of_ne {i j} (h : i ≠ j) (p) : (X P j).order i p = 0 := by
  simp [X, order_ofMon, h]

lemma order_Y_of_ne {i j} (h : i ≠ j) (p) : (Y P j).order i p = 0 := by
  simp [Y, order_ofMon, h]

end

lemma Pure.coeff_jet [Finite ι] [DecidableEq ι] {s : Sec P} {d} (hs : s.Pure d) (i p k) :
    (PowerSeries.coeff k (jet P i p s)).Pure (Function.update d i 0) := by
  rw [← s.sum_ofMon, map_sum, map_sum]
  refine pure_sum fun m hm => ?_
  rw [map_smul, PowerSeries.coeff_smul, coeff_jet_ofMon, ← hs m ((s.mem_support m).mp hm)]
  have h : Function.update (MMon.weight P m) i 0 =
      MMon.weight P (MMon.put P m i (P i).mOne) := by
    funext j; rcases eq_or_ne j i with rfl | h
    · simp [MMon.weight_apply]
    · simp [MMon.weight_apply, h]
  rw [h]
  exact (pure_single _ _ _).smul _

end Sec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
