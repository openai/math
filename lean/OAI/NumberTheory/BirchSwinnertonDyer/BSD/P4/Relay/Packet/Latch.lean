module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Fan.Evaluations

/-!
# The latch

The layer-top projection onto a leaf residual space, annihilating full
insertions in the optional directions. We deduce it here from spinning
the prefix contraction of the entire cube.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
open CategoryTheory Preadditive Limits
open SharedCat SplitCube

variable {C : Type*} [Category* C] [Preadditive C] (R : Packet C)
variable {I J : Relay.Face} {T : C} {i j k : ℕ}

lemma button_eq (e : Adds i I J) :
    R.split.button i J = R.unit J - R.rm e ≫ R.leaf e :=
  R.split.button_eq e

@[reassoc] lemma button_rm (i : ℕ) (e : Adds j I J) :
    R.split.button i J ≫ R.rm e = R.rm e ≫ R.split.button i I := by
  by_cases hi : i ∈ I
  · let f := Adds.of_mem hi
    obtain ⟨_,e',f'⟩ := f.swap e
    rw [R.button_eq f', R.button_eq f, sub_comp, comp_sub, R.unit_rm, R.rm_unit,
      Category.assoc, R.leaf_rm e' f' f e, R.rm_rm_assoc e' f' f e]
  rw [R.split.button_zero hi, comp_zero]
  by_cases ne : i = j
  · subst j; exact R.split.button_rm_zero e
  · rw [R.split.button_zero (fun h => hi (e.pred_mem_iff.mpr ⟨ne,h⟩)), zero_comp]

@[reassoc] lemma zip_rm (k : ℕ) (e : Adds i I J) :
    R.split.zip k J ≫ R.rm e = R.rm e ≫ R.split.zip k I := by
  induction k with
  | zero =>
    rw [zip_zero, zip_zero]
    exact (R.unit_rm e).trans (R.rm_unit e).symm
  | succ k ih =>
    rw [zip_succ, zip_succ, Category.assoc, R.button_rm, ← Category.assoc, ih, Category.assoc]

@[reassoc] lemma zip_rm_zero (e : Adds i I J) (hi : i < k) :
    R.split.zip k J ≫ R.rm e = 0 := by
  rw [R.zip_rm, R.split.zip_missing (fun s => e.notMem (s (Finset.mem_range.mpr hi))),
    comp_zero]

@[reassoc] lemma zip_fault (k : ℕ) (J : Relay.Face) :
    R.split.zip k J ≫ R.fault k J = 0 := by
  rw [fault, comp_neg, comp_sum, Finset.sum_eq_zero, neg_zero]
  intro i hi
  split
  · rw [R.zip_rm_assoc, R.zip_rm_zero_assoc _ (Finset.mem_range.mp hi), zero_comp]
  · rw [comp_zero]

lemma eval_prefixProj (k : ℕ) (I : Relay.Face) :
    (prefixProj I k).eval R = R.split.zip k I := by
  induction k with
  | zero =>
    rw [prefixProj, zip_zero]
    exact Fan.eval_unitFan ..
  | succ k ih =>
    rw [prefixProj, zip_succ]
    split
    · rename_i h
      simp only [Fan.eval_comp, Fan.eval_sub, Fan.eval_unitFan, Fan.eval_leaf, Fan.eval_rm,
        ih, R.button_eq (.of_mem h)]
    · rw [R.split.button_zero ‹_›, comp_zero, Fan.eval_zero]

variable (n : ℤ)

/-- Layer leaf projection (before switches). -/
def pre : R.lane n ⟶ R.lane n := R.split.zip (n.toNat-1) (initial n)

/-- Iteration error. -/
def error : R.lane n ⟶ R.lane n := R.fault (n.toNat-1) (initial n)

def approx (l : ℕ) : R.lane n ⟶ R.lane n := (Recipe.approx n l).eval R

lemma eval_pre : (Recipe.pre n).eval R = R.pre n := R.eval_prefixProj ..

lemma eval_error : (Recipe.error n).eval R = R.error n := by
  rw [Recipe.error, error, fault, Fan.eval_neg, Fan.eval_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · simp only [Fan.eval_comp, Fan.eval_rm, Fan.eval_swap, eval_prefixProj]
  · rw [Fan.eval_zero]

@[reassoc] lemma pre_error : R.pre n ≫ R.error n = 0 := R.zip_fault ..

@[reassoc] lemma pre_idem : R.pre n ≫ R.pre n = R.pre n := R.split.zip_idem ..

@[reassoc] lemma unit_pre : R.unit (initial n) ≫ R.pre n = R.pre n :=
  R.split.u_zip ..

lemma approx_zero : R.approx n 0 = 0 := by rw [approx, Recipe.approx, Fan.eval_zero]

lemma approx_succ (l : ℕ) :
    R.approx n (l+1) = R.pre n + R.error n ≫ R.approx n l := by
  rw [approx, Recipe.approx, Fan.eval_add, eval_pre, Fan.eval_comp, eval_error]
  rfl

@[reassoc] lemma pre_approx_succ (l : ℕ) :
    R.pre n ≫ R.approx n (l+1) = R.pre n := by
  rw [approx_succ, comp_add, pre_idem, pre_error_assoc, zero_comp, add_zero]

@[reassoc] lemma approx_pre (l : ℕ) :
    R.approx n l ≫ R.pre n = R.approx n l := by
  induction l with
  | zero => rw [approx_zero, zero_comp]
  | succ l ih => rw [approx_succ, add_comp, pre_idem, Category.assoc, ih]

@[reassoc] lemma approx_error (l : ℕ) :
    R.approx n l ≫ R.error n = 0 := by
  rw [← R.approx_pre, Category.assoc, pre_error, comp_zero]

@[reassoc] lemma unit_error : R.unit (initial n) ≫ R.error n = R.error n :=
  R.unit_fault ..

@[reassoc] lemma error_unit : R.error n ≫ R.unit (initial n) = R.error n := by
  rw [← R.eval_error, Fan.eval_unit]

def errPow : ℕ → (R.lane n ⟶ R.lane n)
  | 0 => R.unit (initial n)
  | l+1 => errPow l ≫ R.error n

lemma errPow_zero : R.errPow n 0 = R.unit (initial n) := by rw [errPow]

lemma errPow_succ (l : ℕ) : R.errPow n (l+1) = R.errPow n l ≫ R.error n := by rw [errPow]

lemma errPow_succ' (l : ℕ) : R.errPow n (l+1) = R.error n ≫ R.errPow n l := by
  induction l with
  | zero => rw [errPow_succ, errPow_zero, unit_error, error_unit]
  | succ l ih =>
    calc
      _ = (R.error n ≫ R.errPow n l) ≫ R.error n := by rw [errPow_succ, ih]
      _ = _ := by rw [errPow_succ, Category.assoc]

lemma approx_diff (l : ℕ) :
    R.approx n (l+1) - R.approx n l = R.errPow n l ≫ R.pre n := by
  induction l with
  | zero => rw [approx_succ, approx_zero, comp_zero, add_zero, sub_zero, errPow_zero, unit_pre]
  | succ l ih =>
    calc
      _ = R.error n ≫ (R.approx n (l+1) - R.approx n l) := by
        rw [approx_succ, approx_succ, add_sub_add_left_eq_sub, comp_sub]
      _ = _ := by rw [ih, errPow_succ', Category.assoc]

lemma subtop : Finset.range (n.toNat-1) ⊆ initial n :=
  Finset.range_mono (Nat.sub_le ..)

lemma spin_top (x : Vec R.X T) (hx : R.act x = x) (l : ℕ) :
    R.spin (n.toNat-1) l x (initial n) =
      x (initial n) ≫ (R.approx n l + R.errPow n l) := by
  induction l with
  | zero =>
    rw [spin_zero, approx_zero, zero_add, errPow_zero]
    exact (congrFun hx (initial n)).symm
  | succ l ih =>
    rw [spin_succ, R.turn_top _ (subtop n), ih, Category.assoc]
    congr 1
    change _ ≫ (R.pre n + R.error n) = _
    rw [add_comp, comp_add, comp_add, approx_pre, approx_error, add_zero, ← R.approx_diff,
      ← add_assoc, add_sub_cancel, errPow_succ]

lemma errPow_deep {s : Scale} (w : R.Window s.lo s.hi) (l : ℕ) :
    R.Deep (.low s n.toNat (n.toNat-1)) l (R.errPow n l) := by
  induction l with
  | zero =>
    rw [errPow_zero]
    by_cases hn : n ≤ 0
    · rw [R.unit_eq_zero hn]
      exact Inside.zero
    refine Deep.low id (fun h => ?_) (R.unit_idem _)
    have hc := Finset.card_le_card h
    simp only [initial_card, Finset.card_range, Gauge.low] at hc
    omega
  | succ l ih =>
    rw [errPow_succ]
    exact ih.fault w (initial_card _).le

lemma errPow_fuel {s : Scale} (f : R.FitsRange s) {l : ℕ} (hl : Recipe.fuel s n ≤ l) :
    R.errPow n l = 0 :=
  (R.errPow_deep n f.window l).vanish (initial_card _).le hl f

lemma approx_fuel {s : Scale} (f : R.FitsRange s) {l : ℕ} (hl : Recipe.fuel s n ≤ l) :
    R.approx n l = R.latch s n := by
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    rw [← ih, ← sub_eq_zero, approx_diff, R.errPow_fuel _ f h, zero_comp]

lemma spin_fuel {s : Scale} (f : R.FitsRange s) (x : Vec R.X T) (hx : R.act x = x) :
    R.spin (n.toNat-1) (Recipe.fuel s n) x (initial n) = x (initial n) ≫ R.latch s n := by
  rw [spin_top R n x hx, R.errPow_fuel _ f le_rfl, add_zero]
  rfl


/-! ### Latch identities -/

variable {n} {s : Scale}

lemma fuel_pos (s : Scale) (n : ℤ) : 0 < Recipe.fuel s n :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

section
variable (s n)

@[reassoc] lemma latch_pre : R.latch s n ≫ R.pre n = R.latch s n := R.approx_pre ..

@[reassoc] lemma pre_latch : R.pre n ≫ R.latch s n = R.pre n := by
  change R.pre n ≫ R.approx n (Recipe.fuel s n) = _
  obtain ⟨l, e⟩ := Nat.exists_eq_succ_of_ne_zero (fuel_pos s n).ne'
  rw [e, pre_approx_succ]

@[reassoc] lemma latch_idem : R.latch s n ≫ R.latch s n = R.latch s n := by
  calc
    _ = R.latch s n ≫ R.pre n ≫ R.latch s n := by rw [latch_pre_assoc]
    _ = _ := by rw [pre_latch, latch_pre]

@[reassoc] lemma unit_latch : R.unit (initial n) ≫ R.latch s n = R.latch s n :=
  Fan.unit_eval R _

@[reassoc] lemma latch_unit : R.latch s n ≫ R.unit (initial n) = R.latch s n :=
  Fan.eval_unit R _

end

lemma latch_eq (f : R.FitsRange s) (n : ℤ) :
    R.latch s n = R.pre n + R.error n ≫ R.latch s n := by
  calc
    _ = R.approx n (Recipe.fuel s n + 1) := (R.approx_fuel _ f (Nat.le_succ _)).symm
    _ = _ := R.approx_succ ..

private def oneFace (I : Relay.Face) : Vec R.X (R.X I) :=
  Pi.single I (R.unit I)

private lemma oneFace_self (I : Relay.Face) : R.oneFace I I = R.unit I :=
  Pi.single_eq_same ..

private lemma oneFace_ne (h : J ≠ I) : R.oneFace I J = 0 :=
  Pi.single_eq_of_ne h _

private lemma act_oneFace (I : Relay.Face) : R.act (R.oneFace I) = R.oneFace I := by
  funext J
  rw [diag_apply]
  by_cases h : J = I
  · subst J; rw [oneFace_self, R.unit_idem]
  · rw [R.oneFace_ne h, zero_comp]

private lemma diff_oneFace (e : Adds i I J) :
    R.diff (R.oneFace I) J = Cube.sign i I • R.ins e := by
  rw [D_apply, Finset.sum_eq_single i]
  · rw [up_eq _ _ e, oneFace_self, R.unit_ins]
  · intro j hj ne
    have h : J.erase j ≠ I := by
      rintro rfl
      exact ne ((Adds.of_mem hj).index_unique e)
    rw [up_eq _ _ (.of_mem hj), R.oneFace_ne h, zero_comp, smul_zero]
  · exact fun h => (h e.mem).elim

lemma latch_universal (f : R.FitsRange s) (B : R.lane n ⟶ T)
    (hB : R.unit (initial n) ≫ B = B)
    (h : ∀ {I j} (e : Adds j I (initial n)), (j : ℤ) < n-1 → R.ins e ≫ B = 0) :
    R.latch s n ≫ B = B := by
  have e := R.spin_universal (R.oneFace (initial n)) (Recipe.fuel s n) (subtop n) B hB
    (fun e hj => h e (by omega))
  rwa [R.spin_fuel n f _ (R.act_oneFace _), oneFace_self, unit_latch, hB] at e

@[reassoc] lemma ins_latch (f : R.FitsRange s) (e : Adds i I (initial n)) (hi : (i : ℤ) < n-1) :
    R.ins e ≫ R.latch s n = 0 := by
  set k := n.toNat-1
  have he : (k : ℤ)+1 = n := by omega
  have ne : initial k ≠ I := by
    rintro rfl
    exact e.notMem (mem_initial.mpr (by omega))
  have eq : Cube.sign i I • (R.ins e ≫ R.latch s n) = 0 := by
    rw [← zsmul_comp, ← R.diff_oneFace e,
      ← R.spin_fuel n f _ (R.act_diff _), ← R.diff_spin, D_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    let e' := Adds.of_mem hj
    have hz : R.spin k (Recipe.fuel s n) (R.oneFace I) ((initial n).erase j) = 0 := by
      rw [show Recipe.fuel s n = Recipe.fuel s (k+1) from by rw [he]]
      refine spin_fuel_vanish f (R.act_oneFace _) (R.oneFace_ne ne) ?_
      have := e'.card_eq
      rw [initial_card] at this
      omega
    rw [up_eq _ _ e', hz, zero_comp, smul_zero]
  have eq' := congrArg (Cube.sign i I • ·) eq
  simpa only [← mul_smul, sign_self, one_smul, smul_zero] using eq'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet
