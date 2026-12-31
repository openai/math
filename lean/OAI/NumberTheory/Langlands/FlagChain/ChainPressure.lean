module

public import OAI.NumberTheory.Langlands.FlagChain
public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
public import OAI.NumberTheory.Langlands.Degree.DegreeProfit

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Pressure at prices on a chain

For variation estimates, Paper 2.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FlagChain

variable {L : Type*} [CompleteLattice L] [Ranked L] {n : ℕ}
  (C : FlagChain L n) (D : Degree L) (p q : Fin n → ℝ)

/-- Cost of a cut, given prices per unit of rank on the chain grades. -/
def charge (x : L) : ℝ :=
  ∑ i, p i * rk (RankIcc.cut (C.le i) x)

/-- Best degree net of cost. -/
def pressure : ℝ :=
  (⨆ x, D x - ↑(C.charge p x)).toReal

theorem charge_bot : C.charge p ⊥ = 0 := by
  simp [charge, C.rk_cut_cell]

set_option backward.isDefEq.respectTransparency.types false in
theorem charge_top : C.charge p ⊤ = ∑ i, p i * C.mass i := by
  simp [charge, C.rk_cut_cell, mass]

theorem charge_const [CutOK L] (s) (x) : C.charge (fun _ => s) x = s * rk x := by
  simp only [charge, ← Finset.mul_sum, C.sum_rk_cut]

theorem pressure_const [CutOK L] (s) : C.pressure D (fun _ => s) = D.profit s := by
  simp only [pressure, charge_const]; rfl

private lemma cell_nonneg (i : Fin n) (x : L) :
    0 ≤ rk (RankIcc.cut (C.le i) x) := by
  rw [C.rk_cut_cell]
  exact sub_nonneg.mpr (rk_mono (inf_le_inf_left _ (C.le i)))

theorem charge_sub_le (x) :
    C.charge p x - C.charge q x ≤ ∑ i, max (p i - q i) 0 * C.mass i := by
  rw [charge, charge, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul, ← C.rk_top_cell]
  exact mul_le_mul (le_max_left ..) (rk_mono le_top) (cell_nonneg ..) (le_max_right ..)

theorem coe_pressure :
    (C.pressure D p : EReal) = ⨆ x, D x - ↑(C.charge p x) := by
  obtain ⟨b,hb⟩ := D.bounded
  apply EReal.coe_toReal
  · refine ne_top_of_le_ne_top (EReal.coe_ne_top
      (b + ∑ i, max (0 - p i) 0 * C.mass i)) (iSup_le fun x => ?_)
    rw [EReal.coe_add, sub_eq_add_neg, ← EReal.coe_neg]
    exact add_le_add (hb _) (EReal.coe_le_coe_iff.mpr (by
      simpa [charge] using C.charge_sub_le 0 p x))
  · exact ne_bot_of_le_ne_bot (by simp [charge_bot]) (le_iSup _ (⊥ : L))

theorem le_pressure (x : L) :
    D x - ↑(C.charge p x) ≤ (C.pressure D p : EReal) := by
  rw [coe_pressure]; exact le_iSup (fun x => D x - ↑(C.charge p x)) x

theorem le_pressure_real {x : L} (hx : D x ≠ ⊥) :
    (D x).toReal - C.charge p x ≤ C.pressure D p := by
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_sub, EReal.coe_toReal (D.ne_top _) hx]
  exact C.le_pressure ..

theorem pressure_le_real {b : ℝ} (h : ∀ x, D x ≠ ⊥ → (D x).toReal - C.charge p x ≤ b) :
    C.pressure D p ≤ b := by
  rw [← EReal.coe_le_coe_iff, coe_pressure]
  refine iSup_le fun x => ?_
  by_cases hx : D x = ⊥
  · simp [hx]
  · simpa only [EReal.coe_sub, EReal.coe_toReal (D.ne_top _) hx] using
      EReal.coe_le_coe_iff.mpr (h x hx)

theorem pressure_nonneg : 0 ≤ C.pressure D p := by
  simpa [charge_bot] using C.le_pressure_real D p (x := ⊥) (by simp)

theorem pressure_sub_le :
    C.pressure D p - C.pressure D q ≤ ∑ i, max (q i - p i) 0 * C.mass i := by
  rw [sub_le_iff_le_add]
  refine C.pressure_le_real D p (fun x hx => ?_)
  linarith [C.le_pressure_real D q hx, C.charge_sub_le q p x]

theorem pressure_antitone : Antitone (C.pressure D) := by
  intro p q h
  refine sub_nonpos.mp ((C.pressure_sub_le D q p).trans ?_)
  simp [fun i => max_eq_right (sub_nonpos.mpr (h i))]

theorem continuous_pressure : Continuous (C.pressure D) := by
  rw [continuous_iff_continuousAt]
  intro p
  have aux (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (e : f p = C.pressure D p) :
      Filter.Tendsto f (nhds p) (nhds (C.pressure D p)) := e ▸ hf.continuousAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun q => sub_le_comm.mp (C.pressure_sub_le D p q))
    (fun q => sub_le_iff_le_add.mp (C.pressure_sub_le D q p))
  all_goals
    apply aux
    · first | refine continuous_const.sub ?_ | refine Continuous.add ?_ continuous_const
      apply continuous_finsetSum
      intros
      refine (Continuous.max ?_ continuous_const).mul continuous_const
      apply Continuous.sub
      all_goals first | exact continuous_apply _ | exact continuous_const
    · simp

theorem charge_add (x) : C.charge (p+q) x = C.charge p x + C.charge q x := by
  simp [charge, add_mul, Finset.sum_add_distrib]

theorem charge_mono (hp : 0 ≤ p) : Monotone (C.charge p) :=
  fun _ _ h => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (rk_mono (RankIcc.cut_mono _ h)) (hp i)

/-- Cost as total price minus bonuses for intersection with earlier endpoints. -/
theorem charge_steps [CutOK L] {n : ℕ} (C : FlagChain L (n+1)) (p : Fin (n+1) → ℝ) (x : L) :
    C.charge p x = p (Fin.last _) * rk x -
      ∑ i : Fin n, (p i.succ - p i.castSucc) * rk (x ⊓ C.hi i.castSucc) := by
  simp_rw [charge, C.rk_cut_cell, mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun i => p i * rk (x ⊓ C.hi i)),
    Fin.sum_univ_succ (fun i => p i * rk (x ⊓ C.lo i)),
    show C.hi (Fin.last _) = ⊤ from C.cut_last,
    show C.lo 0 = ⊥ from C.cut_zero]
  simp_rw [show ∀ i : Fin n, C.lo i.succ = C.hi i.castSucc from fun _ => rfl]
  rw [inf_top_eq, inf_bot_eq, rk_bot, mul_zero, zero_add]
  ring

private lemma rk_inf_supermod (x y z : L) :
    rk (x ⊓ z) + rk (y ⊓ z) ≤ rk ((x ⊔ y) ⊓ z) + rk ((x ⊓ y) ⊓ z) := by
  rw [← rk_sup_add_rk_inf]
  refine add_le_add (rk_mono (sup_le (inf_le_inf_right _ le_sup_left)
    (inf_le_inf_right _ le_sup_right))) (rk_mono ?_)
  exact le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_left.trans inf_le_right)

theorem charge_submod [CutOK L] (hp : Monotone p) (x y : L) :
    C.charge p (x ⊔ y) + C.charge p (x ⊓ y) ≤ C.charge p x + C.charge p y := by
  cases n with
  | zero => simp [charge]
  | succ n =>
    simp_rw [charge_steps]
    rw [sub_add_sub_comm, sub_add_sub_comm (_ * rk x), ← mul_add, ← mul_add,
      rk_sup_add_rk_inf, sub_le_sub_iff_left,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (rk_inf_supermod ..)
      (sub_nonneg.mpr (hp (show i.castSucc ≤ i.succ from Nat.le_succ _)))

private lemma smod_real {x y : L} (hx : D x ≠ ⊥) (hy : D y ≠ ⊥) :
    (D x).toReal + (D y).toReal ≤ (D (x ⊔ y)).toReal + (D (x ⊓ y)).toReal := by
  obtain ⟨hs,hi⟩ := D.finite_sup_inf hx hy
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, D.coe_of_ne_bot hx,
    D.coe_of_ne_bot hy, D.coe_of_ne_bot hs, D.coe_of_ne_bot hi]
  exact D.supermod ..

/-- Raising some prices hurts less if other prices have been raised. -/
theorem pressure_increasing_differences [CutOK L]
    (hp : Monotone p) {a b : Fin n → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C.pressure D (p+a) + C.pressure D (p+b) ≤
      C.pressure D p + C.pressure D (p+a+b) := by
  rw [← le_sub_iff_add_le]
  apply C.pressure_le_real
  intro x hx
  rw [le_sub_comm]
  apply C.pressure_le_real
  intro y hy
  obtain ⟨hs,hi⟩ := D.finite_sup_inf hx hy
  have h := C.le_pressure_real D (p+a+b) hi
  rw [charge_add,charge_add] at h
  rw [charge_add,charge_add]
  linarith [C.le_pressure_real D p hs, C.charge_submod p hp x y,
    C.charge_mono a ha (show x ⊓ y ≤ x from inf_le_left),
    C.charge_mono b hb (show x ⊓ y ≤ y from inf_le_right), smod_real D hx hy]

theorem pressure_le_slices [CutOK L] (h : ∀ j, D (C.cut j) ≠ ⊥) :
    C.pressure D p ≤ ∑ i,
      (D.slice (C.le i) (h _) (h _)).profit (p i) := by
  apply C.pressure_le_real
  intro x hx
  have v (j) : D (x ⊓ C.cut j) ≠ ⊥ := (D.finite_sup_inf hx (h j)).2
  have e := C.sum_sub (fun a => (D (x ⊓ a)).toReal)
  rw [inf_bot_eq, inf_top_eq, D.bot, EReal.toReal_zero, sub_zero] at e
  rw [← e, charge, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi : D (x ⊓ C.hi i) ≠ ⊥ := v _
  have lo : D (C.lo i) ≠ ⊥ := h _
  have hs := smod_real D hi lo
  rw [inf_assoc, inf_eq_right.mpr (C.le i)] at hs
  apply le_trans (b := (D (x ⊓ C.hi i ⊔ C.lo i)).toReal - (D (C.lo i)).toReal -
      p i * rk (RankIcc.cut (C.le i) x)) (by linarith only [hs])
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_sub,EReal.coe_sub,D.coe_of_ne_bot lo,
    D.coe_of_ne_bot (D.finite_sup_inf hi lo).1]
  exact Degree.net_le_profit (D.slice (C.le i) (h _) (h _)) (p i) (RankIcc.cut (C.le i) x)

theorem charge_grade (i : Fin n) (x : C.Cell i) :
    C.charge p x.val =
      (∑ j, if j < i then p j * C.mass j else 0) + p i * rk x := by
  have : p i * rk x = ∑ j, if j = i then p i * rk x else 0 := by simp
  rw [this, ← Finset.sum_add_distrib]
  unfold charge
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with h|h|h
  · have hx := (C.hi_le_lo h).trans x.lower
    rw [ite_eq_left h, ite_eq_right h.ne, C.rk_cut_cell, inf_eq_right.mpr hx,
      inf_eq_right.mpr ((C.le j).trans hx), mass, add_zero]
  · subst j; rw [RankIcc.cut_val, ite_eq_left rfl, ite_eq_right (lt_irrefl _), zero_add]
  · have hx := x.upper.trans (C.hi_le_lo h)
    rw [ite_eq_right h.not_gt, ite_eq_right h.ne', C.rk_cut_cell, inf_eq_left.mpr hx,
      inf_eq_left.mpr (hx.trans (C.le j)), sub_self, mul_zero, add_zero]

lemma tally {A : Type*} [AddCommGroup A] (v : Fin (n+1) → A) (k : Fin (n+1)) :
    (∑ i : Fin n, if i.castSucc < k then v i.succ - v i.castSucc else 0) = v k - v 0 := by
  convert sum_sub_succ (fun j => v (min j k)) using 1
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rw [min_eq_left (show i.succ ≤ k from h), min_eq_left h.le]
    · have he := not_lt.mp h
      rw [min_eq_right (he.trans Fin.castSucc_lt_succ.le), min_eq_right he, sub_self]
  · simp [min_eq_right (Fin.le_last k)]

theorem slice_le_pressure [CutOK L] (h : ∀ j, D (C.cut j) ≠ ⊥) (i : Fin n) :
    (∑ j, if j < i then (D.slice (C.le j) (h _) (h _)).total - p j * C.mass j else 0) +
      (D.slice (C.le i) (h _) (h _)).profit (p i) ≤ C.pressure D p := by
  have e := tally (fun k => (D (C.cut k)).toReal) i.castSucc
  simp only [Fin.castSucc_lt_castSucc_iff, cut_zero, D.bot, EReal.toReal_zero, sub_zero] at e
  have f : _ = _ := Finset.sum_sub_distrib (s := Finset.univ)
    (f := fun j => if j < i then (D (C.hi j)).toReal - (D (C.lo j)).toReal else 0)
    (g := fun j => if j < i then p j * C.mass j else 0)
  change (∑ j, if j < i then (D (C.hi j)).toReal - (D (C.lo j)).toReal else 0) =
    (D (C.lo i)).toReal at e
  rw [e] at f
  refine le_trans (add_le_add (Eq.le (Eq.trans ?_ f)) le_rfl) ?_
  · apply Finset.sum_congr rfl
    intro j _
    erw [Degree.total_slice]
    split_ifs <;> simp
  rw [← le_sub_iff_add_le']
  apply Degree.profit_le
  intro x
  erw [Degree.net,Degree.slice_apply]
  by_cases hx : D x.val = ⊥
  · simp [hx]
  have hl : D (C.lo i) ≠ ⊥ := h _
  rw [← D.coe_of_ne_bot hx, ← D.coe_of_ne_bot hl, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
  have h' := C.le_pressure_real D p hx
  rw [C.charge_grade] at h'
  simp only [EReal.toReal_coe]
  linarith only [h']
