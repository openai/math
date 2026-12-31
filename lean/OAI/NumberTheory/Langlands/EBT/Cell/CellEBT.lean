module

public import OAI.NumberTheory.Langlands.EBT.CostEBT
public import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-! Based d₂ cells and completeness. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.EBT
variable {X : Type*} [Lattice X] [EMetricSpace X] [EBT X]

@[ext] structure Cell (o : X) where
  val : X
  same : Same val o

namespace Cell
variable {o : X} {x y : Cell o}

instance : Zero (Cell o) := ⟨⟨o, Same.refl _⟩⟩
instance : Inhabited (Cell o) := ⟨0⟩

@[simp] theorem val_zero : (0 : Cell o).val = o := rfl

theorem val_injective : Function.Injective (val (o := o)) := fun _ _ ↦ Cell.ext

instance : PartialOrder (Cell o) := PartialOrder.lift val val_injective

instance : Lattice (Cell o) where
  sup x y := ⟨_, x.same.sup y.same⟩
  inf x y := ⟨_, x.same.inf y.same⟩
  le_sup_left _ _ := le_sup_left (α := X)
  le_sup_right _ _ := le_sup_right (α := X)
  inf_le_left _ _ := inf_le_left (α := X)
  inf_le_right _ _ := inf_le_right (α := X)
  sup_le _ _ _ := sup_le (α := X)
  le_inf _ _ _ := le_inf (α := X)

@[simp] theorem val_sup (x y : Cell o) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] theorem val_inf (x y : Cell o) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] theorem val_le : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

theorem same_val (x y : Cell o) : Same x.val y.val := x.same.trans y.same.symm
theorem finite (x y : Cell o) : egap x.val y.val ≠ ∞ := (egap_finite (same_val x y).1).ne

def realGap (x y : Cell o) := (egap x.val y.val).toReal
def grade (x : Cell o) := realGap x 0 - realGap 0 x

theorem chain {z : Cell o} (h : x ≤ y) (k : y ≤ z) :
    realGap z x = realGap z y + realGap y x := by
  rw [realGap, egap_chain (val_le.mpr h) (val_le.mpr k), ENNReal.toReal_add (finite _ _) (finite _ _)]
  rfl

theorem grade_aux (h : y ≤ x) (k : y ≤ 0) :
    grade x = realGap x y - realGap 0 y := by
  rw [grade, chain (le_inf h k) inf_le_left, chain (le_inf h k) inf_le_right,
    add_sub_add_right_eq_sub]
  simp [realGap, show egap o (x.val ⊓ o) = egap o x.val by rw [inf_comm, egap_inf]]

theorem grade_sub (h : y ≤ x) : grade x - grade y = realGap x y := by
  rw [grade_aux (inf_le_left.trans h) inf_le_right,
    grade_aux inf_le_left inf_le_right, chain inf_le_left h]
  ring

instance : Ranked (Cell o) where
  rk := grade
  rk_strictMono := by
    intro x y h
    rw [← sub_pos, grade_sub h.le]
    exact ENNReal.toReal_pos (fun he ↦ h.not_ge (val_le.mp (egap_zero.mp he))) (finite _ _)
  rk_sup_add_rk_inf x y := by
    rw [← sub_eq_sub_iff_add_eq_add, grade_sub le_sup_right, grade_sub inf_le_left]
    simp [realGap]

@[simp] theorem rk_zero : rk (0 : Cell o) = 0 := sub_self _

theorem gap_eq (x y : Cell o) : gap x y = (egap x.val y.val).toReal := by
  change grade _ - grade _ = _
  rw [grade_sub inf_le_left]
  simp [realGap]

@[simp] theorem egap_val (x y : Cell o) :
    egap x.val y.val = ENNReal.ofReal (gap x y) := by rw [gap_eq, ENNReal.ofReal_toReal (finite _ _)]

theorem gap_sub_gap (x y : Cell o) : gap x y - gap y x = rk x - rk y := by
  rw [gap, gap, inf_comm x]
  ring

def lift (x : Cell o) (t : ℝ) : Cell o :=
  ⟨eshift x.val t, (same_eshift ..).trans x.same⟩

instance : BT (Cell o) where
  mass := mass X
  mass_nonneg := (mass X).coe_nonneg
  shift := lift
  shift_zero x := Cell.ext (eshift_zero _)
  shift_shift x s t := Cell.ext (eshift_add _ _ _)
  shift_mono h k := val_le.mp (eshift_mono (val_le.mpr h) k)
  integrable_gap x y := by
    simp_rw [gap_eq]
    exact integrable_toReal_of_lintegral_ne_top (meas ..).aemeasurable (same_val y x).1.ne
  rk_shift x t := by
    rw [← sub_eq_iff_eq_add', ← gap_sub_gap, gap_eq, gap_eq]
    change (egap (eshift _ t) _).toReal - (egap _ (eshift _ t)).toReal = _
    rw [egap_orbit, ← egap_eshift _ (eshift _ t) (-t), eshift_add, add_neg_cancel,
      eshift_zero, egap_orbit]
    simp [ENNReal.toReal_ofReal', ← mul_sub]

@[simp] theorem val_shift (x : Cell o) (t : ℝ) : (shift x t).val = eshift x.val t := rfl
@[simp] theorem mass_cell : BT.mass (Cell o) = mass X := rfl

instance : MetricSpace (Cell o) := BT.metricSpace _
instance : BTMetric (Cell o) := inferInstanceAs (@BTMetric _ _ _ _ (BT.metricSpace (Cell o)))

@[simp] theorem edist_val (x y : Cell o) :
    edist x.val y.val = ENNReal.ofReal (rdist x y) := by
  rw [edist_eq, egap_val, egap_val, ← ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..)]
  rfl

theorem uniform_val : UniformContinuous (val (o := o)) := by
  refine LipschitzWith.uniformContinuous (K := (√(mass X)).toNNReal) (fun x y ↦ ?_)
  rw [edist_val, edist_dist, ENNReal.ofReal, ENNReal.ofReal, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.mpr (by
    rw [← Real.toNNReal_mul (Real.sqrt_nonneg _)]
    exact Real.toNNReal_le_toNNReal (BTMetric.rdist_le_dist x y))

@[fun_prop] theorem continuous_val : Continuous (val (o := o)) := uniform_val.continuous

@[simp] theorem action_val (x y : Cell o) :
    action x.val y.val = ENNReal.ofReal (dist x y ^ 2) := by
  rw [dist_eq_d₂, d₂, Real.sq_sqrt]
  swap
  · exact mul_nonneg (by norm_num) (add_nonneg (integral_nonneg fun _ ↦ gap_nonneg ..)
      (integral_nonneg fun _ ↦ gap_nonneg ..))
  have aux (x y : Cell o) :
      ∫ t in Set.Ici 0, gap x (shift y t) = (cost x.val y.val).toReal := by
    simp_rw [gap_eq, val_shift]
    exact integral_toReal (meas ..).aemeasurable (ae_lt_top (meas ..) (same_val x y).1.ne)
  rw [aux, aux, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, add_comm,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (same_val x y).1.ne, ENNReal.ofReal_toReal (same_val x y).2.ne]
  rfl

instance [CompleteSpace X] : CompleteSpace (Cell o) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (uniform_val.comp_cauchySeq hf)
  have aux (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, action (f n).val z ≤ ENNReal.ofReal (ε ^ 2) := by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    apply action_lsc tendsto_const_nhds hz
    filter_upwards [eventually_ge_atTop N] with m hm
    change action _ (f m).val ≤ _
    rw [action_val]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hN n hn m hm).le _)
  have sz : Same z o := by
    obtain ⟨n,hn⟩ := (aux 1 zero_lt_one).exists
    exact (action_finite.mp (hn.trans_lt ENNReal.ofReal_lt_top)).symm.trans (f n).same
  let p : Cell o := ⟨z,sz⟩
  refine ⟨p, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := exists_between hε
  filter_upwards [aux δ hδ] with n hn
  change action _ p.val ≤ _ at hn
  rw [action_val, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    sq_le_sq₀ dist_nonneg hδ.le] at hn
  exact hn.trans_lt h

/-- Change of base (rank offset). -/
def rebase {p : X} (h : Same o p) : Cell o ≃o Cell p where
  toFun x := ⟨x.val, x.same.trans h⟩
  invFun x := ⟨x.val, x.same.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable {p : X}

@[simp] theorem val_rebase (h : Same o p) (x) : (rebase h x).val = x.val := rfl

@[simp] theorem rebase_shift (h : Same o p) (x) (t) :
    rebase h (shift x t) = shift (rebase h x) t := rfl

@[simp] theorem gap_rebase (h : Same o p) (x y) :
    gap (rebase h x) (rebase h y) = gap x y := by rw [gap_eq, gap_eq]; rfl

theorem isometry_rebase (h : Same o p) : Isometry (rebase h) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_d₂, dist_eq_d₂]
  simp_rw [d₂, ← rebase_shift, gap_rebase]

instance : TopologicalLattice (Cell o) := BTMetric.topologicalLattice _
instance : OrderClosedTopology (Cell o) := BTMetric.orderClosedTopology _
instance [CompleteSpace X] : RankCC (Cell o) := by exact BTMetric.rankCC _

end Cell
end OAI.NumberTheory.Langlands.EBT
