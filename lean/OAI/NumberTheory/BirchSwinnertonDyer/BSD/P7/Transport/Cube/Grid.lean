module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Cube

open Filter Finset MeasureTheory
open scoped Topology

def rep (p : UnitAddCircle) : ℝ := AddCircle.measurableEquivIco 1 0 p

lemma rep_mem (p : UnitAddCircle) : rep p ∈ Set.Ico 0 1 := by
  simpa [rep] using (AddCircle.measurableEquivIco 1 0 p).property

@[fun_prop]
lemma measurable_rep : Measurable rep := (AddCircle.measurableEquivIco 1 0).measurable.subtype_val

lemma coe_rep (p : UnitAddCircle) : (↑(rep p) : UnitAddCircle) = p :=
  (AddCircle.measurableEquivIco 1 0).left_inv p

lemma rep_coe {t : ℝ} (ht : t ∈ Set.Ico 0 1) : rep t = t :=
  congrArg Subtype.val ((AddCircle.measurableEquivIco 1 0).right_inv ⟨t, by simpa⟩)

scoped instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

local instance : NullSingletonClass (volume : Measure UnitAddCircle) :=
  ⟨fun p => by simpa using AddCircle.volume_closedBall 1 (x := p) 0⟩

private lemma prod_diff {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |∏ i ∈ s, x i - ∏ i ∈ s, y i| ≤ ∑ i ∈ s, |x i - y i| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [prod_cons, prod_cons, sum_cons]
    apply (abs_sub_le _ (y i * ∏ j ∈ s, x j) _).trans
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_prod]
    exact add_le_add
      (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hx i)))
      ((mul_le_of_le_one_left (abs_nonneg _) (hy i)).trans ih)

/-- Coordinate choice and steepness. -/
structure Grid (M d : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] [Fintype d] where
  e : M ≃L[ℝ] (d → ℝ)
  n : ℕ
  pos : 0 < n

namespace Grid

variable {M d : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [Fintype d] (g : Grid M d)

def shape (t : ℝ) := 1 - (2*t-1)^(2*g.n)

private lemma shape_zero : g.shape 0 = 0 := by simp [shape, (even_two_mul g.n).neg_one_pow]
private lemma shape_one : g.shape 1 = 0 := by norm_num [shape]

private lemma unit_abs {t : ℝ} (ht : t ∈ Set.Icc 0 1) : |2*t-1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [ht.1,ht.2]

private lemma shape_mem {t : ℝ} (ht : t ∈ Set.Icc 0 1) : g.shape t ∈ Set.Icc 0 1 := by
  unfold shape
  rw [← (even_two_mul g.n).pow_abs]
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) (unit_abs ht)), sub_le_self _ (by positivity)⟩

private lemma shape_diff {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    |g.shape x - g.shape y| ≤ 4*g.n*|x-y| := by
  rw [abs_sub_comm, shape, shape, sub_sub_sub_cancel_left]
  have h := prod_diff (range (2*g.n)) (fun _ => 2*x-1) (fun _ => 2*y-1)
    (fun _ => unit_abs hx) (fun _ => unit_abs hy)
  rw [prod_const, prod_const, sum_const, card_range, nsmul_eq_mul,
    sub_sub_sub_cancel_right, ← mul_sub, abs_mul] at h
  push_cast at h
  apply h.trans
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (by ring)

private lemma shape_ae (z : ℝ) : ∀ᵐ p : UnitAddCircle, g.shape (rep p) ≠ z := by
  have ae_ne (r : ℝ) : ∀ᵐ p : UnitAddCircle, rep p ≠ r := by
    have : ∀ᵐ p : UnitAddCircle, p ≠ r := by simp [ae_iff]
    exact this.mono (fun p hp he => hp ((coe_rep p).symm.trans (congrArg _ he)))
  by_cases h : ∃ r, g.shape r = z
  swap
  · exact .of_forall fun _ he => h ⟨_,he⟩
  obtain ⟨r,rfl⟩ := h
  filter_upwards [ae_ne r, ae_ne (1-r)] with p hp hp' he
  have hn : 2*g.n ≠ 0 := by have := g.pos; omega
  rw [shape, shape, sub_right_inj, ← (even_two_mul g.n).pow_abs,
    ← (even_two_mul g.n).pow_abs (2*r-1), pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hn,
    abs_eq_abs] at he
  exact he.elim (fun e => hp (by linarith)) (fun e => hp' (by linarith))

private lemma shape_deficit :
    ∫ p : UnitAddCircle, (1 - g.shape (rep p)) = (1:ℝ) / (2*g.n+1) := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  let F (x : ℝ) := (2*x-1)^(2*g.n+1) / (2*(2*g.n+1))
  have der (x : ℝ) : HasDerivAt F ((2*x-1)^(2*g.n)) x := by
    convert! ((((hasDerivAt_id' x).const_mul 2).sub_const 1).pow (2*g.n+1)).div_const (2*(2*g.n+1)) using 1
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  calc
    _ = ∫ x : ℝ in 0..1, (2*x-1)^(2*g.n) := by
      refine intervalIntegral.integral_congr_uIoo fun x hx => ?_
      rw [Set.uIoo_of_le zero_le_one] at hx
      rw [rep_coe ⟨hx.1.le,hx.2⟩, shape, sub_sub_cancel]
    _ = F 1 - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = _ := by
      norm_num [F, pow_succ, (even_two_mul g.n).neg_one_pow]
      field_simp
      norm_num

variable (p : d → UnitAddCircle) (x : M)

/-- Phase shift corresponding to translating the grid (the input `p` in
`frac` uses the sign convention `frac x = e(x) + p mod 1`). -/
def shift : d → UnitAddCircle := fun i => -(↑(g.e x i) : UnitAddCircle)
def frac : d → ℝ := fun i => rep (↑(g.e x i) + p i)
/-- Lower corner of the cell containing x. -/
def corner := x - g.e.symm (g.frac p x)
def bump := ∏ i, g.shape (g.frac p x i)

private lemma frac_mem (i : d) : g.frac p x i ∈ Set.Icc 0 1 := Set.Ico_subset_Icc_self (rep_mem _)

@[fun_prop] lemma measurable_corner [MeasurableSpace M] [BorelSpace M] :
    Measurable (fun q => g.corner q x) := by
  unfold corner frac
  fun_prop

@[fun_prop] lemma measurable_bump : Measurable (fun q => g.bump q x) := by
  unfold bump frac shape
  fun_prop

lemma bump_mem : g.bump p x ∈ Set.Icc 0 1 := by
  have h i := g.shape_mem (g.frac_mem p x i)
  exact ⟨prod_nonneg (fun i _ => (h i).1),
    prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

private lemma frac_shift (c : M) :
    g.frac (p + g.shift c) (x+c) = g.frac p x := by
  funext i
  simp only [frac, shift, map_add, Pi.add_apply, AddCircle.coe_add]
  congr 1
  abel

lemma corner_shift (c : M) : g.corner (p + g.shift c) (x+c) = g.corner p x + c := by
  rw [corner, frac_shift, corner]
  abel

lemma bump_shift (c : M) : g.bump (p + g.shift c) (x+c) = g.bump p x := by
  unfold bump
  rw [frac_shift]

private lemma frac_eq : g.frac p x = g.e (x - g.corner p x) := by
  rw [corner, sub_sub_cancel, g.e.apply_symm_apply]

lemma corner_close : ‖g.corner p x - x‖ ≤ ‖g.e.symm.toContinuousLinearMap‖ := by
  rw [norm_sub_rev, corner, sub_sub_cancel]
  apply (g.e.symm.toContinuousLinearMap.le_opNorm _).trans
  refine mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
  rw [Real.norm_of_nonneg (g.frac_mem p x i).1]
  exact (g.frac_mem p x i).2

private lemma same_corner {y : M} (h : ∀ i, g.e (y - g.corner p x) i ∈ Set.Ico 0 1) :
    g.corner p y = g.corner p x := by
  have eq : g.frac p y = g.e (y - g.corner p x) := by
    funext i
    rw [frac, ← rep_coe (h i)]
    congr 1
    rw [show y - g.corner p x = y - x + (x - g.corner p x) by abel, map_add, ← frac_eq,
      map_sub, Pi.add_apply, Pi.sub_apply, AddCircle.coe_add, AddCircle.coe_sub, frac, coe_rep]
    abel
  rw [corner, eq, g.e.symm_apply_apply, sub_sub_cancel]

/- Lipschitz bounds, extending from each cell by zero. -/

private abbrev clip := Set.projIcc (0:ℝ) 1 zero_le_one

private lemma shape_abs {t : ℝ} (ht : t ∈ Set.Icc 0 1) : |g.shape t| ≤ 1 := by
  rw [abs_of_nonneg (g.shape_mem ht).1]
  exact (g.shape_mem ht).2

def lip : ℝ := (Fintype.card d) * (4*g.n) * ‖g.e.toContinuousLinearMap‖

lemma lip_nonneg : 0 ≤ g.lip := by unfold lip; positivity

lemma cell_lip [DecidableEq M] (y : M) :
    g.bump p x - (if g.corner p y = g.corner p x then g.bump p y else 0)
      ≤ g.lip * dist x y := by
  let c := g.corner p x
  let t := g.e (y-c)
  have eq : ∏ i, g.shape (clip (t i)) =
      if g.corner p y = g.corner p x then g.bump p y else 0 := by
    split
    next he =>
      have : t = g.frac p y := by rw [frac_eq, he]
      rw [this]
      refine prod_congr rfl (fun i _ => ?_)
      rw [clip, Set.projIcc_of_mem _ (g.frac_mem p y i)]
    next he =>
      obtain ⟨i,hi⟩ : ∃ i, t i ∉ Set.Ico 0 1 :=
        not_forall.mp (fun h => he (g.same_corner p x h))
      apply prod_eq_zero (mem_univ i)
      rw [clip]
      rcases lt_or_ge (t i) 0 with lo | lo
      · rw [Set.projIcc_of_le_left _ lo.le]; exact shape_zero g
      · rw [Set.projIcc_of_right_le _ (le_of_not_gt fun up => hi ⟨lo,up⟩)]
        exact shape_one g
  rw [← eq, bump]
  refine (le_abs_self _).trans ((prod_diff _ _ _
    (fun i => g.shape_abs (g.frac_mem p x i))
    (fun i => g.shape_abs (clip (t i)).property)).trans ?_)
  rw [lip, mul_assoc, mul_assoc, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum (fun i _ => (g.shape_diff (g.frac_mem p x i) (clip (t i)).property).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have h := (LipschitzWith.projIcc zero_le_one).dist_le_mul (g.frac p x i) (t i)
  rw [Set.projIcc_of_mem _ (g.frac_mem p x i), NNReal.coe_one, one_mul] at h
  rw [← Real.dist_eq]
  apply h.trans
  rw [frac_eq, dist_eq_norm, dist_eq_norm]
  change ‖(g.e (x-c) - g.e (y-c)) i‖ ≤ _
  rw [← map_sub, sub_sub_sub_cancel_right]
  exact (norm_le_pi_norm _ _).trans (g.e.toContinuousLinearMap.le_opNorm _)

lemma bump_lip : LipschitzWith ⟨g.lip,g.lip_nonneg⟩ (g.bump p) := by
  classical
  have h (x y : M) : g.bump p x - g.bump p y ≤ g.lip * dist x y :=
    le_trans (sub_le_sub_left (by split; exact le_rfl; exact (g.bump_mem p y).1) _) (g.cell_lip p x y)
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h x y, by rw [dist_comm]; exact h y x⟩

lemma eventually_corner (h : g.bump p x ≠ 0) : ∀ᶠ y in 𝓝 x, g.corner p y = g.corner p x := by
  classical
  have hc : Continuous (fun y => g.lip * dist x y) := by fun_prop
  have hlt : g.lip * dist x x < g.bump p x := by simpa using (g.bump_mem p x).1.lt_of_ne h.symm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
  by_contra ne
  have := g.cell_lip p x y
  rw [_root_.ite_eq_right ne, sub_zero] at this
  exact not_lt_of_ge this hy

lemma smoothAt (h : g.bump p x ≠ 0) : ContDiffAt ℝ 1 (g.bump p) x := by
  have hc : ContDiff ℝ 1 (fun y => ∏ i, g.shape (g.e (y - g.corner p x) i)) := by
    unfold shape
    fun_prop
  refine hc.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [g.eventually_corner p x h] with y hy
  rw [bump, frac_eq, hy]

/- Deficit and atomlessness. -/

private lemma shape_int (i : d) :
    Integrable (fun q => g.shape (g.frac q x i)) := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1
    (Eventually.of_forall fun q => g.shape_abs (g.frac_mem q x i))
  unfold shape frac
  fun_prop

lemma integral_preserving {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure S} {ν : Measure T} {f : S → T} (h : MeasurePreserving f μ ν)
    (v : T → ℝ) (hv : Measurable v) :
    ∫ s, v (f s) ∂μ = ∫ t, v t ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hv.aestronglyMeasurable]

private lemma phase_law (i : d) : MeasurePreserving
    (fun q : d → UnitAddCircle => (↑(g.e x i) : UnitAddCircle) + q i) :=
  (measurePreserving_add_left _ _).comp (measurePreserving_eval (fun _ => volume) i)

lemma bump_int : Integrable (fun q => g.bump q x) :=
  Integrable.of_bound (g.measurable_bump x).aestronglyMeasurable 1
    (Eventually.of_forall fun q => by rw [Real.norm_of_nonneg (g.bump_mem q x).1]; exact (g.bump_mem q x).2)

def deficit : ℝ := (Fintype.card d) / (2*g.n+1)

lemma mean_deficit : ∫ q, (1 - g.bump q x) ≤ g.deficit := by
  let r i q := 1 - g.shape (g.frac q x i)
  have hr i : Integrable (r i) := (integrable_const _).sub (g.shape_int x i)
  have he i : ∫ q, r i q = (1:ℝ) / (2*g.n+1) :=
    (integral_preserving (g.phase_law x i) (fun t => 1 - g.shape (rep t))
      (by unfold shape; fun_prop)).trans g.shape_deficit
  calc
    _ ≤ ∫ q, ∑ i, r i q := by
      refine integral_mono ((integrable_const _).sub (g.bump_int x))
        (integrable_finsetSum _ (fun i _ => hr i)) (fun q => ?_)
      have h := prod_diff univ (fun _ => 1) _ (by simp)
        (fun i => g.shape_abs (g.frac_mem q x i))
      rw [prod_const_one] at h
      exact (le_abs_self _).trans (h.trans (sum_le_sum fun i _ =>
        (abs_of_nonneg (sub_nonneg.mpr (g.shape_mem (g.frac_mem q x i)).2)).le))
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hr i)]
      simp [he, deficit, div_eq_mul_inv]

private lemma ae_nonzero : ∀ᵐ q, g.bump q x ≠ 0 := by
  have h : ∀ᵐ q, ∀ i, g.shape (g.frac q x i) ≠ 0 :=
    ae_all_iff.mpr fun i => (g.phase_law x i).quasiMeasurePreserving.ae (g.shape_ae 0)
  exact h.mono fun q hq => prod_ne_zero_iff.mpr (fun i _ => hq i)

/-- Vary one phase: to prove full measure it suffices at fixed other
coordinates (Fubini on all phases and an extra shift in coordinate i). -/
private lemma vary_ae {ι S : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup S]
    [MeasureSpace S] [IsProbabilityMeasure (volume : Measure S)] [MeasurableAdd₂ S]
    [Measure.IsAddRightInvariant (volume : Measure S)]
    (i : ι) {P : (ι → S) → Prop} (hm : MeasurableSet {x | P x})
    (h : ∀ x : ι → S, ∀ᵐ t : S, P (x + (Pi.single i t : ι → S))) : ∀ᵐ x : ι → S, P x := by
  have hs : Measurable (fun b : (ι → S) × S => b.1 + (Pi.single i b.2 : ι → S)) := by
    refine measurable_fst.add (measurable_pi_iff.mpr fun j => ?_)
    by_cases hj : j = i
    · simpa [hj] using measurable_snd
    simp only [Pi.single_eq_of_ne hj]
    exact measurable_const
  have ht : ∀ᵐ t : S, ∀ᵐ x : ι → S, P (x + (Pi.single i t : ι → S)) :=
    (Measure.ae_ae_comm (p := fun (x : ι → S) t => P (x + (Pi.single i t : ι → S)))
      (hm.preimage hs)).mp (.of_forall h)
  obtain ⟨t,ht⟩ := ht.exists
  have ht' := (measurePreserving_add_right volume (-(Pi.single i t : ι → S))).quasiMeasurePreserving.ae ht
  simpa using ht'

lemma bump_ae [Nonempty d] (z : ℝ) : ∀ᵐ q, g.bump q x ≠ z := by
  classical
  by_cases hz : z = 0
  · rw [hz]
    exact g.ae_nonzero x
  let i : d := Classical.ofNonempty
  apply vary_ae i (measurableSet_eq_fun (g.measurable_bump x) measurable_const).compl
  intro q
  let w := ∏ j ∈ univ.erase i, g.shape (g.frac q x j)
  let c : UnitAddCircle := ↑(g.e x i) + q i
  filter_upwards [(measurePreserving_add_left volume c).quasiMeasurePreserving.ae
    (g.shape_ae (z/w))] with t ht
  let q' : d → UnitAddCircle := q + (Pi.single i t : d → UnitAddCircle)
  have he : ∏ j ∈ univ.erase i, g.shape (g.frac q' x j) = w := by
    refine prod_congr rfl (fun j hj => ?_)
    simp only [frac, q', Pi.add_apply, Pi.single_eq_of_ne (mem_erase.mp hj).1, add_zero]
  have hi : g.frac q' x i = rep (c+t) := by
    simp [frac, q', c, add_assoc]
  change g.bump q' x ≠ z
  rw [bump, ← mul_prod_erase _ _ (mem_univ i), hi, he]
  by_cases hw : w = 0
  · rw [hw, mul_zero]; exact Ne.symm hz
  exact fun h => ht ((eq_div_iff hw).mpr h)

lemma ae_clean [Nonempty d] {α : Type*} [Fintype α] (X : α → M) :
    ∀ᵐ q : α → d → UnitAddCircle,
      (∀ y, g.bump (q y) (X y) ≠ 0) ∧ Function.Injective (fun y => g.bump (q y) (X y)) := by
  classical
  refine Eventually.and (ae_all_iff.mpr fun y =>
    (measurePreserving_eval (α := fun _ : α => d → UnitAddCircle) (fun _ => volume) y).quasiMeasurePreserving.ae
      (g.bump_ae (X y) 0)) ?_
  have h : ∀ᵐ q : α → d → UnitAddCircle, ∀ y z, y ≠ z → g.bump (q y) (X y) ≠ g.bump (q z) (X z) := by
    rw [ae_all_iff]
    intro y; rw [ae_all_iff]
    intro z; rw [ae_all_iff]
    intro hyz
    apply vary_ae y
    · exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    intro q
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hyz.symm, add_zero]
    exact (measurePreserving_add_left volume (q y)).quasiMeasurePreserving.ae (g.bump_ae _ _)
  exact h.mono fun q hq y z he => by_contra fun ne => hq y z ne he

end Grid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Cube
