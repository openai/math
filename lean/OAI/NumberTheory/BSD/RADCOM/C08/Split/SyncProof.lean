module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Sync
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Star.Unitary
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SyncInit
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SyncMeasure

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter Finset MeasureTheory

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
  [NormedAlgebra ℝ A] [StarModule ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]

set_option linter.unusedSectionVars false

theorem measurable_link (i j k : ℕ) :
    Measurable (link (K := unitary A) i j k) :=
  (measurable_pi_apply (i, k)).mul (measurable_pi_apply (j, k)).inv

theorem meas_bit : Measurable bit := measurable_of_finite _

theorem fp_one : FinPerm 1 := EventuallyEq.rfl

theorem fp_swap (i j : ℕ) : FinPerm (Equiv.swap i j) := by
  unfold FinPerm
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with _ hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

theorem fix_swap {s : Finset ℕ} {a b : ℕ} (ha : a ∉ s) (hb : b ∉ s) :
    ∀ i ∈ s, Equiv.swap a b i = i := by
  intro i hi
  exact Equiv.swap_apply_of_ne_of_ne
    (fun he => ha (he ▸ hi)) (fun he => hb (he ▸ hi))

namespace SymGrid
variable {μ : Measure (Grid (unitary A))} (hm : SymGrid μ)
include hm

theorem rows {E : Type*} {s : Finset ℕ} {f : ℕ → Grid (unitary A) → E}
    (hf : ∀ p : Equiv.Perm ℕ, FinPerm p → (∀ i ∈ s, p i = i) →
      ∀ j t, f j (shift p 1 t) = f (p j) t) :
    Swaps μ s f :=
  fun _ ha _ hb =>
    ⟨_, hm _ _ (fp_swap ..) fp_one, hf _ (fp_swap ..) (fix_swap ha hb)⟩

theorem cols {E : Type*} {s : Finset ℕ} {f : ℕ → Grid (unitary A) → E}
    (hf : ∀ q : Equiv.Perm ℕ, FinPerm q → (∀ k ∈ s, q k = k) →
      ∀ l t, f l (shift 1 q t) = f (q l) t) :
    Swaps μ s f :=
  fun _ ha _ hb =>
    ⟨_, hm _ _ fp_one (fp_swap ..), hf _ (fp_swap ..) (fix_swap ha hb)⟩

variable [IsProbabilityMeasure μ]

theorem sym_rect (i j k : ℕ) : SymSeq μ {k} 2 (rect i j k) := by
  refine ⟨fun _ _ => norm_rect .., fun _ =>
    ((measurable_link ..).dist (measurable_link ..)).aemeasurable,
    hm.cols (fun q _ hfix l t => ?_)⟩
  rw [rect_shift, hfix k (by simp)]
  rfl

theorem sym_row1 (i j : ℕ) : SymSeq μ ∅ 2 (row1 i j) :=
  ⟨fun _ _ => norm_row1 .., fun k => (hm.sym_rect i j k).meas_avg_real,
    hm.cols (fun _ hq _ _ _ => row1_shift hq ..)⟩

theorem sym_row2 (i : ℕ) : SymSeq μ {i} 2 (row2 i) := by
  refine ⟨fun _ _ => norm_row2 .., fun j => (hm.sym_row1 i j).meas_avg_real,
    hm.rows (fun p _ hfix j t => ?_)⟩
  rw [row2_shift fp_one, hfix i (by simp)]

theorem sym_score : SymSeq μ ∅ 2 score :=
  ⟨fun _ _ => norm_score .., fun i => (hm.sym_row2 i).meas_avg_real,
    hm.rows (fun _ hp _ _ _ => score_shift hp fp_one ..)⟩

theorem integral_row1 : ∫ t, row1 0 1 0 t ∂μ = defect μ :=
  (hm.sym_rect 0 1 0).integral_avg 1 (by decide)

theorem integral_score (i : ℕ) : ∫ t, score i t ∂μ = defect μ := by
  calc
    _ = ∫ t, score 0 t ∂μ := hm.sym_score.integral_eq (by simp) (by simp)
    _ = ∫ t, row2 0 1 t ∂μ := (hm.sym_row2 0).integral_avg 1 (by decide)
    _ = ∫ t, row1 0 1 0 t ∂μ := (hm.sym_row1 0 1).integral_avg 0 (by simp)
    _ = _ := hm.integral_row1

variable (r : Threshold)

theorem meas_eligible (i : ℕ) : AEMeasurable (eligible r i) μ := by
  have : Measurable fun x : ℝ => decide (x ≤ r.val) :=
    (measurable_const.ite (measurableSet_le measurable_id measurable_const)
      measurable_const)
  exact this.comp_aemeasurable (hm.sym_score.meas i)

theorem sym_eligible : SymSeq μ ∅ 1 (fun i t => bit (eligible r i t)) :=
  ⟨fun _ _ => norm_bit _, fun i => meas_bit.comp_aemeasurable (hm.meas_eligible r i),
    hm.rows (fun _ hp _ _ _ => congrArg bit (eligible_shift r hp fp_one ..))⟩

theorem meas_freq : AEMeasurable (freq r) μ :=
  (hm.sym_eligible r).meas_avg_real

theorem meas_good (i : ℕ) : AEMeasurable (fun t => good r t i) μ := by
  have h : Measurable fun x : ℝ × Bool => if 0 < x.1 then x.2 else false :=
    measurable_snd.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  exact h.comp_aemeasurable ((hm.meas_freq r).prodMk (hm.meas_eligible r i))

theorem sym_good : SymSeq μ ∅ 1 (fun i t => bit (good r t i)) :=
  ⟨fun _ _ => norm_bit _, fun i => meas_bit.comp_aemeasurable (hm.meas_good r i),
    hm.rows (fun _ hp _ _ _ => congrArg bit (good_shift r hp fp_one ..))⟩

theorem int_bad (i : ℕ) : Integrable (fun t => 1 - bit (good r t i)) μ :=
  (integrable_const _).sub ((hm.sym_good r).int i)

theorem integral_bad (i : ℕ) :
    ∫ t, 1 - bit (good r t i) ∂μ ≤ 2*(defect μ / r.val) := by
  have ic : Integrable (fun _ => (1:ℝ)) μ := integrable_const _
  have ie := (hm.sym_eligible r).int i
  have id : Integrable (freq r) μ :=
    .of_bound (hm.meas_freq r).aestronglyMeasurable _
      (.of_forall (fun _ => norm_freq ..))
  have he : ∫ t, freq r t ∂μ = ∫ t, bit (eligible r i t) ∂μ :=
    (hm.sym_eligible r).integral_avg i (by simp)
  have le : ∫ t, 1 - bit (eligible r i t) ∂μ ≤ defect μ / r.val := by
    rw [← hm.integral_score i, ← integral_div]
    exact integral_mono (ic.sub ie) ((hm.sym_score.int i).div_const _)
      (fun _ => fail_bound ..)
  calc
    _ ≤ ∫ t, (1 - bit (eligible r i t)) + (1 - freq r t) ∂μ :=
      integral_mono (hm.int_bad r i) ((ic.sub ie).add (ic.sub id))
        (fun _ => bad_bound ..)
    _ ≤ _ := by
      rw [integral_add (ic.sub' ie) (ic.sub' id), integral_sub ic id, he,
          ← integral_sub ic ie, two_mul]
      exact add_le_add le le

theorem sym_link (i j : ℕ) :
    SymSeq μ ∅ 1 (fun k t => (link i j k t).val) :=
  ⟨fun _ _ => norm_unit _, fun _ =>
    (measurable_subtype_coe.comp (measurable_link ..)).aemeasurable,
    hm.cols (fun _ _ _ _ _ => rfl)⟩

theorem meas_iter (n i j : ℕ) :
    AEMeasurable (fun t => iter (good r t) (initial t) n i j) μ := by
  induction n generalizing i j with
  | zero => exact (hm.sym_link i j).meas_avg
  | succ n ih =>
    let x i j (t : Grid (unitary A)) := iter (good r t) (initial t) n i j
    have bx (i j : ℕ) (t) : ‖x i j t‖ ≤ 2 :=
      (initial_near r t).iter_bound ((norm_initial ..).trans (by norm_num)) n
    have sym (i j : ℕ) : SymSeq μ {i,j} (1*(2*2))
        (fun k t => bit (good r t k) • (x i k t * x k j t)) := by
      refine ⟨?_, fun k => ((hm.sym_good r).meas k).smul ((ih i k).mul (ih k j)), ?_⟩
      · intro k t
        rw [norm_smul]
        exact mul_le_mul (norm_bit _) (norm_mul_le_of_le (bx ..) (bx ..))
          (norm_nonneg _) zero_le_one
      · refine hm.rows (fun p hp hfix k t => ?_)
        dsimp only [x]
        rw [good_shift r hp fp_one, iter_shift r hp fp_one, iter_shift r hp fp_one,
          hfix i (by simp), hfix j (by simp)]
    let y i j (t : Grid (unitary A)) :=
      gram (good r t) (iter (good r t) (initial t) n) i j
    have my (i j : ℕ) : AEMeasurable (y i j) μ :=
      (hm.sym_good r).meas_avg_real.inv.smul (sym i j).meas_avg
    have mw (i : ℕ) : AEMeasurable (fun t => whitening (y i i t)) μ :=
      aemeasurable_const.sub (((my i i).sub aemeasurable_const).const_smul (1/2:ℝ))
    have h : Measurable fun z : (Bool × Bool) × A =>
        if z.1.1 ∧ z.1.2 then z.2 else 1 :=
      measurable_snd.ite
        ((measurableSet_eq_fun measurable_fst.fst measurable_const).inter
          (measurableSet_eq_fun measurable_fst.snd measurable_const)) measurable_const
    exact h.comp_aemeasurable
      (((hm.meas_good r i).prodMk (hm.meas_good r j)).prodMk
        (((mw i).mul (my i j)).mul (mw j)))

theorem meas_corrected (i j : ℕ) :
    AEMeasurable (corrected r i j) μ := by
  have h : AEMeasurable (fun t => fixed (good r t) (initial t) i j) μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => hm.meas_iter r n i j)
      (.of_forall fun _ => (initial_near ..).tendsto_iter i j)
  exact h.subtype_mk

theorem integral_close :
    ∫ t, dist (corrected r 0 1 t) (link 0 1 0 t) ∂μ ≤
      40*r.val + defect μ + 8*(defect μ / r.val) := by
  have ia : Integrable (fun t => 40*r.val + row1 0 1 0 t) μ :=
    (integrable_const (40*r.val)).add ((hm.sym_row1 0 1).int 0)
  have ib : Integrable (fun t => 2*((1-bit (good r t 0))+(1-bit (good r t 1)))) μ :=
    ((hm.int_bad r 0).add (hm.int_bad r 1)).const_mul 2
  calc
    _ ≤ ∫ t, 40*r.val + row1 0 1 0 t + 2*((1-bit (good r t 0))+(1-bit (good r t 1))) ∂μ := by
      apply integral_mono _ (ia.add ib) (fun _ => corrected_close ..)
      exact .of_bound
        (((hm.meas_corrected r ..).dist (measurable_link ..).aemeasurable).aestronglyMeasurable)
        2 (.of_forall fun _ => by rw [Real.norm_of_nonneg dist_nonneg]; exact dist_unit_le ..)
    _ ≤ _ := by
      rw [integral_add ia ib, integral_add (integrable_const _) ((hm.sym_row1 0 1).int 0),
          integral_const, probReal_univ, one_smul, hm.integral_row1, integral_const_mul,
          integral_add (hm.int_bad r 0) (hm.int_bad r 1)]
      linarith only [hm.integral_bad r 0, hm.integral_bad r 1]


theorem alignment {ε : ℝ} (hr : r.val ≤ ε/64)
    (hdef : defect μ ≤ r.val ^ 2) : Nonempty (Alignment μ ε) := by
  have h1 : defect μ / r.val ≤ r.val :=
    (div_le_iff₀ r.pos).mpr (by simpa [sq] using hdef)
  have h2 : defect μ ≤ r.val := by nlinarith only [r.pos, r.small, hdef]
  -- Borel representatives
  let g (i : ℕ) := (hm.meas_good r i).mk _
  let z (i j : ℕ) := (hm.meas_corrected r i j).mk _
  have eg i : g i =ᵐ[μ] (fun t => good r t i) := (hm.meas_good r i).ae_eq_mk.symm
  have ez i j : z i j =ᵐ[μ] corrected r i j := (hm.meas_corrected r i j).ae_eq_mk.symm
  have mg i : Measurable (g i) := (hm.meas_good r i).measurable_mk
  refine ⟨⟨g, z, mg, fun i j => (hm.meas_corrected r i j).measurable_mk, ?_,?_,?_,?_,?_,?_⟩⟩
  · intro p q hp hq i
    filter_upwards [(hm p q hp hq).quasiMeasurePreserving.ae (eg i),
      eg (p i)] with t h h'
    rw [h,h',good_shift r hp hq]
  · intro p q hp hq i j
    filter_upwards [(hm p q hp hq).quasiMeasurePreserving.ae (ez i j),
      ez (p i) (p j)] with t h h'
    rw [h,h',corrected_shift r hp hq]
  · intro i j k
    filter_upwards [eg i,eg j,eg k,ez i j,ez j k,ez i k] with t hi hj hk hij hjk hik
    rw [hi,hj,hk,hij,hjk,hik]
    exact corrected_cocycle r t
  · intro i j
    filter_upwards [eg i,eg j,ez i j] with t hi hj hij
    rw [hi,hj,hij]
    exact corrected_off r t
  · let s := {t | g 0 t = false}
    have hs : MeasurableSet s := measurableSet_eq_fun (mg 0) measurable_const
    calc
      μ.real s = ∫ t, s.indicator (fun _ => (1:ℝ)) t ∂μ := by
        rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ t, 1 - bit (good r t 0) ∂μ := by
        apply integral_congr_ae
        filter_upwards [eg 0] with t ht
        rw [← ht]
        cases hf : g 0 t <;> simp [s, Set.indicator, hf, bit]
      _ ≤ ε := by linarith only [hm.integral_bad r 0, h1, hr, r.pos]
  · calc
      _ = ∫ t, dist (corrected r 0 1 t) (link 0 1 0 t) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ez 0 1] with t ht
        rw [ht]
      _ ≤ _ := by linarith only [hm.integral_close r, h1, h2, hr, r.pos]

end SymGrid

public theorem unitary_alignable : Alignable (unitary A) := by
  intro ε hε
  let r : Threshold := ⟨min (1/1024) (ε/64), by positivity, by
    linarith [min_le_left (1/1024) (ε/64)]⟩
  refine ⟨r.val^2, pow_pos r.pos _, ?_⟩
  intro μ _ hm hdef
  exact hm.alignment r (min_le_right _ _) hdef

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
