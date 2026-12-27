module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Drum.Cadence

/-!
# Single-seat search

After exponential tilting (on a profile where a given bid should
win), the law of this seat is the null law tilted by the sum of
the probes on factors playing the intended bid. We need a lower
bound on total mass over tapes.

Under null a bid start is nearly guaranteed. Under a takeover
after its start, abandonment costs at most exp(-ε) of the null mass.
All likelihood arguments are finite (use fixed start time and end time).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Drum

open ProbabilityTheory MeasureTheory Real Set

set_option maxHeartbeats 20000

variable {n m : ℕ}
variable (d : Drum n m)

/-- Event mass when playing this tape, under takeover by bid w. -/
def pay (w : State m) (p : Tape n m) :=
  (d.loud (active w p)).real (d.event w p)

lemma pay_nonneg (w p) : 0 ≤ d.pay w p := measureReal_nonneg

lemma pay_eq (h : 0 ≤ d.info) (w p) (μ : Measure (Room n)) [IsGaussian μ]
    (m : ∀ i, avg μ (coord i) = if i ∈ active w p then 2*d.drift else 0)
    (c : ∀ i j, cvs μ (coord i) (coord j) = if i = j then 2*d.drift else 0) :
    d.pay w p = μ.real (d.event w p) := by
  have e : μ = d.loud (active w p) :=
    gaussian_ext_coord
      (fun i => by rw [m,d.loud_avg h])
      (fun i j => by rw [c,d.loud_cov,d.base_cov h])
  rw [e,pay]

private lemma loud_past (h : 0 ≤ d.info) {t A} (ha : Heard t A)
    (s u : Finset (Fin n)) (e : ∀ i ∈ span t, i ∈ s ↔ i ∈ u) :
    (d.loud s).real A = (d.loud u).real A := by
  have agree : Share (d.loud s) (d.loud u) (span t : Set _) :=
    ⟨fun i hi => by simp [d.loud_avg h,e i hi],
     fun i _ j _ => by rw [d.loud_cov,d.loud_cov]⟩
  exact congrArg ENNReal.toReal (agree.measure_eq ha.meas ha.dep)

private lemma sum_none (h : 0 ≤ d.info) :
    d.base.real (d.finish none) ≤ ∑ p, d.pay none p := by
  simp_rw [pay,active_none,d.loud_empty h]
  exact (measureReal_mono (d.finish_cover none)).trans (measureReal_iUnion_fintype_le _)

variable {ι : Type} [Fintype ι] {r : Round ι}

namespace Ready

variable {d} {s : Stage r} (h : d.Ready s)
include h

lemma all_rejected :
    1 - exp (-(r.N:ℝ)) ≤ ∑ p, d.pay none p :=
  (h.offer_rate m le_rfl).trans (d.sum_none h.nonneg)

/-- End-time mass uses only the shift on the active stretch. -/
private lemma local_law (j k a b) :
    (d.loud (span a)ᶜ).real (d.result j k a b) =
      (d.loud (run a b)).real (d.result j k a b) :=
  d.loud_past h.nonneg (d.heard_result ..) _ _ fun i hi => by simp [run,hi]

private lemma drop_bound (j a b) :
    (d.loud (span a)ᶜ).real (d.result j false a b) ≤
      exp (-d.step) * d.base.real (d.result j false a b) := by
  rw [h.local_law]
  refine real_shift_le _ _ (d.heard_result ..).meas (fun x hx => ?_)
  rw [d.expense h.nonneg]
  exact hx.2.2.2.2

omit h in
private lemma disj (d : Drum n m) (j k a) :
    Pairwise (Function.onFun Disjoint (d.result j k a)) :=
  fun _ _ ne => disjoint_left.mpr fun _ hx hy => ne (unique_end hx.2 hy.2)

private lemma drop_sum (j a) :
    (d.loud (span a)ᶜ).real (⋃ b, d.result j false a b) ≤
      exp (-d.step) * d.base.real (d.offer j a) := by
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun b _ => h.drop_bound j a b).trans ?_)
  rw [← Finset.mul_sum,
    ← measureReal_iUnion_fintype (disj ..) (fun _ => (d.heard_result ..).meas)]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (iUnion_subset fun _ => inter_subset_left))
    (exp_pos _).le

private lemma keep (j a) :
    (1 - exp (-d.step)) * d.base.real (d.offer j a) - exp (-(r.N:ℝ)) ≤
      ∑ b, (d.loud (span a)ᶜ).real (d.result j true a b) := by
  have e : (d.loud (span a)ᶜ).real (d.offer j a) = d.base.real (d.offer j a) := by
    rw [← d.loud_empty h.nonneg]
    exact d.loud_past h.nonneg (d.heard_offer j a) _ _ fun _ hi => by simp [hi]
  have cover := h.result_cover j a
  dsimp only at cover
  rw [e] at cover
  refine le_trans ?_ (measureReal_iUnion_fintype_le _)
  linarith only [cover,h.drop_sum j a]

private lemma pay_total (w : Fin m) :
    ∑ a, ∑ b, (d.loud (span a)ᶜ).real (d.result w true a b) ≤ ∑ p, d.pay (some w) p := by
  let F := d.result w true
  let E a b p := F a b ∩ d.event (some w) p
  have meas a b p : MeasurableSet (E a b p) :=
    (d.heard_result ..).meas.inter (d.meas_event ..)
  let μ p := d.loud (active (some w) p)
  calc
    _ ≤ ∑ a, ∑ p, ∑ b, (μ p).real (E a b p) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [h.local_law]
      calc
        _ ≤ (d.loud (run a b)).real (⋃ p, E a b p) := by
          refine measureReal_mono ?_
          intro x hx
          have hf : x ∈ d.finish (some w) := mem_iUnion₂.mpr ⟨a,b,hx⟩
          obtain ⟨p,hp⟩ := mem_iUnion.mp (d.finish_cover _ hf)
          exact mem_iUnion.mpr ⟨p,hx,hp⟩
        _ ≤ _ := (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun p _ => by
          rcases (E a b p).eq_empty_or_nonempty with z|⟨x,hx⟩
          · simp [z]
          · rw [← d.active_run hx.1 hx.2])
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ => ?_
      have eq a : ∑ b, (μ p).real (E a b p) = (μ p).real (⋃ b, E a b p) :=
        (measureReal_iUnion_fintype (fun _ _ ne =>
          Disjoint.mono inter_subset_left inter_subset_left (disj _ _ _ _ ne))
            (fun b => meas a b p)).symm
      simp_rw [eq]
      rw [← measureReal_iUnion_fintype]
      · exact measureReal_mono (iUnion_subset fun _ => iUnion_subset fun _ => inter_subset_right)
      · intro a a' ne
        refine disjoint_left.mpr fun x hx hy => ?_
        obtain ⟨_,hx⟩ := mem_iUnion.mp hx
        obtain ⟨_,hy⟩ := mem_iUnion.mp hy
        exact ne (unique_offer hx.1.1 hy.1.1)
      · exact fun _ => .iUnion fun _ => meas _ _ _

lemma success (w : Fin m) :
    r.ε * (1-r.ε)^3 ≤ ∑ p, d.pay (some w) p := by
  refine le_trans ?_ ((Finset.sum_le_sum fun a _ => h.keep w.val a).trans (h.pay_total w))
  have dis : Pairwise (Function.onFun Disjoint (d.offer w)) :=
    fun _ _ ne => disjoint_left.mpr fun _ hx hy => ne (unique_offer hx hy)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← measureReal_iUnion_fintype dis (fun _ => (d.heard_offer ..).meas),
    Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h.step]
  push_cast
  have e := r.ε_pos
  have save : r.ε*(1-r.ε) ≤ 1-exp (-r.ε) := by
    calc
      _ ≤ r.ε*exp (-r.ε) := mul_le_mul_of_nonneg_left
        (by linarith only [add_one_le_exp (-r.ε)]) e.le
      _ ≤ _ := by
        rw [exp_neg]
        field_simp
        linarith only [add_one_le_exp r.ε]
  have small : (n+1)*exp (-(r.N:ℝ)) ≤ r.ε^2 * (1/2)^2 := by
    powerlog; linarith only [h.ok.steps,h.ok.cliff,h.logn]
  have smaller : exp (-(r.N:ℝ)) ≤ r.ε := by powerlog; linarith only [h.ok.steps,h.ok.cliff]
  have f := r.ε_lt
  calc
    _ = r.ε*(1-r.ε)*(1-r.ε) - r.ε^2*(1-r.ε)^2 := by ring
    _ ≤ _ := sub_le_sub
      ((mul_le_mul_of_nonneg_left
        ((sub_le_sub_left smaller _).trans (h.offer_rate w w.isLt.le))
          (mul_nonneg e.le (by linarith))).trans
        (mul_le_mul_of_nonneg_right save measureReal_nonneg))
      (small.trans (by gcongr; linarith only [r.ε_le]))

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Drum
