module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspRoll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWeylRotate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeSector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic

/-!
# Leading tape playback

Sum the leading page signals in the aligned coordinates of the wedge.
The input pages here are raw functions (already differentiated, in a playback
application). We also give tools for restricting to boundedly many pages
near any band point, due to annular support in the comoving variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra SmoothBranching.Frame Ultra.Frame EAlg Filter Set
open scoped Matrix Topology
open scoped FastInstances FastInstances.Normed

/-- Contribution of raw message `f` at origin `p`, with the injection matrix `J`. -/
def jp (r : Rates) (p : ℝ) (J : ℝ → Matrix SymIx (Fin 2) ℝ)
    (f : V 3 → V 2) (x : V 4) : Ten ℝ :=
  J (x 0) *ᵥ (r.msg (x 0 - p) *ᵥ f (sp (r.unroll p x)))

def JP (r : Rates) (P : ℝ) (J : ℝ → Matrix SymIx (Fin 2) ℝ)
    (F : ℤ → V 3 → V 2) (x : V 4) : Ten ℝ :=
  ∑' k : ℤ, jp r (k * P) J (F k) x

namespace Sector
variable (S : Sector)

/-- Germ certificate localizing page indices near `x` to offsets `I` from `a`. -/
def Records (P R : ℝ) (x : V 4) (a : ℤ) (I : Finset ℤ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ k : ℤ, sp (S.r.unroll (k * P) y) ∈ Page.ann R → k - a ∈ I

def pageClock (P : ℝ) (x : V 4) : ℝ :=
  (x 0 - Real.log (S.ρ (sp x)) / S.r.κ) / P

def pageBase (P : ℝ) (x : V 4) : ℤ :=
  ⌊S.pageClock P x⌋

lemma pageFrac (P : ℝ) (x : V 4) :
    |S.pageClock P x - S.pageBase P x| < 1 := by
  exact abs_lt.mpr ⟨lt_of_lt_of_le (by norm_num) (Int.fract_nonneg _), Int.fract_lt_one _⟩

namespace Valid
variable {S : Sector} (h : S.Valid) {P : ℝ}
include h

lemma unroll_sp (p : ℝ) (x : V 4) :
    sp (S.r.unroll p x) = S.r.scale (S.r.d p (x 0))⁻¹ * sp x := by
  rw [S.r.d_eq, ← Real.exp_neg, ← neg_mul, neg_sub, h.weights.scale_exp]
  funext i
  rw [sp_apply, S.r.unroll_apply, S.r.dil4_succ]
  rfl

lemma unroll_ρ (p : ℝ) (x : V 4) :
    S.ρ (sp (S.r.unroll p x)) = (S.r.d p (x 0))⁻¹ * S.ρ (sp x) := by
  rw [h.unroll_sp, h.ρ_scale (inv_pos.mpr (S.r.d_pos ..))]

lemma clock_gap (hP : P ≠ 0) (k : ℝ) {x : V 4} (hx : 0 < S.ρ (sp x)) :
    k - S.pageClock P x =
      Real.log (S.ρ (sp (S.r.unroll (k * P) x))) / S.r.κ / P := by
  rw [h.unroll_ρ, Real.log_mul (inv_pos.mpr (S.r.d_pos ..)).ne' hx.ne',
    Real.log_inv, S.r.d_eq, Real.log_exp, pageClock]
  field_simp [h.κ.ne']
  ring

lemma clock_d (hP : P ≠ 0) (k : ℝ) {x : V 4} (hx : 0 < S.ρ (sp x)) :
    S.r.d (k * P) (x 0) = S.ρ (sp x) * Real.exp (-(k - S.pageClock P x) * P * S.r.κ) := by
  apply Real.log_injOn_pos (S.r.d_pos ..) (mul_pos hx (Real.exp_pos _))
  rw [S.r.d_eq, Real.log_exp, Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp, pageClock]
  field_simp [h.κ.ne']
  ring

lemma continuous_radius : Continuous (fun x : V 4 => S.ρ (sp x)) :=
  h.continuous_ρ.comp (continuous_pi (fun _ => continuous_apply _))

lemma pageClock_cont {x : V 4} (hx : 0 < S.ρ (sp x)) :
    ContinuousAt (S.pageClock P) x :=
  ((continuous_apply 0).continuousAt.sub
      ((h.continuous_radius.continuousAt.log hx.ne').div_const _)).div_const _

private lemma records_aux {R C : ℝ} (hP : P ≠ 0)
    (hb : ∀ z ∈ Page.ann R, |Real.log (S.ρ z) / S.r.κ / P| ≤ C)
    {N : ℤ} (hN : C + 2 ≤ N) {x : V 4} (hx : 0 < S.ρ (sp x)) :
    S.Records P R x (S.pageBase P x) (Finset.Icc (-N) N) := by
  have hy : ∀ᶠ y in 𝓝 x, |S.pageClock P y - S.pageBase P x| < 2 :=
    (((h.pageClock_cont hx).sub continuousAt_const).abs).eventually
      (gt_mem_nhds ((S.pageFrac ..).trans (by norm_num)))
  filter_upwards [hy, h.continuous_radius.continuousAt.eventually (lt_mem_nhds hx)]
    with y hy hp k hk
  rw [Finset.mem_Icc, ← abs_le]
  have : |(k : ℝ) - S.pageBase P x| ≤ N := by
    apply (abs_sub_le _ (S.pageClock P y) _).trans
    rw [h.clock_gap hP k hp]
    exact (add_le_add (hb _ hk) hy.le).trans hN
  exact_mod_cast this

end Valid
end Sector

private theorem compact_ann (R : ℝ) : IsCompact {θ : V 2 | ‖θ‖ ∈ Icc R⁻¹ R} :=
  (isCompact_closedBall 0 R).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) (fun θ hx => by
      simpa [Metric.mem_closedBall] using hx.2)

namespace WValid
open scoped Ultra.Grow
variable {S : Hy Sector} (h : WValid S) {P R : ℝ}
include h

lemma ann_log (hR : 0 < R) {z : Hy (V 3)} (hz : Ev (z ∈ Page.ann R)) :
    Real.log (S.ρ z) ≲ 1 := by
  obtain ⟨θ, hθ, ht⟩ := near_of_isCompact (compact_ann R) (x := sp z) hz
  have hn : θ ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hR).trans_le hθ.1)
  obtain ⟨S₀, H⟩ := h.exists_ref
  exact .of_big <| (((H.valid.weights.continuousAt_rho θ).tendsto.comp
    (H.r.tendsto.prodMk_nhds ht.tendsto)).log (H.valid.weights.rho_pos hn).ne').isBigO_one _

theorem records (hP : 0 < P) (hR : 0 < R) :
    ∃ I : Finset ℤ, Ev (∀ x, 0 < S.ρ (sp x) → S.Records P R x (S.pageBase P x) I) := by
  obtain ⟨C, _, hC⟩ := uniformizeBound (· ∈ Page.ann R)
    (fun z => Real.log (S.ρ z) / S.r.κ / P) (fun _ => 1)
    (fun z hz => by ugrow [h.ann_log hR hz, h.κ, hP])
  obtain ⟨N, hN⟩ := exists_int_gt (C + 2)
  use Finset.Icc (-N) N
  filter_upwards [h.valid, hC] with i hv hc x hx
  exact hv.records_aux hP.ne' (by simpa using hc) hN.le hx

omit h in
private lemma exp_bound {x : Hy ℝ} (hx : x ≲ 1) : Real.exp x ≐ 1 := by
  obtain ⟨C, _, hC⟩ := hx
  have ht : Ev (Real.exp x ∈ Icc (Real.exp (-C)) (Real.exp C)) := by
    filter_upwards [hC] with i hi
    obtain ⟨lo, hi⟩ := abs_le.mp (show |x| ≤ C by simpa using hi)
    exact ⟨Real.exp_le_exp.mpr lo, Real.exp_le_exp.mpr hi⟩
  ugrow [ht.mono (·.1), ht.mono (·.2), Real.exp_pos (-C)]

variable {x : Hy (V 4)}

theorem page_d (hP : 0 < P) (hx : Ev (0 < S.ρ (sp x))) (j : ℤ) :
    S.r.d (((S.pageBase P x + j : ℤ) : ℝ) * P) (x 0) ≐ S.ρ (sp x) := by
  let k : Hy ℝ := ↑(S.pageBase P x + j)
  have hb : k - S.pageClock P x ≲ 1 := by
    simp only [k, Int.cast_add]
    have he : Ev (|S.pageClock P x - S.pageBase P x| < 1) := .of_forall (S.pageFrac ..)
    simp_rw [add_sub_right_comm]
    have he := he.mono fun h => (abs_sub_comm ..).trans_lt h
    ugrow [he]
  have he := exp_bound (x := -(k - S.pageClock P x) * P * S.r.κ) (by ugrow [hb, h.κ])
  have hd := (h.valid.and hx).mono fun hv => hv.1.clock_d hP.ne' k hv.2
  change S.r.d (k * P) (x 0) ≐ S.ρ (sp x)
  ugrow [hd, he]

omit h in
private lemma norm_le {S : Sector} (hs : S.Valid) (y : V 3) :
    ‖y‖ ≤ max |y 0| (max 1 (S.ρ y)) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  refine Fin.cases (le_max_left ..) (fun j => ?_) i
  apply (hs.weights.abs_le (sp y) j).trans
  refine le_trans ?_ (le_max_right _ (max 1 (S.ρ y)))
  rcases le_total 1 (S.ρ y) with hj | hj
  · exact (Real.rpow_le_self_of_one_le hj ((hs.α j).2.le.trans (by norm_num))).trans
      (le_max_right ..)
  · exact (Real.rpow_le_one (hs.ρ_nonneg _) hj (hs.α j).1.le).trans (le_max_left ..)

theorem unroll_bound (hx : Ev (x ∈ S.band)) {p : Hy ℝ} (hp : S.ρ (sp x) ≲ S.r.d p (x 0)) :
    ‖sp (S.r.unroll p x)‖ ≲ 1 := by
  have hv : sp x 0 ≲ S.ρ (sp x) := by simpa only [Rates.scale_zero] using h.coord hx 0
  have hv' : Ev (sp (S.r.unroll p x) 0 = (S.r.d p (x 0))⁻¹ * sp x 0) :=
    h.valid.mono fun hi => by rw [hi.unroll_sp, Pi.mul_apply, Rates.scale_zero]
  have hr := h.valid.mono fun hi => hi.unroll_ρ p x
  have hn := h.valid.mono fun hi => norm_le hi (sp (S.r.unroll p x))
  apply Bound.trans (y := |sp (S.r.unroll p x) 0| + (1 + |S.ρ (sp (S.r.unroll p x))|))
  · apply Bound.of_le (.of_forall (norm_nonneg _))
    filter_upwards [hn] with i hi
    exact hi.trans (max_le (le_add_of_nonneg_right (by positivity))
      ((max_le (le_add_of_nonneg_right (abs_nonneg _))
        ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))).trans
          (le_add_of_nonneg_left (abs_nonneg _))))
  ugrow [hv, hv', hr, hp, Ev.of_forall (S.r.d_pos p (x 0))]

end WValid

theorem sum_offsets {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {a : ℤ} {I : Finset ℤ}
    (hf : ∀ k, k - a ∉ I → f k = 0) :
    ∑' k, f k = ∑ j ∈ I, f (a + j) := by
  rw [← (Equiv.addLeft a).tsum_eq f]
  exact tsum_eq_sum (fun j hj => hf _ (by simpa using hj))

theorem JP_offsets {S : Sector} {P R : ℝ} {x : V 4} {a : ℤ} {I : Finset ℤ}
    (hx : S.Records P R x a I) (J : ℝ → Matrix SymIx (Fin 2) ℝ)
    {F : ℤ → V 3 → V 2} (hf : ∀ k, Function.support (F k) ⊆ Page.ann R) :
    JP S.r P J F x =
      ∑ j ∈ I, jp S.r (↑(a + j) * P) J (F (a + j)) x := by
  apply sum_offsets
  intro k hk
  have he : F k (sp (S.r.unroll (k * P) x)) = 0 := by
    by_contra h
    exact hk (hx.self_of_nhds k (hf k h))
  simp [jp, he]

namespace Sector
variable (S : Sector)

/-- Germ certificate localized further, for boxes instead of annuli.
Available even at angular radius zero if longitudinal coordinate is nonzero. -/
structure BoxRecords (P R : ℝ) (x : V 4) (a : ℤ) (I : Finset ℤ) : Prop where
  germ : ∀ᶠ y in 𝓝 x, ∀ k : ℤ, sp (S.r.unroll (k * P) y) ∈ Page.box R → k - a ∈ I
  box : ∀ j ∈ I, sp (S.r.unroll (↑(a + j) * P) x) ∈ Page.box R
  pos : ∀ j ∈ I, 0 < S.ρ (sp x)

private lemma cont_sp {n : ℕ} : Continuous (sp : V (n+1) → V n) :=
  continuous_pi (fun _ => continuous_apply _)

private lemma closed_box (R : ℝ) : IsClosed (Page.box R) :=
  (isClosed_Icc.preimage cont_sp.norm).inter
    (isClosed_le (continuous_apply _).abs continuous_const)

namespace Valid
variable {S : Sector} (h : S.Valid) {R : ℝ}
include h

lemma box_bound (hR : 0 < R) :
    ∃ C, ∀ p (x : V 4), sp (S.r.unroll p x) ∈ Page.box R → |sp x 0| ≤ C * S.ρ (sp x) := by
  obtain ⟨c, hc, hb⟩ := (compact_ann R).exists_forall_le' h.weights.continuous_rho.continuousOn
    (fun _ hθ => h.weights.rho_pos (norm_pos_iff.mp ((inv_pos.mpr hR).trans_le hθ.1)))
  refine ⟨R / c, fun p x hx => ?_⟩
  have hd := inv_pos.mpr (S.r.d_pos p (x 0))
  have hlo : c ≤ S.ρ (sp (S.r.unroll p x)) := hb _ hx.1
  have hhi : |sp (S.r.unroll p x) 0| ≤ R := hx.2
  rw [h.unroll_ρ] at hlo
  rw [h.unroll_sp, Pi.mul_apply, Rates.scale_zero, abs_mul, abs_of_pos hd] at hhi
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ R := hhi
    _ = R / c * c := (div_mul_cancel₀ _ hc.ne').symm
    _ ≤ _ := by rw [mul_left_comm]; gcongr

lemma box_void {x : V 4} (hne : sp x ≠ 0) (hz : S.ρ (sp x) = 0) (hR : 0 < R) :
    ∀ᶠ y in 𝓝 x, ∀ p, sp (S.r.unroll p y) ∉ Page.box R := by
  have hz' : sp (sp x) = 0 := by
    by_contra hn
    exact (h.weights.rho_pos hn).ne' hz
  have hv : sp x 0 ≠ 0 := by
    intro he
    exact hne (funext <| Fin.cases he (fun j => congrFun hz' j))
  obtain ⟨C, hC⟩ := h.box_bound hR
  have hopen : IsOpen {y : V 4 | C * S.ρ (sp y) < |sp y 0|} :=
    isOpen_lt (continuous_const.mul h.continuous_radius)
      ((continuous_apply _).comp cont_sp).abs
  have hx : C * S.ρ (sp x) < |sp x 0| := by rw [hz, mul_zero]; exact abs_pos.mpr hv
  exact (hopen.eventually_mem hx).mono fun y hy p hp => (not_lt_of_ge (hC p y hp)) hy

lemma boxRecords {x : V 4} (hne : sp x ≠ 0) (hR : 0 < R) {P : ℝ} {a : ℤ} {I : Finset ℤ}
    (hr : 0 < S.ρ (sp x) → S.Records P R x a I) :
    ∃ J ⊆ I, S.BoxRecords P R x a J := by
  classical
  rcases (h.ρ_nonneg (sp x)).eq_or_lt with hz | hp
  · refine ⟨∅, by simp, ?_, by simp, by simp⟩
    exact (h.box_void hne hz.symm hR).mono fun y hy k hk => (hy _ hk).elim
  let f (j : ℤ) (y : V 4) := sp (S.r.unroll (↑(a + j) * P) y)
  refine ⟨I.filter (fun j => f j x ∈ Page.box R), Finset.filter_subset .., ?_,
    fun _ hj => (Finset.mem_filter.mp hj).2, fun _ _ => hp⟩
  have he : ∀ᶠ y in 𝓝 x, ∀ j ∈ I, f j y ∈ Page.box R → f j x ∈ Page.box R := by
    rw [Finset.eventually_all]
    intro j hj
    by_cases hx : f j x ∈ Page.box R
    · exact Eventually.of_forall (fun _ _ => hx)
    have hc : Continuous (f j) := cont_sp.comp (S.r.contDiff_unroll _ (k := 0)).continuous
    exact (((closed_box R).isOpen_compl.preimage hc).eventually_mem hx).mono
      fun _ hy h => (hy h).elim
  filter_upwards [he, hr hp] with y h1 h2 k hk
  exact Finset.mem_filter.mpr ⟨h2 k hk.1, h1 _ (h2 k hk.1) (by simpa [f] using hk)⟩

end Valid
end Sector

namespace WValid
variable {S : Hy Sector} (h : WValid S) {P R : ℝ}
include h

theorem box_records (hP : 0 < P) (hR : 0 < R) :
    ∃ I : Finset ℤ, Ev (∀ x, sp x ≠ 0 → ∃ J ⊆ I, S.BoxRecords P R x (S.pageBase P x) J) := by
  obtain ⟨I, he⟩ := h.records hP hR
  use I
  filter_upwards [h.valid, he] with i hv hr x hx using hv.boxRecords hx hR (hr x)

theorem box_at (hP : 0 < P) (hR : 0 < R) {x : Hy (V 4)} (hx : Ev (sp x ≠ 0)) :
    ∃ J : Finset ℤ, Ev (S.BoxRecords P R x (S.pageBase P x) J) := by
  obtain ⟨I, he⟩ := h.box_records hP hR
  by_contra hall
  have hno : Ev (∀ J ∈ I.powerset, ¬ S.BoxRecords P R x (S.pageBase P x) J) := by
    rw [Ev, Finset.eventually_all]
    intro J _
    exact ev_not.mpr fun ht => hall ⟨J, ht⟩
  obtain ⟨i, hn, he, hx⟩ := (hno.and (he.and hx)).exists_point
  obtain ⟨J, hs, hb⟩ := he x hx
  exact hn J (Finset.mem_powerset.mpr hs) hb

end WValid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge
