module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Costs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSecondProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff

/-!
# Reduction to retarded propagation

For charged systems (polynomial coefficient costs, with outflow),
reduce `Gain` (see Costs) to the retarded estimate `Paid`.

* `Paid.gain`: pass from retarded to general data by cutting off
  the field over a brief interval ("ramp"). Used both for the long
  estimate (with support) and the single-period estimate.
* `run_period`: stitch from short intervals. If any propagation
  estimate fails, take the earliest standard part of a failing endpoint.
  This is attained (saturation). To exclude failure, it suffices
  to have a local-in-time retarded estimate there assuming good
  propagation to strictly earlier standard times.
* `period_gain`: general slabs of length at most a period.
* See Ratio and Retarded for the retarded estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Dominance Price Sat.Tactic

open Set Aug Wave Wave.Energy MeasureTheory Filter
open scoped Topology Accelerate

variable {s : Stage} {ι : Type} [Fintype ι]
variable {K : Scale} {E : Type} [NormedAddCommGroup E]

/-! ## Cutoff commutator -/

section

variable {x : X 4} [NormedSpace ℝ E]

theorem first_congr {u v : X 4 → E} (h : u =ᶠ[𝓝 x] v) :
    first u x = first v x := by
  funext i
  cases i with
  | none => exact h.self_of_nhds
  | some i => simpa only [first_some] using pd_congr i h

@[simp] theorem first_zero (x) :
    first (0 : X 4 → E) x = 0 := by
  funext i
  cases i <;> simp [pd]

variable (a : LinearEq ι) {u v : X 4 → ι → E}

theorem residual_congr (h : u =ᶠ[𝓝 x] v) :
    residual a u x = residual a v x :=
  (a x).lhs_congr h

@[simp] theorem residual_zero (x) :
    residual a (0 : X 4 → ι → E) x = 0 :=
  (a x).lhs_zero x

theorem residual_add (hu : CAt 2 u x) (hv : CAt 2 v x) :
    residual a (u+v) x = residual a u x + residual a v x :=
  (a x).lhs_add hu hv

theorem residual_smul (hu : CAt 2 u x) (r : ℝ) :
    residual a (r • u) x = r • residual a u x :=
  (a x).lhs_smul r hu

end

section
variable {G : Gauge} {x : ℋ (X 4)} {f : ℋ (X 4 → ℝ)} {a : ℋ (LinearEq ι)}
    {u : ℋ (X 4 → ι → ℝ)}
    (hf : G.Sym 2 f x (fun _ => 1) 1)
    (ha : G.Dom (a x) 1)
    (hu : Ev (CAt 2 u x))
include hf ha hu

theorem mul_vanish_dom (hz : Ev (f x = 0)) :
    G.Dom (residual a (f • u) x) ‖first u x‖ := by
  have hud : G.Dom (first u x) ‖first u x‖ := Gauge.Dom.self_norm
  have hv : G.Dom (first (f • u) x) ‖first u x‖ := by
    simpa only [one_mul] using! first_dom
      ((hf.lower (by decide : (1 : ℕ∞) ≤ 2)).smul
        (sym_of_first hud (hu.mono fun h => h.lower (by decide))))
  have hp (i j) : G.Dom (pds [i, j] (f • u) x) ‖first u x‖ := by
    have hp : G.Dom (pds [i, j] f x) 1 := by
      simpa using hf.bound [i, j] le_rfl
    have hd (k) : G.Dom (pd k f x) 1 := by
      simpa using (hf.pd (l := 1) k le_rfl).val
    have hud' (k) : G.Dom (pd k u x) ‖first u x‖ := by
      simpa only [first_some] using! hud.coord (some k)
    rw [← one_mul (‖first u x‖ : ℋ ℝ)]
    refine (((hp.smul (hud.coord none)).add ((hd j).smul (hud' i))).add
      ((hd i).smul (hud' j))).mono_left ?_
    evt [hf.uc 2 le_rfl, hu, hz] with hf hu hz
    have he := pd_pd_smul i j hf hu
    rw [hz, zero_smul, add_zero] at he
    exact (congrArg norm he).le
  refine (hp 0 0).sub ?_
  simpa only [one_mul] using! (top_dom ha.fst hp).add (low_dom (a := a x) ha.snd hv)

/-- For the commutator coming from a cutoff, pay only first-order cost:
subtract from the cutoff its value at the point. -/
theorem mul_res_dom :
    G.Dom (‖residual a (f • u) x‖^2) (‖residual a u x‖^2 + ‖first u x‖^2) := by
  let z : ℋ (X 4 → ℝ) := fun y => f y - f x
  have hz : G.Sym 2 z x (fun _ => 1) 1 := hf.sub (Gauge.Sym.const hf.val)
  have hd := mul_vanish_dom hz ha hu (Ev.all (sub_self _))
  have he : Ev (residual a (f • u) x =
      residual a (z • u) x + f x • residual a u x) := by
    evt [hz.uc 2 le_rfl, hu] with hz hu
    have e : f • u = z • u + f x • u := by
      funext y
      exact (sub_add_cancel _ _).symm.trans
        (congrArg (· + _) (sub_smul (f y) (f x) (u y)).symm)
    rw [e, residual_add _ (hz.smul hu) (v := f x • u), residual_smul _ hu]
    exact (contDiffAt_const (c := f x)).smul hu
  dominance only [he, hd, hf.val]

end

/-- Switch on just within `(r,r+d)`. -/
def ramp (r d : ℝ) (x : X 4) := Real.smoothTransition (3*d⁻¹*x 0 - (3*d⁻¹*r + 1))

theorem ramp_reg (r d) (k : ℕ∞) : ContDiff ℝ (k : WithTop ℕ∞) (ramp r d) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_apply ℝ ℝ 0)).sub contDiff_const)

theorem ramp_zero {r d} (hd : 0 < d) {x : X 4} (hx : x 0 ≤ r) :
    ramp r d =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [((continuous_apply 0).continuousAt (x := x)).eventually
    (gt_mem_nhds (hx.trans_lt (show r < r + d/3 by price only [hd])))] with y hy
  change y 0 < _ at hy
  apply Real.smoothTransition.zero_of_nonpos
  field_simp
  linarith only [hy]

theorem ramp_one {r d} (hd : 0 < d) {x : X 4} (hx : r+d ≤ x 0) :
    ramp r d =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [((continuous_apply 0).continuousAt (x := x)).eventually
    (lt_mem_nhds ((show r + 2*d/3 < r+d by price only [hd]).trans_le hx))] with y hy
  change _ < y 0 at hy
  apply Real.smoothTransition.one_of_one_le
  field_simp
  linarith only [hy]

theorem ramp_sym {G : Gauge} {d : ℋ ℝ} (hd : G.Dom d⁻¹ 1)
    (r : ℋ ℝ) (k : ℕ∞) (x : ℋ (X 4)) :
    G.Sym k (ramp r d) x (fun _ => 1) 1 := by
  let L : ℋ (X 4 →L[ℝ] ℝ) := (3*d⁻¹) • ContinuousLinearMap.proj 0
  have hL : G.Drift k (fun y => L y) x (fun _ => 1) 1 := by
    refine Gauge.Drift.of_linear L fun i => ?_
    change G.Dom (3*d⁻¹*axis (X 4) i 0) _
    dominance only [hd]
  exact (hL.sub (Gauge.Drift.const (3*d⁻¹*r+1))).smoothTransition

/-! ## From retarded to general

'Retarded' for the estimate just requires zero full first jet on
the initial slice.

1. `short`: polynomial energy cost over a (very short)
   inverse-polynomial `timespan`, by elementary outflow energy.
2. `endpoint`: `Paid` implies endpoint estimate for retarded trials,
   even on long intervals, using the trace estimate.
3. `late`: cut off `u` to test (2); pay for the commutator by (1).
-/

/-- Bulk estimate with polynomial loss for retarded fields with given support. -/
def Paid (K : Scale) (s : Stage) (a : ℋ (LinearEq ι))
    (r t : ℋ ℝ) (S : ℋ (Set (X 4))) : Prop :=
  ∀ u : ℋ (X 4 → ι → ℝ), Ev (COn 2 u (s.slab (Icc r t))) →
    Ev (∀ x ∈ s.slab (Icc r t), u x ≠ 0 → x ∈ S) →
    Ev (∀ x ∈ s.slab {r}, first u x = 0) →
    Loss K (bulk s r t (first u)) (bulk s r t (residual a u))

/-- Polynomial coefficient costs on a stage with outflow. -/
def Charged (K : Scale) (s : Stage) (a : ℋ (LinearEq ι)) : Prop :=
  ∃ M : ℋ ℝ, K.Modt M ∧ Ev (Invoice s a M)

/-- Short time energy lasts on an inverse-polynomial scale. -/
private def timespan (ι : Type) [Fintype ι] (M : ℝ) :=
  (fee ι M)⁻¹

theorem fee_pos {M : ℝ} (hm : 1 ≤ M) : 0 < fee ι M :=
  mul_pos (tax_pos _) (pow_pos (zero_lt_one.trans_le hm) _)

theorem slab_mono {I J : Set ℝ} (h : I ⊆ J) : s.slab I ⊆ s.slab J :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem space_mono {I J : Set ℝ} (h : I ⊆ J) :
    spaceTime s.slice I ⊆ spaceTime s.slice J :=
  fun _ hx => ⟨h hx.1, hx.2⟩

theorem sqOn_mono {S T : Set (X 4)} (h : S ⊆ T) {u : X 4 → E}
    (hi : IntegrableOn (fun x => ‖u x‖^2) T) :
    sqOn S u ≤ sqOn T u :=
  setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall h)

theorem bulk_congr (hs : s.Valid) {r t} {u v : X 4 → E}
    (h : EqOn u v (s.slab (Icc r t))) : bulk s r t u = bulk s r t v :=
  setIntegral_congr_fun (measurable_spaceTime hs measurableSet_Icc)
    fun _ hx => by rw [h (spaceTime_subset _ _ hx)]

theorem bulk_add (hs : s.Valid) {r t b} (hb : b ∈ Icc r t) {u : X 4 → E}
    (hi : IntegrableOn (fun x => ‖u x‖^2) (spaceTime s.slice (Icc r t))) :
    bulk s r t u ≤ bulk s r b u + bulk s b t u := by
  let S := spaceTime s.slice (Icc r t)
  let A := spaceTime s.slice (Icc r b)
  let B := spaceTime s.slice (Icc b t)
  have ha : A ⊆ S := space_mono (Icc_subset_Icc_right hb.2)
  have hb' : B ⊆ S := space_mono (Icc_subset_Icc_left hb.1)
  have hab : S \ A ⊆ B := by
    rintro x ⟨hx, hn⟩
    have h : b ≤ x 0 := le_of_not_gt fun h => hn ⟨⟨hx.1.1, h.le⟩, hx.2⟩
    exact ⟨⟨h, hx.1.2⟩, hx.2⟩
  have h := sqOn_mono hab (hi.mono_set hb')
  unfold sqOn at h
  rw [setIntegral_sdiff (measurable_spaceTime hs measurableSet_Icc) hi ha] at h
  exact sub_le_iff_le_add'.mp h

/-- Basic regularity for an energy test. -/
structure Trial (s : Stage) (a : ℋ (LinearEq ι))
    (r t : ℋ ℝ) (u : ℋ (X 4 → ι → ℝ)) : Prop where
  stage : s.Valid
  time : Ev (r ≤ t)
  cts : Ev (ContinuousOn a s.D)
  reg : Ev (COn 2 u (s.slab (Icc r t)))

section
variable {a : ℋ (LinearEq ι)} {r t b v M : ℋ ℝ} {u : ℋ (X 4 → ι → ℝ)}
    {S : ℋ (Set (X 4))}

namespace Trial
variable (h : Trial s a r t u)
include h

theorem int : Ev (IntegrableOn (fun x => ‖residual a u x‖^2)
    (spaceTime s.slice (Icc r t))) := by
  evt [h.reg, h.cts] with hr hc
  exact residual_int h.stage isCompact_Icc hr (hc.mono fun _ hx => hx.1)

theorem int_first : Ev (IntegrableOn (fun x => ‖first u x‖^2)
    (spaceTime s.slice (Icc r t))) := by
  evt [h.reg] with hr
  have hf : COn 1 (first u) (s.slab (Icc r t)) :=
    fun _ hx => first_reg (hr _ hx)
  exact ((hf.continuousOn.norm.pow 2).integrableOn_compact
    (h.stage.compact_slab isCompact_Icc)).mono_set (spaceTime_subset ..)

theorem sub (hb : Ev (b ≤ v)) (hi : Ev (Icc b v ⊆ Icc r t)) :
    Trial s a b v u :=
  ⟨h.stage, hb, h.cts, by
    evt [h.reg, hi] with hr hi
    exact fun x hx => hr x (slab_mono hi hx)⟩

theorem pre (hb : Ev (b ∈ Icc r t)) : Trial s a r b u :=
  h.sub (hb.mono And.left) (hb.mono fun h => Icc_subset_Icc_right h.2)

theorem post (hb : Ev (b ∈ Icc r t)) : Trial s a b t u :=
  h.sub (hb.mono And.right) (hb.mono fun h => Icc_subset_Icc_left h.1)

theorem bill (hi : Ev (Icc b v ⊆ Icc r t)) :
    Loss K (bulk s b v (residual a u)) (input s r t a u) := by
  apply loss_le
  evt [h.int, hi] with hr hi
  exact ⟨bulk_nonneg .., (sqOn_mono (space_mono hi) hr).trans
    (le_add_of_nonneg_left (eSq_nonneg ..))⟩

theorem born (hb : Ev (b ≤ t)) :
    Loss K (input s r b a u) (input s r t a u) := by
  apply loss_le
  evt [h.int, hb] with hr hb
  exact ⟨input_nonneg .., add_le_add le_rfl
    (sqOn_mono (space_mono (Icc_subset_Icc_right hb)) hr)⟩

variable (hm : K.Modt M) (hi : Ev (Invoice s a M))
include hm hi

private theorem short (hd : Ev (t ≤ r + timespan ι M)) :
    Loss K (eSq s.slice t u) (input s r t a u) ∧
      Loss K (bulk s r t (first u)) (input s r t a u) := by
  have hc : K.Modt (fee ι M * Real.exp 1) := by
    unfold fee
    dominance only [hm]
  have he : Ev (eSq s.slice t u + bulk s r t (first u) ≤
      (fee ι M * Real.exp 1) * input s r t a u) := by
    evt [hi, hd, h.time, h.reg] with hi hd ht hr
    simpa only [feeExp, timespan, mul_inv_cancel₀ (fee_pos hi.one).ne']
      using hi.energy ht hr (sub_le_iff_le_add'.mpr hd)
  constructor
  · refine Loss.mk hc ?_
    evt [he]
    rw [Real.norm_of_nonneg (eSq_nonneg ..)]
    exact (le_add_of_nonneg_right (bulk_nonneg ..)).trans he
  · refine Loss.mk hc ?_
    evt [he]
    rw [Real.norm_of_nonneg (bulk_nonneg ..)]
    exact (le_add_of_nonneg_left (eSq_nonneg ..)).trans he

private theorem endpoint (hp : Paid K s a r t S)
    (hs : Ev (∀ x ∈ s.slab (Icc r t), u x ≠ 0 → x ∈ S))
    (hz : Ev (∀ x ∈ s.slab {r}, first u x = 0)) :
    Loss K (eSq s.slice t u) (bulk s r t (residual a u)) := by
  have hz' : Ev (eSq s.slice r u = 0) := by
    evt [hz]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun y hy => ?_)
    rw [hz _ ⟨(interior_subset hy : y ∈ s.slice r), rfl⟩, norm_zero]
    simp
  have hc : K.Modt (fee ι M) := by unfold fee; dominance only [hm]
  have he : Loss K (eSq s.slice t u)
      (bulk s r t (residual a u) + bulk s r t (first u)) := by
    refine Loss.mk hc ?_
    evt [h.time, h.reg, hi, hz'] with ht hr hi hz
    rw [Real.norm_of_nonneg (eSq_nonneg ..)]
    simpa only [input, hz, zero_add] using hi.trace ht hr
  have refl (x : ℋ ℝ) : Loss K x x := Loss.iff_boost.mpr fun _ _ => Gauge.Dom.refl
  exact he.trans ((refl _).join (hp u h.reg hs hz)
    (Ev.all ⟨add_nonneg (bulk_nonneg ..) (bulk_nonneg ..), le_rfl⟩))

private theorem ramp_cost (hd : Ev (t ≤ r + timespan ι M)) :
    Loss K (bulk s r t (residual a (ramp r (timespan ι M) • u))) (input s r t a u) := by
  have hc : K.Modt (timespan ι M)⁻¹ := by
    simp only [timespan, inv_inv]
    unfold fee
    dominance only [hm]
  let d : ℋ ℝ := timespan ι M
  let v : ℋ (X 4 → ι → ℝ) := ramp r d • u
  let f : ℋ (X 4 → ℝ) := fun x => ‖residual a u x‖^2 + ‖first u x‖^2
  have hf : Ev (IntegrableOn f (spaceTime s.slice (Icc r t))) := by
    evt [h.int, h.int_first] with h₁ h₂
    exact h₁.add h₂
  have he : Loss K (bulk s r t (residual a v))
      (∫ x in spaceTime s.slice (Icc r t), f x) := by
    refine Loss.integral (Ev.all (measurable_spaceTime h.stage measurableSet_Icc))
      hf (Ev.all fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    intro x hx
    have hx' : Ev (x ∈ s.slab (Icc r t)) :=
      hx.mono fun hx => spaceTime_subset _ _ hx
    apply Loss.iff_boost.mpr
    intro L hl
    have hdom : L.g.Dom (a x) 1 := by
      refine (Scale.Bd.zero_iff.mp (hm.boost hl)).mono_left ?_
      evt [hi, hx']
      exact (hi.all x hx'.1).trans (le_abs_self _)
    have hu : Ev (CAt 2 u x) := by
      evt [h.reg, hx'] with hr hx'
      exact hr x hx'
    exact mul_res_dom (ramp_sym (Scale.Bd.zero_iff.mp (hc.boost hl)) r _ x) hdom hu
  apply he.trans
  apply (h.bill (b := r) (v := t) (K := K) (Ev.all fun hx => hx)).join (h.short hm hi hd).2
  evt [h.int, h.int_first] with h₁ h₂
  exact ⟨integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _),
    (integral_add h₁ h₂).le⟩

private theorem late (hp : Paid K s a b t S)
    (hb : Ev (b ≤ r))
    (hs : Ev (∀ x ∈ s.slab (Icc r t), u x ≠ 0 → x ∈ S)) :
    Loss K (eSq s.slice t u) (input s r t a u) := by
  let d : ℋ ℝ := timespan ι M
  have hd : Ev (0 < d) := hi.mono fun hi => inv_pos.mpr (fee_pos hi.one)
  by_cases hd' : Ev (t ≤ r+d)
  · exact (h.short hm hi hd').1
  have ht : Ev (r+d ∈ Icc r t) := by
    evt [hd, Ev.not_iff.mpr hd'] with hd h
    exact ⟨le_add_of_nonneg_right hd.le, (not_le.mp h).le⟩
  -- `t > r+d`. Retarded test `v` for the slab from `b` to `t`.
  let v : ℋ (X 4 → ι → ℝ) := ramp r d • u
  have hz : Ev (∀ x : X 4, x 0 ≤ r → v =ᶠ[𝓝 x] 0) := by
    evt [hd]
    intro x hx
    filter_upwards [ramp_zero hd hx] with y hy
    change ramp r d y • u y = 0
    rw [hy, zero_smul]
  have he : Ev (∀ x : X 4, r+d ≤ x 0 → v =ᶠ[𝓝 x] u) := by
    evt [hd]
    intro x hx
    filter_upwards [ramp_one hd hx] with y hy
    change ramp r d y • u y = _
    rw [hy, one_smul]
  have hb' : Ev (r ∈ Icc b t) := Ev.and_iff.mpr ⟨hb, h.time⟩
  have hv : Trial s a b t v := by
    refine ⟨h.stage, hb'.mono fun h => h.1.trans h.2, h.cts, ?_⟩
    evt [hz, h.reg] with hz hr
    intro x hx
    rcases le_total (x 0) r with hh|hh
    · exact contDiffAt_const.congr_of_eventuallyEq (hz x hh)
    exact (ramp_reg _ _ _).contDiffAt.smul (hr x ⟨hx.1, hh, hx.2.2⟩)
  -- `v` agrees at endpoint, so apply (2).
  have h₁ : Loss K (eSq s.slice t u) (bulk s b t (residual a v)) := by
    have hs' : Ev (∀ x ∈ s.slab (Icc b t), v x ≠ 0 → x ∈ S) := by
      evt [hz, hs]
      intro x hx hn
      have hh : r ≤ x 0 := le_of_not_gt fun h => hn (hz x h.le).self_of_nhds
      refine hs x ⟨hx.1, hh, hx.2.2⟩ (fun e => hn ?_)
      change ramp r d x • u x = 0
      rw [e, smul_zero]
    have hz' : Ev (∀ x ∈ s.slab {b}, first v x = 0) := by
      evt [hz, hb]
      intro x hx
      rw [first_congr (hz x ((show x 0 = b from hx.2).trans_le hb)), first_zero]
    refine (hv.endpoint hm hi hp hs' hz').congr ?_ (Ev.all rfl)
    evt [he, ht]
    exact integral_congr_ae (.of_forall fun y => congrArg (fun z => ‖z‖^2)
      (first_congr (he (X.cons t y) ht.2)))
  -- Split bulk residual cost of `v`: zero, ramp interval, last interval.
  have h₂ : Loss K (bulk s r (r+d) (residual a v)) (input s r t a u) :=
    ((h.pre ht).ramp_cost hm hi (Ev.all le_rfl)).trans (h.born (ht.mono And.right))
  have h₃ : Loss K (bulk s (r+d) t (residual a u)) (input s r t a u) :=
    h.bill (ht.mono fun ht => Icc_subset_Icc_left ht.1)
  refine h₁.trans (h₂.join h₃ ?_)
  evt [hv.int, (hv.post hb').int, hb', ht, he, hz] with i i' hb' ht he hz
  have zero : bulk s b r (residual a v) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [residual_congr _ (hz x hx.1.2), residual_zero, norm_zero]
    simp
  refine ⟨bulk_nonneg .., (bulk_add h.stage hb' i).trans ?_⟩
  rw [zero, zero_add]
  refine (bulk_add h.stage ht i').trans (add_le_add le_rfl ?_)
  exact (bulk_congr h.stage fun x hx => residual_congr _ (he x hx.2.1)).le

end Trial

theorem Charged.stage (h : Charged K s a) : s.Valid := by
  obtain ⟨_, _, hm⟩ := h
  exact Ev.const_iff.mp (hm.mono fun h => h.stage)

theorem Charged.cts (h : Charged K s a) : Ev (ContinuousOn a s.D) := by
  obtain ⟨_, _, hm⟩ := h
  exact hm.mono fun h => h.cts

/-- A retarded estimate ending at `t` gives `Gain` even from later
starting times. -/
theorem Paid.gain (hp : Paid K s a b t S) (hc : Charged K s a)
    (hb : Ev (b ≤ r)) (hrt : Ev (r ≤ t)) : Gain K s a r t S := by
  intro u hu hs
  have h : Trial s a r t u := ⟨hc.stage, hrt, hc.cts, hu⟩
  obtain ⟨_, hm, hi⟩ := hc
  exact h.late hm hi hp hb hs

theorem Charged.trans (h : Charged K s a) (hb : Ev (b ∈ Icc r t))
    (g₁ : Gain K s a r b univ) (g₂ : Gain K s a b t univ) :
    Gain K s a r t univ := by
  intro u hu _
  have hh : Trial s a r t u :=
    ⟨h.stage, hb.mono fun h => h.1.trans h.2, h.cts, hu⟩
  have h₁ := (g₁ u (hh.pre hb).reg (by simp)).trans (hh.born (hb.mono And.right))
  have h₂ : Loss K (bulk s b t (residual a u)) (input s r t a u) :=
    hh.bill (hb.mono fun hb => Icc_subset_Icc_left hb.1)
  exact (g₂ u (hh.post hb).reg (by simp)).trans
    (h₁.join h₂ (Ev.all ⟨input_nonneg .., le_rfl⟩))

end

/-! ## Stitching one period -/

theorem cost_shift {d : ℝ} (hp : Function.Periodic s.slice d)
    {a : LinearEq ι} (ha : Cyl.Periodic a d) {r t C}
    (h : CostAt s a r t univ C) : CostAt s a (r+d) (t+d) univ C := by
  intro u hu _
  let D : X 4 := X.cons d 0
  let v := fun x => u (x + D)
  have hv : COn 2 v (s.slab (Icc r t)) := by
    rw [← Stage.region_eq] at hu ⊢
    intro x hx
    refine (hu (x+D) ?_).comp x (contDiffAt_id.add contDiffAt_const)
    simpa only [region, mem_ofPred_eq, Pi.add_apply, D, X.cons_zero, X.tail_add,
      X.tail_cons, add_zero, hp _, mem_Icc, add_le_add_iff_right] using hx
  have hf x : first v x = first u (x+D) := by
    funext i
    cases i with
    | none => rfl
    | some i => simp only [first_some, v, pd_comp_add_right]
  have he z : eSq s.slice (z+d) u = eSq s.slice z v := by
    unfold eSq
    rw [hp z]
    simp only [hf, D, ← X.cons_add, add_zero]
  have hz (x) : residual a v x = residual a u (x+D) := by
    have hj : jet v (pd 0 v) x = jet u (pd 0 u) (x+D) := hf x
    have hh : a (x+D) = a x := ha x
    rw [residual, residual, hh, Coeff.acc, Coeff.acc, Coeff.vel, Coeff.vel, hj]
    simp only [WP.vel, pds_cons, pds_nil, v, pd_comp_add_right]
  have hs : (fun x => x+D) ⁻¹' spaceTime s.slice (Icc (r+d) (t+d)) =
      spaceTime s.slice (Icc r t) := by
    ext x
    simp only [spaceTime, mem_preimage, region, mem_ofPred_eq, Pi.add_apply, D, X.cons_zero,
      X.tail_add, X.tail_cons, add_zero, hp _, mem_Icc, add_le_add_iff_right]
  rw [he, he, ← (measurePreserving_add_right volume D).setIntegral_preimage_emb
    (Homeomorph.addRight D).measurableEmbedding, hs]
  simp_rw [← hz]
  exact h v hv (by simp)

variable {a : ℋ (LinearEq ι)}

theorem undo_echo (hs : s.Valid) (hp : Ev (Cyl.Periodic a s.L))
    {r t d : ℋ ℝ} (hd : Ev (∃ z : ℤ, d = z • s.L))
    (hg : Gain K s a (r+d) (t+d) univ) :
    Gain K s a r t univ := by
  obtain ⟨C, hc, he⟩ := hg.cost
  apply Gain.mk hc
  evt [he, hd, hp]
  obtain ⟨z, hz⟩ := hd
  have hz' : (-z) • s.L = -d := by rw [hz, neg_smul]
  have h₁ : Function.Periodic s.slice (-d) := hz' ▸ hs.echo.zsmul (-z)
  have h₂ : Cyl.Periodic a (-d) := by
    rw [← hz', zsmul_eq_mul]
    exact hp.int_mul _
  simpa using cost_shift h₁ h₂ he

/-- Successful endpoint: can propagate to t from any earlier (nonnegative) time. -/
def Success (K : Scale) (s : Stage) (a : ℋ (LinearEq ι)) (t : ℋ ℝ) : Prop :=
  ∀ r : ℋ ℝ, Ev (r ∈ Icc 0 t) → Gain K s a r t univ

theorem period_gain (hc : Charged K s a) (hp : Ev (Cyl.Periodic a s.L))
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 s.L) → Success K s a t)
    {r t : ℋ ℝ} (hrt : Ev (r ≤ t)) (ht : Ev (t ≤ r+s.L)) :
    Gain K s a r t univ := by
  let z : ℋ ℤ := (existsUnique_add_zsmul_mem_Ico hc.stage.pos r 0).choose
  let d : ℋ ℝ := z • s.L
  have hd : Ev (r+d ∈ Icc 0 s.L) := by
    evt []
    have hd : r+d ∈ Ico 0 (0+s.L) := (existsUnique_add_zsmul_mem_Ico hc.stage.pos r 0).choose_spec.1
    rw [zero_add] at hd
    exact Ico_subset_Icc_self hd
  have hd' : Ev (r+d ∈ Icc 0 (t+d)) := by
    evt [hd, hrt]
    exact ⟨hd.1, add_le_add hrt le_rfl⟩
  refine undo_echo hc.stage hp (d := d) (Ev.all ⟨z, rfl⟩) ?_
  by_cases hb : Ev (t+d ≤ s.L)
  · refine h _ ?_ _ hd'
    evt [hd', hb]
    exact ⟨hd'.1.trans hd'.2, hb⟩
  have hb : Ev (s.L ∈ Icc (r+d) (t+d)) := by
    evt [hd, Ev.not_iff.mpr hb] with hd hb
    exact ⟨hd.2, (not_le.mp hb).le⟩
  refine hc.trans hb (h s.L (Ev.all ⟨hc.stage.pos.le, le_rfl⟩) _ hd) ?_
  refine undo_echo hc.stage hp (d := -s.L) (Ev.all ⟨-1, by simp⟩) ?_
  apply h
  · evt [ht, hd, hb]
    exact ⟨by linarith only [hb.2], by linarith only [hd.2, ht]⟩
  · evt [hb]
    exact ⟨by simp, add_le_add hb.2 le_rfl⟩

/-- Can run from the beginning to every strictly earlier
standard-part endpoint. -/
def Earlier (K : Scale) (s : Stage) (a : ℋ (LinearEq ι)) (q : ℝ) : Prop :=
  ∀ (t : ℋ ℝ), Ev (t ∈ Icc 0 s.L) → ∀ b : ℝ, b < q → Cv t b → Success K s a t

private theorem shadow_closed {α : Type} [TopologicalSpace α] [FirstCountableTopology α]
    {P : (ℋ α) → Prop} (h : Sat P) : IsClosed {z | ∃ x, P x ∧ Cv x z} := by
  refine ⟨isOpen_iff_mem_nhds.mpr fun z hz => ?_⟩
  obtain ⟨s, hs, he⟩ := Spillover.uniform_sat (l := 𝓝 z) id (fun x => ¬P x)
    (by simpa only [not_not]) (fun x hx hp => hz ⟨x, hp, hx⟩)
  refine mem_of_superset (eventually_eventually_nhds.mpr hs) ?_
  rintro y hy ⟨x, hp, hc⟩
  exact he x (hc.ev hy) hp

/-- To get `Gain` within one period, it suffices at each time to provide
a `Paid` estimate on a short interval ending there, assuming gain strictly
earlier (at standard parts scale). -/
theorem run_period (hc : Charged K s a)
    (step : ∀ q ∈ Icc 0 s.L, Earlier K s a q →
      ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 s.L) → Cv t q →
        ∃ r ∈ Icc 0 s.L, (r = 0 ∨ r < q) ∧ Paid K s a r t univ) :
    ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 s.L) → Success K s a t := by
  let bad (t : ℋ ℝ) := Ev (t ∈ Icc 0 s.L) ∧ ¬ Success K s a t
  have sat : Sat bad := by
    unfold bad Success Gain Loss
    sati
  let S := {q : ℝ | ∃ t : ℋ ℝ, bad t ∧ Cv t q}
  have mem {q} (h : q ∈ S) : q ∈ Icc 0 s.L := by
    obtain ⟨_, ht, hq⟩ := h
    exact hq.mem_closed isClosed_Icc ht.1
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset (shadow_closed sat) (@mem)
  intro t₀ ht
  by_contra h
  have ne : S.Nonempty := by
    obtain ⟨q, _, hq⟩ := exists_cv_mem isCompact_Icc ht
    exact ⟨q, t₀, ⟨ht, h⟩, hq⟩
  obtain ⟨q, hq, first⟩ := compact.exists_isLeast ne
  have he : Earlier K s a q := by
    intro t ht b hb hcv
    by_contra hn
    exact hb.not_ge (first ⟨t, ⟨ht, hn⟩, hcv⟩)
  have hqm := mem hq
  obtain ⟨t, ⟨ht, hn⟩, hcv⟩ := hq
  obtain ⟨r, hr, hh, hp⟩ := step q hqm he t ht hcv
  apply hn
  intro v hv
  by_cases hl : Ev (r ≤ v)
  · exact hp.gain hc hl (hv.mono And.right)
  have hr' := hh.resolve_left (by
    rintro rfl
    exact hl (hv.mono And.left))
  have hv' : Ev (v ∈ Icc 0 r) :=
    Ev.and_iff.mpr ⟨hv.mono And.left, (Ev.not_iff.mpr hl).mono fun h => (not_le.mp h).le⟩
  have hrt := hcv.ev (le_mem_nhds hr')
  exact hc.trans (b := r) (Ev.and_iff.mpr ⟨hv'.mono And.right, hrt⟩)
    (he r (Ev.all hr) r hr' cv_const v hv') (hp.gain hc (Ev.all le_rfl) hrt)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
