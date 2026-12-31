module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit.Synthesis
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit

/-!
# Small-cost time profiles

Mq: local weight spikes, for charging array vertices and for
absorbing the (only slice controlled) correction trial.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Damping SmoothBranching.Ultra SmoothBranching.Rig.Zoom SmoothBranching.EAlg Filter Set MeasureTheory SmoothBranching.Ultra.Budget
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Topology ContDiff Interval

sb_fix_matrix

section
variable {β : Budget} {ι : Type*} [Nonempty ι] {s : Hy (Finset ι)} {g : Hy (ι → ℝ)}

lemma sum_hyper {f : Hy (ι → ℝ)} (hg : Ev (∀ i ∈ s, 0 ≤ g i))
    (h : ∀ i : Hy ι, Ev (i ∈ s) → f i ≲[β] g i) :
    (∑ i ∈ s, f i) ≲[β] ∑ i ∈ s, g i := by
  obtain ⟨C, hc, hp, bd⟩ := β.uniform (fun i => i ∈ s) f g h
  refine ⟨C, hc, hp, ?_⟩
  filter_upwards [hg, bd] with _ hg bd
  rw [abs_of_nonneg (Finset.sum_nonneg hg), Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
  simpa only [abs_of_nonneg (hg i hi)] using bd i hi

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Hy E}

lemma sum_hyper_jet {f : Hy (ι → E → F)} (hg : Ev (∀ i ∈ s, 0 ≤ g i))
    (h : ∀ i : Hy ι, Ev (i ∈ s) → AllJetAt β (g i) (f i) x) :
    AllJetAt β (∑ i ∈ s, g i) (fun y => ∑ i ∈ s, f i y) x := by
  intro k
  have cd : Ev (∀ i ∈ s, ContDiffAt ℝ k (f i) x) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi k).cd
  refine ⟨cd.mono ContDiffAt.sum, ?_⟩
  simp only [← Finset.sum_apply]
  ugrow [cd.mono jnorm_sum, show Ev (0 ≤ jnorm k (∑ i ∈ s, f i) x) from Eventually.of_forall fun _ => jnorm_nonneg ..,
    sum_hyper (f := fun i => jnorm k (f i) x) hg (fun i hi => (h i hi k).bound)]

end

/-- Single spike of width d and mass m. -/
def pip (d m t : ℝ) : ℝ := (m / d) / (1 + (t / d)^2)

lemma pip_nn {m d : ℝ} (hd : 0 < d) (hm : 0 ≤ m) (t : ℝ) : 0 ≤ pip d m t := by
  unfold pip; positivity

lemma pip_int {m d c : ℝ} (hd : 0 < d) :
    Integrable (fun t => pip d m (t-c)) ∧
    (∫ t, pip d m (t-c)) = Real.pi * m := by
  simp only [pip, div_eq_mul_inv (m/d)]
  refine ⟨((integrable_inv_one_add_sq.comp_div hd.ne').comp_sub_right c).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun t : ℝ => (1+(t/d)^2)⁻¹),
    Measure.integral_comp_div (fun t : ℝ => (1+t^2)⁻¹),
    abs_of_pos hd, integral_univ_inv_one_add_sq, smul_eq_mul]
  field_simp

section
open scoped SmoothBranching.Ultra.JGrow

variable [Zoom] [Depth] [Early] {l : ℕ}

lemma pip_plot {m d : Hy ℝ} (hd : Ev (r ≤ d)) (t c : Hy ℝ) :
    Plot subp (pip d m (t-c)) r (fun y => pip d m (y-c)) t := by
  simp only [Plot, pip, add_sub_right_comm, smul_eq_mul, add_div]
  jgrow [hd, r_pos]

lemma sum_spurt {ι : Type*} [Nonempty ι] {s : Hy (Finset ι)}
    {d m c : Hy (ι → ℝ)}
    (h : Ev (∀ i ∈ s, r ≤ d i ∧ 0 ≤ m i))
    (cost : (∑ i ∈ s, m i) ≺[level l] 1) :
    Spurt l (fun t => ∑ i ∈ s, pip (d i) (m i) (t-c i)) := by
  have nn (t : Hy ℝ) : Ev (∀ i ∈ s, 0 ≤ pip (d i) (m i) (t-c i)) := by
    filter_upwards [h, r_pos] with _ h hr i hi
    exact pip_nn (hr.trans_le (h i hi).1) (h i hi).2 _
  have ev : Ev (∀ i ∈ s,
      Integrable (fun t => pip (d i) (m i) (t-c i)) ∧
      (∫ t, pip (d i) (m i) (t-c i)) = Real.pi * m i) := by
    filter_upwards [h, r_pos] with _ h hr i hi using pip_int (hr.trans_le (h i hi).1)
  constructor
  · filter_upwards with _
    unfold pip; fun_prop (disch := intros; positivity)
  · exact ev_forall.mpr fun t => (nn t).mono Finset.sum_nonneg
  · filter_upwards [ev] with _ h using integrable_finsetSum _ (fun i hi => (h i hi).1)
  · have e : Ev ((∫ t, ∑ i ∈ s, pip (d i) (m i) (t-c i)) = Real.pi * ∑ i ∈ s, m i) := by
      filter_upwards [ev] with _ h
      rw [Finset.mul_sum, integral_finsetSum _ (fun i hi => (h i hi).1)]
      exact Finset.sum_congr rfl fun i hi => (h i hi).2
    ugrow [e, Ultra.Bound.const Real.pi, cost]
  · intro t
    simp only [Finset.mul_sum]
    refine (sum_hyper (g := m) (h.mono fun h i hi => (h i hi).2) ?_).trans (by ugrow [cost])
    intro i hi
    unfold pip
    ugrow [r_pos, (hi.mp (h.all i)).left]
  · intro t
    refine (sum_hyper_jet (nn t) ?_).mono (by ugrow [(nn t).mono Finset.sum_nonneg])
    intro i hi
    exact pip_plot (hi.mp (h.all i)).left _ _
  · intro t u
    have z := (nn t).mono Finset.sum_nonneg
    refine Budget.Bound.trans (y := (∑ i ∈ s, pip (d i) (m i) (t-c i)) * (1+|u-t|/r)^10) ?_
      (by ugrow [z])
    simp only [Finset.sum_mul]
    apply sum_hyper
    · filter_upwards [nn t] with _ hn i hi using mul_nonneg (hn i hi) (by positivity)
    intro i hi
    have e : Ev (t-c i = (u-c i) - (u-t)) := Eventually.of_forall fun _ => by ring
    unfold pip
    ugrow [r_pos, (hi.mp (h.all i)).left, e]

omit [Early] in
lemma Spurt.add {s t : Hy Profile1} (hs : Spurt l s) (ht : Spurt l t) :
    Spurt l (fun x => s x + t x) := by
  constructor
  · filter_upwards [hs.cont, ht.cont] with _ hs ht using hs.add ht
  · filter_upwards [hs.nn, ht.nn] with _ hs ht x using add_nonneg (hs x) (ht x)
  · filter_upwards [hs.int, ht.int] with _ hs ht using hs.add ht
  · have e : Ev ((∫ x, s x+t x) = (∫ x, s x) + (∫ x, t x)) := by
      filter_upwards [hs.int, ht.int] with _ hs ht using integral_add hs ht
    ugrow [e, hs.cost, ht.cost]
  · intro x; ugrow [hs.size x, ht.size x]
  · intro x
    exact ((hs.jet x).mono (by ugrow [hs.nn.all x, ht.nn.all x])).add
      ((ht.jet x).mono (by ugrow [hs.nn.all x, ht.nn.all x]))
  · intro x y; ugrow [hs.nn.all x, ht.nn.all x, hs.temp x y, ht.temp x y]

end

/-! ## Trial

Integrate the slice budget on time bins of width r, placing a
spike for each bin. To pay for pointwise jets through 300, use one
time derivative also controlled by the budget.
-/

def bins (r : ℝ) := Finset.range ⌊2/r⌋₊

def left (r : ℝ) (i : ℕ) := (i : ℝ) * r - 1

def mass (r : ℝ) (v : Profile1) (i : ℕ) :=
  r ^ (-1.05 : ℝ) * ∫ t in left r i..left r (i+1), |v t|

def binsFee (r : ℝ) (v : Profile1) (t : ℝ) :=
  ∑ i ∈ bins r, pip r (mass r v i) (t - left r i)

section
open intervalIntegral

lemma slice_budget {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : Profile1} {a r u : ℝ}
    (hr : 0 < r) (hu : u ∈ Icc a (a+r)) (hv : Continuous v)
    (h : ∀ t ∈ Icc a (a+r), ‖f t‖ ≤ v t ∧ ∃ y, HasDerivAt f y t ∧ ‖y‖ ≤ v t / r) :
    ‖f u‖ ≤ 3 * (∫ t in a..a+r, v t) / r := by
  choose y hy using fun t ht => (h t ht).2
  let G t := (∫ z in a..t, v z) / r
  have dG t : HasDerivAt G (v t / r) t :=
    (integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).div_const _
  have est t (ht : t ∈ Icc a (a+r)) : ‖f t - f a‖ ≤ G (a+r) := by
    have mono := monotoneOn_of_deriv_nonneg (convex_Icc a (a+r))
      (fun t _ => (dG t).continuousAt.continuousWithinAt)
      (fun t _ => (dG t).differentiableAt.differentiableWithinAt)
      (fun t h' => by
        rw [(dG t).deriv]
        exact div_nonneg ((norm_nonneg _).trans (h _ (interior_subset h')).1) hr.le)
    refine le_trans ?_ (mono ht ⟨by simpa using hr.le, le_rfl⟩ ht.2)
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun t => f t - f a) (f' := fun t => deriv f t) ?_ ?_ ?_ dG ?_ ht
    · exact fun t ht => ((hy t ht).1.continuousAt.sub continuousAt_const).continuousWithinAt
    · exact fun t ht => (((hy t (Ico_subset_Icc_self ht)).1.differentiableAt.hasDerivAt).sub_const _).hasDerivWithinAt
    · simp [G]
    · intro t ht
      have hz := hy t (Ico_subset_Icc_self ht)
      rw [hz.1.deriv]
      exact hz.2
  have bound t (ht : t ∈ Icc a (a+r)) : ‖f u‖ - 2 * G (a+r) ≤ v t := by
    linarith [est t ht, est u hu, norm_sub_norm_le (f u) (f a),
      (norm_sub_norm_le (f a) (f t)).trans_eq (norm_sub_rev ..), (h t ht).1]
  have e := integral_mono_on (μ := volume) (hu.1.trans hu.2) intervalIntegrable_const (hv.intervalIntegrable ..) bound
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_sub, mul_left_comm r 2] at e
  unfold G at e
  rw [mul_div_cancel₀ _ hr.ne'] at e
  rw [le_div_iff₀ hr, mul_comm]
  linarith

variable {r : ℝ} {v : Profile1}

structure Slice (r : ℝ) (v : Profile1) (u : Fabric) : Prop where
  cd : ∀ x ∈ ann, ContDiffAt ℝ 301 u x
  cont : Continuous v
  cost : (∫ t in Icc (-1:ℝ) 1, v t ^ 2) ≤ r ^ (2.2:ℝ)
  bound : ∀ x ∈ ann, jnorm 301 (fun y => u (x + r • y)) 0 ≤ v (x 0)

lemma spot_buffer {x y : V 4} (hx : x ∈ spotBand) (h : rad (x-y) ≤ 1/128) : y ∈ ann := by
  rw [mem_spotBand] at hx
  have l := rad_add_le (x-y) y
  have u := rad_sub_le x (x-y)
  rw [sub_add_cancel] at l
  rw [sub_sub_cancel] at u
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma Slice.pay {u : Fabric} (h : Slice r v u)
    (hr : 0 < r) (hs : r ≤ 1/128) {x : V 4} {a : ℝ}
    (hx : x ∈ spotBand) (ha : x 0 ∈ Icc a (a+r)) :
    jnorm 300 (fun y => u (x + r • y)) 0 ≤ 3 * (∫ t in a..a+r, |v t|) / r := by
  rw [jnorm_le_iff]
  intro k hk
  let e : V 4 := Pi.single 0 1
  let p t := ((t-x 0)/r) • e
  let f y := u (x+r • y)
  rw [← show p (x 0) = 0 by simp [p] ]
  refine slice_budget (f := fun t => iteratedFDeriv ℝ k f (p t)) hr ha h.cont.abs ?_
  intro t ht
  let z := x+r • p t
  have ze : z = x + (t-x 0) • e := by simp [z, p, smul_smul, mul_div_cancel₀ _ hr.ne']
  have zm : z ∈ ann := by
    apply spot_buffer hx
    rw [ze, sub_add_eq_sub_sub, sub_self, zero_sub, rad_neg, rad_smul,
      show rad e = 1 by simp [e, rad], mul_one, abs_le]
    constructor <;> linarith only [ht.1, ht.2, ha.1, ha.2, hs]
  have cd : ContDiffAt ℝ 301 f (p t) :=
    ContDiffAt.comp (f := fun y => x + r • y) _ (h.cd z zm) (by fun_prop)
  have j : jnorm 301 f (p t) ≤ |v t| := by
    simpa only [show z 0 = t by rw [ze]; simp [e],
      show (fun y => u (z+r • y)) = (fun y => f (p t + y)) by simp [z, f, smul_add, add_assoc],
      jnorm_comp_add_left, add_zero] using (h.bound z zm).trans (le_abs_self _)
  refine ⟨(iteratedFDeriv_le_jnorm (by omega)).trans j, ?_⟩
  have der : HasDerivAt p ((1/r) • e) t :=
    (((hasDerivAt_id' t).sub_const (x 0)).div_const r).smul_const e
  have df := (cd.differentiableAt_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_of_le hk))
  refine ⟨_, df.hasFDerivAt.comp_hasDerivAt _ der, (ContinuousLinearMap.le_opNorm ..).trans ?_⟩
  rw [norm_smul, show ‖e‖ = 1 by simp [e, Pi.norm_single], mul_one, Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc, mul_one, norm_fderiv_iteratedFDeriv]
  gcongr
  exact (iteratedFDeriv_le_jnorm (by omega)).trans j

lemma left_step (i : ℕ) : left r (i+1) = left r i + r := by
  unfold left; push_cast; ring

lemma bin_exists (hr : 0 < r) (hs : r ≤ 1/128) {t : ℝ} (ht : |t| ≤ 1/2) :
    ∃ i ∈ bins r, t ∈ Icc (left r i) (left r i + r) := by
  rw [abs_le] at ht
  let i := ⌊(t+1)/r⌋₊
  have hl : i * r ≤ t+1 := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (by linarith) hr.le))
  have hu := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((t+1)/r))
  refine ⟨i, Finset.mem_range.mpr (Nat.le_floor ?_), ⟨?_, ?_⟩⟩
  · push_cast; rw [le_div_iff₀ hr]; linarith only [hl, ht.2, hs]
  · unfold left; linarith only [hl]
  · change t+1 < (i+1:ℝ)*r at hu
    unfold left; linarith only [hu]

lemma mass_nn (hr : 0 < r) (i : ℕ) : 0 ≤ mass r v i := by
  unfold mass
  rw [left_step]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _)

lemma sum_mass {u : Fabric} (h : Slice r v u) (hr : 0 < r) :
    (∑ i ∈ bins r, mass r v i) ≤ r ^ (-1.05:ℝ) * (3 * r^(1.1:ℝ)) := by
  unfold bins mass
  rw [← Finset.mul_sum,
    sum_integral_adjacent_intervals (fun i _ => h.cont.abs.intervalIntegrable _ _)]
  gcongr
  rw [show left r 0 = -1 by simp [left] ]
  have hu : left r ⌊2/r⌋₊ ≤ 1 := by
    have := (le_div_iff₀ hr).mp (Nat.floor_le (show 0 ≤ 2/r by positivity))
    unfold left; linarith
  have p : 0 ≤ ∫ t in left r ⌊2/r⌋₊..1, |v t| :=
    intervalIntegral.integral_nonneg hu fun _ _ => abs_nonneg _
  refine (le_add_of_nonneg_right p).trans ?_
  rw [integral_add_adjacent_intervals (h.cont.abs.intervalIntegrable ..) (h.cont.abs.intervalIntegrable ..)]
  let A := r^(1.1:ℝ)
  apply le_of_mul_le_mul_left _ (show 0 < A by unfold A; positivity)
  rw [← intervalIntegral.integral_const_mul]
  have c : Continuous (fun t => v t ^ 2) := h.cont.pow 2
  refine (integral_mono_on (by norm_num) ((continuous_const.mul h.cont.abs).intervalIntegrable ..)
    ((c.add (continuous_const (y := A^2))).intervalIntegrable ..) ?_).trans ?_
  · intro t _
    change A * |v t| ≤ v t ^ 2 + A ^ 2
    nlinarith [sq_nonneg (A-|v t|), sq_abs (v t), sq_nonneg A, sq_nonneg (v t)]
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (c.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul,
    integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  have g := h.cost
  rw [show r^(2.2:ℝ) = A^2 by
    unfold A; rw [← Real.rpow_mul_natCast hr.le]; norm_num] at g
  change _ ≤ A * (3*A)
  linarith

end

section
variable [Zoom] [Depth] [Early] [Slow] {u : Hy Fabric} {l : ℕ}

structure TrialSpike (l : ℕ) (u : Hy Fabric) (s : Hy Profile1) : Prop extends Spurt l s where
  pay {x : Hy (V 4)} (hx : Ev (x ∈ spotBand)) :
    JetAt subp 300 (r^(1.05:ℝ) * s (x 0)) (fun y => u (x+r • y)) 0

lemma bins_spike (hl : level l ≤ subp) {v : Hy Profile1} (h : Ev (Slice r v u)) :
    TrialSpike l u (binsFee r v) := by
  have nn : Ev (∀ i, 0 ≤ mass r v i) := r_pos.mono mass_nn
  constructor
  · refine sum_spurt (nn.mono fun h i _ => ⟨le_rfl, h i⟩) ?_
    have e : Ev (0 ≤ ∑ i ∈ bins r, mass r v i) := nn.mono fun h => Finset.sum_nonneg fun i _ => h i
    tempoR [hl, e, r_pos.mp (h.mono sum_mass)]
  intro x hx
  have hs : Ev (r ≤ 1/128) := by tempoR []
  refine ⟨?_, ?_⟩
  · filter_upwards [h, hx] with _ h hx
    norm_num
    refine ContDiffAt.comp (f := fun y => x+r • y) _ ?_ (by fun_prop)
    simpa using (h.cd _ (spot_ann hx)).of_le (show (300:ℕ∞ω) ≤ 301 by norm_num)
  have ex : Ev (∃ i ∈ bins r, x 0 ∈ Icc (left r i) (left r i+r)) := by
    filter_upwards [r_pos, hs, hx] with _ hr hs hx
    exact bin_exists hr hs ((norm_le_pi_norm x 0).trans ((norm_le_rad x).trans
      ((mem_spotBand.mp hx).2.trans (by norm_num))))
  obtain ⟨i, hi⟩ := ev_exists.mp ex
  have facts : Ev (|x 0 - left r i| ≤ r ∧
      pip r (mass r v i) (x 0 - left r i) ≤ binsFee r v (x 0) ∧
      0 ≤ jnorm 300 (fun y => u (x+r • y)) 0 ∧
      jnorm 300 (fun y => u (x+r • y)) 0 ≤
      3 * (∫ t in left r i..left r (i+1), |v t|) / r) := by
    filter_upwards [r_pos, hs, hx, h, hi, nn] with _ hr hs hx h hi nn
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, Finset.single_le_sum
      (f := fun i => pip r (mass r v i) (x 0 - left r i))
      (fun i _ => pip_nn hr (nn i) _) hi.1, jnorm_nonneg .., ?_⟩
    · linarith [hi.2.1]
    · linarith [hi.2.2]
    rw [left_step]
    exact h.pay hr hs hx hi.2
  unfold pip mass at facts
  ugrow [facts, r_pos]

lemma Trial.spikes (h : Trial u) (hl : level l ≤ subp) :
    ∃ s : Hy Tiles, ∀ j : Hy ℤ, TrialSpike l (recenter j u) (s j) := by
  have e : Ev (∃ v : Tiles, ∀ j, Slice r (v j) (recenter j u)) := by
    filter_upwards [h.cd, h.cost] with _ hc ht
    choose v hv using ht
    refine ⟨v, fun j => ⟨fun x hx => ?_, (hv j).1, (hv j).2.1, (hv j).2.2⟩⟩
    exact (hc _ ((dy_eq_zero j).not.mpr (ann_mem hx))).comp _ (contDiff_dy _).contDiffAt
  obtain ⟨v, hv⟩ := ev_exists.mp e
  exact ⟨fun j => binsFee r (v j), fun j => bins_spike hl (hv.all j)⟩

end

/-! ## Anchor spikes -/

def hub (d : Kit) (j : ℤ) (i : Lift) := dy (-j) (d.vertex i).x

def deck (d : Kit) (j : ℤ) := d.onDeck (shift j - 8) (shift j)

section
variable {d : Kit} {j : ℤ} (hp : 0 < d.period)
  (hv : ∀ i ∈ d.slots, (d.v i).x ≠ 0)
include hp hv

lemma deck_mem {i : Lift} (hi : d.has i) (hm : hub d j i ∈ ann) :
    i ∈ deck d j := by
  have ne := ann_mem hm
  refine (Kit.mem_onDeck hp hv).mpr ⟨hi, ?_⟩
  rw [← show dy j (hub d j i) = (d.vertex i).x by rw [hub, dy_dy_neg],
    ell_dy ne, ell]
  have up := Real.log_nonpos (rad_nonneg _) (hm.2.trans (by norm_num))
  have low : -8 ≤ Real.log (rad (hub d j i)) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) hm.1)
    rw [show (1:ℝ)/128 = (2^7)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> linarith

lemma sparse_deck {B b : ℝ} (hb : d.Sparse B b) :
    ((deck d j).card : ℝ) ≤ (8+1) * (B/b) := by
  let a := shift j - 8
  suffices ∀ n : ℕ, ((d.onDeck a (a+n)).card : ℝ) ≤ (n+1:ℝ) * (B/b) by
    have := this 8
    norm_num [a] at this
    norm_num [deck]
    exact this
  intro n
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, one_mul] using hb a (d.onDeck a (a+0)) (by
      intro i hi
      obtain ⟨e, l, u⟩ := (Kit.mem_onDeck hp hv).mp hi
      exact ⟨e, l, u.trans (by linarith)⟩)
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, add_mul, one_mul]
    refine le_trans ?_ (add_le_add ih (hb (a+n) (d.onDeck (a+n) (a+n+1)) (fun _ => (Kit.mem_onDeck hp hv).mp)))
    rw [← Nat.cast_add, Nat.cast_le]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le ..)
    intro i
    simp only [Kit.mem_onDeck hp hv, Finset.mem_union, mem_Icc]
    rintro ⟨e, l, u⟩
    rcases le_total (ell (d.vertex i).x) (a+n) with h|h
    · exact .inl ⟨e, l, h⟩
    · exact .inr ⟨e, h, u⟩

end

section
variable {d : Hy Kit} {j : Hy ℤ} {i : Hy Lift} {x y : Hy (V 4)}

lemma seed_ne (hd : Optic.Foundation d) : Ev (∀ i ∈ d.slots, (d.v i).x ≠ 0) := by
  filter_upwards [hd.vertex] with _ hd i hi
  exact (dy_eq_zero _).not.mp (hd (i, 0) hi).mem

lemma norm_spot (hx : Ev (x ∈ spotBand)) : ‖x‖ ≐ 1 :=
  ann_norm (hx.mono fun h => spot_ann h)

lemma ann_near (hx : Ev (x ∈ spotBand)) (hy : ‖x-y‖ ≺ 1) :
    Ev (y ∈ ann) := by
  have h : Ev (rad (x-y) ≤ 1/128) := by ugrow [hy, rad_tick (x-y)]
  filter_upwards [hx, h] with _ hx h using spot_buffer hx h

lemma mem_near (hd : Optic.Foundation d) (hx : Ev (x ∈ spotBand))
    (hi : Ev (d.has i)) (hy : ‖x - hub d j i‖ ≺ 1) :
    Ev (i ∈ deck d j) := by
  filter_upwards [hd.positive, seed_ne hd, hi, ann_near hx hy]
  exact fun _ hp hv hi hy => deck_mem hp hv hi hy

lemma deck_count (hd : Optic.Foundation d) (j : Hy ℤ) :
    Nat.cast (deck d j).card ≲ d.slots.card := by
  have h : Ev (((deck d j).card:ℝ) ≤ (2 * 8 + 1) * d.slots.card) := by
    filter_upwards [hd.positive] with _ hp
    refine (Kit.card_onDeck (a := shift j - 8) (c := shift j) hp (by linarith)).trans ?_
    rw [sub_sub_cancel]
  ugrow [h, show Ev (0 ≤ ((deck d j).card:ℝ)) from .of_forall (Nat.cast_nonneg _)]

variable [Zoom] [Depth]

def gap (d : Hy Kit) (j : Hy ℤ) (x : Hy (V 4)) : Hy ℝ := d.rel r (dy j x)

lemma gap_ge (d : Hy Kit) (j : Hy ℤ) (x : Hy (V 4)) : Ev (r ≤ gap d j x) :=
  .of_forall (d.scale_le_rel ..)

variable [Early]

lemma gap_tick (d : Hy Kit) (j : Hy ℤ) (hx : ‖x‖ ≐ 1) :
    gap d j x ≐ r + d.distTo (dy j x) / 2^j := by
  simp only [gap, Kit.rel, rad_dy]
  ugrow [hx, rad_tick x, r_pos,
    show Ev (0 < (2:ℝ)^j) from Eventually.of_forall fun _ => (by positivity),
    show Ev (0 ≤ d.distTo (dy j x)) from .of_forall (d.distTo_nonneg _)]

lemma gap_near (hx : ‖x‖ ≐ 1) (hy : ‖y‖ ≐ 1)
    (hs : ‖x-y‖ ≺ gap d j x) : gap d j y ≐ gap d j x := by
  have h : Ev (|d.distTo (dy j y) - d.distTo (dy j x)| ≤ 2^j*‖x-y‖ ∧
      0 < (2:ℝ)^j ∧ 0 ≤ d.distTo (dy j y) ∧ 0 ≤ d.distTo (dy j x)) := by
    filter_upwards with _
    refine ⟨(d.abs_distTo_sub_le ..).trans ?_, by positivity, d.distTo_nonneg _, d.distTo_nonneg _⟩
    rw [norm_sub_rev, dy, dy, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  ugrow [h, r_pos, gap_tick d j hx, gap_tick d j hy, hs]

omit [Zoom] [Depth] [Early] in
lemma hub_norm (d : Kit) (j : ℤ) (i : Lift) (x : V 4) :
    ‖dy j x - (d.vertex i).x‖ = 2^j * ‖x - hub d j i‖ := by
  rw [← show dy j (hub d j i) = (d.vertex i).x by rw [hub, dy_dy_neg],
    dy, dy, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]

lemma gap_hit (hx : ‖x‖ ≐ 1) (hs : gap d j x ≺ 1) :
    ∃ i : Hy Lift, Ev (d.big i) ∧ ‖x-hub d j i‖ ≲ gap d j x := by
  let D : Hy ℝ := d.distTo (dy j x)
  have p : Ev (0 < (2:ℝ)^j) := Eventually.of_forall fun _ => by positivity
  have hD : Ev (0 ≤ D) := .of_forall (d.distTo_nonneg _)
  have t : gap d j x ≐ r + D/2^j := gap_tick d j hx
  have b : Ev (D + 2^j*r ≤ 2^j*‖x‖) := by ugrow [p, hD, t, r_pos, hx, hs]
  have ex : Ev (∃ i, d.big i ∧ 2^j * ‖x-hub d j i‖ < D + 2^j*r) := by
    filter_upwards [b, p, r_pos] with _ b p hr
    rcases d.distTo_approx (z := dy j x) (r := D + 2^j*r)
      (lt_add_of_pos_right _ (mul_pos p hr)) with h | ⟨i, hi, h⟩
    · rw [dy, norm_smul, Real.norm_of_nonneg p.le] at h; exact False.elim (b.not_gt h)
    exact ⟨i, hi, by rwa [← hub_norm]⟩
  obtain ⟨i, hi⟩ := ev_exists.mp ex
  exact ⟨i, hi.left, by ugrow [hi.right, p, hD, t, r_pos]⟩

lemma gap_hub (hx : ‖x‖ ≐ 1) (hi : Ev (d.big i)) :
    gap d j x ≲ r + ‖x-hub d j i‖ := by
  have h : Ev (d.distTo (dy j x) ≤ 2^j * ‖x-hub d j i‖ ∧
      0 < (2:ℝ)^j ∧ 0 ≤ d.distTo (dy j x)) := by
    filter_upwards [hi] with _ hi
    rw [← hub_norm]
    exact ⟨d.distTo_le_vertex hi _, by positivity, d.distTo_nonneg _⟩
  ugrow [h, gap_tick d j hx, r_pos]

end

def steps (r : ℝ) := Finset.range (⌊Real.log r⁻¹⌋₊ + 1)
def width (r : ℝ) (i : ℕ) := r * Real.exp i

lemma width_ge {r : ℝ} (hr : 0 < r) (i : ℕ) : r ≤ width r i :=
  le_mul_of_one_le_right hr.le (Real.one_le_exp (Nat.cast_nonneg _))

lemma step_exists {r D : ℝ} (hr : 0 < r) (hd : r ≤ D) (hu : D ≤ 1) :
    ∃ i ∈ steps r, width r i ≤ D ∧ D ≤ width r i * Real.exp 1 := by
  let a := Real.log (D/r)
  have hD := hr.trans_le hd
  have p : 0 ≤ a := Real.log_nonneg ((one_le_div hr).mpr hd)
  have e : D = r * Real.exp a := by
    unfold a; rw [Real.exp_log (by positivity), mul_div_cancel₀ _ hr.ne']
  refine ⟨⌊a⌋₊, Finset.mem_range.mpr (Nat.succ_le_succ (Nat.floor_mono ?_)), ?_, ?_⟩
  · apply Real.log_le_log (by positivity)
    rw [← one_div]; gcongr
  · rw [width, e]
    gcongr
    exact Nat.floor_le p
  · rw [width, mul_assoc, ← Real.exp_add, e]
    gcongr
    exact (Nat.lt_floor_add_one a).le

section
variable [Zoom] [Depth]

/-- Spikes covering the trial, radial shell cost and a seam
charge z along each deck vertex time. -/
structure Fees (l : ℕ) (d : Hy Kit) (u : Hy Fabric)
    (z : Hy ℝ) (j : Hy ℤ) (s : Hy Profile1) : Prop extends TrialSpike l u s where
  shell {x : Hy (V 4)} (hx : Ev (x ∈ spotBand)) :
    b^(1.1:ℝ) / gap d j x ≲ 1 + s (x 0)
  seam {i : Hy Lift} (hi : Ev (i ∈ deck d j)) {t : Hy ℝ}
    (ht : Ev (|t-hub d j i 0| ≤ r)) : z/r ≲ 1 + s t

def radial (d : Hy Kit) (j : Hy ℤ) : Hy Profile1 :=
  fun t => ∑ i ∈ deck d j ×ˢ steps r, pip (width r i.2) (b^(1.1:ℝ)) (t-hub d j i.1 0)

variable [Early] [Slow] {d : Hy Kit} {j : Hy ℤ} {l : ℕ}

lemma radial_spurt (hl : level l ≤ subp) (hc : Nat.cast (deck d j).card ≲[subp] b⁻¹) :
    Spurt l (radial d j) := by
  apply sum_spurt
  · filter_upwards [r_pos, b_pos] with _ hr hb i _ using ⟨width_ge hr _, by positivity⟩
  simp only [steps, Finset.sum_const, nsmul_eq_mul, Finset.card_product,
    Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have e : Ev (0 ≤ (⌊Real.log r⁻¹⌋₊:ℝ) ∧ (⌊Real.log r⁻¹⌋₊:ℝ) ≤ Real.log r⁻¹) :=
    log_r_tick.1.mono fun h => ⟨by positivity, Nat.floor_le h.le⟩
  tempoB [log_r_tick, e, hc, hl]

omit [Slow] in
lemma radial_near (hd : Optic.Foundation d) {x : Hy (V 4)}
    (hx : Ev (x ∈ spotBand)) (hs : gap d j x ≺ 1) :
    b^(1.1:ℝ) / gap d j x ≲ radial d j (x 0) := by
  obtain ⟨i, hi, hn⟩ := gap_hit (norm_spot hx) hs
  have hm := mem_near (j := j) hd hx (hi.mono fun h => h.1) (by ugrow [hn, hs])
  have ex : Ev (∃ k ∈ steps r, width r k ≤ gap d j x ∧ gap d j x ≤ width r k * Real.exp 1) := by
    have h : Ev (gap d j x ≤ 1) := by ugrow [hs]
    filter_upwards [r_pos, gap_ge d j x, h] with _ hr hd hu using step_exists hr hd hu
  obtain ⟨k, hk⟩ := ev_exists.mp ex
  have e : Ev (r ≤ width r k ∧ |x 0-hub d j i 0| ≤ ‖x-hub d j i‖ ∧
      pip (width r k) (b^(1.1:ℝ)) (x 0-hub d j i 0) ≤ radial d j (x 0)) := by
    filter_upwards [r_pos, b_pos, hm, hk.left] with _ hr hb hm hk
    exact ⟨width_ge hr _, norm_le_pi_norm (x-hub d j i) 0, Finset.single_le_sum
      (f := fun i : Lift × ℕ => pip (width r i.2) (b^(1.1:ℝ)) (x 0-hub d j i.1 0))
      (a := (i, k)) (fun i _ => pip_nn (hr.trans_le (width_ge hr _)) (by positivity) _)
      (Finset.mem_product.mpr ⟨hm, hk⟩)⟩
  unfold pip at e
  ugrow [r_pos, b_pos, hk.right, e, hn, Ultra.Bound.const (Real.exp 1)]

lemma fees (hd : Optic.Foundation d) (hc : Nat.cast d.slots.card ≲[subp] b⁻¹)
    {u : Hy Fabric} (hu : Trial u) (hl : level l ≤ subp)
    {z : Hy ℝ} (hz : Ev (0 ≤ z))
    (cost : ∀ j : Hy ℤ, (deck d j).card * z ≺[level l] 1) :
    ∃ s : Hy Tiles, ∀ j : Hy ℤ, Fees l d (recenter j u) z j (s j) := by
  obtain ⟨s, hs⟩ := hu.spikes hl
  let g : Hy Tiles := fun j t => ∑ i ∈ deck d j, pip r z (t-hub d j i 0)
  refine ⟨fun j t => s j t + g j t +
    ∑ i ∈ deck d j ×ˢ steps r, pip (width r i.2) (b^(1.1:ℝ)) (t-hub d j i.1 0), ?_⟩
  intro j
  change Fees _ _ _ _ _ (fun t => s j t + g j t + radial d j t)
  have f : Spurt l (radial d j) := radial_spurt hl (by ugrow [deck_count hd j, hc])
  have e : Spurt l (g j) :=
    sum_spurt (hz.mono fun hz _ _ => ⟨le_rfl, hz⟩) (by simpa using cost j)
  have nn (t : Hy ℝ) := ((hs j).nn.all t).and ((e.nn.all t).and (f.nn.all t))
  constructor
  · exact ⟨((hs j).toSpurt.add e).add f, fun {x} hx =>
      ((hs j).pay hx).mono (by ugrow [nn (x 0)])⟩
  · intro x hx
    by_cases hn : gap d j x ≺ 1
    · ugrow [radial_near hd hx hn, nn (x 0)]
    · tempoB [hn, nn (x 0)]
  intro i hi t ht
  have h : Ev (pip r z (t-hub d j i 0) ≤ g j t) := by
    filter_upwards [r_pos, hz, hi] with _ hr hz hi
    exact Finset.single_le_sum (f := fun i => pip r z (t-hub d j i 0))
      (fun _ _ => pip_nn hr hz _) hi
  unfold pip at h
  ugrow [nn t, h, r_pos, hz, ht]

end

section
variable [Zoom] [Depth] [Early] [Slow] {d : Hy Kit} {u : Hy Fabric}

lemma weak_fees (hd : Input.Weak d) (hu : Trial u) :
    ∃ s : Hy Tiles, ∀ j : Hy ℤ, Fees 2 d (recenter j u) 0 j (s j) :=
  fees hd.toFoundation (by tempoB [hd.count]) hu mac_subp (.of_forall le_rfl)
    (fun _ => by simp only [mul_zero]; ugrow [])

def Ticket (d : Hy Kit) (z : Hy ℝ) : Prop :=
  ∀ (i : Hy Lift), Ev (d.has i) → ∀ n : Hy (V 3), Ev (rad n = 1) → ∀ y : Hy (V 4),
    d.strongAmp b i.1 ^ 2 * pd 0 (Profile.phi (d.profile i.1) n) y ≺[spare] z

lemma strong_fees [Bench] [Bench.Brief] (hd : Input.Strong d) (hu : Trial u) :
    ∃ z : Hy ℝ, b^(1.1:ℝ) ≲ z ∧ Ticket d z ∧
      ∃ s : Hy Tiles, ∀ j : Hy ℤ, Fees 1 d (recenter j u) z j (s j) := by
  obtain ⟨B, hB, h⟩ := hd.sparse_charge
  refine ⟨√Bench.charge * (b/B) + b^(1.1:ℝ), by ugrow [h.left, b_pos], ?_,
    fees hd.toFoundation hd.count hu (spare_mac.trans mac_subp) ?_ ?_⟩
  · intro i hi n hn y
    have e : Ev (d.amp i.1 ^ 2 * |pd 0 (Profile.phi (d.profile i.1) n) y| ≤ Bench.charge / B) := by
      filter_upwards [h, hi, hn] with _ h hi hn using h.2.2 _ hi _ hn _
    unfold Kit.strongAmp
    ugrow [e, h.left, b_pos, Bench.charge_pos, Bench.charge_small]
  · filter_upwards [h.left, b_pos] with _ h hb; positivity
  · intro j
    have e : Ev (0 ≤ ((deck d j).card:ℝ) ∧ ((deck d j).card:ℝ) ≤ (8+1)*(B/b)) := by
      filter_upwards [hd.positive, seed_ne hd.toFoundation, h] with _ hp hv h
      exact ⟨by positivity, sparse_deck hp hv h.2.1⟩
    tempoB [e, h.left, hB, Bench.charge_pos, Bench.charge_small]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Exit
