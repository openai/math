module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Quiet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Stokes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Stress -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Energy estimate on bounded moving domains

Includes the trace variant with no exponential but a spacetime norm on the right.
The proof uses the wave stress current as in V A5.3. We use Stokes' inequality
in a form that does not require regularity of the boundary (via partition of
unity and local decomposition into currents pointing in constant directions).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

-- begin internal

section
namespace Bulk
open scoped Price
open scoped Accelerate FastAdditive
open Set Filter
open scoped Topology

open Stress Stokes

variable {a b M : ℝ} {s : Set (X 4)} {p : X 4 → WP}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u v : X 4 → E} {f : X 4 → ℝ}

/-! ## Energy flux for a scalar projection -/

/-- Spatial-slice data for a possibly inhomogeneous pair (velocity independent). -/
def data (u v : X 4 → E) (t : ℝ) : YData E := (slice u t, slice v t)

variable {t : ℝ} {x : X 3}

lemma slice_jet (hu : DifferentiableAt ℝ u (X.cons t x)) :
    (data u v t).jet x = jet u v (X.cons t x) := by
  funext k
  cases k with
  | none => rfl
  | some i => exact Fin.cases rfl (fun j => pd_slice j hu) i

lemma slice_wp (hu : CAt 2 u (X.cons t x)) (hv : CAt 1 v (X.cons t x)) (q : WP) :
    q.spatial (data u v t) x = q.vel u v (X.cons t x) := by
  simp only [WP.spatial, data, fun i j => pds_slice [i, j] hu, pd_slice _ hv.diff1]
  rfl

/-- Relate actual evolution of the jet to the model time derivative in Stress. -/
lemma time_jet (hu : CAt 2 u (X.cons t x)) (hv : CAt 1 v (X.cons t x)) :
    kick (p (X.cons t x)) (data u v t) x =
      pd 0 (jet u v) (X.cons t x) - error p u v (X.cons t x) := by
  funext k
  rw [Pi.sub_apply, ← pd_apply 0 (hu.jet hv).diff1, error]
  cases k with
  | none => simp [kick, data, slice]
  | some μ =>
    cases μ using Fin.cases with
    | zero => simp [kick, slice_wp hu hv]
    | succ i =>
      simp only [kick, data, Fin.cases_succ, pd_slice _ hv.diff1, jet_some_succ]
      rw [pd_comm _ _ hu, Pi.sub_def, pd_sub _ (hu.pd 0 (by decide)).diff1 hv.diff1, sub_sub_cancel]

variable (A : E →L[ℝ] ℝ)

/-- Current for a single real projection. -/
def pulse (p : X 4 → WP) (u v : X 4 → E) (y : X 4) : X 4 :=
  J (p y) (proj A (jet u v y))

lemma pulse_reg {y} (hu : CAt 2 u y) (hv : CAt 1 v y) (hp : CAt 1 p y) :
    CAt 1 (pulse A p u v) y :=
  cAt_J hp (cAt_proj A (hu.jet hv))

lemma pulse_slice {i : Fin 3}
    (hu : CAt 2 u (X.cons t x)) (hv : CAt 1 v (X.cons t x)) (hp : CAt 1 p (X.cons t x)) :
    pd i (fun z => J (slice p t z) (proj A ((data u v t).jet z)) i.succ) x =
      pd i.succ (fun y => pulse A p u v y i.succ) (X.cons t x) := by
  have h := CAt.pi_iff.mp (pulse_reg A hu hv hp) i.succ
  refine (pd_congr i ?_).trans (pd_slice i h.diff1)
  filter_upwards [(cAt_cons (k := 0) t x).continuousAt.eventually
    (hu.ev (by decide))] with z hz
  rw [slice_jet (hz.diff (by decide))]
  rfl

lemma source_real {m y z f : ℝ} (hm : 1 ≤ m) (hy : 0 ≤ y) (he : z ≤ m * y + f) :
    150 * m ^ 2 * y ^ 2 + 500 * m ^ 2 * y ^ 2 +
      2 * (25 * (3 * m ^ 2) * y * z) ≤
      1000 * m ^ 3 * (y ^ 2 + f ^ 2) := by
  have hm0 : 0 ≤ m := by positivity
  linear_combination
    (150 * m ^ 2 * y) * he +
    (75 * m ^ 2) * (sq_nonneg (y-f)) +
    (m ^ 2 * (725*y^2 + 75*f^2)) * hm +
    (m ^ 2 * (125*y^2 + 925*f^2)) * hm0

/-- Bound the divergence. We have:
* spatial divergence estimate, involving the model time derivative;
* time derivative estimate, involving the actual time derivative.
The discrepancy is controlled by the equation error. -/
lemma pump_one (hA : ‖A‖ ≤ 1) (hM : 1 ≤ M)
    (y : X 4) (hu : CAt 2 u y) (hv : CAt 1 v y) (hp : CAt 1 p y) (hg : (p y).Good)
    (hc : ‖p y‖ ≤ M) (hd : ∀ i, ‖pd i p y‖ ≤ M)
    (he : ‖error p u v y‖ ≤ M * ‖jet u v y‖ + f y) :
    |dv (pulse A p u v) y| ≤ 1000 * M ^ 3 * (‖jet u v y‖ ^ 2 + f y ^ 2) := by
  obtain ⟨t, x, rfl⟩ : ∃ (t : ℝ) (x : X 3), y = X.cons t x := ⟨y 0, y.tail, by simp⟩
  have hs := spatial (d := data u v t) A (cAt_slice hu) (cAt_slice hv) (cAt_slice hp)
    hg hM hc (fun i => by rw [pd_slice i hp.diff1]; apply hd)
  dsimp only at hs
  simp only [pulse_slice A hu hv hp] at hs
  simp only [slice_jet (hu.diff (by decide)), slice,
    time_jet hu hv, proj_sub, form_sub] at hs
  have ht := pd_J_bound hp hg (cAt_proj A (hu.jet hv)) hM hc (hd 0) 0
  rw [pd_proj A 0 (hu.jet hv)] at ht
  have h := form_bound (proj A (jet u v (X.cons t x))) (proj A (error p u v (X.cons t x)))
    (abs_K hM hc 0)
  unfold dv
  rw [Fin.sum_univ_succ]
  refine le_trans ?_ (source_real hM (norm_nonneg _) he)
  unfold pulse at *
  price! only [ht, hs, h, proj_bound A hA (jet u v (X.cons t x)),
    proj_bound A hA (error p u v (X.cons t x))]

/-! ## Energy flux -/

open Module (finrank)

variable [FiniteDimensional ℝ E]

/-- Current summed over Auerbach coordinates. -/
def current (p : X 4 → WP) (u v : X 4 → E) (y : X 4) : X 4 :=
  ∑ i, pulse (Auer.proj E i) p u v y

lemma current_reg {y} (hu : CAt 2 u y) (hv : CAt 1 v y) (hp : CAt 1 p y) :
    CAt 1 (current p u v) y :=
  ContDiffAt.sum fun _ _ => pulse_reg _ hu hv hp

variable (E) in
/-- Dimension-only factor in the estimates for the vector-valued current. -/
def base : ℝ :=
  let d : ℝ := finrank ℝ E
  max (max 1 (d^2 * 20)) <| max (d*75) (d*1000)

variable (E) in
def rate (M : ℝ) : ℝ := base E * M ^ 5

omit [FiniteDimensional ℝ E] in
lemma absorb {x y : ℝ} {k : ℕ} (hM : 1 ≤ M)
    (h : x*y ≤ base E) (hk : k ≤ 5) :
    x * (y * M ^ k) ≤ rate E M := by
  rw [← mul_assoc]
  exact mul_le_mul h (pow_le_pow_right₀ hM hk) (zero_le_one.trans (one_le_pow₀ hM))
    (zero_le_one.trans (le_max_of_le_left (le_max_left ..)))

omit [FiniteDimensional ℝ E] in
lemma rate_one (hM : 1 ≤ M) : 1 ≤ rate E M := by
  exact one_le_mul_of_one_le_of_one_le (le_max_of_le_left (le_max_left ..)) (one_le_pow₀ hM)

omit [FiniteDimensional ℝ E] in
lemma rate_square (hM : 1 ≤ M) :
    1 + (rate E M) ^ 2 ≤ (1 + base E ^ 2) * M ^ 10 := by
  have h := one_le_pow₀ (n := 10) hM
  unfold rate
  linear_combination h

lemma lower {y} (hg : (p y).Good) (hM : 1 ≤ M) (hc : ‖p y‖ ≤ M)
    (hq : ∀ ξ, ‖ξ‖ ^ 2 ≤ M * (p y).quad ξ) :
    ‖jet u v y‖ ^ 2 ≤ rate E M * current p u v y 0 := by
  let d := current p u v y 0
  have eq : d = ∑ i, J (p y) (proj (Auer.proj E i) (jet u v y)) 0 := Finset.sum_apply ..
  have nn : 0 ≤ d := eq.symm ▸ Finset.sum_nonneg fun i _ => density_nonneg _ hg
  have hM3 : 0 ≤ 20 * M ^ 3 := by positivity
  have h0 := mul_nonneg hM3 nn
  have h : ‖jet u v y‖ ≤ finrank ℝ E * Real.sqrt (20 * M ^ 3 * d) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))).mpr
      fun k => Auer.norm_le fun i => ?_
    refine (norm_le_pi_norm (proj (Auer.proj E i) (jet u v y)) k).trans
      ((Real.le_sqrt (norm_nonneg _) h0).mpr ?_)
    rw [eq]
    exact (coercive _ hg hM hc hq).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => density_nonneg (proj (Auer.proj E j) (jet u v y)) hg)
        (Finset.mem_univ i)) hM3)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow, Real.sq_sqrt h0, ← mul_assoc _ _ d]
  apply mul_le_mul_of_nonneg_right _ nn
  exact absorb hM (le_max_of_le_left (le_max_right ..)) (by decide)

lemma upper {y} (hM : 1 ≤ M) (hc : ‖p y‖ ≤ M) :
    current p u v y 0 ≤ rate E M * ‖jet u v y‖ ^ 2 := by
  rw [current, Finset.sum_apply]
  have h (i) : |pulse (Auer.proj E i) p u v y 0| ≤ 75 * M ^ 2 * ‖jet u v y‖ ^ 2 :=
    (abs_J _ hM hc 0).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (proj_bound _ (Auer.proj_le E i) _) 2) (by positivity))
  refine (le_abs_self _).trans ((sum_bound h).trans ?_)
  rw [Fintype.card_fin, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact absorb hM (le_max_of_le_right (le_max_left ..)) (by decide)

lemma dv_current {y} (hu : CAt 2 u y) (hv : CAt 1 v y) (hp : CAt 1 p y) :
    dv (current p u v) y = ∑ i, dv (pulse (Auer.proj E i) p u v) y := by
  have reg (μ i) := (CAt.pi_iff.mp (pulse_reg (Auer.proj E i) hu hv hp) μ).diff1
  simp only [dv, current, Finset.sum_apply, pd_sum _ (fun i _ => reg _ i)]
  rw [Finset.sum_comm]

lemma pump (hM : 1 ≤ M)
    (y : X 4) (hu : CAt 2 u y) (hv : CAt 1 v y) (hp : CAt 1 p y) (hg : (p y).Good)
    (hc : ‖p y‖ ≤ M) (hd : ∀ i, ‖pd i p y‖ ≤ M)
    (he : ‖error p u v y‖ ≤ M * ‖jet u v y‖ + f y) :
    |dv (current p u v) y| ≤ rate E M * (‖jet u v y‖ ^ 2 + f y ^ 2) := by
  rw [dv_current hu hv hp]
  refine (sum_bound fun i =>
    pump_one _ (Auer.proj_le E i) hM y hu hv hp hg hc hd he).trans ?_
  rw [Fintype.card_fin, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact absorb hM (le_max_of_le_right (le_max_right ..)) (by decide)

lemma future_current {y} (hg : (p y).Good) :
    Future (p y).metric dtCov (current p u v y) :=
  Finset.sum_induction _ _ (fun _ _ => hg.temporal.future_add) (future_zero ..)
    fun _ _ => future _ hg hg.temporal.isMetric hg.metric_inv

lemma current_zero {y} (h : jet u v y = 0) : current p u v y = 0 := by
  have z : J (p y) 0 = 0 := by ext; simp [J, form]
  simp [current, pulse, h, z, proj]

/-- Nonnegative weighted balance. -/
def Leaks (a b : ℝ) (s : Set (X 4)) (p : X 4 → WP) (u v : X 4 → E) : Prop :=
  ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → (∀ t, 0 ≤ w t) →
    0 ≤ balance a b s (fun x => w (x 0) • current p u v x)

lemma weighted_reg (hp : Regular p s) (hu : COn 2 u s) (hv : COn 1 v s)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    COn 1 (fun x => w (x 0) • current p u v x) s :=
  fun x hx => (hw.comp (by fun_prop)).contDiffAt.smul
    (current_reg (hu x hx) (hv x hx) (hp.smooth x hx))

lemma window_leaks (hs : Window (uIcc a b) s)
    (hp : Regular p (closure s)) (hu : COn 2 u (closure s)) (hv : COn 1 v (closure s))
    (he : Escapes (fun x => (p x).metric) (Real.sign (b-a)) s ∨ Buffered s (jet u v)) :
    Leaks a b s p u v := by
  intro w hw hn
  refine nonneg hs ?_ (fun x hx => (hp.good x hx).temporal)
    (fun x hx => cAt_T (hp.smooth x hx)) ?_ (weighted_reg hp hu hv hw)
    (fun x hx => (future_current (hp.good x hx)).smul (hn _)) ?_
  · exact fun x hx => ((hp.good x hx).cAt_metric.continuousAt.comp
      (hp.smooth x hx).continuousAt).continuousWithinAt
  · exact fun x hx => timelike (hp.good x hx).temporal.isMetric (hp.good x hx).metric_inv
  · exact he.imp_right fun hb x hx hn =>
      (hb x hx hn).mono fun y hy => by simp only [current_zero hy, smul_zero]

open Torus

omit [FiniteDimensional ℝ E] in
lemma jet_periodic (hu : ∀ x, DifferentiableAt ℝ u (X.cons t x))
    (hp : Per (slice u t)) (hv : Per (slice v t)) :
    Per (slice (jet u v) t) := by
  intro x k
  unfold slice
  rw [← slice_jet (hu _), ← slice_jet (hu _)]
  funext μ
  cases μ with
  | none => exact hp x k
  | some i => exact Fin.cases (hv x k) (fun j => hp.pd j x k) i

lemma box_leaks
    (hp : Regular p (slab (uIcc a b)))
    (hu : COn 2 u (slab (uIcc a b))) (hv : COn 1 v (slab (uIcc a b)))
    (hp' : ∀ t ∈ uIcc a b, Per (slice p t))
    (hu' : ∀ t ∈ uIcc a b, Per (slice u t))
    (hv' : ∀ t ∈ uIcc a b, Per (slice v t)) :
    Leaks a b (box a b) p u v := by
  intro w hw _
  refine (box_balance (weighted_reg hp hu hv hw) ?_).ge
  intro t ht x k
  have cp := hp' t ht x k
  have cj := jet_periodic (fun z => (hu (X.cons t z) ht).diff (by decide))
    (hu' t ht) (hv' t ht) x k
  unfold slice at cp cj ⊢
  simp only [X.cons_zero, current, pulse, cp, cj]

omit [FiniteDimensional ℝ E] in
lemma jet_cont (hu : COn 2 u s) (hv : COn 1 v s) : ContinuousOn (jet u v) s :=
  fun x hx => ((hu x hx).jet (hv x hx)).continuousAt.continuousWithinAt

/-- Given the leakage sign, everything is set for abstract energy estimates. -/
theorem charge (hs : Zone a b s) (hl : Leaks a b s p u v)
    {r : Set (X 4)} (sub : closure s ⊆ r)
    (hp : Regular p r) (hu : COn 2 u r) (hv : COn 1 v r)
    (hM : 1 ≤ M) (hc : Cost p r M) (hf : ContinuousOn f r)
    (he : ∀ x ∈ s, ‖error p u v x‖ ≤ M * ‖jet u v x‖ + f x) :
    Charge a b s (current p u v) (fun x => ‖jet u v x‖ ^ 2) (fun x => f x ^ 2) (rate E M) := by
  have m := subset_closure.trans sub
  exact ⟨hs, fun x hx => current_reg (hu x (sub hx)) (hv x (sub hx)) (hp.smooth x (sub hx)),
    ((jet_cont hu hv).mono sub).norm.pow 2, (hf.mono sub).pow 2, fun x => sq_nonneg _,
    fun x => sq_nonneg _, hl, rate_one hM,
    fun x hx => lower (hp.good x (m hx)) hM (hc.coeff x (m hx)) (hc.quad x (m hx)),
    fun x hx => upper hM (hc.coeff x (m hx)),
    fun x hx => pump hM x (hu x (m hx)) (hv x (m hx)) (hp.smooth x (m hx))
      (hp.good x (m hx)) (hc.coeff x (m hx)) (hc.deriv x (m hx)) (he x hx)⟩

/-! ## Homogeneous uniqueness -/

omit [FiniteDimensional ℝ E] in
lemma initial_zero (hw : Window (uIcc a b) s) (hu : COn 2 u (closure s))
    (hz : ∀ x ∈ s, x 0 = a → u x = 0 ∧ v x = 0)
    (y : X 4) (hy : y ∈ s) (ht : y 0 = a) : jet u v y = 0 := by
  obtain ⟨x, rfl⟩ : ∃ x : X 3, y = X.cons a x := ⟨y.tail, by rw [← ht]; simp⟩
  have h : slice u a =ᶠ[𝓝 x] 0 := by
    filter_upwards [(hw.cut_open left_mem_uIcc).mem_nhds hy] with z hz'
    exact (hz _ hz' rfl).1
  funext k
  cases k with
  | none => exact h.eq_of_nhds
  | some i =>
    cases i using Fin.cases with
    | zero => exact (hz _ hy rfl).2
    | succ j =>
      rw [jet_some_succ, ← pd_slice j ((hu _ (subset_closure hy)).diff (by decide)), pd_congr j h]
      exact pd_const _ _

end Bulk
end

-- end internal

public section

/-! ## Main estimates -/

open Bulk Stokes MeasureTheory -- internal

open Set Filter
open scoped Topology

variable {a b M : ℝ} {s : Set (X 4)} {p : X 4 → WP}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite-dimensional constant. -/
def tax (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] : ℝ := /-impl-/
  1 + base E ^ 2

theorem tax_pos : 0 < tax E := /-impl-/ by
  unfold tax
  positivity

variable {E} {u v : X 4 → E} {f : X 4 → ℝ}

/-- Window energy and trace inequalities, with polynomial loss parameter and
(for the energy inequality only) the usual exponential in time;
see `Estimates`. Either the window is outflow or one works away from the window boundary
(via the jet support). -/
theorem estimate (hw : Window (uIcc a b) s) (hp : Regular p (closure s))
    (hex : Escapes (fun x => (p x).metric) (Real.sign (b-a)) s ∨ Buffered s (jet u v))
    (hu : COn 2 u (closure s)) (hv : COn 1 v (closure s))
    (hM : 1 ≤ M) (hc : Cost p (closure s) M) (hf : ContinuousOn f (closure s))
    (he : ∀ x ∈ s, ‖error p u v x‖ ≤ M * ‖jet u v x‖ + f x) :
    Estimates a b s (jet u v) f (tax E * M ^ 10) := /-impl-/ by
  have h := charge (window_zone hw) (window_leaks hw hp hu hv hex) Subset.rfl hp hu hv hM hc hf he
  exact ⟨h.energy (rate_square hM), h.terminal (rate_square hM)⟩

/-- Window uniqueness (including closure), from zero data. -/
theorem Quiet.zero (hq : Quiet p u v (closure s))
    (hw : Window (uIcc a b) s)
    (hex : Escapes (fun x => (p x).metric) (Real.sign (b-a)) s)
    (hz : ∀ x ∈ s, x 0 = a → u x = 0 ∧ v x = 0) :
    EqOn (jet u v) 0 (closure s) := /-impl-/ by
  have cont := jet_cont hq.disp hq.vel
  refine EqOn.of_subset_closure ?_ cont continuousOn_const subset_closure Subset.rfl
  have hi := initial_zero hw hq.disp hz
  rcases eq_or_ne a b with rfl | hne
  · intro x hx
    apply hi x hx
    simpa using (show x 0 ∈ uIcc a a from hw.sub hx)
  have hs := window_zone hw
  obtain ⟨c, hc, cost⟩ := hq.toRegular.cost hs.compact
  obtain ⟨d, _, err⟩ := hq.uniform hs.compact
  have hM := le_max_of_le_left hc (c := d)
  have H := charge hs (window_leaks hw hq.toRegular hq.disp hq.vel (.inl hex))
    Subset.rfl hq.toRegular hq.disp hq.vel hM (cost.raise hq.toRegular (le_max_left ..))
    (continuousOn_const (c := (0 : ℝ)))
    fun x hx => by
      rw [add_zero]
      exact (err x (subset_closure hx)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  have h := H.energy le_rfl
  have ha : trace s a (fun x => ‖jet u v x‖ ^ 2) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy => by simp [hi (X.cons a y) hy rfl]
  simp only [ha, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, add_zero, mul_zero] at h
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ (cont.mono subset_closure)
    continuousOn_const (hw.thick (inf_lt_sup.mpr hne))
  have h' := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall H.nnq) (hs.int H.cont)).mp
    (le_antisymm ((le_add_of_nonneg_left (trace_nonneg b H.nnq)).trans h) (integral_nonneg H.nnq))
  filter_upwards [h'] with x hx
  simpa using hx

/-- Weighted version on a periodic slab (with ordinary coordinate volume). -/
theorem estimate_periodic {L : ℝ} (hab : a ≤ b)
    (hp : Regular p (slab (Icc a b)))
    (hu : COn 2 u (slab (Icc a b))) (hv : COn 1 v (slab (Icc a b)))
    (hp' : ∀ t ∈ Icc a b, Torus.Per (slice p t))
    (hu' : ∀ t ∈ Icc a b, Torus.Per (slice u t))
    (hv' : ∀ t ∈ Icc a b, Torus.Per (slice v t))
    (hM : 1 ≤ M) (hc : Cost p (slab (Icc a b)) M)
    (hf : ContinuousOn f (slab (Icc a b)))
    (he : ∀ x ∈ slab (Icc a b), ‖error p u v x‖ ≤ M * ‖jet u v x‖ + f x)
    (hL : tax E * M^10 ≤ L) :
    let w := fun t => Real.exp (-L * t)
    let q := fun x => ‖jet u v x‖ ^ 2
    let s := {x : X 4 | x 0 ∈ Icc a b ∧ x.tail ∈ Torus.cube 3}
    w b * (∫ y in Torus.cube 3, q (X.cons b y)) + (∫ x in s, w (x 0) * q x) ≤
      tax E * M^10 * (w a * (∫ y in Torus.cube 3, q (X.cons a y)) +
        ∫ x in s, w (x 0) * f x ^ 2) := /-impl-/ by
  rw [← uIcc_of_le hab] at *
  intro w q s
  have h := charge (box_zone a b) (box_leaks hp hu hv hp' hu' hv')
    (box_closure a b) hp hu hv hM hc hf (fun x hx => he x hx.1)
  have e := h.weighted (rate_square hM) hL 0
  have ew : wt a b L 0 = w := by ext; simp [wt, sg, w, hab]
  dsimp only [trace] at e
  rw [ew, box_cut right_mem_uIcc, box_cut left_mem_uIcc] at e
  exact e

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
