module

public import OAI.MathematicalPhysics.NavierStokes.Kato.Equation
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.LocalTheory
public import OAI.Analysis.Volterra.PowerWeights
import OAI.Analysis.HeatKernel.Vector

/-!
# Kato estimates and local existence

For Paper IV, "Openness in the critical velocity space". We follow that proof,
contracting just in L⁶, then getting L∞ via L¹².

* `Triple` records the exponent conditions for a weighted quadratic estimate.
* Bootstrap: in L³ through time zero, in L∞ at positive times, solving the same
  integral equation (using compatibility of all interpretations).
* Splitting off a positive-time tail gives a bounded mild solution.
* Uniqueness by contraction near zero, then uniqueness in the bounded mild theory.
* `short`: existence and Lipschitz bounds for data in a small ball.
* See `Persistence` for restart of maximal solutions and classical PDE.
-/

open OAI.Analysis HeatKernel NormEstimates VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.BoundedMild

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open _root_.MeasureTheory Set Filter
open scoped Topology

namespace Kato

open Mixed
open Volterra hiding Solves life sol
open scoped FastNormed FastVector FastLp

scoped instance : Fact (1 ≤ (12 : ENNReal)) := ⟨by norm_num⟩

variable {ν T t : ℝ} {p r q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ q)]

/-! ## Response in L^q to initial data and tensor load -/

/-- Velocity tensor (when exponents match). -/
def stress (r : ENNReal) [Fact (1 ≤ r)] (u : ℝ → X p) : ℝ → Y r :=
  fun s => flux p r s (u s)

def response (ν : ℝ) (q : ENNReal) [Fact (1 ≤ q)] (f : X p) (F : ℝ → Y r) : ℝ → X q :=
  free ν p q f + duhamel 0 (kernel ν r q) F

/-- Integrability for the response, at each time, with compatible kernel exponents.
We push Duhamel across exponents here. A path with values in one L^p space can match
a path in another (same values a.e. in space at each positive time). Suppose the initial
data and tensor loads match, with p ≤ q and this validity condition for each response.
Then for positive viscosity the responses match (`Valid.response_ae`).
-/
structure Valid (ν : ℝ) (q : ENNReal) [Fact (1 ≤ q)] (T : ℝ) (F : ℝ → Y r) : Prop where
  le : r ≤ q
  integ {t : ℝ} : t ∈ Icc 0 T →
    IntervalIntegrable (fun s => kernel ν r q t s (F s)) volume 0 t

section

variable {p' r' q' : ENNReal} [Fact (1 ≤ p')] [Fact (1 ≤ r')] [Fact (1 ≤ q')]

lemma outer_ae (hp : p⁻¹ + q⁻¹ = r⁻¹) (hp' : p'⁻¹ + q'⁻¹ = r'⁻¹)
    {x : X p} {y : X q} {x' : X p'} {y' : X q'}
    (hx : x =ᵐ[volume] x') (hy : y =ᵐ[volume] y') :
    outerLp p q r ℝ x y =ᵐ[volume] outerLp p' q' r' ℝ x' y' := by
  refine (outerLp_ae hp x y).trans (EventuallyEq.trans ?_ (outerLp_ae hp' x' y').symm)
  exact (hx.and hy).mono fun _ h => congrArg₂ outer h.1 h.2

variable {F : ℝ → Y r} {G : ℝ → Y r'}
variable (hν : 0 < ν)
include hν

lemma kernel_ae (hr : r ≤ q) (hr' : r' ≤ q') {x : Y r} {y : Y r'} (h : x =ᵐ[volume] y)
    {s : ℝ} (hst : s < t) :
    kernel ν r q t s x =ᵐ[volume] kernel ν r' q' t s y := by
  have hz : 0 < RCLike.re (ν * (t - s)) := mul_pos hν (sub_pos.mpr hst)
  refine (Lp.coeFn_neg _).trans (EventuallyEq.trans (EventuallyEq.neg ?_) (Lp.coeFn_neg _).symm)
  refine (stokesLp_ae hr hz x).trans ?_
  rw [stokes_congr hz h]
  exact (stokesLp_ae hr' hz y).symm

/-- Reinterpret just the load; nothing changes in the Duhamel integrals. -/
lemma Valid.transfer (h : Valid ν q T F) (hr : r' ≤ q) (f : X p)
    (e : ∀ s ∈ Ioc 0 T, F s =ᵐ[volume] G s) :
    Valid ν q T G ∧ EqOn (response ν q f F) (response ν q f G) (Icc 0 T) := by
  have eq {t} (ht : t ∈ Icc 0 T) (s) (hs : s ∈ Ioo 0 t) :
      kernel ν r q t s (F s) = kernel ν r' q t s (G s) :=
    Lp.ext (kernel_ae hν h.le hr (e s ⟨hs.1, hs.2.le.trans ht.2⟩) hs.2)
  refine ⟨⟨hr, ?_⟩, fun t ht => congrArg (free ν p q f t + ·) (integral_congr_Ioo ht.1 (eq ht))⟩
  intro t ht
  have hi := h.integ ht
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1] at hi ⊢
  exact hi.congr_fun (fun s hs => eq ht s hs) measurableSet_Ioo

theorem Valid.response_ae (h : Valid ν q T F) (h' : Valid ν q' T G)
    (hp : p ≤ q) (hp' : p' ≤ q') {f : X p} {g : X p'} (hfg : f =ᵐ[volume] g)
    (e : ∀ s ∈ Ioc 0 T, F s =ᵐ[volume] G s) (ht : t ∈ Ioc 0 T) :
    response ν q f F t =ᵐ[volume] response ν q' g G t := by
  refine (Lp.coeFn_add ..).trans (EventuallyEq.trans ?_ (Lp.coeFn_add ..).symm)
  refine (free_ae hν hp hp' hfg ht.1).add ?_
  have ht' := Ioc_subset_Icc_self ht
  exact lp_interval_ae ht'.1 (h.integ ht') (h'.integ ht') fun s hs =>
    kernel_ae hν h.le h'.le (e s ⟨hs.1, hs.2.le.trans ht.2⟩) hs.2

end

/-! ## Scale-invariant estimates -/

/-- Time weight. -/
def weight (q : ENNReal) := -heatGain 3 3 q

lemma weight_three : weight 3 = 0 := by simp [weight]

lemma weight_six : weight 6 = 1 / 4 := by norm_num [weight, heatGain]

lemma weight_twelve : weight 12 = 3 / 8 := by norm_num [weight, heatGain]

lemma weight_top : weight ⊤ = 1 / 2 := by norm_num [weight, heatGain]

section

variable (hν : 0 < ν)
include hν

theorem gauge_free (hq : 3 ≤ q) :
    ∃ C > (0 : ℝ), ∀ f T, gauge (weight q) T (free ν 3 q f) ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hc⟩ := free_le hν hq
  exact ⟨C, hC, fun f _ => Volterra.gauge_le (by positivity) (fun t ht => hc f t ht.1)⟩

/-- For weighted vanishing at zero we approximate by heat-smoothed data. -/
theorem vanishes_free (hq : 3 ≤ q) (hw : 0 < weight q) (f : X 3) (T : ℝ) :
    Vanishes (weight q) T (free ν 3 q f) := by
  obtain ⟨C, _, hc⟩ := free_le hν hq
  refine ⟨(free_cont hν hq f).mono (fun _ ht => ht.1), ?_⟩
  rw [Vanishes.lim_iff]
  refine tendsto_order.mpr ⟨fun _ h => eventually_mem_nhdsWithin.mono fun _ ht =>
    h.trans_le (mul_nonneg (Real.rpow_nonneg ht.1.le _) (norm_nonneg _)), ?_⟩
  intro ε hε
  let g := free ν 3 3 f
  have lim : Tendsto (fun s => C * ‖f - g s‖) (𝓝[>] 0) (𝓝 0) := by
    have h := free_self_cont hν (by norm_num) f 0 self_mem_Ici
    simpa only [Mixed.free_zero, sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := f).sub (h.mono Ioi_subset_Ici_self).tendsto).norm.const_mul C
  obtain ⟨s, hs, small⟩ := (eventually_mem_nhdsWithin.and
    (lim.eventually (gt_mem_nhds (half_pos hε)))).exists
  -- The evolution from g(s) stays regular and vanishes with the weight.
  have lim' : Tendsto (fun t => t ^ weight q * ‖free ν 3 q f (s + t)‖) (𝓝 0) (𝓝 0) := by
    have shift : Tendsto (s + ·) (𝓝 0) (𝓝 s) := by
      simpa using (continuousAt_id (x := 0)).tendsto.const_add s
    have c := (free_cont hν hq f).continuousAt (Ioi_mem_nhds hs)
    simpa only [zero_mul, Function.comp_def] using (weight_lim hw).mul (c.tendsto.comp shift).norm
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lim'.eventually (gt_mem_nhds (half_pos hε)))] with t ht lt
  rw [← free_free hν le_rfl hq hs ht.1] at lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (norm_le_norm_sub_add _ (free ν 3 q (g s) t)) (Real.rpow_nonneg ht.1.le _))
  rw [← Pi.sub_apply, ← free_sub, mul_add, ← add_halves ε]
  exact add_lt_add ((hc _ _ ht.1).trans_lt small) lt

end

/-- Use L^p for both velocities, L^r for product and L^q for output. -/
structure Triple (p r q : ENNReal) : Prop where
  start : 3 ≤ q
  square : p⁻¹ + p⁻¹ = r⁻¹
  le : r ≤ q
  order : -1 < power r q
  early : weight p + weight p < 1
  scaling : weight q = weight p + weight p - power r q - 1

private lemma inv_add (r : ENNReal) : (2 * r)⁻¹ + (2 * r)⁻¹ = r⁻¹ := by
  rw [← two_mul, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma triple_6 (q : ENNReal) (hq : 3 ≤ q) (hw : weight q < 1 / 2) :
    Triple 6 3 q := by
  have eq : power 3 q = -weight q - 1 / 2 := by unfold power weight; ring
  refine ⟨hq, by convert inv_add 3 using 3 <;> norm_num, hq, ?_, ?_, ?_⟩
  · linarith only [eq, hw]
  · rw [weight_six]
    norm_num
  · rw [weight_six, eq]
    ring

theorem triple_three : Triple 6 3 3 := triple_6 3 le_rfl (by rw [weight_three]; norm_num)
theorem triple_six : Triple 6 3 6 := triple_6 6 (by norm_num) (by rw [weight_six]; norm_num)
theorem triple_twelve : Triple 6 3 12 :=
  triple_6 12 (by norm_num) (by rw [weight_twelve]; norm_num)

theorem triple_top : Triple 12 6 ⊤ := by
  have eq : power 6 ⊤ = -3 / 4 := by norm_num [power, heatGain]
  refine ⟨le_top, by convert inv_add 6 using 3 <;> norm_num, le_top, ?_, ?_, ?_⟩
  · rw [eq]
    norm_num
  · rw [weight_twelve]
    norm_num
  · rw [weight_top, weight_twelve, eq]
    norm_num

lemma pos_six : 0 < weight 6 := by rw [weight_six]; norm_num

lemma pos_twelve : 0 < weight 12 := by rw [weight_twelve]; norm_num

lemma pos_top : 0 < weight ⊤ := by rw [weight_top]; norm_num

namespace Triple

variable (h : Triple p r q) (hν : 0 < ν)
include h hν

theorem estimate :
    ∃ D > 0, ∀ T, QuadraticBound (weight p) (weight q)
      (fun u : ℝ → X p => duhamel 0 (kernel ν r q) (stress r u)) D T := by
  obtain ⟨_, k⟩ := kernelOn hν h.le h.order
  exact quadratic k (outerLp p p r ℝ) h.early h.scaling

variable {u : ℝ → X p}

theorem valid (hu : Vanishes (weight p) T u) : Valid ν q T (stress r u) := by
  obtain ⟨_, k⟩ := kernelOn hν h.le h.order
  exact ⟨h.le, fun ht => (k T).integrable_power h.early (hu.square (outerLp p p r ℝ)) ht⟩

theorem vanishes (hw : 0 < weight q) (f : X 3) (hu : Vanishes (weight p) T u) :
    Vanishes (weight q) T (response ν q f (stress r u)) := by
  obtain ⟨_, _, est⟩ := h.estimate hν
  exact (vanishes_free hν h.start hw f T).add ((est T).vanishes hu)

end Triple

/-! ## Solutions -/

variable {f : X 3} {u v : ℝ → X 6}

namespace Solves

lemma iff_response :
    Solves ν f T u ↔ Vanishes (weight 6) T u ∧
      EqOn u (response ν 6 f (stress 3 u)) (Ioc 0 T) := by
  rw [weight_six]
  exact ⟨fun h => ⟨⟨h.cont, Vanishes.lim_iff.mpr h.vanishes⟩, fun _ => h.eqn _⟩,
    fun h => ⟨h.1.cont, Vanishes.lim_iff.mp h.1.lim, fun _ ht => h.2 ht⟩⟩

variable (h : Solves ν f T u)
include h

theorem van : Vanishes (weight 6) T u := (iff_response.mp h).1

theorem fixed : EqOn u (response ν 6 f (stress 3 u)) (Ioc 0 T) := (iff_response.mp h).2

theorem valid (hν : 0 < ν) : Valid ν 6 T (stress 3 u) := triple_six.valid hν h.van

theorem mono (ht : t ≤ T) : Solves ν f t u :=
  iff_response.mpr ⟨h.van.mono ht, h.fixed.mono (Ioc_subset_Ioc_right ht)⟩

theorem congr (e : EqOn v u (Ioc 0 T)) : Solves ν f T v :=
  iff_response.mpr ⟨h.van.congr e, fun _ ht =>
    (e ht).trans ((h.fixed ht).trans (pic_congr
      (K := kernel ν 3 6) (N := flux 6 3) (v := free ν 3 6 f)
      (e.symm.mono Ioo_subset_Ioc_self) (Ioc_subset_Icc_self ht)))⟩

end Solves

/-! ### Bootstrap and compatibility -/

def toThree (ν : ℝ) (f : X 3) (u : ℝ → X 6) := response ν 3 f (stress 3 u)
def toTwelve (ν : ℝ) (f : X 3) (u : ℝ → X 6) := response ν 12 f (stress 3 u)
def toTop (ν : ℝ) (f : X 3) (u : ℝ → X 6) := response ν ⊤ f (stress 6 (toTwelve ν f u))

theorem three_zero (ν : ℝ) (f : X 3) (u : ℝ → X 6) : toThree ν f u 0 = f := by
  rw [toThree, response, Pi.add_apply, Mixed.free_zero, duhamel_self, add_zero]

variable (hν : 0 < ν)
include hν

namespace Solves
variable (h : Solves ν f T u)
include h

theorem three_cont : ContinuousOn (toThree ν f u) (Icc 0 T) := by
  obtain ⟨_, _, est⟩ := triple_three.estimate hν
  have ct := (est T).vanishes h.van
  rw [weight_three] at ct
  exact ((free_self_cont hν (by norm_num) f).mono Icc_subset_Ici_self).add
    (ct.ends (duhamel_self ..))

theorem twelve_vanishes : Vanishes (weight 12) T (toTwelve ν f u) :=
  triple_twelve.vanishes hν pos_twelve f h.van

theorem top_vanishes : Vanishes (weight ⊤) T (toTop ν f u) :=
  triple_top.vanishes hν pos_top f (h.twelve_vanishes hν)

theorem compatible {F : ℝ → Y r} (hF : Valid ν q T F) (hq : 3 ≤ q)
    (e : ∀ s ∈ Ioc 0 T, F s =ᵐ[volume] stress 3 u s)
    (ht : t ∈ Ioc 0 T) : response ν q f F t =ᵐ[volume] u t := by
  rw [h.fixed ht]
  exact hF.response_ae hν (h.valid hν) hq triple_six.start .rfl e ht

theorem three_ae (ht : t ∈ Ioc 0 T) : toThree ν f u t =ᵐ[volume] u t :=
  h.compatible hν (triple_three.valid hν h.van) le_rfl (fun _ _ => .rfl) ht

theorem twelve_ae (ht : t ∈ Ioc 0 T) : toTwelve ν f u t =ᵐ[volume] u t :=
  h.compatible hν (triple_twelve.valid hν h.van) triple_twelve.start (fun _ _ => .rfl) ht

theorem top_ae (ht : t ∈ Ioc 0 T) : toTop ν f u t =ᵐ[volume] u t :=
  h.compatible hν (triple_top.valid hν (h.twelve_vanishes hν)) le_top
    (fun _ hs => outer_ae triple_top.square triple_six.square
      (h.twelve_ae hν hs) (h.twelve_ae hν hs)) ht

/-- In particular the equation holds in L∞ (with Bochner integrability).
As with L⁶ the interpretation for the velocity is at positive times only. -/
theorem top_rule :
    Valid ν ⊤ T (stress ⊤ (toTop ν f u)) ∧
    EqOn (toTop ν f u) (response ν ⊤ f (stress ⊤ (toTop ν f u))) (Icc 0 T) :=
  (triple_top.valid hν (h.twelve_vanishes hν)).transfer hν le_top f (fun _ hs =>
    have e := (h.twelve_ae hν hs).trans (h.top_ae hν hs).symm
    outer_ae triple_top.square (by simp) e e)

end Solves

/-! ### Semigroup splitting -/

section
variable {a b : ℝ}

theorem Valid.split {f : X p} {w : ℝ → X q}
    (h : Valid ν q (a + b) (stress r w))
    (hp : p ≤ q) (ha : 0 < a) (eq : w a = response ν q f (stress r w) a)
    (ht : t ∈ Icc 0 b) :
    response ν q f (stress r w) (a + t) =
      response ν q (w a) (stress r (fun s => w (a + s))) t :=
  (Mixed.restart hν hp h.le (.inl ha) f).pic_split (u := w) ha.le ht eq
    (h.integ ⟨ha.le, le_add_of_nonneg_right (ht.1.trans ht.2)⟩)
    (h.integ ⟨add_nonneg ha.le ht.1, add_le_add le_rfl ht.2⟩)

omit hν in
lemma shift_mem (ha : 0 < a) (ht : t ∈ Icc 0 b) : a + t ∈ Ioc 0 (a + b) :=
  ⟨add_pos_of_pos_of_nonneg ha ht.1, add_le_add le_rfl ht.2⟩

theorem Solves.tail (h : Solves ν f (a + b) u) (ha : 0 < a) (hb : 0 ≤ b) :
    BoundedMild.Solves ν (toTop ν f u a) b (fun t => toTop ν f u (a + t)) := by
  refine ⟨.of_continuousOn ((h.top_vanishes hν).cont.comp'
    (continuousOn_const.add continuousOn_id) (fun _ => shift_mem ha)), ?_⟩
  obtain ⟨val, eq⟩ := h.top_rule hν
  exact fun _ ht => (eq (Ioc_subset_Icc_self (shift_mem ha ht))).trans
    (val.split hν le_top ha (eq ⟨ha.le, le_add_of_nonneg_right hb⟩) ht)

theorem Solves.tail_ae (h : Solves ν f (a + b) u) (ha : 0 < a) (hb : 0 ≤ b)
    {y : X ⊤} (hy : y =ᵐ[volume] u a) :
    b < BoundedMild.lifespan ν y ∧ BoundedMild.solution ν y b =ᵐ[volume] u (a + b) := by
  rw [Lp.ext (hy.trans (h.top_ae hν ⟨ha, le_add_of_nonneg_right hb⟩).symm)]
  obtain ⟨lt, eq⟩ := BoundedMild.maximal hν (h.tail hν ha hb)
  refine ⟨lt, ?_⟩
  rw [← eq ⟨hb, le_rfl⟩]
  exact h.top_ae hν (shift_mem ha ⟨hb, le_rfl⟩)

end

/-! ### Contraction at zero and uniqueness -/

lemma short_constants :
    ∃ A > (0 : ℝ), ∃ L > (0 : ℝ),
      (∀ {T : ℝ}, 0 ≤ T → ∀ f, gauge (weight 6) T (free ν 3 6 f) ≤ A / 2 →
        ∃ u, Solves ν f T u ∧ gauge (weight 6) T u ≤ A) ∧
      ∀ {T : ℝ} {f g u v}, Solves ν f T u → Solves ν g T v →
        gauge (weight 6) T u ≤ A → gauge (weight 6) T v ≤ A →
        gauge (weight 6) T (u - v) ≤ L * ‖f - g‖ := by
  obtain ⟨C, hC, cost⟩ := gauge_free hν triple_six.start
  obtain ⟨d, hd, quad⟩ := triple_six.estimate hν
  let A := (1 / 2) / d
  have small : d * A ≤ 1 / 2 := (mul_div_cancel₀ _ hd.ne').le
  have van := vanishes_free hν triple_six.start pos_six
  refine ⟨A, div_pos (by norm_num) hd, 2 * C, by positivity, ?_, ?_⟩
  · intro T hT f hf
    obtain ⟨u, hu, bu, eq⟩ := (quad T).exists_solution small hT (van ..) hf
    exact ⟨u, Solves.iff_response.mpr ⟨hu, eq⟩, bu⟩
  · intro T f g u v hu hv bu bv
    have diff := (van f T).sub (van g T)
    apply ((quad T).compare small diff hu.van hv.van bu bv hu.fixed hv.fixed).trans
    rw [← free_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost ..) zero_le_two

theorem unique_short (hT : 0 < T) (hu : Solves ν f T u) (hv : Solves ν f T v) :
    ∃ t ∈ Ioc 0 T, EqOn u v (Ioc 0 t) := by
  obtain ⟨A, hA, _, _, _, compare⟩ := short_constants hν
  have : (𝓝[Ioc 0 T] 0).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hT]; infer_instance
  obtain ⟨t, ht, bu, bv⟩ := (eventually_mem_nhdsWithin.and
    ((hu.van.limit.eventually (gt_mem_nhds hA)).and
      (hv.van.limit.eventually (gt_mem_nhds hA)))).exists
  have le := compare (hu.mono ht.2) (hv.mono ht.2) bu.le bv.le
  rw [sub_self, norm_zero, mul_zero] at le
  exact ⟨t, ht, (hu.van.mono ht.2).eq (hv.van.mono ht.2) le⟩

theorem Solves.unique (hu : Solves ν f T u) (hv : Solves ν f T v) :
    EqOn u v (Ioc 0 T) := by
  intro t ht
  replace hu := hu.mono ht.2
  replace hv := hv.mono ht.2
  obtain ⟨a, ha, e⟩ := unique_short hν ht.1 hu hv
  have yu := hu.top_ae hν ha
  have yv : toTop ν f u a =ᵐ[volume] v a := by rwa [← e ⟨ha.1, le_rfl⟩]
  obtain ⟨b, hb, rfl⟩ := exists_nonneg_add_of_le ha.2
  exact Lp.ext ((hu.tail_ae hν ha.1 hb yu).2.symm.trans (hv.tail_ae hν ha.1 hb yv).2)

theorem Solves.eq_sol (hu : Solves ν f T u) : EqOn u (sol ν f) (Ioc 0 T) := by
  intro t ht
  have h := hu.mono ht.2
  have ex : ∃ u, Solves ν f t u := ⟨_, h⟩
  rw [sol, dite_eq_left ex]
  exact h.unique hν ex.choose_spec ⟨ht.1, le_rfl⟩

theorem solves (hT : T < life ν f) : Solves ν f T (sol ν f) := by
  obtain ⟨_, ⟨t, rfl, _, _, hu⟩, lt⟩ := lt_sSup_iff.mp hT
  exact (hu.congr (hu.eq_sol hν).symm).mono (EReal.coe_lt_coe_iff.mp lt).le

/-! ### Local existence on a ball with Lipschitz control -/

lemma free_small (a : X 3) {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ∃ t ∈ Ioc 0 T, ∃ ρ > 0, ∀ f, ‖f - a‖ < ρ → gauge (weight 6) t (free ν 3 6 f) ≤ ε := by
  obtain ⟨C, hC, cost⟩ := gauge_free hν triple_six.start
  have van := vanishes_free hν triple_six.start pos_six
  have : (𝓝[Ioc 0 T] 0).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hT]; infer_instance
  obtain ⟨t, ht, small⟩ := (eventually_mem_nhdsWithin.and
    ((van a T).limit.eventually (gt_mem_nhds (half_pos hε)))).exists
  refine ⟨t, ht, ε / 2 / C, by positivity, ?_⟩
  intro f hf
  apply ((van f t).gauge_triangle (van a t)).trans
  rw [← free_sub, ← add_halves ε]
  exact add_le_add ((cost ..).trans ((lt_div_iff₀' hC).mp hf).le) small.le

/-- Lipschitz dependence in the weighted norm on a ball of data. -/
structure Controlled (a : X 3) (ρ T : ℝ) (U : X 3 → ℝ → X p) : Prop where
  van {f : X 3} : ‖f - a‖ < ρ → Vanishes (weight p) T (U f)
  lip : ∃ L > (0 : ℝ), ∀ {f g}, ‖f - a‖ < ρ → ‖g - a‖ < ρ →
    gauge (weight p) T (U f - U g) ≤ L * ‖f - g‖

namespace Controlled

variable {a : X 3} {ρ : ℝ} {U : X 3 → ℝ → X p} (h : Controlled a ρ T U) (hρ : 0 < ρ)
include h hρ

omit hν in
theorem bounded : ∃ A > (0 : ℝ), ∀ {f}, ‖f - a‖ < ρ → gauge (weight p) T (U f) ≤ A := by
  obtain ⟨L, hL, lip⟩ := h.lip
  have ha : ‖a - a‖ < ρ := by simpa
  refine ⟨_, add_pos_of_pos_of_nonneg (mul_pos hL hρ) (gauge_nonneg _ _ (U a)), fun hf =>
    ((h.van hf).gauge_triangle (h.van ha)).trans (add_le_add ((lip hf ha).trans ?_) le_rfl)⟩
  exact mul_le_mul_of_nonneg_left hf.le hL.le

theorem step (tr : Triple p r q) (hw : 0 < weight q) :
    Controlled a ρ T (fun f => response ν q f (stress r (U f))) := by
  obtain ⟨A, hA, bound⟩ := h.bounded hρ
  obtain ⟨L, hL, lip⟩ := h.lip
  obtain ⟨C, hC, cost⟩ := gauge_free hν tr.start
  obtain ⟨d, hd, est⟩ := tr.estimate hν
  specialize est T
  refine ⟨fun hf => tr.vanishes hν hw _ (h.van hf), C + d * A * L, by positivity, ?_⟩
  intro f g hf hg
  rw [response, response, add_sub_add_comm, ← free_sub, add_mul, mul_assoc (d * A)]
  have vt := (est.vanishes (h.van hf)).sub (est.vanishes (h.van hg))
  apply ((vanishes_free hν tr.start hw _ _).gauge_add vt).trans
  exact add_le_add (cost ..) ((est.lip (h.van hf) (h.van hg) (bound hf) (bound hg)).trans
    (mul_le_mul_of_nonneg_left (lip hf hg) (by positivity)))

end Controlled

/-- L∞ solution (at positive times below `life`). -/
def solTop (ν : ℝ) (f : X 3) := toTop ν f (sol ν f)

theorem short (a : X 3) (hT : 0 < T) :
    ∃ t ∈ Ioc 0 T, ∃ ρ > 0,
      (∀ {f}, ‖f - a‖ < ρ → Solves ν f t (sol ν f)) ∧
      Controlled a ρ t (sol ν) ∧ Controlled a ρ t (solTop ν) := by
  obtain ⟨A, hA, L, hL, ex, lip⟩ := short_constants hν
  obtain ⟨t, ht, ρ, hρ, small⟩ := free_small hν a (half_pos hA) hT
  have good {f} (hf : ‖f - a‖ < ρ) :
      Solves ν f t (sol ν f) ∧ gauge (weight 6) t (sol ν f) ≤ A := by
    obtain ⟨_, hu, b⟩ := ex ht.1.le f (small f hf)
    have e := hu.eq_sol hν
    exact ⟨hu.congr e.symm, (hu.van.gauge_le_of_eq e).trans b⟩
  have c : Controlled a ρ t (sol ν) :=
    ⟨fun hf => (good hf).1.van, L, hL, fun hf hg =>
      lip (good hf).1 (good hg).1 (good hf).2 (good hg).2⟩
  have c' := c.step hν hρ triple_twelve pos_twelve
  exact ⟨t, ht, ρ, hρ, fun hf => (good hf).1, c, c'.step hν hρ triple_top pos_top⟩

omit hν in
lemma Solves.le_life (hu : Solves ν f T u) (hT : 0 ≤ T) : T ≤ life ν f :=
  le_sSup (s := {t | ∃ T : ℝ, t = (T : EReal) ∧ 0 ≤ T ∧ ∃ u, Solves ν f T u})
    ⟨T, rfl, hT, u, hu⟩

theorem life_pos (f : X 3) : 0 < life ν f := by
  obtain ⟨t, ht, ρ, hρ, good, _⟩ := short hν f zero_lt_one
  exact (EReal.coe_pos.mpr ht.1).trans_le ((good (by simpa)).le_life ht.1.le)

end Kato

end

end OAI.MathematicalPhysics.NavierStokes
