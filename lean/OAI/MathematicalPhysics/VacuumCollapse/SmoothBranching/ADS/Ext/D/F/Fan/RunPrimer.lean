module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisFourier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Background for high-frequency line solves

* Fixed points via gain in an *auxiliary* price measured on harmonics.
* One-sided propagation of prices, for using residual-divergence
  estimates available only to one side.
* Compactly supported primitives and mean-free periodic primitives.
* Projecting Einstein-density linearization and divergence onto clock harmonics.
* Algebra of the principal response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Filter Set

namespace Primer

/-! ## Contractive iteration with price comparisons

`R x y` means `y` is one step from `x`. Gain in `w`, which will use
prices on all Fourier coefficients and can apply different weights
to different components. No passing through global field prices
between iterations (the contraction gain may be much smaller than
the fee for passing back and forth). -/

section
variable {A : Type} [AddCommGroup A] [Prices A]

structure Gain (S : A → Prop) (R : A → A → Prop)
    (w : ℝ → A → Prop) (d tax : ℝ) : Prop where
  zero : S 0
  sub {x y} : S x → S y → S (x-y)
  bounded {x} : S x → ∃ p, Price p x
  closed {x : ℕ → A} {y} : (∀ n, S (x n)) → Convs x y → S y
  out {p x} : S x → w p x → Price (p-tax) x
  inner {p x} : S x → Price p x → w (p-tax) x
  step {x} : S x → ∃ y, S y ∧ R x y
  pos : 0 < d
  gain {p x y x' y'} : R x x' → R y y' → w p (x-y) → w (p+d) (x'-y')

variable [PriceGroup A] {S : A → Prop} {R : A → A → Prop}
  {w : ℝ → A → Prop} {d tax : ℝ}

theorem Gain.exists_fix [PriceComplete A] (h : Gain S R w d tax) :
    ∃ x, S x ∧ R x x := by
  choose! f hs hf using @h.step
  let x : ℕ → A := Nat.rec 0 fun _ => @f
  have hx (n) : S (x n) := by
    induction n with
    | zero => exact h.zero
    | succ n ih => exact hs ih
  have hr (n) : R (x n) (x (n+1)) := hf (hx n)
  have hc : PriceCauchy x := by
    obtain ⟨a, ha⟩ := h.bounded (h.sub (hx 1) (hx 0))
    have g (n : ℕ) : w (a-tax+n*d) (x (n+1)-x n) := by
      induction n with
      | zero =>
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact h.inner (h.sub (hx (0+1)) (hx 0)) ha
      | succ n ih =>
          rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
          exact h.gain (hr (n+1)) (hr n) ih
    apply priceCauchy_of_succ
    intro p
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((p+2*tax-a)/d))] with n hn
    exact (h.out (h.sub (hx (n+1)) (hx n)) (g n)).mono
      (by linarith only [(div_le_iff₀ h.pos).mp hn])
  obtain ⟨y, hy⟩ := hc.complete
  have hys := h.closed hx hy
  obtain ⟨z, hzs, hz⟩ := h.step hys
  have hz' : Convs (fun n => x (n+1)) z := by
    intro p
    filter_upwards [hy (p+2*tax)] with n hn
    have wt := h.gain (hr n) hz (h.inner (h.sub (hx n) hys) hn)
    exact (h.out (h.sub (hx (n+1)) hzs) wt).mono (by linarith only [h.pos])
  cases hz'.uniq (hy.limZ.comp (tendsto_add_atTop_nat 1)).convs
  exact ⟨_, hys, hz⟩

end

/-- Reach a target bound on a solution, by bootstrapping from an
arbitrary price seed. Also used for separation in the weighted metric.
In particular, no pricey iteration back through modulation/demodulation. -/
theorem climb {P : ℝ → Prop} {d target : ℝ} (pos : 0 < d) (seed : ∃ p, P p)
    (step : ∀ {p q}, P p → q ≤ p+d → q ≤ target → P q) :
    P target := by
  obtain ⟨p, hp⟩ := seed
  suffices H : ∀ n : ℕ, target ≤ p+n*d → P target by
    obtain ⟨n, hn⟩ := exists_nat_gt ((target-p)/d)
    exact H n (sub_le_iff_le_add'.mp ((div_le_iff₀ pos).mp hn.le))
  intro n
  induction n generalizing p with
  | zero =>
    intro h
    rw [Nat.cast_zero, zero_mul, add_zero] at h
    exact step hp (le_add_of_le_of_nonneg h pos.le) le_rfl
  | succ n ih =>
    intro h
    rcases le_total target (p+d) with h'|h'
    · exact step hp h' le_rfl
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ d, ← add_assoc] at h
    exact ih _ (step hp le_rfl h') h

/-! ## Testing a single residue half-space -/

section

variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

section
variable [ArcTheory] {r p : ℝ}

theorem test_one_side {f : K → A} (hf : Arc f) (hr : 0 < r)
    (hp : ∀ t, 0 < t → ExactPrice r t → Price p (f t)) : Price p (f 0) := by
  let g (t : K) := f (t*t)
  have hg : Arc g := hf.comp (Arc.id.mul .id) fun _ ht => by
    have h := mem_delta.mp ht
    simpa only [mem_delta, add_zero] using h.mul h
  obtain ⟨t, ht, test⟩ := ArcTheory.arc_exists_test (fun (_ : Unit) => hg) (half_pos hr)
  have H : Price p (g t) :=
    hp _ (mul_self_pos.mpr ht.ne_zero) ((add_halves r) ▸ ht.mul ht)
  simpa only [g, zero_mul] using test () p H 0 .zero

/-- Extrapolate across a lip by moving to test points further in. -/
theorem test_lip {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {x v : B} {f : B → A} {s : ℝ}
    (hf : Hol f (disc s x)) (hv : Price 0 v) (hr : s < r)
    (hp : ∀ t : K, 0 < t → ExactPrice r t → Price p (f (x+t • v))) : Price p (f x) := by
  have h := (Price.mon s).smul hv
  rw [add_zero] at h
  suffices Price p (f (x + (0:K) • mon s • v)) by simpa
  refine test_one_side (hf.line h) (sub_pos.mpr hr) fun t ht ht' => ?_
  rw [smul_smul]
  exact hp _ (mul_pos ht (mon_pos s)) ((sub_add_cancel r s) ▸ ht'.mul (.mon s))
end

/-! ## Primitive on a price-zero-sized segment -/

def Short (f : K → A) : Prop := ∀ x, f x ≠ 0 → Price 0 x

/-- Left primitive (on inputs supported in price-zero).
Written with a fixed lower limit for joint lifting. -/
def history (f : K → A) (x : K) : A :=
  integralZ (boxZ (-mon (-1)) x) f

variable {f g : K → A}

theorem history_sub (x : K) :
    history (fun t => f t - g t) x = history f x - history g x :=
  integralZ_sub ..

theorem box_vanish {a b : K} (h : ∀ t ∈ uIcc a b, f t = 0) :
    integralZ (boxZ a b) f = 0 :=
  (integralZ_congr (by rw [boxZ_set_k]; exact fun t ht => h t ht)).trans (integralZ_zero _)

omit [Module K A] [Arcs A] [Cart A] [Prices A] in
private theorem earlier (h : Short f) {p : ℝ} (hp : p < 0) :
    ∀ t, f t ≠ 0 → -mon p < t ∧ t < mon p :=
  fun t ht => abs_lt.mp ((h t ht).high hp).abs_lt_mon

theorem Short.history_before (h : Short f) {x} (hx : ∀ t, f t ≠ 0 → x < t) :
    history f x = 0 :=
  box_vanish fun t ht => by
    by_contra he
    exact (max_lt ((earlier h (neg_neg_of_pos one_pos)) t he).1 (hx t he)).not_ge ht.2

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [IntegrationTheory]

theorem dif_history (hf : Lifts f) (x) : HasDifZ (history f) x 1 (f x) :=
  hasDifZ_primitive hf (subset_univ _) .univ

theorem Short.history_from (h : Short f) (hf : Lifts f) {a}
    (ha : ∀ t, f t ≠ 0 → a < t) (x) :
    history f x = integralZ (boxZ a x) f := by
  calc
    _ = history f a + integralZ (boxZ a x) f := (boxZ_add_k (hf.restrict _)).symm
    _ = _ := by rw [h.history_before ha, zero_add]

theorem Short.history_after (h : Short f) (hf : Lifts f) {x}
    (hx : ∀ t, f t ≠ 0 → t < x) : history f x = integralZ volumeZ f := by
  let a := min x (-mon (-1))
  have ha (t) (he : f t ≠ 0) : a < t :=
    (min_le_right ..).trans_lt (earlier h (by norm_num) t he).1
  have le : a ≤ x := min_le_left ..
  rw [h.history_from hf ha]
  refine (volumeZ_eq_boxZ (a := a) hf (fun _ => le) fun t he => ?_).symm
  rw [boxZ_set_k, uIcc_of_le le]
  exact ⟨(ha t he).le, (hx t he).le⟩

/-- Fixed-gap representation. Useful when changing the endpoint while
maintaining a carrier wave. -/
theorem Short.history_gap (h : Short f) (hf : Lifts f) {x} (hx : Price 0 x)
    {p : ℝ} (hp : p < 0) :
    history f x = ∫ᶻ t in (-mon p)..0, f (t + x) := by
  rw [boxZ_translate (hf.restrict _), zero_add]
  refine h.history_from hf (fun t he => ?_) x
  exact add_lt_of_lt_sub_right (abs_lt.mp (((h t he).sub hx).high hp).abs_lt_mon).1

theorem Short.price_total (h : Short f) (hf : Lifts f) {p : ℝ} (hp : Price p f) :
    Price p (integralZ volumeZ f) := by
  have e := price_volumeZ hf hp h
  rwa [mul_zero, add_zero] at e

theorem Short.price_history [GenericTheory]
    (h : Short f) (hf : Lifts f) {p : ℝ} (hp : Price p f) :
    Price p (history f) := by
  intro x
  apply Price.close
  intro s hs
  let m := mon (s-p)
  have e (t) (he : f t ≠ 0) : -m < t ∧ t < m := earlier h (sub_neg.mpr hs) t he
  rcases le_total x (-m) with h₁ | h₁
  · rw [h.history_before fun t he => h₁.trans_lt (e t he).1]
    exact .zero
  rcases le_total m x with h₂ | h₂
  · rw [h.history_after hf fun t he => (e t he).2.trans_le h₂]
    exact (h.price_total hf hp).mono hs.le
  have hm : Price (s-p) m := .mon _
  have mass : Price (s-p) (boxZ (-m) x).mass := by
    rw [boxZ_mass_k]
    exact (hm.of_abs_le ((abs_le.mpr ⟨h₁,h₂⟩).trans (le_abs_self _))).sub hm.neg
  rw [h.history_from hf fun t he => (e t he).1]
  exact (price_integralZ_finite mass (hf.restrict _) fun t _ => hp t).mono
    (sub_add_cancel _ _).ge

/-- Correcting the primitive to be compact by charging its total to a
transition lying over a prescribed hinge. Both ends are then dead
outside the original slot. -/
theorem Short.hinge (h : Short f) (hf : Lifts f) {S : Set K} {a b : K}
    (ha : a ∈ S) (hb : b ∈ S) (conn : S.OrdConnected)
    (sp : ∀ t, f t ≠ 0 → t ∈ S)
    {x c} (rise : x < a → c = 0) (done : b < x → c = 1) (hx : x ∉ S) :
    history f x - (c : K) • integralZ volumeZ f = 0 := by
  rcases lt_or_ge x a with lt|ge
  · have earlier t (he : f t ≠ 0) : x < t :=
      lt_of_not_ge fun e => hx (conn.out (sp t he) ha ⟨e, lt.le⟩)
    rw [h.history_before earlier, rise lt, zero_smul, sub_self]
  · have later t (he : t ∈ S) : t < x :=
      lt_of_not_ge fun e => hx (conn.out ha he ⟨ge,e⟩)
    rw [h.history_after hf (fun t he => later t (sp t he)), done (later b hb), one_smul, sub_self]

variable {I T : Type} [Reps I T] {F : I → K → A} {s : I → K}

theorem lift_history (hF : Lifts (Function.uncurry F)) (hs : Lifts s) :
    Lifts (fun i => history (F i) (s i)) :=
  liftsOn_boxZ (.const _) hs (hF.restrict _)

theorem lift_total (hF : Lifts (Function.uncurry F)) (sh : ∀ i, Short (F i)) :
    Lifts (fun i => integralZ volumeZ (F i)) := by
  apply (lift_history hF (.const (mon (-1)))).congr
  intro i _
  have hi : Lifts (F i) := ((LiftsOn.const i).pair .id).post hF
  exact (sh i).history_after hi fun t he => (earlier (sh i) (by norm_num) t he).2

end

/-! ## Periodic mean-free primitive -/

def tiltKernel (t : K) : K := t - ∫ᶻ z, z ∂unitZ

/-- Periodic primitive on nonzero modes, zero on the constant mode. -/
def pit (f : K → A) (x : K) : A :=
  ∫ᶻ t, tiltKernel t • f (t+x) ∂unitZ

theorem pit_sub (x) :
    pit (fun t => f t - g t) x = pit f x - pit g x := by
  simp only [pit, smul_sub, integralZ_sub]

theorem pit_const (c : A) (x) : pit (fun _ => c) x = 0 := by
  unfold pit tiltKernel
  rw [integralZ_smul_const, integralZ_sub, unitZ_const, sub_self, zero_smul]

theorem pit_periodic (per : PeriodicZ f) : PeriodicZ (pit f) := by
  intro x t ht
  apply integralZ_congr
  intro u _
  dsimp only
  rw [← add_assoc, per _ _ ht]

theorem lift_tiltKernel : Lifts tiltKernel :=
  LiftsOn.id.sub (.const _)

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [IntegrationTheory]

theorem pit_eq (hf : Lifts f) (per : PeriodicZ f) (x) :
    pit f x = (∫ᶻ t, tiltKernel t • f t ∂unitZ) +
      integralZ (boxZ 0 x) f - x • integralZ unitZ f := by
  let g := fun t => tiltKernel t • f t
  have hg : Lifts g := lift_tiltKernel.smul hf
  have shift (a b s) : ∫ᶻ t in a..b, g (t+s) = integralZ (boxZ (a+s) (b+s)) g :=
    boxZ_translate (hg.restrict _)
  have plus (a b c) : integralZ (boxZ a b) g + integralZ (boxZ b c) g =
      integralZ (boxZ a c) g := boxZ_add_k (hg.restrict _)
  calc
    _ = integralZ (boxZ (0+x) (1+x)) g - x • integralZ unitZ f := by
      rw [← shift, ← unitZ_translate x per hf, ← integralZ_smul]
      change pit f x = (∫ᶻ t, g (t+x) ∂unitZ) - _
      rw [← integralZ_sub]
      apply integralZ_congr
      intro t _
      dsimp only [g, tiltKernel]
      rw [← sub_smul, sub_right_comm, add_sub_cancel_right]
    _ = _ := by
      change _ = integralZ (boxZ 0 1) g + _ - _
      congr 1
      rw [zero_add, add_comm 1]
      apply add_left_cancel (a := integralZ (boxZ 0 x) g)
      rw [plus, ← plus _ 1, add_left_comm, add_right_inj, ← integralZ_add]
      have sh := shift 0 x 1
      rw [zero_add] at sh
      rw [← sh]
      apply integralZ_congr
      intro t _
      dsimp only [g, tiltKernel]
      rw [per _ 1 CartInt.one, add_sub_right_comm, add_smul, one_smul]

theorem dif_pit (hf : Lifts f) (per : PeriodicZ f) (x) :
    HasDifZ (pit f) x 1 (f x - integralZ unitZ f) := by
  rw [funext (pit_eq hf per)]
  apply HasDifZ.sub
  · rw [← zero_add (f x)]
    exact (.add (.const _) (hasDifZ_primitive hf (subset_univ _) .univ))
  · simpa only [one_smul, smul_zero, add_zero] using
      ((HasDifZ.id (x := x) (v := 1)).smul (.const (integralZ unitZ f)))

variable [GenericTheory]

theorem mean_pit (hf : Lifts f) (per : PeriodicZ f) :
    integralZ unitZ (pit f) = 0 := by
  have hl : Lifts (Function.uncurry fun x t => tiltKernel t • f (t+x)) :=
    (LiftsOn.id.snd.post lift_tiltKernel).smul ((LiftsOn.id.snd.add (.fst .id)).post hf)
  unfold pit
  rw [integralZ_swap_finite (hl.restrict _), ← pit_const (integralZ unitZ f) 0]
  apply integralZ_congr
  intro t _
  dsimp only
  rw [integralZ_smul, ← unitZ_translate t per hf]
  simp only [add_comm t]

theorem price_avg {p : ℝ} (hf : Lifts f) (hp : ∀ t ∈ unitZ.set, Price p (f t)) :
    Price p (integralZ unitZ f) := by
  rw [← zero_add p]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact .one) (hf.restrict _) hp

theorem price_pit {p : ℝ} (hf : Lifts f) (hp : Price p f) :
    Price p (pit f) := by
  have e t (ht : t ∈ unitZ.set) : Price 0 (t : K) := by
    rw [unitZ_set_k] at ht
    exact Price.one.of_le ht.1 ht.2
  intro x
  apply price_avg (lift_tiltKernel.smul ((LiftsOn.id.add (.const x)).post hf))
  intro t ht
  rw [← zero_add p]
  exact ((e t ht).sub (price_avg .id e)).smul (hp _)

theorem lift_pit {I T : Type} [Reps I T] {F : I → K → A} {s : I → K}
    (hF : Lifts (Function.uncurry F)) (hs : Lifts s) :
    Lifts (fun i => pit (F i) (s i)) :=
  LiftsOn.integralZ_finite
    ((LiftsOn.id.snd.post lift_tiltKernel).smul
      ((LiftsOn.id.fst.pair (LiftsOn.id.snd.add (LiftsOn.id.fst.post hs))).post hF))

end

/-! ## Harmonic projection -/

open Raw

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]

/-- Divergence is still liftable jointly in all passive parameters, at
fixed point. No assumptions on the metric needed here. -/
theorem lift_div [RawTheory]
    {I T : Type} [AddCommGroup I] [Module K I] [Prices I] [Arcs I] [Cart I]
    [Reps I T] [AddCommGroup T] [Module ℝ T] [RepsCart I T]
    {F : Profile I} {w} (h : UniformZ w F) (g : MF) (x : K4) :
    Lifts (fun t => Raw.div g (freeze F t) x) := by
  unfold Raw.div EE.Spot.divDen EE.divDen
  refine LiftsOn.pi fun i => LiftsOn.add ?_ ?_
  · refine LiftsOn.sum fun a _ => ?_
    exact (LiftsOn.id.pair (.const x)).post (((uniform_matrix.mp h) a i).dx a).lifts
  · refine LiftsOn.sum fun a _ => LiftsOn.sum fun b _ => ?_
    exact (LiftsOn.const _).mul (((LiftsOn.id.pair (.const x)).post h.lifts).entry a b)

/-- Projecting divergence of a residual, using only the divergence
bounds at a fixed point. -/
theorem price_divMode [RawTheory] [ClockTheory]
    {i : Type} [Finite i] {F : MP i} {g : MF} {x : K4}
    {p w : ℝ} (h : UniformZ w F)
    (hp : ∀ t, Price p (Raw.div g (freeze F t) x)) (k : Clock i) :
    Price p (Raw.div g (Clock.mode F k) x) := by
  rw [← Clock.mode_divergence h]
  let D := fun z : Clock i × K => Raw.div g (freeze F z.1) x
  have hl : Lifts D := LiftsOn.id.fst.post (lift_div h g x)
  exact Clock.price_mode (x := 0) hl hp k

private theorem oneReindex : Cart.Reindex (fun t : Clock Unit => t ()) := by
  refine ⟨⟨(fun i => ⟨(),i⟩), (fun j => j.2), fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intros
  rfl

private theorem oneUniform {F : Profile K} {w} (h : UniformZ w F) :
    UniformZ w (fun z : Clock Unit × K4 => F (z.1 (), z.2)) where
  lifts := ((LiftsOn.id.fst.apply ()).pair (.snd .id)).post h.lifts
  hol z _ ha hm :=
    h.hol (z.1 (), z.2) ((ha.fst.apply ()).pair ha.snd) fun _ ht =>
      let he := mem_disc.mp (hm ht)
      (he.fst.apply ()).pair he.snd

variable [IntegrationTheory]

private theorem oneMode {F : Profile K}
    (h : ∀ x, Lifts (fun t => F (t,x))) (k : K) :
    Clock.mode (fun z : Clock Unit × K4 => F (z.1 (), z.2)) (fun _ => k)
      = fun x => fourierCoeffZ (fun t => F (t,x)) k := by
  funext x
  simp only [Clock.mode, fourierCoeffZ_apply, waveZ]
  rw [← unitZ_reindex oneReindex (C := KM)]
  · apply integralZ_congr
    intro t _
    dsimp only
    simp only [pairZ_pi, Fintype.sum_unique]
    rfl
  · simp only [pairZ_k]
    exact (((LiftsOn.const _).mul .id).wave).smul ((h x).restrict _)

variable {F : Profile K} {w}

private theorem oneMode' (h : UniformZ w F) (k) :
    Clock.mode (fun z : Clock Unit × K4 => F (z.1 (), z.2)) (fun _ => k)
      = fun x => fourierCoeffZ (fun t => F (t,x)) k :=
  oneMode (fun x => (LiftsOn.id.pair (.const x)).post h.lifts) k

variable [ClockTheory]

theorem uniformModeK (h : UniformZ w F) (k : K) :
    UniformZ w (fun x => fourierCoeffZ (fun t => F (t,x)) k) := by
  rw [← oneMode' h]
  exact Clock.uniform_mode (oneUniform h) _

theorem linModeK (h : UniformZ w F) {Λ g}
    (hl : ∀ x, Lifts (fun t => L Λ g (freeze F t) x)) (k : K) :
    (fun x => fourierCoeffZ (fun t => L Λ g (freeze F t) x) k) =
      L Λ g (fun x => fourierCoeffZ (fun t => F (t,x)) k) := by
  rw [← oneMode' h, ← Clock.mode_lin (oneUniform h)]
  exact (oneMode (F := lin Λ g F) hl k).symm

theorem price_divModeK [RawTheory] {g : MF} {x : K4} {p : ℝ}
    (h : UniformZ w F)
    (hp : ∀ t, Price p (Raw.div g (freeze F t) x)) (k : K) :
    Price p (Raw.div g (fun y => fourierCoeffZ (fun t => F (t,y)) k) x) := by
  rw [← oneMode' h]
  exact price_divMode (oneUniform h) (fun t => hp (t ())) _

end Primer

/-! ## Pin: the pointwise symbol -/

namespace Pin

open scoped Matrix
open SW

/-! We first gather the closure properties of a number of rational
expressions. The coefficients need to

* respect prices, including keeping track of a homogeneous last argument,
* respect high-price approximation,
* respect conjugation,
* lift,
* send arcs to arcs.

For efficiency we prove a single closure lemma for each expression
using an abstract filtered criterion on functions.

`Grade` here is just a real price level. To avoid repetitive arithmetic
we represent translations by their action, so the neutral element is
*definitionally* neutral on either side. -/

structure Grade where
  act : Option ℝ → Option ℝ
  law (x) : (act x).getD 0 = (act none).getD 0 + x.getD 0

instance : Zero Grade := ⟨⟨id, fun _ => (zero_add _).symm⟩⟩

def level (a : Grade) : ℝ := (a.act none).getD 0

instance : Add Grade where
  add a b := ⟨a.act ∘ b.act, fun x => by
    dsimp only [Function.comp_apply]
    rw [a.law (b.act x), a.law (b.act none), add_assoc, b.law x]⟩

theorem level_add (a b : Grade) : level (a+b) = level a + level b :=
  a.law (b.act none)

def charge (p : ℝ) : Grade where
  act x := some (x.elim p (p + ·))
  law x := by
    cases x with
    | none => exact (add_zero p).symm
    | some _ => rfl

variable [Zoom]

structure Ink (ι : Type) where
  color : Grade → (ι → KC) → Prop
  zero {p} : color p (fun _ => 0)
  one : color 0 (fun _ => 1)
  half : color 0 (fun _ => EE.half)
  add {p x y} : color p x → color p y → color p (fun i => x i + y i)
  sub {p x y} : color p x → color p y → color p (fun i => x i - y i)
  mul {p q x y} : color p x → color q y → color (p+q) (fun i => x i * y i)

abbrev Vc := Vec KC
abbrev Yarn := Lane KC
abbrev Screen := Fin 2 → KM

namespace Ink

variable {ι : Type} (I : Ink ι)

def V (p : Grade) (x : ι → Vc) : Prop := ∀ j, I.color p fun i => x i j
def L (p : Grade) (x : ι → Yarn) : Prop := ∀ j, I.color p fun i => x i j
def M (p : Grade) (x : ι → KM) : Prop := ∀ j k, I.color p fun i => x i j k
def H (p : Grade) (x : ι → Screen) : Prop := ∀ j, I.M p fun i => x i j

variable {p q : Grade}
  {x : ι → KC} {a b : ι → Vc} {m n : ι → KM}

theorem sum {J : Type} [Fintype J] {c : J → ι → KC} (h : ∀ j, I.color p (c j)) :
    I.color p (fun i => ∑ j, c j i) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simpa using I.zero
  | @insert j _ hj ih =>
    simpa only [Finset.sum_insert hj] using I.add (h j) ih

theorem mm (hm : I.M p m) (hn : I.M q n) :
    I.M (p+q) (fun i => m i * n i) :=
  fun j k => I.sum fun t => I.mul (hm j t) (hn t k)

theorem mv (hm : I.M p m) (ha : I.V q a) :
    I.V (p+q) (fun i => m i *ᵥ a i) :=
  fun j => I.sum fun t => I.mul (hm j t) (ha t)

theorem scale (hx : I.color p x) (hm : I.M q m) :
    I.M (p+q) (fun i => x i • m i) :=
  fun j k => I.mul hx (hm j k)

theorem mt (hm : I.M p m) :
    I.M p (fun i => (m i)ᵀ) :=
  fun j k => hm k j

theorem plus (hm : I.M p m) (hn : I.M p n) :
    I.M p (fun i => m i + n i) :=
  fun j k => I.add (hm j k) (hn j k)

theorem minus (hm : I.M p m) (hn : I.M p n) :
    I.M p (fun i => m i - n i) :=
  fun j k => I.sub (hm j k) (hn j k)

theorem pair (hm : I.M p m) (hn : I.M q n) :
    I.color (p+q) (fun i => EE.pair (m i) (n i)) :=
  I.sum fun j => I.sum fun k => I.mul (hm j k) (hn j k)

theorem raise (hm : I.M 0 m) (hn : I.M p n) :
    I.M p (fun i => EE.raise (m i) (n i)) :=
  I.mm (I.mm hm hn) hm

theorem id_mat : I.M 0 (fun _ => 1) := by
  intro j k
  by_cases e : j = k
  · simpa only [Matrix.one_apply, ite_eq_left e] using I.one
  · simpa only [Matrix.one_apply, ite_eq_right e] using I.zero

theorem vec (ha : I.V p a) (hb : I.V q b) :
    I.M (p+q) (fun i => Matrix.vecMulVec (a i) (b i)) :=
  fun j k => I.mul (ha j) (hb k)

theorem sq (hm : I.M p m) (ha : I.V 0 a) :
    I.color p (fun i => SW.sq (m i) (a i)) :=
  I.sum fun j => I.mul (ha j) (I.mv hm ha j)

theorem sym (ha : I.V 0 a) (hb : I.V p b) :
    I.M p (fun i => EE.sym (a i) (b i)) :=
  fun j k => I.add (I.mul (ha j) (hb k)) (I.mul (hb j) (ha k))

theorem proj (ha : I.V 0 a) (hb : I.V 0 b) :
    I.M 0 (fun i => SW.proj (a i) (b i)) :=
  I.minus I.id_mat (I.vec hb ha)

theorem symm (hm : I.M p m) :
    I.M p (fun i => SW.symm (m i)) :=
  I.scale I.half (I.plus hm (I.mt hm))

theorem test (ha : I.V 0 a) (hb : I.V 0 b) (hm : I.M p m) :
    I.M p (fun i => SW.test (a i) (b i) (m i)) :=
  I.mm (I.mm (I.proj ha hb) (I.symm hm)) (I.mt (I.proj ha hb))

theorem cut (ha : I.V 0 a) (hb : I.V 0 b) (hm : I.M p m) :
    I.M p (fun i => SW.cut (a i) (b i) (m i)) :=
  I.mm (I.mm (I.mt (I.proj ha hb)) (I.symm hm)) (I.proj ha hb)

theorem partner (hm : I.M 0 m) (ha : I.V 0 a) (hb : I.V 0 b) :
    I.V 0 (fun i => SW.partner (m i) (a i) (b i)) :=
  fun j => I.sub (I.mv hm hb j) (I.mul (I.mul I.half (I.sq hm hb)) (ha j))

theorem virtual (hm : I.M 0 m) (ha : I.V 0 a) (hb : I.V 0 b) (hx : I.color 0 x)
    (hn : I.M p n) :
    I.M p (fun i => SW.virtual (m i) (a i) (b i) (x i) (n i)) :=
  let z := I.test ha hb hn
  I.scale hx (I.cut ha hb (I.minus (I.raise hm z) (I.scale (I.mul I.half (I.pair hm z)) hm)))

theorem complement (hm : I.M 0 m) (ha : I.V 0 a) (hb : I.V 0 b) (hn : I.M p n) :
    I.M p (fun i => SW.complement (m i) (a i) (b i) (n i)) :=
  let r := I.partner hm ha hb
  let e := I.minus hm (I.sym ha r)
  let z := I.test ha hb hn
  I.cut ha hb (I.plus
    (I.minus
      (I.scale (I.mul I.half (I.pair e z)) (I.vec r r))
      (I.sym r (I.mv e (I.mv z r))))
    (I.scale (I.mul I.half (I.sq z r)) e))

variable {h : ι → Screen} {l : ι → Yarn}

theorem read (hm : I.M 0 m) (hh : I.H 0 h) (hn : I.M p n) :
    I.L p (fun i => readTT (m i) (h i) (n i)) :=
  fun j => I.mul I.half (I.pair (I.raise hm (hh j)) hn)

theorem write (hh : I.H q h) (hl : I.L p l) :
    I.M (p+q) (fun i => writeTT (h i) (l i)) := by
  intro j k
  simp only [writeTT, Matrix.sum_apply]
  exact I.sum fun t => I.mul (hl t) (hh t j k)

/-! Instantiations -/

theorem half_cast : (EE.half : KC) = (↑((2:ℚ)⁻¹)) := rfl

theorem price_half : Price 0 (EE.half : KC) := by
  rw [half_cast, ← map_ratCast KC.complex]
  exact .complex _

def priced : Ink Unit where
  color p x := Price (level p) (x ())
  zero := .zero
  one := (Price.one : Price 0 (1 : KC))
  half := price_half
  add := Price.add
  sub := Price.sub
  mul hx hy := level_add .. ▸ hx.mul hy

def path : Ink K where
  color _ := Arc
  zero := .const _
  one := .const _
  half := .const _
  add := Arc.add
  sub := Arc.sub
  mul := Arc.mul

def lifts {R : Type} [Reps ι R] (U : Set ι) : Ink ι where
  color _ x := LiftsOn x U
  zero := .const _
  one := .const _
  half := .const _
  add := LiftsOn.add
  sub := LiftsOn.sub
  mul := LiftsOn.mul

def conjugate (i j : ι) : Ink ι where
  color _ x := x j = star (x i)
  zero := (star_zero _).symm
  one := (star_one _).symm
  half := by rw [half_cast, star_ratCast]
  add hx hy := by rw [star_add, ← hx, ← hy]
  sub hx hy := by rw [star_sub, ← hx, ← hy]
  mul hx hy := by rw [star_mul', ← hx, ← hy]

structure Approx (ε p : ℝ) (x y : KC) : Prop where
  lhs : Price p x
  rhs : Price p y
  diff : Price (p+ε) (x-y)

theorem Approx.refl {ε p : ℝ} {x : KC} (h : Price p x) : Approx ε p x x :=
  ⟨h, h, sub_self x ▸ Price.zero⟩

def approx (ε : ℝ) (i j : ι) : Ink ι where
  color p x := Approx ε (level p) (x i) (x j)
  zero := .refl .zero
  one := .refl (Price.one : Price 0 (1 : KC))
  half := .refl price_half
  add hx hy := ⟨hx.lhs.add hy.lhs, hx.rhs.add hy.rhs,
    by dsimp only; rw [add_sub_add_comm]; exact hx.diff.add hy.diff⟩
  sub hx hy := ⟨hx.lhs.sub hy.lhs, hx.rhs.sub hy.rhs,
    by dsimp only; rw [sub_sub_sub_comm]; exact hx.diff.sub hy.diff⟩
  mul hx hy := by
    rw [level_add]
    refine ⟨hx.lhs.mul hy.lhs, hx.rhs.mul hy.rhs, ?_⟩
    have u := hx.lhs.mul hy.diff
    have v := hx.diff.mul hy.rhs
    rw [← add_assoc, mul_sub] at u
    rw [add_right_comm, sub_mul] at v
    exact u.sub_trans v

end Ink

/-- Parameters for inverting the principal symbol. The coefficients
`k2`, `k1` will incorporate the volume, frequency and numerical factors
from the calibrated window. The frame is zero for virtual harmonics. -/
structure Flag where
  sec : Bool
  m : KM
  u : KM
  p : Vc
  v : Vc
  iq : KC
  h : Screen
  k2 : KC
  k1 : KC

namespace Flag

variable (r : Flag)

/-- Principal response, off the TT block. -/
def lead (f : KM) : KM :=
  r.k2 • (if r.sec then complement r.m r.p r.v f else virtual r.m r.p r.v r.iq f)

/-- Transport source. -/
def make (f : KM) : Yarn :=
  fun j => r.k1 * EE.pair (r.h j) f

def label : KM → Yarn := readTT r.u r.h

def render : Yarn → KM := writeTT r.h

def rest (y : KM) : KM := y - r.render (r.label y)

theorem lin_label : IsLinearMap KC r.label := lin_readTT ..

theorem lin_render : IsLinearMap KC r.render := lin_writeTT ..

theorem lin_rest : IsLinearMap KC r.rest where
  map_add := by
    intros
    rw [rest, rest, rest, r.lin_label.map_add, r.lin_render.map_add, add_sub_add_comm]
  map_smul := by
    intros
    rw [rest, rest, r.lin_label.map_smul, r.lin_render.map_smul, smul_sub]

theorem lin_make : IsLinearMap KC r.make where
  map_add x y := by
    funext j
    simp only [make, (lin_pair _).map_add, Pi.add_apply, mul_add]
  map_smul c x := by
    funext j
    simp only [make, (lin_pair _).map_smul, Pi.smul_apply, mul_smul_comm]

theorem lin_lead : IsLinearMap KC r.lead where
  map_add x y := by
    unfold lead
    split
    · rw [(lin_complement ..).map_add, smul_add]
    · rw [(lin_virtual ..).map_add, smul_add]
  map_smul c x := by
    unfold lead
    split
    · rw [(lin_complement ..).map_smul, smul_comm]
    · rw [(lin_virtual ..).map_smul, smul_comm]

def bulb : KC := if r.sec then 1 else 0

theorem select (y z : KM) :
    (if r.sec then y else z) = r.bulb • (y-z) + z := by
  unfold bulb
  split <;> simp

variable {ι : Type}

structure Tint (I : Ink ι) (p₁ p₂ : Grade) (s : ι → Flag) : Prop where
  bulb : I.color 0 fun i => (s i).bulb
  m : I.M 0 fun i => (s i).m
  u : I.M 0 fun i => (s i).u
  p : I.V 0 fun i => (s i).p
  v : I.V 0 fun i => (s i).v
  iq : I.color 0 fun i => (s i).iq
  h : I.H 0 fun i => (s i).h
  k2 : I.color p₂ fun i => (s i).k2
  k1 : I.color p₁ fun i => (s i).k1

namespace Tint

variable {I : Ink ι} {p₁ p₂ q : Grade} {s : ι → Flag} (t : Tint I p₁ p₂ s)
  {y : ι → KM}
include t

theorem label (hy : I.M q y) :
    I.L q (fun i => (s i).label (y i)) := I.read t.u t.h hy

theorem render {l} (hl : I.L q l) :
    I.M q (fun i => (s i).render (l i)) := I.write t.h hl

theorem rest (hy : I.M q y) :
    I.M q (fun i => (s i).rest (y i)) :=
  I.minus hy (t.render (t.label hy))

theorem make (hy : I.M q y) :
    I.L (p₁+q) (fun i => (s i).make (y i)) :=
  fun j => I.mul t.k1 (I.pair (t.h j) hy)

theorem lead (hy : I.M q y) :
    I.M (p₂+q) (fun i => (s i).lead (y i)) := by
  simp only [Flag.lead, select]
  have a := I.virtual t.m t.p t.v t.iq hy
  have b := I.complement t.m t.p t.v hy
  exact I.scale t.k2 (I.plus (I.scale t.bulb (I.minus b a)) a)
end Tint

/-- Nondegenerate symbol with sharp costs. -/
structure Clear (d : ℝ) : Prop where
  priced : Tint Ink.priced (charge d) (charge (2*d)) (fun _ => r)
  setup : Setup r.m r.u r.p r.v
  null : r.sec = true → sq r.u r.p = 0
  frame : r.sec = true → Frame r.u r.p r.v r.h
  virtual : r.sec = false → r.iq * sq r.u r.p = 1
  empty : r.sec = false → r.h = 0
  k2 : r.k2 ≠ 0
  k1 : Low d r.k1

namespace Clear

variable {r} {d p : ℝ} (h : r.Clear d)
include h

theorem price_rest {y} (hy : Price p y) : Price p (r.rest y) :=
  h.priced.rest (y := fun _ => y) (q := charge p) hy

theorem price_make {f} (hf : Price p f) : Price (d+p) (r.make f) :=
  h.priced.make (y := fun _ => f) (q := charge p) hf

theorem price_label {y} (hy : Price p y) : Price p (r.label y) :=
  h.priced.label (y := fun _ => y) (q := charge p) hy

theorem price_render {l} (hl : Price p l) : Price p (r.render l) :=
  h.priced.render (l := fun _ => l) (q := charge p) hl

theorem price_lead {f} (hf : Price p f) : Price (2*d+p) (r.lead f) :=
  h.priced.lead (y := fun _ => f) (q := charge p) hf

theorem empty_render (s : r.sec = false) (l) : r.render l = 0 := by
  simp [render, writeTT, h.empty s]

theorem empty_label (s : r.sec = false) (y) : r.label y = 0 := by
  funext j
  simp [label, readTT, EE.raise, EE.pair, h.empty s]

theorem empty_make (s : r.sec = false) (f) : r.make f = 0 := by
  funext j
  simp [make, h.empty s, EE.pair]

theorem empty_rest (s : r.sec = false) (y) : r.rest y = y := by
  rw [rest, h.empty_render s, sub_zero]

theorem label_render (s : r.sec = true) (l) : r.label (r.render l) = l :=
  (h.frame s).read_write _

theorem slice_render (l) : Slice r.v (r.render l) := by
  cases s : r.sec
  · rw [h.empty_render s]
    exact slice_zero _
  · exact ((h.frame s).tt_writeTT l).slice

theorem rest_render (l) : r.rest (r.render l) = 0 := by
  cases s : r.sec
  · rw [h.empty_rest s, h.empty_render s]
  · rw [rest, h.label_render s, sub_self]

theorem slice_rest {y} (hy : Slice r.v y) : Slice r.v (r.rest y) :=
  hy.sub (h.slice_render _)

theorem label_rest (y) : r.label (r.rest y) = 0 := by
  cases s : r.sec
  · exact h.empty_label s _
  · rw [rest, r.lin_label.map_sub, h.label_render s, sub_self]

theorem rest_rest (y) : r.rest (r.rest y) = r.rest y := by
  rw [rest, h.label_rest, r.lin_render.map_zero, sub_zero]

variable [Theory]

theorem slice_lead (f) : Slice r.v (r.lead f) := by
  unfold lead
  apply Slice.smul
  split
  · exact Theory.slice_complement h.setup.gauge ..
  · exact Theory.slice_virtual h.setup.gauge ..

theorem label_lead (f) : r.label (r.lead f) = 0 := by
  cases s : r.sec
  · exact h.empty_label s _
  · have e : r.label (complement r.m r.p r.v f) = 0 := by
      funext j
      rw [label, readTT, Theory.pair_tt_complement h.setup (h.null s) ((h.frame s).tt j), mul_zero]
      rfl
    rw [lead, ite_eq_left s, r.lin_label.map_smul, e, smul_zero]

theorem rest_lead (f) : r.rest (r.lead f) = r.lead f := by
  rw [rest, h.label_lead, r.lin_render.map_zero, sub_zero]

theorem symbol_zero : EE.symbol r.m r.u r.p 0 = 0 := by
  have z : EE.sym r.p 0 = 0 := by ext i j : 1; simp [EE.sym]
  exact z ▸ Theory.symbol_gauge h.setup.g_symm h.setup.inv r.p 0

/-- Recovery of the *tested* density on this symbol. It suffices to
satisfy the principal equation and have small charge in the
transported variable (the latter only for secular harmonics). -/
theorem tested {f} (hz : r.lead f = 0)
    (hm : r.sec = true → Price (d+p) (r.make f)) :
    Price p (test r.p r.v f) := by
  unfold lead at hz
  have e := (smul_eq_zero.mp hz).resolve_left h.k2
  cases s : r.sec
  · rw [ite_eq_right (by simp [s])] at e
    rw [← Theory.symbol_virtual h.setup (h.virtual s), e, h.symbol_zero]
    exact Price.zero
  · rw [ite_eq_left s] at e
    have H := Theory.symbol_complement h.setup (h.null s) (h.frame s) f
    rw [e, h.symbol_zero] at H
    rw [sub_eq_zero.mp H.symm]
    apply Price.sum
    intro j _
    have hj : Price p (EE.pair (r.h j) f) := by
      have hp := h.k1.inv.mul (Price.apply (hm s) j)
      rwa [neg_add_cancel_left, make, inv_mul_cancel_left₀ h.k1.ne_zero] at hp
    have t := Ink.priced.raise h.priced.u (h.priced.h j)
    have hr : Price 0 (EE.raise r.u (r.h j)) := t
    exact ((Ink.price_half.mul hj).smul hr).mono (by rw [zero_add, add_zero])
end Clear

def Path (s : K → Flag) : Prop := Tint Ink.path 0 0 s

namespace Path

variable {s : K → Flag}

theorem label (h : Path s) {y} (hy : Arc y) :
    Arc (fun i => (s i).label (y i)) :=
  Tint.label (q := 0) h hy

theorem render (h : Path s) {y} (hy : Arc y) :
    Arc (fun i => (s i).render (y i)) :=
  Tint.render (q := 0) h hy

theorem rest (h : Path s) {y} (hy : Arc y) :
    Arc (fun i => (s i).rest (y i)) :=
  Tint.rest (q := 0) h hy

theorem make (h : Path s) {y} (hy : Arc y) :
    Arc (fun i => (s i).make (y i)) :=
  Tint.make (q := 0) h hy

theorem lead (h : Path s) {y} (hy : Arc y) :
    Arc (fun i => (s i).lead (y i)) :=
  Tint.lead (q := 0) h hy

end Path

def Liftable {R : Type} [Reps ι R] (s : ι → Flag) (U : Set ι) : Prop :=
  Tint (Ink.lifts U) 0 0 s

namespace Liftable

variable {R : Type} [Reps ι R] {s : ι → Flag} {U : Set ι}

theorem label (h : Liftable s U) {y} (hy : LiftsOn y U) :
    LiftsOn (fun i => (s i).label (y i)) U :=
  .pi (Tint.label (q := 0) h hy.entry)

theorem render (h : Liftable s U) {y} (hy : LiftsOn y U) :
    LiftsOn (fun i => (s i).render (y i)) U :=
  .matrix (Tint.render (q := 0) h hy.apply)

theorem rest (h : Liftable s U) {y} (hy : LiftsOn y U) :
    LiftsOn (fun i => (s i).rest (y i)) U :=
  .matrix (Tint.rest (q := 0) h hy.entry)

theorem make (h : Liftable s U) {y} (hy : LiftsOn y U) :
    LiftsOn (fun i => (s i).make (y i)) U :=
  .pi (Tint.make (q := 0) h hy.entry)

theorem lead (h : Liftable s U) {y} (hy : LiftsOn y U) :
    LiftsOn (fun i => (s i).lead (y i)) U :=
  .matrix (Tint.lead (q := 0) h hy.entry)

end Liftable

end Flag
end Pin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
