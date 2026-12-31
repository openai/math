module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Meshwork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# One-dimensional integral tools for angular synthesis

Reflecting-wave proof (ADS `isynth`). Tools on the angular profiles:

* L1 estimates for the radiation models (`Lint.l1`, `Clean.l1`) at end.
* In namespace `Forge` (tools used to prove the angular synthesis result):
  FTC estimates for concentration in an angle. Triangle averaging
  for longitudinal profiles (which needn't have derivatives).
  Latitude integration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

namespace Forge
open scoped ZoomCalc.ZMerge ZoomCalc.ZRead

variable [Zoom]

def τ : K := 2 * K.pi

def circle : MeasureZ K := scaleZ τ⁻¹ (boxZ 0 τ)

/-- A function with liftable derivative. -/
structure Pair (f g : K → K) : Prop where
  val : Lifts f
  dif : Lifts g
  at' (x : K) : HasDifZ f x 1 (g x)

structure Twice (f g h : K → K) : Prop where
  pair : Pair f g
  next : Pair g h
  per : f τ = f 0
  per' : g τ = g 0

def prim (a : K) (f : K → K) (x : K) : K := integralZ (boxZ a x) f

def E (x : K) : K := ((1 + |x|)^2)⁻¹

theorem one_le_tau : 1 ≤ τ :=
  Reads.one.le (.mul (.ofNat 2) .pi_const)
    (.of_forall (show 1 ≤ 2 * Real.pi by linarith [Real.one_le_pi_div_two]))

theorem tau_pos : 0 < τ := zero_lt_one.trans_le one_le_tau

theorem int_circle (f : K → K) :
    integralZ circle f = τ⁻¹ * integralZ (boxZ 0 τ) f :=
  integral_scaleZ_k _ _ _

theorem circle_mass : circle.mass = 1 := by
  change integralZ circle (fun _ => 1) = _
  rw [int_circle, integralZ_const, smul_eq_mul, mul_one, boxZ_mass_k, sub_zero,
    inv_mul_cancel₀ tau_pos.ne']

instance [IntegrationTheory] : circle.Finite := scaleZ_finite _ _

instance [IntegrationTheory] [GenericTheory] : circle.Pos :=
  pos_of_mass_nonneg (by rw [circle_mass]; exact zero_le_one)

variable {f g f' g' f'' g'' : K → K}

theorem chain {x d e : K} (hg : HasDifZ g x 1 d) (hf : HasDifZ f (g x) 1 e) :
    HasDifZ (fun x => f (g x)) x 1 (d * e) := by
  have h := hg.limZ_value.sub (.const (g x))
  rw [sub_self] at h
  rw [hasDifZ_iff_limZ]
  refine (hg.limZ.mul (hf.limZ_slopeZ.comp h.tendsto)).congr (.of_forall fun t => ?_)
  simp only [smul_eq_mul, mul_one]
  rw [mul_assoc, ← smul_eq_mul (g _ - g x), smul_slopeZ, smul_eq_mul, mul_one,
    add_sub_cancel]

namespace Pair

theorem id : Pair (fun x => x) (fun _ => 1) :=
  ⟨.id, .const _, fun _ => .id⟩

theorem const (a : K) : Pair (fun _ => a) (fun _ => 0) :=
  ⟨.const _, .const _, fun _ => .const _⟩

theorem add (hf : Pair f f') (hg : Pair g g') :
    Pair (fun x => f x + g x) (fun x => f' x + g' x) :=
  ⟨hf.val.add hg.val, hf.dif.add hg.dif, fun _ => (hf.at' _).add (hg.at' _)⟩

theorem sub (hf : Pair f f') (hg : Pair g g') :
    Pair (fun x => f x - g x) (fun x => f' x - g' x) :=
  ⟨hf.val.sub hg.val, hf.dif.sub hg.dif, fun _ => (hf.at' _).sub (hg.at' _)⟩

theorem mul (hf : Pair f f') (hg : Pair g g') :
    Pair (fun x => f x * g x) (fun x => f' x * g x + f x * g' x) :=
  ⟨hf.val.mul hg.val, (hf.dif.mul hg.val).add (hf.val.mul hg.dif),
    fun _ => (hf.at' _).mul (hg.at' _)⟩

theorem cmul (hf : Pair f f') (c : K) :
    Pair (fun x => c * f x) (fun x => c * f' x) := by
  simpa only [zero_mul, zero_add] using (const c).mul hf

theorem comp (hf : Pair f f') (hg : Pair g g') :
    Pair (fun x => f (g x)) (fun x => g' x * f' (g x)) :=
  ⟨by zread [hf.val, hg.val], by zread [hg.dif, hf.dif, hg.val],
    fun _ => chain (hg.at' _) (hf.at' _)⟩

theorem congr (hf : Pair f f') (h₀ : ∀ x, f x = g x) (h₁ : ∀ x, f' x = g' x) : Pair g g' :=
  (funext h₁) ▸ (funext h₀) ▸ hf

theorem shift (hf : Pair f f') (a : K) : Pair (fun x => f (x+a)) (fun x => f' (x+a)) := by
  simpa only [add_zero, one_mul] using hf.comp (id.add (const a))

variable [IntegrationTheory]

theorem ftc (hf : Pair f f') (a b : K) : integralZ (boxZ a b) f' = f b - f a :=
  integralZ_eq_sub (hf.val.restrict _) (hf.dif.restrict _) (fun _ _ => hf.at' _)

theorem integral (hf : Pair f f') (h : f τ = f 0) : integralZ circle f' = 0 := by
  rw [int_circle, hf.ftc, h, sub_self, mul_zero]

theorem ibp (hf : Pair f f') (hg : Pair g g') (hf₀ : f τ = f 0) (hg₀ : g τ = g 0) :
    (∫ᶻ x, f' x * g x ∂circle) = -(∫ᶻ x, f x * g' x ∂circle) := by
  rw [eq_neg_iff_add_eq_zero, ← integralZ_add]
  exact (hf.mul hg).integral (by rw [hf₀, hg₀])

end Pair

theorem Twice.ibp [IntegrationTheory] (hf : Twice f f' f'') (hg : Twice g g' g'') :
    (∫ᶻ x, f'' x * g x ∂circle) = ∫ᶻ x, f x * g'' x ∂circle := by
  rw [hf.next.ibp hg.pair hf.per' hg.per, hf.pair.ibp hg.next hf.per hg.per', neg_neg]

theorem Twice.sub (hf : Twice f f' f'') (hg : Twice g g' g'') :
    Twice (fun x => f x - g x) (fun x => f' x - g' x) (fun x => f'' x - g'' x) :=
  ⟨hf.pair.sub hg.pair, hf.next.sub hg.next, by rw [hf.per, hg.per], by rw [hf.per', hg.per']⟩

theorem Twice.cmul (hf : Twice f f' f'') (a : K) :
    Twice (fun x => a * f x) (fun x => a * f' x) (fun x => a * f'' x) :=
  ⟨hf.pair.cmul a, hf.next.cmul a, by rw [hf.per], by rw [hf.per']⟩

theorem Twice.compose (hg : Twice g g' g'') (hf : Pair f f') (hf' : Pair f' f'') :
    Twice (fun x => f (g x)) (fun x => g' x * f' (g x))
      (fun x => g'' x * f' (g x) + g' x * (g' x * f'' (g x))) :=
  ⟨hf.comp hg.pair, hg.next.mul (hf'.comp hg.pair),
    by rw [hg.per], by rw [hg.per', hg.per]⟩

/-! ## Primitives and collision estimate -/

theorem lifts_E : Lifts E := by
  unfold E; zread
  intros; positivity

theorem E_neg (x : K) : E (-x) = E x := by unfold E; rw [abs_neg]

theorem E_pos (x : K) : 0 < E x := by unfold E; positivity

section
variable [IntegrationTheory]

theorem pair_prim (hf : Lifts f) (a : K) : Pair (prim a f) f :=
  ⟨liftsOn_boxZ (.const _) .id (by unfold Function.uncurry; zread [hf]), hf,
    fun _ => hasDifZ_primitive hf (Set.subset_univ _) .univ⟩

theorem box_comp (hf : Lifts f) (hg : Pair g g') (a b : K) :
    (∫ᶻ x in a..b, g' x * f (g x)) = integralZ (boxZ (g a) (g b)) f :=
  (((pair_prim hf 0).comp hg).ftc a b).trans ((pair_prim hf 0).ftc _ _).symm

theorem box_aff (hf : Lifts f) (c d a b : K) :
    c * (∫ᶻ x in a..b, f (d + c * x)) = integralZ (boxZ (d + c*a) (d + c*b)) f := by
  simpa only [mul_one, zero_add, integralZ_const_mul] using
    box_comp hf ((Pair.const d).add (Pair.id.cmul c)) a b

theorem box_flip (hf : Lifts f) (a b : K) :
    (∫ᶻ x in a..b, f (-x)) = integralZ (boxZ (-b) (-a)) f := by
  rw [boxZ_symm_k (hf.restrict _), eq_neg_iff_add_eq_zero, ← neg_eq_iff_add_eq_zero]
  simpa only [neg_one_mul, zero_add] using (box_aff hf (-1) 0 a b)

theorem unit_aff (hf : Lifts f) (c d : K) :
    c * (∫ᶻ x, f (d + c * x) ∂unitZ) = integralZ (boxZ d (d+c)) f := by
  rw [unitZ, show (Cart.one : K) = 1 from rfl]
  simpa only [mul_zero, mul_one, add_zero] using box_aff hf c d 0 1

private theorem prim_E_bound' {x : K} (hx : 0 ≤ x) : |prim 0 E x| ≤ 1 := by
  have H : prim 0 E x = x / (1+x) - 0 / (1+0) := by
    refine integralZ_eq_sub (f := fun t => t / (1+t)) ?_ (lifts_E.restrict _) ?_
    · rw [Set.uIcc_of_le hx]; zread
      exact fun _ h => (add_pos_of_pos_of_nonneg one_pos h.1).ne'
    · rw [Set.uIoo_of_le hx]
      intro t ht
      have i : HasDifZ (fun x => x) t 1 1 := .id
      apply (i.div ((HasDifZ.const 1).add i) (add_pos one_pos ht.1).ne').congr_value
      rw [one_mul, zero_add, mul_one, add_sub_cancel_right, E, abs_of_pos ht.1, one_div]
  rw [H, zero_div, sub_zero, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact le_add_of_nonneg_left zero_le_one

theorem prim_E_bound (x : K) : |prim 0 E x| ≤ 1 := by
  rcases le_total 0 x with h|h
  · exact prim_E_bound' h
  have f := box_flip lifts_E 0 x
  simp only [E_neg, neg_zero] at f
  rw [prim, f, boxZ_symm_k (lifts_E.restrict _), abs_neg]
  exact prim_E_bound' (neg_nonneg.mpr h)

theorem box_E (a b : K) : integralZ (boxZ a b) E ≤ 2 := by
  rw [(pair_prim lifts_E 0).ftc, sub_eq_add_neg, ← one_add_one_eq_two]
  exact add_le_add (le_of_abs_le (prim_E_bound _)) ((neg_le_abs _).trans (prim_E_bound _))

/-- Useful nonstationary-phase-type estimate in one line of integration by
parts. `E` has a bounded primitive; so for periodic f, the integral of
`E(f)` charged with squared speed costs only the acceleration bound. -/
theorem Twice.collision [GenericTheory] (h : Twice f f' f'') {B : K}
    (hB : ∀ x, |f'' x| ≤ B) :
    (∫ᶻ x, f' x ^ 2 * E (f x) ∂circle) ≤ B := by
  have hg := (pair_prim lifts_E 0).comp h.pair
  calc
    _ = ∫ᶻ x, f' x * E (f x) * f' x ∂circle := by
      zmerge circle; intro x _; rw [sq, mul_right_comm]
    _ = -(∫ᶻ x, prim 0 E (f x) * f'' x ∂circle) :=
      hg.ibp h.next (by rw [h.per]) h.per'
    _ ≤ B := by
      zmerge circle with circle_mass
      · intro x _
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (prim_E_bound _)).trans (hB _)
      · exact (hg.val.mul h.next.dif).neg.restrict _
      · exact .const _

end

/-! ## Averaging bounds -/

attribute [local zread] ZMerge.reads_sum

section
variable [GenericTheory] {A B R S : Type} [Reps A R] [Reps B S]
variable {μ : MeasureZ A} {ν : MeasureZ B} [μ.Finite] [ν.Finite]

theorem avg_abs (hm : μ.mass = 1) {f : A → K} {b : K} (hf : LiftsOn f μ.set)
    (h : ∀ x ∈ μ.set, |f x| ≤ b) : |integralZ μ f| ≤ b := by
  simpa only [hm, abs_one, one_mul] using abs_integralZ_le hf h

theorem swap {f : A → B → K} (hf : LiftsOn (fun p => f p.1 p.2) (μ.set ×ˢ ν.set)) :
    (∫ᶻ x, (∫ᶻ y, f x y ∂ν) ∂μ) = ∫ᶻ y, (∫ᶻ x, f x y ∂μ) ∂ν :=
  integralZ_swap_finite hf

variable [μ.Pos] [ν.Pos]

theorem avg_sq (hm : μ.mass = 1) {f : A → K} (hf : LiftsOn f μ.set) :
    integralZ μ f ^ 2 ≤ ∫ᶻ x, f x ^ 2 ∂μ := by
  have := integralZ_mul_sq_le (μ := μ) (g := fun _ => 1) hf.integrableZ
    ((LiftsOn.const _).integrableZ)
  simpa only [mul_one, one_pow, integralZ_const, hm, one_smul] using this

private theorem avg_l2 (hm : μ.mass = 1) {f : B → A → K} {b : K}
    (hf : Lifts (fun p : B × A => f p.1 p.2)) (h : ∀ x ∈ μ.set, (∫ᶻ y, f y x ^ 2 ∂ν) ≤ b) :
    (∫ᶻ y, integralZ μ (f y)^2 ∂ν) ≤ b := by
  calc
    _ ≤ ∫ᶻ y, (∫ᶻ x, f y x ^ 2 ∂μ) ∂ν := by
      zmerge ν
      · intro y _; exact avg_sq hm (by zread [hf])
      · zread [hf]
      · zread [hf]
    _ ≤ b := by
      rw [swap (by zread [hf])]
      zmerge μ with hm
      · exact h
      · zread [hf]
      · exact .const _

end

/-! ## Triangle smoothing

For periodic f we take two box averages with step 1/q, in opposite
directions. This gives a function with two derivatives; the second
derivative exactly samples second differences. Also the error of
smoothing can itself be written as an average of second differences.
So for f of class Zyg we get L² bounds directly from Cauchy–Schwarz.
-/

namespace Triangle

def slide (h : K) (f : K → K) (x : K) : K := ∫ᶻ u, f (x+h*u) ∂unitZ

def smooth (q : K) (f : K → K) : K → K := slide q⁻¹ (slide (-q⁻¹) f)

def second (q : K) (f : K → K) (h x : K) : K := q^2 * (f (x+h) - 2*f x + f (x-h))

def fault (q : K) (f : K → K) (x : K) : K := q^2 * (2 * (smooth q f x - f x))

/-- Twice the error times the square of the frequency, or smoothed second derivative,
whichever is larger. -/
def budget (q : K) (f : K → K) (x : K) : K :=
  max |fault q f x| |second q f q⁻¹ x|

variable {q T : K}

private theorem period (h : K) (hf : ∀ x, f (x+τ) = f x) (x : K) :
    slide h f (x+τ) = slide h f x :=
  integralZ_congr (fun u _ => by rw [add_right_comm, hf])

theorem budget_nonneg (x : K) : 0 ≤ budget q f x :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem second_le (x : K) : |second q f q⁻¹ x| ≤ budget q f x := le_max_right _ _

theorem fault_le (x : K) : q^2 * |f x - smooth q f x| ≤ budget q f x := by
  refine le_trans ?_ (le_max_left ..)
  rw [fault, abs_mul, abs_mul, abs_sq, abs_sub_comm, abs_of_pos (show (0:K) < 2 by norm_num)]
  gcongr
  exact le_mul_of_one_le_left (abs_nonneg _) one_le_two

variable [IntegrationTheory]

private theorem slide_pair (hf : Lifts f) {h : K} (hn : h ≠ 0) :
    Pair (slide h f) (fun x => h⁻¹ * (f (x+h) - f x)) := by
  have g := pair_prim hf 0
  refine (((g.shift h).sub g).cmul h⁻¹).congr (fun x => ?_) (fun _ => rfl)
  rw [← g.ftc, ← unit_aff hf, inv_mul_cancel_left₀ hn]
  rfl

theorem twice (hq : q ≠ 0) (hf : Lifts f) (hp : ∀ x, f (x+τ) = f x) :
    ∃ D, Twice (smooth q f) D (second q f q⁻¹) := by
  have h := inv_ne_zero hq
  have g := slide_pair hf (neg_ne_zero.mpr h)
  refine ⟨_, slide_pair g.val h, ?_, ?_, ?_⟩
  · refine (((g.shift q⁻¹).sub g).cmul _).congr (fun _ => rfl) (fun x => ?_)
    rw [second, add_neg_cancel_right, sub_eq_add_neg x, inv_neg, inv_inv]
    ring
  · simpa only [zero_add, smooth] using period q⁻¹ (period (-q⁻¹) hp) 0
  · rw [← zero_add τ, add_right_comm, period _ hp, period _ hp]

variable [GenericTheory]

theorem lifts_smooth (hf : Lifts f) : Lifts (smooth q f) := by
  unfold smooth slide
  zread [hf]

theorem lifts_budget (hf : Lifts f) : Lifts (budget q f) := by
  unfold budget fault second
  zread [hf, lifts_smooth (q := q) hf]

theorem smooth_le (hf : Lifts f) (hv : ∀ x, |f x| ≤ T) (x : K) :
    |smooth q f x| ≤ T := by
  unfold smooth slide
  refine avg_abs unitZ_mass (by zread [hf]) (fun _ _ => ?_)
  exact avg_abs unitZ_mass (by zread [hf]) (fun _ _ => hv _)

private theorem fault_avg (hf : Lifts f) :
    fault q f = fun x =>
      ∫ᶻ u, (∫ᶻ v, second q f (q⁻¹ * (u-v)) x ∂unitZ) ∂unitZ := by
  funext x
  unfold fault smooth slide
  rw [mul_sub, two_mul]
  nth_rw 2 [swap (by zread [hf])]
  zmerge (unitZ : MeasureZ K) with unitZ_mass
  intro u _
  zmerge (unitZ : MeasureZ K) with unitZ_mass
  intro v _
  unfold second
  rw [neg_mul, neg_mul, mul_sub q⁻¹, sub_sub_eq_add_sub, ← sub_eq_add_neg,
    ← sub_eq_add_neg, ← add_sub_assoc]
  ring

omit [IntegrationTheory] [GenericTheory] in
private theorem diff_short (hp : 0 < q) {u v : K} (hu : u ∈ unitZ.set) (hv : v ∈ unitZ.set) :
    |q⁻¹ * (u-v)| ≤ q⁻¹ := by
  rw [unitZ_set_k] at hu hv
  have h : |u-v| ≤ 1 := by
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_self _ hv.1).trans hu.2, (sub_le_self _ hu.1).trans hv.2⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
  exact mul_le_of_le_one_right (inv_pos.mpr hp).le h

theorem budget_lip (hp : 0 < q) (hf : Lifts f) (hT : 0 ≤ T)
    (hd : ∀ x h, |f (x+h) - f x| ≤ T * |h|) (x : K) :
    budget q f x ≤ 2 * q * T := by
  have H {h} (hh : |h| ≤ q⁻¹) : |second q f h x| ≤ 2 * q * T := by
    rw [second, abs_mul, abs_sq]
    calc
      _ ≤ q^2 * (T*|h| + T*|h|) := by
        gcongr
        rw [two_mul, sub_add_eq_sub_sub, sub_add_eq_add_sub, add_sub_assoc, sub_eq_add_neg x]
        exact (abs_add_le ..).trans (add_le_add (hd x h)
          (by simpa only [abs_neg] using hd x (-h)))
      _ ≤ q^2 * (T*q⁻¹ + T*q⁻¹) := by gcongr
      _ = _ := by field_simp; ring
  refine max_le ?_ (H (abs_of_pos (inv_pos.mpr hp)).le)
  rw [fault_avg hf]
  refine avg_abs unitZ_mass (by unfold second; zread [hf]) fun _ hu => ?_
  exact avg_abs unitZ_mass (by unfold second; zread [hf]) fun _ hv => H (diff_short hp hu hv)

omit [IntegrationTheory] [GenericTheory] in
private theorem second_z (hq : 1 ≤ q) (hz : Zyg T f) {h} (hh : |h| ≤ q⁻¹) :
    (∫ᶻ x, second q f h x ^ 2 ∂circle) ≤ q * T^2 := by
  have hp : 0 < q := one_pos.trans_le hq
  have e : second q f h = second q f |h| := by
    rcases le_total 0 h with h0|h0
    · rw [abs_of_nonneg h0]
    funext x
    rw [abs_of_nonpos h0, second, second, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  rw [e]
  rcases (abs_nonneg h).eq_or_lt with h0|h0
  · have h' : ∀ x, second q f |h| x = 0 := by
      intro x; rw [← h0, second, add_zero, sub_zero]; ring
    simp only [h', zero_pow two_ne_zero, integralZ_zero]
    positivity
  rw [int_circle]
  simp only [second, mul_pow, integralZ_const_mul]
  calc
    _ ≤ τ⁻¹ * ((q^2)^2 * (T^2 * |h|^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hz.diff _ h0 (hh.trans (inv_le_one_of_one_le₀ hq))) (sq_nonneg _))
        (inv_nonneg.mpr tau_pos.le)
    _ ≤ (q^2)^2 * (T^2 * q⁻¹^3) :=
      (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ one_le_tau)).trans
        (by gcongr)
    _ = _ := by field_simp

theorem budget_z (hq : 1 ≤ q) (hf : Lifts f) (hz : Zyg T f) :
    (∫ᶻ x, budget q f x ^ 2 ∂circle) ≤ 2 * (q * T^2) := by
  have hp := one_pos.trans_le hq
  calc
    _ ≤ (∫ᶻ x, fault q f x ^ 2 ∂circle) + (∫ᶻ x, second q f q⁻¹ x ^ 2 ∂circle) := by
      zmerge circle
      · intro x _
        unfold budget
        rcases max_choice |fault q f x| |second q f q⁻¹ x| with e|e <;> rw [e, sq_abs]
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      · zread [lifts_budget (q := q) hf]
      · unfold second fault; zread [hf, lifts_smooth (q := q) hf]
    _ ≤ _ := by
      rw [two_mul]
      refine add_le_add ?_ (second_z hq hz (abs_of_pos (inv_pos.mpr hp)).le)
      rw [fault_avg hf]
      refine avg_l2 unitZ_mass (by unfold second; zread [hf]) fun _ hu => ?_
      refine avg_l2 unitZ_mass (by unfold second; zread [hf]) fun _ hv => ?_
      exact second_z hq hz (diff_short hp hu hv)

end Triangle

/-! ## Latitude -/

attribute [local zread] Reads.longitude
variable {ℓ : K} {ρ : KS2 → K}

/-- Measure on the band coordinate. -/
abbrev latitude (ℓ : K) : MeasureZ K := boxZ (-ℓ⁻¹) ℓ⁻¹

theorem band_lifts (h : Lifts ρ) :
    Lifts (fun p : K × K => band ρ ℓ p.1 p.2) := by
  unfold band; zread [h]

theorem band_per (y φ : K) : band ρ ℓ y (φ+τ) = band ρ ℓ y φ := by
  have e := KS2.longitude_int φ (ℓ*y) IntK.one
  rw [one_mul] at e
  unfold band τ
  rw [e]

theorem band_support (hs : ∀ x, ρ x ≠ 0 → |x.1 2| ≤ 1/2)
    {y φ : K} (hne : band ρ ℓ y φ ≠ 0) : |ℓ*y| ≤ 1/2 := by
  have h := hs _ (right_ne_zero_of_mul hne)
  rw [KS2.longitude_val', arr3_2] at h
  have hi : (1:K)/2 < 1 := by norm_num
  rw [abs_le, min_le_iff] at h
  have hi' := (h.2.resolve_left (not_le_of_gt hi))
  have hl := h.1.trans (min_le_right ..)
  rw [le_max_iff] at hl
  exact abs_le.mpr ⟨hl.resolve_left (not_le_of_gt (neg_lt_neg hi)), (le_max_right ..).trans hi'⟩

theorem weight_pos (y : K) : 0 < weight y := by unfold weight; positivity

theorem one_lt_log : 1 < K.logSize := by simpa using K.real_lt_logSize 1

theorem logPower_one : logPower 1 = K.logSize := by
  rw [logPower, map_one, one_mul, K.exp_log K.logSize_pos]

private theorem logPower_neg : logPower (-1/5) ≤ K.logSize := by
  rw [logPower]
  conv_rhs => rw [← K.exp_log K.logSize_pos]
  refine K.exp_le_exp (.log _) (mul_le_of_le_one_left ?_ ?_)
  · simpa only [K.log_one] using K.log_le_log one_pos one_lt_log.le
  · simp only [map_div₀, map_neg, map_one, map_ofNat]; norm_num

theorem box_pos [IntegrationTheory] [GenericTheory] {a b : K} (h : a ≤ b) :
    (boxZ a b).Pos :=
  pos_of_mass_nonneg (by rw [boxZ_mass_k]; exact sub_nonneg.mpr h)

section
variable [IntegrationTheory]

theorem marginal_lat (hp : 0 < ℓ) (hr : Lifts ρ) (hs : ∀ x, ρ x ≠ 0 → |x.1 2| ≤ 1/2)
    (φ : K) : marginal ρ ℓ φ = ∫ᶻ y, band ρ ℓ y φ ∂latitude ℓ := by
  have hn := inv_pos.mpr hp
  refine volumeZ_eq_boxZ (by zread [band_lifts (ℓ := ℓ) hr]) (fun _ => neg_le_self hn.le) ?_
  intro y hy
  rw [boxZ_set_k, Set.uIcc_of_le (neg_le_self hn.le), Set.mem_Icc,
    ← abs_le, ← one_div, le_div_iff₀' hp]
  have h := band_support hs hy
  rw [abs_mul, abs_of_pos hp] at h
  exact h.trans (by norm_num)

variable [GenericTheory]

theorem latitude_pos (hp : 0 < ℓ) : (latitude ℓ).Pos :=
  box_pos (neg_le_self (inv_pos.mpr hp).le)

theorem lat_bound (hp : 0 < ℓ) {u : K → K} (hu : Lifts u) {T : K} (hT : 0 ≤ T)
    (h : ∀ y, |u y| ≤ T * E y) :
    |integralZ (latitude ℓ) u| ≤ T * 2 := by
  let := latitude_pos hp
  calc
    _ ≤ T * integralZ (latitude ℓ) E := by
      zmerge (latitude ℓ)
      · exact fun y _ => h y
      · exact hu.restrict _
      · zread [lifts_E]
    _ ≤ _ := mul_le_mul_of_nonneg_left (box_E ..) hT

variable [KBridgeTheory]

omit [IntegrationTheory] [GenericTheory] in
theorem sphere_lon (hr : Lifts ρ) :
    integralZ kProb2 ρ =
      2⁻¹ * ∫ᶻ z in (-1:K)..1, ∫ᶻ φ, ρ (KS2.longitude φ z) ∂circle := by
  rw [kProb_integral hr, kArea2_mass, kArea2_longitude hr, smul_eq_mul]
  simp only [int_circle, integralZ_const_mul, τ]
  rw [show (4:K)*K.pi = 2*(2*K.pi) by ring, mul_inv, mul_assoc]

theorem sphere_lat (hp : 0 < ℓ) (hr : Lifts ρ) :
    integralZ kProb2 ρ = ∫ᶻ y, (∫ᶻ φ, band ρ ℓ y φ ∂circle) ∂latitude ℓ := by
  let v (z : K) := ∫ᶻ φ, ρ (KS2.longitude φ z) ∂circle
  have hv : Lifts v := by unfold v; zread [hr]
  have a := box_aff hv ℓ 0 (-ℓ⁻¹) ℓ⁻¹
  simp only [zero_add, mul_neg, mul_inv_cancel₀ hp.ne'] at a
  rw [sphere_lon hr, ← a]
  unfold band v
  rw [← mul_assoc, mul_comm 2⁻¹ ℓ, ← div_eq_mul_inv]
  simp only [integralZ_const_mul, latitude]

private theorem sphere_bound (hp : 0 < ℓ) (hr : Lifts ρ) {T : K}
    (h : ∀ y φ, |band ρ ℓ y φ| ≤ T / weight y) :
    |∫ᶻ x, |ρ x| ∂kProb2| ≤ T * 2 := by
  have hT : 0 ≤ T := by
    have d := (abs_nonneg _).trans (h 0 0)
    simpa only [weight, abs_zero, add_zero, one_pow, div_one] using d
  have hr' : Lifts (fun x => |ρ x|) := by zread [hr]
  rw [sphere_lat hp hr']
  refine lat_bound hp (by zread [band_lifts (ℓ := ℓ) hr']) hT fun y => ?_
  refine (avg_abs circle_mass (by zread [band_lifts (ℓ := ℓ) hr'])
      (b := T / weight y) ?_).trans ?_
  · intro φ _
    rw [band, abs_mul, abs_abs, ← abs_mul]
    exact h y φ
  · rw [E, ← div_eq_mul_inv]
    gcongr
    unfold weight
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by decide)

end

end Forge

open Forge

variable [Zoom] [IntegrationTheory] [GenericTheory] [KBridgeTheory] {ℓ : K} {f : KS2 → K}

theorem Lint.l1 (h : Lint ℓ f) (hp : 0 < ℓ) :
    High 0 (∫ᶻ x, |f x| ∂kProb2) := by
  obtain ⟨T,hT,h'⟩ := h.lip
  have g := sphere_bound hp h.lifts fun y => (h' y).value
  zprice +sign [hT, g]

theorem Wide.l1 (h : Wide ℓ f) (hp : 0 < ℓ) :
    Price 0 (∫ᶻ x, |f x| ∂kProb2) := by
  obtain ⟨T,hT,h'⟩ := h.lip
  have g := sphere_bound hp h.smooth.liftsOn fun y => (h' y).1.value
  zprice +sign [hT, g]

theorem Clean.l1 [Request] [Design] {sat : Bool} {vert : K} {B : KS2 → K}
    (h : Clean sat ℓ vert B f) (hb : Ground ℓ B) (hp : 0 < ℓ) :
    Price 0 (∫ᶻ x, |f x| ∂kProb2) := by
  obtain ⟨C,D,hc,hd,rfl⟩ := h
  have hr : Lifts (B+C+D) := (hb.lifts.add hc.smooth.liftsOn).add hd.lifts
  obtain ⟨T,hT,h'⟩ := hd.lip
  have hz (y φ) : |band (B+C+D) ℓ y φ| ≤ (K.logSize + K.logSize + T) / weight y := by
    rw [band, Pi.add_apply, Pi.add_apply, mul_add, mul_add, add_div, add_div]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_))
      ((h' y).value φ))
    · rw [← band, hb.zonal, ← logPower_one]
      exact hb.soft _ _ one_pos
    · exact ((hc.zyg 0 y).value φ).trans
        (div_le_div_of_nonneg_right logPower_neg (weight_pos y).le)
  zprice +sign [sphere_bound hp hr hz, ExactPrice.logSize, hT]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle
