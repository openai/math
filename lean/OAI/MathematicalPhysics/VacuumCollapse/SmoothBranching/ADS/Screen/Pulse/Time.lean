module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Filter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Temporal band calculus

We use convolution against compact kernels with exact moment conditions.
`LP q` localizes to frequency cost ≤ q. `Gap l` says no frequencies with cost
strictly less than l. Together they let us work on intervals much as one would
with frequency projections. There is no need to choose a sharp projection,
and `LP q` need not be one.

* `TimeTheory`: core convolution facts. `TimeTestTheory`: testing facts.
* Linear algebra does not require liftability.
* For less elementary facts expect `[ArcTheory] [GenericTheory]
  [IntegrationTheory] [TimeTheory] [TimeTestTheory]`, compatible
  representation (`RepsCart`), and liftability of functions each time.
* `Spool` is for sharing proofs involving both `LP` and `lop`; a
  representation by a compact integral over shifts.
* `test_per_iff` is designed for **periodic linear solves**:
  one can retain both exact low-frequency gap and exact support, at once,
  by testing. It works with k-ball invariant sets (no internality).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc
open scoped FastAdd

local macro "∀shape " A:ident R:ident ", " b:term : term =>
  `(∀ {$A $R : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A $R] [AddCommGroup $R] [Module ℝ $R] [RepsCart $A $R], $b)

class TimeTheory : Prop where
  isGasket : ∀ [Zoom], IsGasket gasket

  /-- Kernel written in physical coordinates. -/
  LP_kernel : ∀ [Zoom], ∀shape A R, ∀ (q) {f : K → A}, Lifts f → ∀ t,
    LP q f t = ∫ᶻ u, ((mon q)⁻¹ * gasket ((t - u) / mon q)) • f u ∂volumeZ

  timeHol_LP : ∀ [Zoom], ∀shape A R,
    ∀ {f : K → A} {q}, Lifts f → TimeHol q (LP q f)

  /-- Local reproduction of strictly wider functions. -/
  LP_of_hol : ∀ [Zoom], ∀shape A R, ∀ {f : K → A} {q p t},
    Lifts f → Hol f (kBall p t) → p < q → LP q f t = f t

  hasDifZ_lop : ∀ [Zoom], ∀shape A R, ∀ (q) {f : K → A},
    Lifts f → ∀ t, HasDifZ (lop q f) t 1 (f t - LP q f t)

export TimeTheory (isGasket LP_kernel timeHol_LP LP_of_hol hasDifZ_lop)

open Classical in
class TimeTestTheory : Prop where
  test_iff : ∀ [Zoom], ∀shape A R, ∀ {l} {f : K → A}, Lifts f →
    (Gap l f ↔ ∀ q < l, ∀ φ, IntegrableZ φ volumeZ → TimeHol q φ →
      (∫ᶻ t, (φ t : K) • f t ∂volumeZ) = 0)

  /-- Testing for gap+support simultaneously.
  The test is slow on the putative support and may be fast elsewhere. -/
  test_per_iff : ∀ [Zoom], ∀shape A R,
    ∀ {P : K} {l h a : ℝ} {E : Set K} {f : K → A},
      0 < P → Price (-a) P⁻¹ → a < l → l ≤ h →
      (∀ t j, IntK j → t ∈ E → t + P*j ∈ E) →
      (∀ t u, High a (u - t) → t ∈ E → u ∈ E) →
      Lifts f → (∀ t j, IntK j → f (t + P*j) = f t) → TimeHol h f →
      ((∀ r, a < r → r < l → ∀ φ : K → K, Lifts φ →
        (∀ t j, IntK j → φ (t + P*j) = φ t) →
        (∀ t, Hol φ (kBall (if t ∈ E then r else h) t)) →
        (∫ᶻ t in 0..P, φ t • f t) = 0) ↔ Gap l f ∧ ∀ t, t ∉ E → f t = 0)

export TimeTestTheory (test_iff test_per_iff)

variable [Zoom] {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {p q l h : ℝ} {b : Bool} {f g : K → A}

/-! ## Linear algebra -/

theorem LP_add (q) (f g : K → A) : LP q (fun t => f t + g t) = LP q f + LP q g := by
  funext t
  simp only [Pi.add_apply, LP, smul_add, integralZ_add]

theorem LP_smul (q) (c : K) (f : K → A) :
    LP q (fun t => c • f t) = c • LP q f := by
  funext t
  simp only [Pi.smul_apply, LP, smul_comm _ c, integralZ_smul]

@[expose] def LPLinear (q : ℝ) : (K → A) →ₗ[K] K → A where
  toFun := LP q
  map_add' := LP_add q
  map_smul' := LP_smul q

@[simp] theorem LP_zero (q) : LP q (fun _ => (0:A)) = 0 :=
  (LPLinear q (A:=A)).map_zero

theorem LP_neg (q) (f : K → A) : LP q (fun t => -f t) = -LP q f :=
  (LPLinear q).map_neg f

theorem LP_sub (q) (f g : K → A) : LP q (fun t => f t - g t) = LP q f - LP q g :=
  (LPLinear q).map_sub f g

theorem LP_sum (q) {ι : Type*} (s : Finset ι) (f : ι → K → A) :
    LP q (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, LP q (f i) := by
  simp only [← Finset.sum_apply]
  exact map_sum (LPLinear q) f s

theorem LP_map (q) (e : A →ₗ[K] B) (f : K → A) :
    LP q (fun t => e (f t)) = fun t => e (LP q f t) := by
  funext t
  simp only [LP, map_integralZ, map_smul]

theorem LP_shift (q) (f : K → A) (x) :
    LP q (fun t => f (t + x)) = fun t => LP q f (t + x) := by
  funext t
  simp only [LP, add_sub_right_comm _ x]

theorem LP_rebase (q p) (f : K → A) :
    LP q (fun t => f (mon p * t)) = fun t => LP (p + q) f (mon p * t) := by
  funext t
  simp only [LP, mon_add, mul_sub, mul_assoc]

theorem lop_add (q) (f g : K → A) : lop q (fun t => f t + g t) = lop q f + lop q g := by
  funext t
  simp only [Pi.add_apply, lop, smul_add, integralZ_add]

theorem lop_smul (q) (c : K) (f : K → A) :
    lop q (fun t => c • f t) = c • lop q f := by
  funext t
  simp only [Pi.smul_apply, lop, smul_comm _ c, integralZ_smul]

@[expose] def lopLinear (q : ℝ) : (K → A) →ₗ[K] K → A where
  toFun := lop q
  map_add' := lop_add q
  map_smul' := lop_smul q

@[simp] theorem lop_zero (q) : lop q (fun _ => (0:A)) = 0 :=
  (lopLinear q (A:=A)).map_zero

theorem lop_neg (q) (f : K → A) : lop q (fun t => -f t) = -lop q f :=
  (lopLinear q).map_neg f

theorem lop_sub (q) (f g : K → A) : lop q (fun t => f t - g t) = lop q f - lop q g :=
  (lopLinear q).map_sub f g

theorem lop_sum (q) {ι : Type*} (s : Finset ι) (f : ι → K → A) :
    lop q (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, lop q (f i) := by
  simp only [← Finset.sum_apply]
  exact map_sum (lopLinear q) f s

theorem lop_map (q) (e : A →ₗ[K] B) (f : K → A) :
    lop q (fun t => e (f t)) = fun t => e (lop q f t) := by
  funext t
  simp only [lop, map_integralZ, map_smul]

theorem lop_shift (q) (f : K → A) (x) :
    lop q (fun t => f (t + x)) = fun t => lop q f (t + x) := by
  funext t
  simp only [lop, add_sub_right_comm _ x]

theorem lop_rebase (q p) (f : K → A) :
    mon p • lop q (fun t => f (mon p * t)) =
      fun t => lop (p + q) f (mon p * t) := by
  funext t
  simp only [Pi.smul_apply, lop, ← integralZ_smul, smul_smul,
    mon_add, mul_sub, mul_assoc, mul_left_comm (mon p) (gasket _)]

namespace TimeHol

omit [AddCommGroup A] [Module K A] [Prices A] [Cart A] in
theorem const (c : A) : TimeHol h (fun _ => c) := fun _ => .const c

theorem smul {φ : K → K} (hφ : TimeHol h φ) (hf : TimeHol h f) :
    TimeHol h (fun t => φ t • f t) :=
  fun t => (hφ t).smul (hf t)

theorem bilinear {g : K → B} (hf : TimeHol h f) (hg : TimeHol h g)
    (e : A →ₗ[K] B →ₗ[K] C) : TimeHol h (fun t => e (f t) (g t)) :=
  fun t => (hf t).bilinear (hg t) e

theorem mul {f g : K → K} (hf : TimeHol h f) (hg : TimeHol h g) :
    TimeHol h (fun t => f t * g t) := hf.smul hg

theorem add (hf : TimeHol h f) (hg : TimeHol h g) : TimeHol h (fun t => f t + g t) :=
  fun t => (hf t).add (hg t)

theorem sub (hf : TimeHol h f) (hg : TimeHol h g) : TimeHol h (fun t => f t - g t) :=
  fun t => (hf t).sub (hg t)

theorem neg (hf : TimeHol h f) : TimeHol h (fun t => -f t) :=
  fun t => (hf t).neg

theorem const_smul (hf : TimeHol h f) (c : K) : TimeHol h (fun t => c • f t) :=
  (const c).smul hf

theorem linear (hf : TimeHol h f) (e : A →ₗ[K] B) :
    TimeHol h (fun t => e (f t)) :=
  fun t => (hf t).linear e

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K → A}
    (hf : ∀ i ∈ s, TimeHol h (f i)) :
    TimeHol h (fun t => ∑ i ∈ s, f i t) :=
  fun t => Hol.sum fun i hi => hf i hi t

omit [AddCommGroup A] [Module K A] [Prices A] [Cart A]
theorem mono (hf : TimeHol h f) (e : h ≤ q) : TimeHol q f :=
  fun t => (hf t).mono (kBall_anti e)

theorem zero [Zero A] : TimeHol h (fun _ => (0:A)) := .const _

theorem shift (hf : TimeHol h f) (x) : TimeHol h (fun t => f (t + x)) := by
  intro t
  apply (hf (t + x)).comp (.add .id (.const x))
  intro u hu
  change High h (u + x - (t + x))
  rwa [add_sub_add_right_eq_sub]

theorem reflect (hf : TimeHol h f) : TimeHol h (fun t => f (-t)) := by
  intro t
  apply (hf (-t)).comp (.neg .id)
  intro u hu
  change High h (-u - -t)
  rw [show -u - -t = -(u - t) by abel]
  exact High.neg hu

theorem rebase (hf : TimeHol h f) (p) :
    TimeHol (h - p) (fun t => f (mon p * t)) := by
  intro t
  apply (hf (mon p * t)).comp (.mul (.const _) .id)
  intro u hu
  change High h (mon p * u - mon p * t)
  rw [← mul_sub]
  exact ((Price.mon p).mul_high (q := h - p) hu).mono (by linarith)

end TimeHol

theorem Gap.mono (hf : Gap l f) (e : q ≤ l) : Gap q f :=
  fun _ eq => hf _ (eq.trans_le e)

theorem TimeBand.mono {b' : Bool} (hf : TimeBand b l h f) (e : h ≤ p)
    (d : b' → b ∧ q ≤ l) : TimeBand b' q p f :=
  ⟨fun hb => (hf.gap (d hb).1).mono (d hb).2, hf.hol.mono e⟩

namespace Gap

theorem zero : Gap l (fun _ => (0:A)) :=
  fun _ _ => LP_zero _

theorem add (hf : Gap l f) (hg : Gap l g) : Gap l (fun t => f t + g t) :=
  fun q hq => by rw [LP_add, hf q hq, hg q hq, add_zero]

theorem sub (hf : Gap l f) (hg : Gap l g) : Gap l (fun t => f t - g t) :=
  fun q hq => by rw [LP_sub, hf q hq, hg q hq, sub_zero]

theorem neg (hf : Gap l f) : Gap l (fun t => -f t) :=
  fun q hq => by rw [LP_neg, hf q hq, neg_zero]

theorem const_smul (hf : Gap l f) (c : K) : Gap l (fun t => c • f t) :=
  fun q hq => by rw [LP_smul, hf q hq, smul_zero]

theorem linear (hf : Gap l f) (e : A →ₗ[K] B) :
    Gap l (fun t => e (f t)) :=
  fun q hq => by rw [LP_map, hf q hq]; funext t; exact e.map_zero

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K → A}
    (hf : ∀ i ∈ s, Gap l (f i)) :
    Gap l (fun t => ∑ i ∈ s, f i t) :=
  fun q hq => by rw [LP_sum]; exact Finset.sum_eq_zero fun i hi => hf i hi q hq

theorem shift (hf : Gap l f) (x) : Gap l (fun t => f (t + x)) :=
  fun q hq => by rw [LP_shift, hf q hq]; rfl

theorem rebase (hf : Gap l f) (p) :
    Gap (l - p) (fun t => f (mon p * t)) :=
  fun q hq => by rw [LP_rebase, hf _ (by linarith)]; rfl

end Gap

namespace TimeBand

theorem zero : TimeBand b l h (fun _ => (0:A)) :=
  ⟨fun _ => .zero, .zero⟩

theorem add (hf : TimeBand b l h f) (hg : TimeBand b l h g) : TimeBand b l h (fun t => f t + g t) :=
  ⟨fun hb => (hf.gap hb).add (hg.gap hb), hf.hol.add hg.hol⟩

theorem sub (hf : TimeBand b l h f) (hg : TimeBand b l h g) : TimeBand b l h (fun t => f t - g t) :=
  ⟨fun hb => (hf.gap hb).sub (hg.gap hb), hf.hol.sub hg.hol⟩

theorem neg (hf : TimeBand b l h f) : TimeBand b l h (fun t => -f t) :=
  ⟨fun hb => (hf.gap hb).neg, hf.hol.neg⟩

theorem const_smul (hf : TimeBand b l h f) (c : K) : TimeBand b l h (fun t => c • f t) :=
  ⟨fun hb => (hf.gap hb).const_smul c, hf.hol.const_smul c⟩

theorem linear (hf : TimeBand b l h f) (e : A →ₗ[K] B) :
    TimeBand b l h (fun t => e (f t)) :=
  ⟨fun hb => (hf.gap hb).linear e, hf.hol.linear e⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K → A}
    (hf : ∀ i ∈ s, TimeBand b l h (f i)) :
    TimeBand b l h (fun t => ∑ i ∈ s, f i t) :=
  ⟨fun hb => .sum fun i hi => (hf i hi).gap hb, .sum fun i hi => (hf i hi).hol⟩

theorem shift (hf : TimeBand b l h f) (x) : TimeBand b l h (fun t => f (t + x)) :=
  ⟨fun hb => (hf.gap hb).shift x, hf.hol.shift x⟩

theorem rebase (hf : TimeBand b l h f) (p) :
    TimeBand b (l - p) (h - p) (fun t => f (mon p * t)) :=
  ⟨fun hb => (hf.gap hb).rebase p, hf.hol.rebase p⟩

end TimeBand

theorem TimeHol.coord_iff :
    TimeHol h f ↔ ∀ i, TimeHol h (fun t => Cart.coord (f t) i) := by
  refine ⟨fun hf i => hf.linear ((LinearMap.proj i).comp Cart.coord.toLinearMap), fun hf => ?_⟩
  let := Fintype.ofFinite (Cart.Index A)
  rw [show f = _ from funext fun t => (Cart.sum_coord (f t)).symm]
  exact TimeHol.sum fun i _ => (hf i).linear (LinearMap.id.smulRight (Cart.unit i))

theorem Gap.coord_iff :
    Gap l f ↔ ∀ i, Gap l (fun t => Cart.coord (f t) i) := by
  refine ⟨fun hf i => hf.linear ((LinearMap.proj i).comp Cart.coord.toLinearMap), fun hf => ?_⟩
  let := Fintype.ofFinite (Cart.Index A)
  rw [show f = _ from funext fun t => (Cart.sum_coord (f t)).symm]
  exact Gap.sum fun i _ => (hf i).linear (LinearMap.id.smulRight (Cart.unit i))

theorem TimeBand.coord_iff :
    TimeBand b l h f ↔ ∀ i, TimeBand b l h (fun t => Cart.coord (f t) i) := by
  refine ⟨fun hf i => hf.linear ((LinearMap.proj i).comp Cart.coord.toLinearMap), fun hf => ?_⟩
  let := Fintype.ofFinite (Cart.Index A)
  rw [show f = _ from funext fun t => (Cart.sum_coord (f t)).symm]
  exact TimeBand.sum fun i _ => (hf i).linear (LinearMap.id.smulRight (Cart.unit i))

/-! ## Locality -/

private theorem abs_window {u : K} (hu : u ∈ (boxZ (-1) 1).set) : |u| ≤ 1 := by
  rw [boxZ_set_k, Set.uIcc_of_le (by norm_num : (-1:K) ≤ 1)] at hu
  exact abs_le.mpr hu

private theorem window (q : ℝ) (t : K) {u}
    (hu : u ∈ (boxZ (-1) 1).set) : |t - mon q * u - t| ≤ mon q := by
  rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (mon_pos _)]
  exact mul_le_of_le_one_right (mon_pos _).le (abs_window hu)

private theorem window2 (q : ℝ) (t : K) {u v}
    (hu : u ∈ (boxZ (-1) 1).set) (hv : v ∈ (boxZ 0 1).set) :
    |t - mon q * u * v - t| ≤ mon q := by
  rw [boxZ_set_k, Set.uIcc_of_le zero_le_one] at hv
  rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg hv.1]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) hv.2)
  simpa using window q 0 hu

variable {t : K}

theorem LP_congr (e : ∀ u, |u - t| ≤ mon q → f u = g u) :
    LP q f t = LP q g t := by
  apply integralZ_congr'
  intro u hu
  rw [e _ (window q t hu)]

theorem lop_congr (e : ∀ u, |u - t| ≤ mon q → f u = g u) :
    lop q f t = lop q g t := by
  apply integralZ_congr'
  intro u hu
  congr 1
  exact integralZ_congr' fun _ hv => e _ (window2 q t hu hv)

theorem LP_eq_zero (h : ∀ u, |u - t| ≤ mon q → f u = 0) : LP q f t = 0 :=
  (LP_congr (g := fun _ => 0) h).trans (congrFun (LP_zero q) t)

theorem lop_eq_zero (h : ∀ u, |u - t| ≤ mon q → f u = 0) : lop q f t = 0 :=
  (lop_congr (g := fun _ => 0) h).trans (congrFun (lop_zero q) t)

/-! ## Common convolution operations

For proofs about both LP and lop. A rectangle of shifts with weights;
two parameters suffice. The action is written as an iterated integral
to give exact identification (even without liftability).
-/

structure Spool where
  step : K × K → K
  amp : K × K → K

@[expose] def Spool.act (s : Spool) (f : K → A) (t : K) : A :=
  ∫ᶻ u in -1..1, ∫ᶻ v in 0..1, s.amp (u,v) • f (t - s.step (u,v))

@[expose] def LPSpool (q : ℝ) : Spool :=
  ⟨fun x => mon q * x.1, fun x => gasket x.1⟩

@[expose] def lopSpool (q : ℝ) : Spool :=
  ⟨fun x => mon q * x.1 * x.2, fun x => gasket x.1 * (mon q * x.1)⟩

@[simp] theorem LPSpool_act (q) :
    (LPSpool q).act = LP (A:=A) q := by
  funext f t
  simp [Spool.act, LPSpool, LP, integralZ_const_boxZ]

@[simp] theorem lopSpool_act (q) :
    (lopSpool q).act = lop (A:=A) q := by
  funext f t
  simp only [Spool.act, lopSpool, lop, integralZ_smul]

namespace Spool

@[expose] def sheet : MeasureZ (K × K) := boxZ (-1,0) (1,1)

structure OK (s : Spool) : Prop where
  step : LiftsOn s.step sheet.set
  amp : LiftsOn s.amp sheet.set

instance [IntegrationTheory] : sheet.Finite := by unfold sheet; infer_instance

lemma mem_sheet {x : K × K} : x ∈ sheet.set ↔
    x.1 ∈ (boxZ (-1) 1).set ∧ x.2 ∈ (boxZ 0 1).set := by
  rw [sheet, boxZ_set_prod]
  rfl

theorem act_add (s : Spool) (f g : K → A) : s.act (fun t => f t + g t) = s.act f + s.act g := by
  funext t
  simp only [Pi.add_apply, act, smul_add, integralZ_add]

theorem act_smul (s : Spool) (c : K) (f : K → A) :
    s.act (fun t => c • f t) = c • s.act f := by
  funext t
  simp only [Pi.smul_apply, act, smul_comm _ c, integralZ_smul]

@[expose] def actLinear (s : Spool) : (K → A) →ₗ[K] K → A where
  toFun := s.act
  map_add' := act_add s
  map_smul' := act_smul s

@[simp] theorem act_zero (s : Spool) : s.act (fun _ => (0:A)) = 0 :=
  (actLinear s (A:=A)).map_zero

theorem act_neg (s : Spool) (f : K → A) : s.act (fun t => -f t) = -s.act f :=
  (actLinear s).map_neg f

theorem act_sub (s : Spool) (f g : K → A) : s.act (fun t => f t - g t) = s.act f - s.act g :=
  (actLinear s).map_sub f g

theorem act_sum (s : Spool) {ι : Type*} (I : Finset ι) (f : ι → K → A) :
    s.act (fun t => ∑ i ∈ I, f i t) = ∑ i ∈ I, s.act (f i) := by
  simp only [← Finset.sum_apply]
  exact map_sum (actLinear s) f I

theorem act_map (s : Spool) (e : A →ₗ[K] B) (f : K → A) :
    s.act (fun t => e (f t)) = fun t => e (s.act f t) := by
  funext t
  simp only [act, map_integralZ, map_smul]

theorem act_shift (s : Spool) (f : K → A) (x) :
    s.act (fun t => f (t + x)) = fun t => s.act f (t + x) := by
  funext t
  simp only [act, add_sub_right_comm _ x]

variable {s : Spool}

theorem act_congr (e : ∀ x ∈ sheet.set, f (t - s.step x) = g (t - s.step x)) :
    s.act f t = s.act g t :=
  integralZ_congr' fun u hu => integralZ_congr' fun v hv => by
    rw [e (u,v) (mem_sheet.mpr ⟨hu,hv⟩)]

lemma mass_sheet [IntegrationTheory] : sheet.mass = 2 := by
  change (∫ᶻ _ : K × K, (1:K) ∂sheet) = 2
  rw [sheet, boxZ_prod (LiftsOn.const _)]
  norm_num [integralZ_const_boxZ]

end Spool

open Spool

lemma LPSpool_ok [TimeTheory] (q) : (LPSpool q).OK :=
  ⟨.mul (.const _) (.fst .id), (.post (p := gasket) (.fst .id) isGasket.lifts)⟩

lemma lopSpool_ok [TimeTheory] (q) : (lopSpool q).OK :=
  ⟨.mul (.mul (.const _) (.fst .id)) (.snd .id),
    .mul (.post (.fst .id) isGasket.lifts) (.mul (.const _) (.fst .id))⟩

lemma LPSpool_amp [TimeTheory] (q) (x) :
    Price 0 ((LPSpool q).amp x) := isGasket.price x.1

lemma LPSpool_step (q) {x} (hx : x ∈ sheet.set) :
    |(LPSpool q).step x| ≤ mon q := by
  simpa [LPSpool] using window q 0 (mem_sheet.mp hx).1

lemma lopSpool_step (q) {x} (hx : x ∈ sheet.set) :
    |(lopSpool q).step x| ≤ mon q := by
  simpa [lopSpool] using window2 q 0 (mem_sheet.mp hx).1 (mem_sheet.mp hx).2

lemma lopSpool_amp [TimeTheory] (q) {x} (hx : x ∈ sheet.set) :
    Price q ((lopSpool q).amp x) := by
  have hs := (Price.mon q).of_abs_le ((LPSpool_step q hx).trans (le_abs_self _))
  simpa [lopSpool, LPSpool] using (isGasket.price x.1).mul hs

variable {X Y : Type} [Reps X Y] {U : Set X} {F : X → K → A}
  {s : Spool}
  {R S T : Type}
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]

namespace Spool.OK

lemma lifts_sheet (hs : s.OK) (lf : Lifts f) (t) :
    LiftsOn (fun x => s.amp x • f (t - s.step x)) sheet.set :=
  hs.amp.smul (.post (.sub (.const _) hs.step) lf)

lemma lifts_density (hs : s.OK) {u : X → K}
    (lf : LiftsOn (Function.uncurry F) (U ×ˢ Set.univ)) (lu : LiftsOn u U) :
    LiftsOn (fun p => s.amp p.2 • F p.1 (u p.1 - s.step p.2)) (U ×ˢ sheet.set) :=
  (hs.amp.comp (.snd .id) (fun _ h => h.2)).smul
    (lf.comp (U := U ×ˢ sheet.set) (f := fun p => (p.1, u p.1 - s.step p.2)) (.pair (.fst .id)
      ((lu.comp (.fst .id) (fun _ h => h.1)).sub
       (hs.step.comp (.snd .id) (fun _ h => h.2)))) (fun _ h => ⟨h.1, trivial⟩))

end Spool.OK

omit [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
private lemma slice (lf : LiftsOn (Function.uncurry F) (U ×ˢ Set.univ))
    {x} (hx : x ∈ U) : Lifts (F x) :=
  lf.comp (f := fun t => (x,t)) (.pair (.const _) .id) (fun _ _ => ⟨hx,trivial⟩)

variable [IntegrationTheory]

namespace Spool.OK

lemma integral (hs : s.OK) (lf : Lifts f) (t) :
    s.act f t = ∫ᶻ x, s.amp x • f (t - s.step x) ∂sheet :=
  (boxZ_prod (hs.lifts_sheet lf t)).symm

variable [GenericTheory]

lemma liftsOn (hs : s.OK) {u : X → K}
    (lf : LiftsOn (Function.uncurry F) (U ×ˢ Set.univ)) (lu : LiftsOn u U) :
    LiftsOn (fun x => s.act (F x) (u x)) U := by
  refine (LiftsOn.integralZ_finite
    (f := fun x y => s.amp y • F x (u x - s.step y)) (hs.lifts_density lf lu)).congr ?_
  exact fun _ hx => (hs.integral (slice lf hx) _).symm

lemma lifts (hs : s.OK) (lf : Lifts f) : Lifts (s.act f) :=
  hs.liftsOn (F := fun _ => f) (.post (p := f) (f := Prod.snd) (.snd .id) lf) .id

lemma price (hs : s.OK) (lf : Lifts f)
    (ha : ∀ x ∈ sheet.set, Price p (s.amp x))
    (hf : ∀ x ∈ sheet.set, Price q (f (t - s.step x))) :
    Price (p + q) (s.act f t) := by
  rw [hs.integral lf, ← zero_add (p + q)]
  exact price_integralZ_finite (by rw [mass_sheet]; exact .ofNat _) (hs.lifts_sheet lf t)
    fun x hx => (ha x hx).smul (hf x hx)

lemma through (hs : s.OK) {μ : MeasureZ X} [μ.Finite]
    (lf : LiftsOn (Function.uncurry F) (μ.set ×ˢ Set.univ)) :
    s.act (fun t => ∫ᶻ x, F x t ∂μ) = fun t => ∫ᶻ x, s.act (F x) t ∂μ := by
  have li : Lifts (fun t => ∫ᶻ x, F x t ∂μ) :=
    LiftsOn.integralZ_finite (lf.comp (f := Prod.swap) (.pair (.snd .id) (.fst .id))
      (fun _ h => ⟨h.2,h.1⟩))
  funext t
  rw [hs.integral li]
  simp only [← integralZ_smul]
  symm
  apply Eq.trans _ (integralZ_swap_finite (f := fun x y => s.amp y • F x (t - s.step y))
    (hs.lifts_density lf (.const t)))
  exact integralZ_congr' fun _ hx => hs.integral (slice lf hx) _

lemma comm (hs : s.OK) {r : Spool} (hr : r.OK) (lf : Lifts f) :
    s.act (r.act f) = r.act (s.act f) := by
  let F (x : K × K) (t : K) := r.amp x • f (t - r.step x)
  have lF : LiftsOn (Function.uncurry F) (sheet.set ×ˢ Set.univ) :=
    (hr.amp.comp (.fst .id) (fun _ h => h.1)).smul (.post
      (.sub (.snd .id) (hr.step.comp (.fst .id) fun _ h => h.1)) lf)
  rw [show r.act f = _ from funext (hr.integral lf), hs.through lF]
  funext t
  rw [hr.integral (hs.lifts lf)]
  simp only [F, sub_eq_add_neg, act_smul, act_shift, Pi.smul_apply]

end Spool.OK

/-! ## Differentiation

Through a compact shift kernel. For additional parameters, one can
commute the directional derivative through with joint liftability
hypotheses, or if the parameter follows an arc, with liftability for
each parameter. The latter uses the stronger arc-integral theorems.
-/

variable {D D' : K → K → A} {V : Set K} {z : K}

namespace Spool.OK

lemma arc (hs : s.OK) (lf : ∀ x ∈ delta, Lifts (D x))
    (ha : ∀ t, Arc (fun x => D x t)) (t) :
    Arc (fun x => s.act (D x) t) :=
  (arc_integralZ_finite (f := fun x y => s.amp y • D x (t - s.step y))
    (fun _ _ => Arc.smul (.const _) (ha _)) (fun _ hx => hs.lifts_sheet (lf _ hx) t)).congr
      (fun _ hx => (hs.integral (lf _ hx) t).symm)

lemma param (hs : s.OK) (hn : NearZ z V)
    (lf : LiftsOn (Function.uncurry D) (V ×ˢ Set.univ))
    (ld : LiftsOn (Function.uncurry D') (V ×ˢ Set.univ))
    (hd : ∀ x ∈ V, ∀ t, HasDifZ (fun y => D y t) x 1 (D' x t))
    (t) : HasDifZ (fun x => s.act (D x) t) z 1 (s.act (D' z) t) := by
  rw [hs.integral (slice ld hn.mem)]
  apply (hasDifZ_integralZ (f := fun x y => s.amp y • D x (t - s.step y))
    (g := fun x y => s.amp y • D' x (t - s.step y)) hn (hs.lifts_density lf (.const _))
    (hs.lifts_density ld (.const _)) (fun _ hx _ _ => (hd _ hx _).const_smul _)).congr
  exact Filter.mem_of_superset hn (fun _ hx => (hs.integral (slice lf hx) _).symm)

omit [IntegrationTheory] in
private lemma delta_mem (hz : z ∈ delta) : delta ∈ nhdsZ z :=
  Filter.mem_of_superset (show disc 0 z ∈ nhdsZ z from NearZ.disc _ _)
    fun x hx => (sub_add_cancel x z) ▸ High.add hx hz

lemma param_arc [ArcTheory] (hs : s.OK) (lf : ∀ x ∈ delta, Lifts (D x))
    (ha : ∀ t, Arc (fun x => D x t)) (hz : z ∈ delta) (v t : K) :
    HasDifZ (fun x => s.act (D x) t) z v
      (s.act (fun u => difZ (fun x => D x u) z v) t) := by
  let G (x : K) (y : K × K) := s.amp y • D x (t - s.step y)
  have ga : ∀ y ∈ sheet.set, Arc (fun x => G x y) :=
    fun _ _ => Arc.smul (.const _) (ha _)
  have gi : ∀ x ∈ delta, IntegrableZ (G x) sheet :=
    fun _ hx => (hs.lifts_sheet (lf _ hx) t).integrableZ
  have hd := hasDifZ_integralZ_arc v ga gi hz
  rw [sheet, boxZ_prod (integrableZ_difZ_arc v ga gi hz).lifts] at hd
  simp only [show ∀ y, difZ (fun x => G x y) z v = _ from fun y =>
    (((ha (t - s.step y)).hasDifZ hz v).const_smul (s.amp y)).difZ] at hd
  exact hd.congr (Filter.mem_of_superset (delta_mem hz)
    (fun _ hx => (hs.integral (lf _ hx) _).symm))

lemma dif (hs : s.OK) (lf : Lifts f) (lg : Lifts g)
    (hd : ∀ t, HasDifZ f t 1 (g t)) (t) :
    HasDifZ (s.act f) t 1 (s.act g t) := by
  have h (x u) : HasDifZ (fun y => f (u + y)) x 1 (g (u + x)) := by
    simpa only [HasDifZ, add_assoc] using hd (u + x)
  simpa only [act_shift, zero_add] using
    hs.param (D := fun x u => f (u + x)) (D' := fun x u => g (u + x))
      (show NearZ t Set.univ from (Filter.univ_mem (f := nhdsZ t)))
      (.post (f := fun p : K × K => p.2 + p.1) (.add (.snd .id) (.fst .id)) lf)
      (.post (f := fun p : K × K => p.2 + p.1) (.add (.snd .id) (.fst .id)) lg)
      (fun x _ => h x) 0

end Spool.OK

theorem Spool.OK.param_hol [ArcTheory] (hs : s.OK)
    (lf : ∀ x ∈ kBall p z, Lifts (D x))
    (ha : ∀ t, Hol (fun x => D x t) (kBall p z)) (v t) :
    HasDifZ (fun x => s.act (D x) t) z v
      (s.act (fun u => difZ (fun x => D x u) z v) t) := by
  have h : HolAt (fun x => s.act (D x) t) z :=
    ⟨p, fun _ a m => hs.arc (fun _ hx => lf _ (m hx)) (fun u => ha u a m) t⟩
  let φ x := z + mon p * x
  have e : φ 0 = z := by simp [φ]
  have a : Arc φ := (.add (.const _) (.mul (.const _) .id))
  have m : Set.MapsTo φ delta (kBall p z) := by
    intro x hx
    change High p (z + mon p * x - z)
    simpa using (Price.mon p).mul_high (q := 0) hx
  have dφ : HasDifZ φ 0 (v / mon p) v := by
    simpa [smul_eq_mul, mul_div_cancel₀ _ (mon_pos p).ne'] using
      (HasDifZ.const z).add ((HasDifZ.id (x:=0) (v:=v/mon p)).const_smul (mon p))
  have e' (g : K → A) (hg : HolAt g z) :
      difZ (fun x => g (φ x)) 0 (v / mon p) = difZ g z v := by
    simpa only [e] using (dφ.comp (g := g) (by rw [e]; exact hg)).difZ
  have ch := (hs.param_arc (D := fun x => D (φ x))
    (fun _ hx => lf _ (m hx)) (fun u => ha u a m) zero_mem_delta (v / mon p) t).difZ
  rw [e' _ h] at ch
  simp_rw [show ∀ u, difZ (fun x => D (φ x) u) 0 (v / mon p) = _
    from fun u => e' (fun x => D x u) ⟨p,ha u⟩] at ch
  rw [← ch]
  exact h.hasDifZ v

theorem Spool.OK.derivative [ArcTheory] (hs : s.OK)
    (hf : TimeHol h f) (lf : Lifts f) (t v) :
    difZ (s.act f) t v = s.act (fun u => difZ f u v) t := by
  have e (g : K → A) (u) : difZ (fun x => g (u + x)) t v = difZ g (u+t) v := by
    rw [← difZ_line, ← difZ_line (x := u+t)]
    simp only [add_assoc]
  have ha (u) : Hol (fun x => f (u + x)) (kBall h t) := by
    simp_rw [add_comm u]
    exact hf.shift u t
  have eq := (hs.param_hol (D := fun x u => f (u + x))
    (fun x _ => .post (.add .id (.const x)) lf) ha v 0).difZ
  simpa only [act_shift, e, s.act_shift (fun u => difZ f u v), zero_add] using eq

/-! ## LP and lop, as spool operations -/

section
variable [TimeTheory]

theorem LP_lifts [GenericTheory] (q) (lf : Lifts f) : Lifts (LP q f) := by
  rw [← LPSpool_act]
  exact (LPSpool_ok q).lifts lf

theorem LP_liftsOn [GenericTheory] (q) {u : X → K}
    (lf : LiftsOn (Function.uncurry F) (U ×ˢ Set.univ)) (lu : LiftsOn u U) :
    LiftsOn (fun x => LP q (F x) (u x)) U := by
  rw [← LPSpool_act]
  exact (LPSpool_ok q).liftsOn lf lu

theorem LP_through [GenericTheory] (q) {μ : MeasureZ X} [μ.Finite]
    (lf : LiftsOn (Function.uncurry F) (μ.set ×ˢ Set.univ)) :
    LP q (fun t => ∫ᶻ x, F x t ∂μ) = fun t => ∫ᶻ x, LP q (F x) t ∂μ := by
  rw [← LPSpool_act]
  exact (LPSpool_ok q).through lf

theorem LP_arc (q) (lf : ∀ x ∈ delta, Lifts (D x))
    (ha : ∀ t, Arc (fun x => D x t)) (t) :
    Arc (fun x => LP q (D x) t) := by
  rw [← LPSpool_act]
  exact (LPSpool_ok q).arc lf ha t

theorem LP_param (q) (hn : NearZ z V)
    (lf : LiftsOn (Function.uncurry D) (V ×ˢ Set.univ))
    (ld : LiftsOn (Function.uncurry D') (V ×ˢ Set.univ))
    (hd : ∀ x ∈ V, ∀ t, HasDifZ (fun y => D y t) x 1 (D' x t))
    (t) : HasDifZ (fun x => LP q (D x) t) z 1 (LP q (D' z) t) := by
  rw [← LPSpool_act]
  exact (LPSpool_ok q).param hn lf ld hd t

theorem LP_param_arc [ArcTheory] (q) (lf : ∀ x ∈ delta, Lifts (D x))
    (ha : ∀ t, Arc (fun x => D x t)) (hz : z ∈ delta) (v t : K) :
    HasDifZ (fun x => LP q (D x) t) z v
      (LP q (fun u => difZ (fun x => D x u) z v) t) := by
  rw [← LPSpool_act]
  exact (LPSpool_ok q).param_arc lf ha hz v t

theorem LP_dif (q) (lf : Lifts f) (lg : Lifts g)
    (hd : ∀ t, HasDifZ f t 1 (g t)) (t) :
    HasDifZ (LP q f) t 1 (LP q g t) := by
  rw [← LPSpool_act]
  exact (LPSpool_ok q).dif lf lg hd t

theorem LP_price [GenericTheory] (lf : Lifts f)
    (hf : ∀ u, |u - t| ≤ mon q → Price p (f u)) :
    Price p (LP q f t) := by
  rw [← LPSpool_act, ← zero_add p]
  apply (LPSpool_ok q).price lf (fun x _ => LPSpool_amp q x)
  intro x hx
  apply hf
  rw [sub_sub_cancel_left, abs_neg]
  exact LPSpool_step q hx

theorem LP_param_hol [ArcTheory] (q)
    (lf : ∀ x ∈ kBall p z, Lifts (D x))
    (ha : ∀ t, Hol (fun x => D x t) (kBall p z)) (v t) :
    HasDifZ (fun x => LP q (D x) t) z v
      (LP q (fun u => difZ (fun x => D x u) z v) t) := by
  rw [← LPSpool_act]
  exact (LPSpool_ok q).param_hol lf ha v t

theorem difZ_LP [ArcTheory] (q) (hf : TimeHol h f) (lf : Lifts f) (t v) :
    difZ (LP q f) t v = LP q (fun u => difZ f u v) t := by
  rw [← LPSpool_act]
  exact (LPSpool_ok q).derivative hf lf t v

theorem lop_lifts [GenericTheory] (q) (lf : Lifts f) : Lifts (lop q f) := by
  rw [← lopSpool_act]
  exact (lopSpool_ok q).lifts lf

theorem lop_liftsOn [GenericTheory] (q) {u : X → K}
    (lf : LiftsOn (Function.uncurry F) (U ×ˢ Set.univ)) (lu : LiftsOn u U) :
    LiftsOn (fun x => lop q (F x) (u x)) U := by
  rw [← lopSpool_act]
  exact (lopSpool_ok q).liftsOn lf lu

theorem lop_through [GenericTheory] (q) {μ : MeasureZ X} [μ.Finite]
    (lf : LiftsOn (Function.uncurry F) (μ.set ×ˢ Set.univ)) :
    lop q (fun t => ∫ᶻ x, F x t ∂μ) = fun t => ∫ᶻ x, lop q (F x) t ∂μ := by
  rw [← lopSpool_act]
  exact (lopSpool_ok q).through lf

theorem lop_arc (q) (lf : ∀ x ∈ delta, Lifts (D x))
    (ha : ∀ t, Arc (fun x => D x t)) (t) :
    Arc (fun x => lop q (D x) t) := by
  rw [← lopSpool_act]
  exact (lopSpool_ok q).arc lf ha t

theorem lop_param (q) (hn : NearZ z V)
    (lf : LiftsOn (Function.uncurry D) (V ×ˢ Set.univ))
    (ld : LiftsOn (Function.uncurry D') (V ×ˢ Set.univ))
    (hd : ∀ x ∈ V, ∀ t, HasDifZ (fun y => D y t) x 1 (D' x t))
    (t) : HasDifZ (fun x => lop q (D x) t) z 1 (lop q (D' z) t) := by
  rw [← lopSpool_act]
  exact (lopSpool_ok q).param hn lf ld hd t

theorem lop_param_arc [ArcTheory] (q) (lf : ∀ x ∈ delta, Lifts (D x))
    (ha : ∀ t, Arc (fun x => D x t)) (hz : z ∈ delta) (v t : K) :
    HasDifZ (fun x => lop q (D x) t) z v
      (lop q (fun u => difZ (fun x => D x u) z v) t) := by
  rw [← lopSpool_act]
  exact (lopSpool_ok q).param_arc lf ha hz v t

theorem lop_dif (q) (lf : Lifts f) (lg : Lifts g)
    (hd : ∀ t, HasDifZ f t 1 (g t)) (t) :
    HasDifZ (lop q f) t 1 (lop q g t) := by
  rw [← lopSpool_act]
  exact (lopSpool_ok q).dif lf lg hd t

theorem lop_price [GenericTheory] (lf : Lifts f)
    (hf : ∀ u, |u - t| ≤ mon q → Price p (f u)) :
    Price (q + p) (lop q f t) := by
  rw [← lopSpool_act]
  apply (lopSpool_ok q).price lf (fun _ hx => lopSpool_amp q hx)
  intro x hx
  apply hf
  rw [sub_sub_cancel_left, abs_neg]
  exact lopSpool_step q hx

theorem lop_param_hol [ArcTheory] (q)
    (lf : ∀ x ∈ kBall p z, Lifts (D x))
    (ha : ∀ t, Hol (fun x => D x t) (kBall p z)) (v t) :
    HasDifZ (fun x => lop q (D x) t) z v
      (lop q (fun u => difZ (fun x => D x u) z v) t) := by
  rw [← lopSpool_act]
  exact (lopSpool_ok q).param_hol lf ha v t

theorem difZ_lop [ArcTheory] (q) (hf : TimeHol h f) (lf : Lifts f) (t v) :
    difZ (lop q f) t v = lop q (fun u => difZ f u v) t := by
  rw [← lopSpool_act]
  exact (lopSpool_ok q).derivative hf lf t v

variable [GenericTheory]

theorem LP_comm (p q) (lf : Lifts f) : LP p (LP q f) = LP q (LP p f) := by
  rw [← LPSpool_act, ← LPSpool_act]
  exact (LPSpool_ok p).comm (LPSpool_ok q) lf

theorem lop_comm (p q) (lf : Lifts f) : lop p (lop q f) = lop q (lop p f) := by
  rw [← lopSpool_act, ← lopSpool_act]
  exact (lopSpool_ok p).comm (lopSpool_ok q) lf

theorem LP_lop_comm (p q) (lf : Lifts f) : LP p (lop q f) = lop q (LP p f) := by
  rw [← LPSpool_act, ← lopSpool_act]
  exact (LPSpool_ok p).comm (lopSpool_ok q) lf

end

/-! ## Band operations -/

namespace TimeHol
omit [IntegrationTheory] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

omit [AddCommGroup A] [Module K A] [Prices A] [Cart A] in
theorem holAt (hf : TimeHol h f) (t) : HolAt f t := ⟨h,hf t⟩

variable [ArcTheory]

theorem hasDifZ (hf : TimeHol h f) (t v) :
    HasDifZ f t v (difZ f t v) := (hf.holAt t).hasDifZ v

theorem derivative (hf : TimeHol h f) (v : K) :
    TimeHol h (fun t => difZ f t v) :=
  fun t => (hf t).hol_difZ_const (WideZ.disc h t) v

theorem limit {ι : Type} {r : Filter ι} [r.NeBot] [r.IsCountablyGenerated]
    {f : ι → K → A} (hf : ∀ᶠ i in r, TimeHol h (f i))
    (he : ∀ t, LimZ r (fun i => f i t) (g t)) :
    TimeHol h g :=
  fun t φ ha hm => arc_of_limZ (g := fun i u => f i (φ u))
    (hf.mono fun _ hi => hi t ha hm) (fun _ _ => he _)

theorem param {v} (hn : NearZ z V)
    (hf : ∀ x ∈ V, TimeHol h (D x))
    (hd : ∀ t, HasDifZ (fun y => D y t) z v (g t)) :
    TimeHol h g := by
  refine limit (r := puncturedZ (0 : K))
    (f := fun x t => x⁻¹ • (D (z + x • v) t - D z t)) ?_ (fun t => (hd t).limZ)
  have hm : LimZ (puncturedZ (0 : K)) (fun x => z + x • v) z := by
    simpa using (LimZ.const z).add ((LimZ.punctured (x := (0 : K))).smul (.const v))
  exact Filter.mem_of_superset (hm.tendsto hn) fun _ hx =>
    ((hf _ hx).sub (hf _ hn.mem)).const_smul _

end TimeHol

theorem TimeHol.integral {μ : MeasureZ X} [μ.Finite] {G : K → X → A}
    (lf : ∀ t, LiftsOn (G t) μ.set)
    (hf : ∀ x ∈ μ.set, TimeHol h (fun t => G t x)) :
    TimeHol h (fun t => ∫ᶻ x, G t x ∂μ) :=
  fun t φ ha hm => arc_integralZ_finite (f := fun x => G (φ x))
    (fun x hx => hf x hx t ha hm) (fun _ _ => lf _)

theorem TimeHol.act (hf : TimeHol h f) (lf : Lifts f) (hs : s.OK) :
    TimeHol h (s.act f) := by
  rw [funext (hs.integral lf)]
  apply TimeHol.integral (hs.lifts_sheet lf)
  intro x _
  simpa only [sub_eq_add_neg] using (hf.shift (-s.step x)).const_smul (s.amp x)

variable [TimeTheory]

omit [IntegrationTheory] in
theorem TimeHol.LP_id (hf : TimeHol h f) (lf : Lifts f) (e : h < q) :
    LP q f = f :=
  funext fun t => LP_of_hol lf (hf t) e

omit [IntegrationTheory] in
theorem Gap.zero_of_hol (hf : Gap l f) (hh : TimeHol h f) (lf : Lifts f) (e : h < l) :
    f = 0 := by
  obtain ⟨r,ha,hb⟩ := exists_between e
  exact (hh.LP_id lf ha).symm.trans (hf r hb)

/-! ### Differentiation on a band -/

theorem Gap.dif (hf : Gap l f) (lf : Lifts f) (lg : Lifts g)
    (hd : ∀ t, HasDifZ f t 1 (g t)) :
    Gap l g := by
  intro p hp
  funext t
  have hh := LP_dif p lf lg hd t
  rw [hf p hp] at hh
  exact hh.difZ.symm.trans (difZ_const ..)

theorem Gap.param (hn : NearZ z V)
    (hf : ∀ x ∈ V, Gap l (D x))
    (lf : LiftsOn (Function.uncurry D) (V ×ˢ Set.univ))
    (ld : LiftsOn (Function.uncurry D') (V ×ˢ Set.univ))
    (hd : ∀ x ∈ V, ∀ t, HasDifZ (fun y => D y t) x 1 (D' x t)) :
    Gap l (D' z) := by
  intro p hp
  funext t
  have hh := (LP_param p hn lf ld hd t).congr (g := fun _ => 0)
    (Filter.mem_of_superset hn fun _ hx => congrFun (hf _ hx p hp) t)
  exact hh.difZ.symm.trans (difZ_const ..)

theorem Gap.param_arc [ArcTheory]
    (hf : ∀ x ∈ delta, Gap l (D x))
    (lf : ∀ x ∈ delta, Lifts (D x))
    (ha : ∀ t, Arc (fun x => D x t)) (hz : z ∈ delta) (v) :
    Gap l (fun t => difZ (fun x => D x t) z v) := by
  intro p hp
  funext t
  have hh := (LP_param_arc p lf ha hz v t).congr (g := fun _ => 0)
    (Filter.mem_of_superset (Spool.OK.delta_mem hz) fun _ hx => congrFun (hf _ hx p hp) t)
  exact hh.difZ.symm.trans (difZ_const ..)

theorem Gap.param_hol [ArcTheory]
    (hf : ∀ x ∈ kBall p z, Gap l (D x))
    (lf : ∀ x ∈ kBall p z, Lifts (D x))
    (ha : ∀ t, Hol (fun x => D x t) (kBall p z)) (v) :
    Gap l (fun t => difZ (fun x => D x t) z v) := by
  intro q hq
  funext t
  have hh := (LP_param_hol q lf ha v t).congr (g := fun _ => 0)
    (Filter.mem_of_superset (show disc p z ∈ nhdsZ z from NearZ.disc _ _)
      fun _ hx => congrFun (hf _ hx q hq) t)
  exact hh.difZ.symm.trans (difZ_const ..)

theorem Gap.derivative [ArcTheory]
    (hf : Gap l f) (ha : TimeHol h f) (lf : Lifts f) (v) :
    Gap l (fun t => difZ f t v) := by
  intro q hq
  funext t
  rw [← difZ_LP q ha lf, hf q hq]
  exact difZ_const ..

namespace TimeBand
variable [ArcTheory]

theorem derivative (hf : TimeBand b l h f) (lf : Lifts f) (v) :
    TimeBand b l h (fun t => difZ f t v) :=
  ⟨fun hb => (hf.gap hb).derivative hf.hol lf v, hf.hol.derivative v⟩

theorem param (hn : NearZ z V)
    (hf : ∀ x ∈ V, TimeBand b l h (D x))
    (lf : LiftsOn (Function.uncurry D) (V ×ˢ Set.univ))
    (ld : LiftsOn (Function.uncurry D') (V ×ˢ Set.univ))
    (hd : ∀ x ∈ V, ∀ t, HasDifZ (fun y => D y t) x 1 (D' x t)) :
    TimeBand b l h (D' z) :=
  ⟨fun hb => Gap.param hn (fun x hx => (hf x hx).gap hb) lf ld hd,
    TimeHol.param hn (fun x hx => (hf x hx).hol) (hd z hn.mem)⟩

theorem param_arc
    (hf : ∀ x ∈ delta, TimeBand b l h (D x))
    (lf : ∀ x ∈ delta, Lifts (D x))
    (ha : ∀ t, Arc (fun x => D x t)) (hz : z ∈ delta) (v) :
    TimeBand b l h (fun t => difZ (fun x => D x t) z v) :=
  ⟨fun hb => Gap.param_arc (fun x hx => (hf x hx).gap hb) lf ha hz v,
    TimeHol.param (Spool.OK.delta_mem hz) (fun x hx => (hf x hx).hol)
      (fun t => (ha t).hasDifZ hz v)⟩

theorem param_hol
    (hf : ∀ x ∈ kBall p z, TimeBand b l h (D x))
    (lf : ∀ x ∈ kBall p z, Lifts (D x))
    (ha : ∀ t, Hol (fun x => D x t) (kBall p z)) (v) :
    TimeBand b l h (fun t => difZ (fun x => D x t) z v) :=
  ⟨fun hb => Gap.param_hol (fun x hx => (hf x hx).gap hb) lf ha v,
    TimeHol.param (NearZ.disc p z) (fun x hx => (hf x hx).hol)
      (fun t => HolAt.hasDifZ ⟨p,ha t⟩ v)⟩

end TimeBand

/-! ### Reflection -/

omit [TimeTheory] in
private lemma kernel_reflect (lf : Lifts f) :
    (∫ᶻ u in -1..1, f (-u)) = ∫ᶻ u in -1..1, f u := by
  have card : Nat.card (Cart.Index K) = 1 := show Nat.card Unit = 1 by simp
  have h := boxZ_scale (c := -1) (a := -1) (b := 1) (lf.restrict _)
  simp [card] at h
  rw [boxZ_symm_k (lf.restrict _)] at h
  exact neg_inj.mp h

theorem LP_reflect (q) (lf : Lifts f) :
    LP q (fun t => f (-t)) = fun t => LP q f (-t) := by
  funext t
  have hh : Lifts (fun u => gasket u • f (-t - mon q * u)) :=
    isGasket.lifts.smul (.post (.sub (.const _) (.mul (.const _) .id)) lf)
  apply Eq.trans _ (kernel_reflect hh)
  simp only [LP, isGasket.even, mul_neg, sub_neg_eq_add, neg_sub']

theorem Gap.reflect (hf : Gap l f) (lf : Lifts f) : Gap l (fun t => f (-t)) :=
  fun q hq => by rw [LP_reflect q lf, hf q hq]; rfl

theorem TimeBand.reflect (hf : TimeBand b l h f) (lf : Lifts f) :
    TimeBand b l h (fun t => f (-t)) :=
  ⟨fun hb => (hf.gap hb).reflect lf, hf.hol.reflect⟩

variable [GenericTheory]

theorem lop_reflect (q) (lf : Lifts f) :
    lop q (fun t => f (-t)) = fun t => -lop q f (-t) := by
  funext t
  have hh : Lifts (fun u => (gasket u * (mon q * u)) •
      (∫ᶻ v in 0..1, f (-t - mon q * u * v))) :=
    (isGasket.lifts.mul (.mul (.const _) .id)).smul
      (LiftsOn.integralZ_finite (.post (f := fun p : K × K => -t - mon q * p.1 * p.2)
        (.sub (.const _) (.mul (.mul (.const _) (.fst .id)) (.snd .id))) lf))
  apply Eq.trans _ (congrArg Neg.neg (kernel_reflect hh))
  simp only [lop, isGasket.even, mul_neg, neg_mul, sub_neg_eq_add, neg_sub',
    neg_smul, integralZ_neg, neg_neg]

/-! ### Localization -/

theorem LP_absorb (e : p < q) (lf : Lifts f) :
    LP p (LP q f) = LP p f := by
  rw [LP_comm p q lf]
  exact (timeHol_LP lf).LP_id (LP_lifts _ lf) e

theorem gap_sub_LP (q) (lf : Lifts f) :
    Gap q (fun t => f t - LP q f t) :=
  fun _ e => by rw [LP_sub, LP_absorb e lf, sub_self]

theorem gap_of_cofinal (lf : Lifts f)
    (he : ∀ p < l, ∃ q, p < q ∧ LP q f = 0) :
    Gap l f := by
  intro p hp
  obtain ⟨q, hq, eq⟩ := he p hp
  rw [← LP_absorb hq lf, eq]; exact LP_zero _

theorem Gap.of_local (lf : Lifts f) (e : p < l)
    (he : ∀ t, ∃ g, Gap l g ∧ Set.EqOn f g (kBall p t)) :
    Gap l f := by
  apply gap_of_cofinal lf
  intro r hr
  obtain ⟨q, h, hq⟩ := exists_between (max_lt e hr)
  obtain ⟨hp, hr'⟩ := max_lt_iff.mp h
  refine ⟨q, hr', ?_⟩
  funext t
  obtain ⟨g, hg, eq⟩ := he t
  exact (LP_congr (fun _ hu => eq (((Price.mon _).of_abs_le
    (hu.trans (le_abs_self _))).high hp))).trans (congrFun (hg q hq) t)

theorem TimeBand.of_local (lf : Lifts f) (eh : p ≤ h) (el : b → p < l)
    (he : ∀ t, ∃ g, TimeBand b l h g ∧ Set.EqOn f g (kBall p t)) :
    TimeBand b l h f := by
  constructor
  · intro hb
    exact Gap.of_local lf (el hb) fun t =>
      let ⟨g,hg,eq⟩ := he t
      ⟨g,hg.gap hb,eq⟩
  · intro t
    obtain ⟨_,hg,eq⟩ := he t
    exact (hg.hol t).congr (eq.symm.mono (kBall_anti eh))

theorem Gap.act (hf : Gap l f) (lf : Lifts f) (hs : s.OK) :
    Gap l (s.act f) := by
  intro q hq
  rw [← LPSpool_act, (LPSpool_ok q).comm hs lf, LPSpool_act, hf q hq]
  exact s.act_zero

theorem TimeBand.act (hf : TimeBand b l h f) (lf : Lifts f) (hs : s.OK) :
    TimeBand b l h (s.act f) :=
  ⟨fun hb => (hf.gap hb).act lf hs, hf.hol.act lf hs⟩

omit [GenericTheory] in
theorem TimeHol.via_LP (hf : TimeHol h f) (lf : Lifts f) (q) :
    TimeHol h (LP q f) := by
  rw [← LPSpool_act]
  exact hf.act lf (LPSpool_ok q)

omit [GenericTheory] in
theorem TimeHol.via_lop (hf : TimeHol h f) (lf : Lifts f) (q) :
    TimeHol h (lop q f) := by
  rw [← lopSpool_act]
  exact hf.act lf (lopSpool_ok q)

theorem Gap.via_LP (hf : Gap l f) (lf : Lifts f) (q) :
    Gap l (LP q f) := by
  rw [← LPSpool_act]
  exact hf.act lf (LPSpool_ok q)

theorem Gap.via_lop (hf : Gap l f) (lf : Lifts f) (q) :
    Gap l (lop q f) := by
  rw [← lopSpool_act]
  exact hf.act lf (lopSpool_ok q)

theorem TimeBand.via_LP (hf : TimeBand b l h f) (lf : Lifts f) (q) :
    TimeBand b l h (LP q f) := by
  rw [← LPSpool_act]
  exact hf.act lf (LPSpool_ok q)

theorem TimeBand.via_lop (hf : TimeBand b l h f) (lf : Lifts f) (q) :
    TimeBand b l h (lop q f) := by
  rw [← lopSpool_act]
  exact hf.act lf (lopSpool_ok q)

theorem timeBand_LP_sub (e : p ≤ q) (lf : Lifts f) :
    TimeBand true p q (fun t => LP q f t - LP p f t) :=
  ⟨fun _ r hr => by rw [LP_sub, LP_absorb (hr.trans_le e) lf, LP_absorb hr lf, sub_self],
    (timeHol_LP lf).sub ((timeHol_LP lf).mono e)⟩

/-! ### Integrals and limits -/

theorem Gap.integral {μ : MeasureZ X} [μ.Finite]
    (lf : LiftsOn (Function.uncurry F) (μ.set ×ˢ Set.univ))
    (hf : ∀ x ∈ μ.set, Gap l (F x)) :
    Gap l (fun t => ∫ᶻ x, F x t ∂μ) := by
  intro q hq
  rw [LP_through q lf]
  funext t
  exact (integralZ_congr' (g := fun _ => 0)
    (fun x hx => congrFun (hf x hx q hq) t)).trans (integralZ_zero μ)

theorem TimeBand.integral {μ : MeasureZ X} [μ.Finite]
    (lf : LiftsOn (Function.uncurry F) (μ.set ×ˢ Set.univ))
    (hf : ∀ x ∈ μ.set, TimeBand b l h (F x)) :
    TimeBand b l h (fun t => ∫ᶻ x, F x t ∂μ) :=
  ⟨fun hb => Gap.integral lf (fun x hx => (hf x hx).gap hb),
    TimeHol.integral (fun t => lf.comp (f := fun x => (x,t))
      (.pair .id (.const t)) (fun _ hx => ⟨hx,trivial⟩)) (fun x hx => (hf x hx).hol)⟩

theorem Gap.limit {ι : Type} {r : Filter ι} [r.NeBot] {f : ι → K → A}
    (lg : Lifts g) (hf : ∀ᶠ i in r, Lifts (f i) ∧ Gap l (f i))
    (he : ∀ p, ∀ᶠ i in r, ∀ t, Price p (f i t - g t)) :
    Gap l g := by
  intro q hq
  funext t
  apply zero_of_price
  intro p
  obtain ⟨i,⟨li,hi⟩,e⟩ := (hf.and (he p)).exists
  have hp := (LP_price (q:=q) (t:=t) (li.sub lg) (fun u _ => e u)).neg
  simpa [LP_sub, hi q hq] using hp

theorem TimeBand.limit [ArcTheory]
    {ι : Type} {r : Filter ι} [r.NeBot] [r.IsCountablyGenerated] {f : ι → K → A}
    (lg : Lifts g) (hf : ∀ᶠ i in r, Lifts (f i) ∧ TimeBand b l h (f i))
    (he : ∀ p, ∀ᶠ i in r, ∀ t, Price p (f i t - g t)) :
    TimeBand b l h g :=
  ⟨fun hb => Gap.limit lg (hf.mono fun _ hi => ⟨hi.1,hi.2.gap hb⟩) he,
    TimeHol.limit (hf.mono fun _ hi => hi.2.hol) (fun t p => (he p).mono fun _ hi => hi t)⟩

/-! ## Primitive on a gap -/

omit [GenericTheory] in
theorem lop_dif_eq (q) (lf : Lifts f) (lg : Lifts g)
    (hd : ∀ t, HasDifZ f t 1 (g t)) :
    lop q g = f - LP q f :=
  funext fun t => (lop_dif q lf lg hd t).difZ.symm.trans (hasDifZ_lop q lf t).difZ

omit [IntegrationTheory] [GenericTheory] in
theorem Gap.primitive (hf : Gap l f) (lf : Lifts f) (e : q < l) (t) :
    HasDifZ (lop q f) t 1 (f t) := by
  simpa [hf q e] using hasDifZ_lop q lf t

omit [GenericTheory] in
theorem Gap.lop_dif (hf : Gap l f) (lf : Lifts f) (lg : Lifts g)
    (hd : ∀ t, HasDifZ f t 1 (g t)) (e : q < l) :
    lop q g = f := by rw [lop_dif_eq q lf lg hd, hf q e, sub_zero]

theorem Gap.lop_eq (hf : Gap l f) (lf : Lifts f) (e : p < l) (d : q < l) :
    lop p f = lop q f :=
  (hf.via_lop lf q).lop_dif (lop_lifts q lf) lf (hf.primitive lf d) e

theorem Gap.price_lop (hf : Gap l f) (lf : Lifts f) (e : q < l)
    (hp : ∀ u, |u - t| ≤ mon q → Price p (f u)) :
    Price (l + p) (lop q f t) := by
  apply Price.close
  intro r hr
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt e (show r - p < l by linarith))
  obtain ⟨hq, hr'⟩ := max_lt_iff.mp ha
  rw [hf.lop_eq lf e ha']
  exact (lop_price lf (fun u hu => hp u (hu.trans (mon_strictAnti hq).le))).mono (by linarith)

/-! ## Slow multiplication -/

omit [TimeTheory] [IntegrationTheory] [GenericTheory]
  [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]

variable [TimeTestTheory]

theorem Gap.slow_smul {φ : K → K} (hf : Gap l f) (lf : Lifts f)
    (hφ : TimeHol p φ) (lφ : Lifts φ) (e : p < l) :
    Gap l (fun t => φ t • f t) := by
  apply (test_iff (lφ.smul lf)).mpr
  intro q hq ψ iψ hψ
  simp_rw [smul_smul]
  exact (test_iff lf).mp hf (max p q) (max_lt e hq) _
    (iψ.mul_right (lφ.restrict _)) ((hψ.mono (le_max_right ..)).mul (hφ.mono (le_max_left ..)))

theorem Gap.slow {g : K → B} (hf : Gap l f) (lf : Lifts f)
    (hg : TimeHol p g) (lg : Lifts g) (e : p < l)
    (M : B →ₗ[K] A →ₗ[K] C) :
    Gap l (fun t => M (g t) (f t)) := by
  let := Fintype.ofFinite (Cart.Index B)
  have ee (t) : M (g t) (f t) = ∑ i, M (Cart.unit i) (Cart.coord (g t) i • f t) := by
    conv_lhs => rw [← Cart.sum_coord (g t)]
    simp [LinearMap.sum_apply]
  simp_rw [ee]
  exact Gap.sum fun i _ =>
    (hf.slow_smul lf (TimeHol.coord_iff.mp hg i) (lg.coord.apply i) e).linear _

theorem TimeBand.slow_smul {φ : K → K} (hf : TimeBand b l h f) (lf : Lifts f)
    (hφ : TimeHol p φ) (lφ : Lifts φ) (eh : p ≤ h) (el : b → p < l) :
    TimeBand b l h (fun t => φ t • f t) :=
  ⟨fun hb => (hf.gap hb).slow_smul lf hφ lφ (el hb), (hφ.mono eh).smul hf.hol⟩

theorem TimeBand.slow {g : K → B} (hf : TimeBand b l h f) (lf : Lifts f)
    (hg : TimeHol p g) (lg : Lifts g) (eh : p ≤ h) (el : b → p < l)
    (M : B →ₗ[K] A →ₗ[K] C) :
    TimeBand b l h (fun t => M (g t) (f t)) :=
  ⟨fun hb => (hf.gap hb).slow lf hg lg (el hb) M,
    (hg.mono eh).bilinear hf.hol M⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
