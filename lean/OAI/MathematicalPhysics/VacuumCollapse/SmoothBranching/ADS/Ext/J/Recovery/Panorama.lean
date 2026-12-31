module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Story
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldPave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Averaging box for junction recovery

In the final constraint argument we test equations and a flux identity
at very low temporal frequencies. This file develops the testing
functional. We take long integer multiples of the relevant periods.
Then:

* The pure translation characters and our axial averages are integrated
  exactly, even on some mixed products.
* We can integrate by parts with extremely small end errors on the long
  axes, without presupposing exact periodicity of every factor.

Thus this also implements the averaging in the flux argument without
having to descend to the skew torus in return coordinates.

We give the rules for frequency testing (`test_axis`, `test_miss`, `test_match`);
also for testing a divergence (including `test_div_match`, recovering exactly
the section-moment factor to use in the Ward argument). Finally we apply Stokes
to the axial and temporal fluxes, giving recovery from zero-mode axial testing
to small leakage to control of testing both charges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery

set_option autoImplicit false

public section
noncomputable section

open scoped DPrice
open ZoomCalc
open scoped Matrix ZoomCalc.Tablet FastAdd

variable [Request] [Design] [Forecast] [Zoom] (s : Stage)

theorem left_neg : left s < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos (mon_pos _)) (mon_pos _)

theorem right_pos : 0 < right s :=
  div_pos (mon_pos _) (mon_pos _)

theorem left_lt : left s < right s :=
  (left_neg s).trans (right_pos s)

namespace Panorama

def loops : K :=
  K.floor (mon (-s.fy (s.v 232))) + 1

def depth : K := right s - left s

def extent : K4 :=
  ![2 * K.pi / (s.α * s.ct * s.mesh) * loops s,
    2 * K.pi / (s.α ^ 2 * s.cu * s.axial) * loops s,
    depth s,
    2 * K.pi * loops s]

def ray (p : K4) : K4 :=
  fun i => (if i = 2 then left s else 0) + extent s i * p i

/-- Radial integral and three long averages. -/
def area (f : K4 → KC) : KC :=
  depth s • (∫ᶻ p, f (ray s p) ∂unitZ)

theorem loops_pos : 0 < loops s :=
  (mon_pos _).trans (K.lt_floor_add_one _)

theorem loops_int : IntK (loops s) :=
  (IntK.floor _).add .one

theorem depth_pos : 0 < depth s :=
  sub_pos.mpr (left_lt s)

private theorem length : Price (-s.fy 2) (depth s) := by
  unfold depth left right Params.edge Params.other Params.α
  dprice s.weight_pos []

variable {s}

private theorem ct_price (hs : s.Valid) : Price (-s.fy s.geom) s.ct :=
  hs.frame.drift.ct_price

private theorem cu_price (hs : s.Valid) : Price (-s.fy s.geom) s.cu :=
  hs.frame.drift.cu_price

private theorem long (hs : s.Valid) {i : Fin 4} (hi : i ≠ 2) :
    Low (-s.fy (s.v 231.8)) (extent s i) := by
  have hl : Low (-s.fy (s.v 232)) (loops s) := by
    refine (ExactPrice.mon _).low.of_abs_le ?_
    rw [abs_of_pos (mon_pos _), abs_of_pos (loops_pos _)]
    exact (K.lt_floor_add_one _).le
  have pct : s.ct ≠ 0 := hs.frame.drift.ct_ne
  have pcu : s.cu ≠ 0 := hs.frame.drift.cu_ne
  fin_cases i
  · change Low _ (2 * K.pi / (s.α * s.ct * s.mesh) * _)
    unfold Params.α
    have nz : s.α * s.ct * s.mesh ≠ 0 := mul_ne_zero (mul_ne_zero (mon_pos _).ne' pct) hs.clk.mesh_pos.ne'
    unfold Params.α at nz
    dprice s.weight_pos [hl, ExactPrice.pi_const, ct_price hs, hs.clk.mesh_price, nz]
  · change Low _ (2 * K.pi / (s.α ^ 2 * s.cu * s.axial) * _)
    unfold Params.α
    have nz : s.α ^ 2 * s.cu * s.axial ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mon_pos _).ne') pcu) hs.clk.axial_pos.ne'
    unfold Params.α at nz
    dprice s.weight_pos [hl, ExactPrice.pi_const, cu_price hs, hs.clk.axial_price, nz]
  · exact (hi rfl).elim
  · change Low _ (2 * K.pi * loops s)
    dprice s.weight_pos [hl, ExactPrice.pi_const]

variable (s)

private theorem ray_two (p : K4) :
    ray s p 2 = left s + depth s * p 2 :=
  rfl

private theorem ray_lifts : Lifts (ray s) :=
  .pi fun i => .add (.const _) (.mul (.const _) (LiftsOn.id.apply i))

private theorem ray_maps : Set.MapsTo (ray s) unitZ.set (strip s) := by
  intro p hp
  have h := mem_unitZ_set_pi.mp hp 2
  rw [unitZ_set_k] at h
  constructor
  · rw [ray_two, le_add_iff_nonneg_right]
    exact mul_nonneg (depth_pos s).le h.1
  · rw [ray_two, ← le_sub_iff_add_le']
    exact mul_le_of_le_one_right (depth_pos s).le h.2

/-! ## Integral properties -/

theorem area_congr {f g : K4 → KC} (h : Set.EqOn f g (strip s)) :
    area s f = area s g :=
  congrArg (_ • ·) (integralZ_congr (fun _ hp => h (ray_maps _ hp)))

theorem area_zero : area s (fun _ => 0) = 0 := by
  rw [area, integralZ_zero, smul_zero]

theorem area_add (f g : K4 → KC) :
    area s (fun x => f x + g x) = area s f + area s g := by
  rw [area, integralZ_add, smul_add]
  rfl

theorem area_sub (f g : K4 → KC) :
    area s (fun x => f x - g x) = area s f - area s g := by
  rw [area, integralZ_sub, smul_sub]
  rfl

theorem area_mul (c : KC) (f : K4 → KC) :
    area s (fun x => c * f x) = c * area s f := by
  rw [area, integralZ_const_mul_c, area, mul_smul_comm]

theorem area_sum {ι : Type} (t : Finset ι) (f : ι → K4 → KC) :
    area s (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, area s (f i) := by
  simp only [area]
  rw [integralZ_sum _ t (fun i p => f i (ray s p)), Finset.smul_sum]

variable {s} [IntegrationTheory] [GenericTheory]

omit [Request] [Design] [Forecast] in
private theorem cost {f : K4 → KC} {w : ℝ} (lf : LiftsOn f unitZ.set)
    (hf : ∀ p ∈ unitZ.set, Price w (f p)) :
    Price w (integralZ unitZ f) := by
  simpa only [zero_add] using price_integralZ_finite (p := 0)
    (by rw [unitZ_mass]; exact .one) lf hf

theorem price_area {f : K4 → KC} {w : ℝ} (lf : LiftsOn f (strip s))
    (hf : ∀ X ∈ strip s, Price w (f X)) :
    Price (w - s.fy 2) (area s f) := by
  rw [sub_eq_neg_add]
  exact (length s).smul (cost (lf.comp ((ray_lifts s).restrict _) (ray_maps s))
    (fun _ h => hf _ (ray_maps s h)))

theorem area_integral {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite] {f : A → K4 → KC}
    (lf : LiftsOn (Function.uncurry f) (μ.set ×ˢ strip s)) :
    area s (fun x => ∫ᶻ a, f a x ∂μ) = ∫ᶻ a, area s (f a) ∂μ := by
  simp only [area]
  rw [integralZ_smul]
  congr 1
  exact (integralZ_swap_finite (f := fun a p => f a (ray s p))
    (lf.comp (.pair LiftsOn.id.fst (LiftsOn.id.snd.post (ray_lifts s)))
    (fun _ h => ⟨h.1, ray_maps s h.2⟩))).symm

theorem lifts_area {A R : Type} [Reps A R] {f : A → K4 → KC} {t : Set A}
    (lf : LiftsOn (Function.uncurry f) (t ×ˢ strip s)) :
    LiftsOn (fun a => area s (f a)) t :=
  .smul (.const _) (LiftsOn.integralZ_finite
    (lf.comp (.pair LiftsOn.id.fst (LiftsOn.id.snd.post (ray_lifts s)))
      (fun _ h => ⟨h.1, ray_maps s h.2⟩)))

/-! ## Slicing the unit cube -/

section

omit [Request] [Design] [Forecast] [IntegrationTheory] [GenericTheory]

private def side (i : Fin 4) (p : K4) (x : K) : K4 :=
  fun j => if j = i then x else p j

private theorem side_self (i p x) : side i p x i = x := ite_eq_left rfl

private theorem coord (p : K4) (i) : Cart.coord (A := K4) p ⟨i,()⟩ = p i := rfl

private theorem update (p : K4) (i : Fin 4) (x : K) :
    Cart.update (A := K4) p (⟨i,()⟩ : Cart.Index K4) x = side i p x := by
  funext j
  rw [← coord (Cart.update ..) j]
  by_cases h : j = i
  · rw [h, Cart.coord_update_same, side_self]
  · rw [Cart.coord_update_of_ne, coord, side, ite_eq_right h]
    intro he
    exact h (congrArg Sigma.fst he)

private theorem side_in {p : K4} {x : K} (i : Fin 4) (hp : p ∈ unitZ.set) (hx : x ∈ unitZ.set) :
    side i p x ∈ unitZ.set := by
  rw [mem_unitZ_set_pi]
  intro j
  by_cases h : j = i
  · rwa [h, side_self]
  · rw [side, ite_eq_right h]
    exact mem_unitZ_set_pi.mp hp _

private theorem side_lifts (i) : Lifts (Function.uncurry (side i)) := by
  apply LiftsOn.pi
  intro j
  simp only [Function.uncurry, side]
  by_cases h : j = i
  · simp only [ite_eq_left h]
    exact LiftsOn.id.snd
  · simp only [ite_eq_right h]
    exact LiftsOn.id.fst.apply j

end

omit [Request] [Design] [Forecast] in
private theorem slice {f : K4 → KC} (lf : LiftsOn f unitZ.set) (i : Fin 4) :
    integralZ unitZ f = ∫ᶻ p, (∫ᶻ x, f (side i p x) ∂unitZ) ∂unitZ := by
  rw [unitZ_update (⟨i,()⟩ : Cart.Index K4) lf]
  simp only [update]
  symm
  exact integralZ_swap_finite (lf.comp ((side_lifts i).restrict _) (fun _ h => side_in i h.1 h.2))

section
omit [IntegrationTheory] [GenericTheory]

private theorem ray_side (s : Stage) (i : Fin 4) (p : K4) (x : K) :
    ray s (side i p x) = ray s (side i p 0) + Pi.single i (extent s i * x) := by
  funext j
  by_cases h : j = i
  · rw [h, Pi.add_apply, Pi.single_eq_same]
    simp only [ray, side_self, mul_zero, add_zero]
  · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
    simp only [ray, side, ite_eq_right h]

omit [Request] [Design] [Forecast] in
private theorem bit_zero : (0 : K) ∈ unitZ.set := by
  rw [unitZ_set_k]; exact Set.left_mem_Icc.mpr zero_le_one

omit [Request] [Design] [Forecast] in
private theorem bit_one : (1 : K) ∈ unitZ.set := by
  rw [unitZ_set_k]; exact Set.right_mem_Icc.mpr zero_le_one

omit [Request] [Design] [Forecast] in
private theorem xlate_zero (v : K) : Pi.single (0 : Fin 4) v = shift4 v 0 0 := by
  funext i
  fin_cases i <;> simp [shift4]

omit [Request] [Design] [Forecast] in
private theorem xlate_one (v : K) : Pi.single (1 : Fin 4) v = shift4 0 v 0 := by
  funext i
  fin_cases i <;> simp [shift4]

private theorem pull_lifts {f : K4 → KC} (lf : LiftsOn f (strip s)) :
    LiftsOn (fun p => f (ray s p)) unitZ.set :=
  lf.comp ((ray_lifts s).restrict _) (ray_maps s)

end

/-! ## Axial and character reductions -/

theorem price_area_of_axial {f : K4 → KC} {w : ℝ} (lf : LiftsOn f (strip s))
    (h : ∀ X ∈ strip s, Price w (axial s (loops s) f X)) :
    Price (w - s.fy 2) (area s f) := by
  rw [area, slice (pull_lifts lf) 1, sub_eq_neg_add]
  refine (length s).smul (cost ?_ ?_)
  · exact LiftsOn.integralZ_finite ((pull_lifts lf).comp ((side_lifts 1).restrict _)
      (fun _ h => side_in 1 h.1 h.2))
  · intro p hp
    suffices (∫ᶻ x, f (ray s (side 1 p x)) ∂unitZ) =
        axial s (loops s) f (ray s (side 1 p 0)) by
      rw [this]
      exact h _ (ray_maps s (side_in 1 hp bit_zero))
    refine integralZ_congr fun x _ => ?_
    rw [ray_side, xlate_one, mul_assoc x, mul_comm x]
    rfl

omit [Request] [Design] [Forecast] [GenericTheory] in
theorem integral_wave {a : K} (ha : IntK a) (ha0 : a ≠ 0) :
    ∫ᶻ x, KC.wave (a*x) ∂unitZ = 0 := by
  have per : PeriodicZ (fun x => KC.wave (a*x)) := by
    intro x k hk
    beta_reduce
    rw [mul_add, KC.wave_add_int _ (ha.mul (cartInt_k.mp hk))]
  have e := unitZ_translate (a⁻¹ / 2) per (((LiftsOn.const _).mul LiftsOn.id).wave)
  have p (x : K) : KC.wave (a*(x+a⁻¹/2)) = -KC.wave (a*x) := by
    rw [mul_add, ← mul_div_assoc, mul_inv_cancel₀ ha0, KC.wave_add]
    have : KC.wave (1/2) = -1 := by
      rw [KC.wave, show (2 : K) * K.pi * (1/2) = K.pi by ring, KC.phase_pi]
    rw [this, mul_neg_one]
  simp only [p, integralZ_neg] at e
  exact neg_eq_self.mp e

private theorem area_zero_of_line {f : K4 → KC} (lf : LiftsOn f (strip s))
    {a : K} (ha : IntK a) (ha0 : a ≠ 0) (i : Fin 4)
    (h : ∀ X x, f (X + Pi.single i (extent s i * x)) = KC.wave (a*x) * f X) :
    area s f = 0 := by
  rw [area, slice (pull_lifts lf) i]
  have hz (p : K4) : (∫ᶻ x, f (ray s (side i p x)) ∂unitZ) = 0 := by
    calc
      _ = ∫ᶻ x, KC.wave (a*x) * f (ray s (side i p 0)) ∂unitZ :=
        integralZ_congr fun _ _ => by rw [ray_side, h]
      _ = _ := by rw [integralZ_mul_const_c, integral_wave ha ha0, zero_mul]
  simp only [hz, integralZ_zero, smul_zero]

omit [Request] [Design] [Forecast] [GenericTheory] [IntegrationTheory] in
private theorem twist {u : K} (hu : u ≠ 0) (q m n x : K) :
    u * q * (2 * K.pi / (u * m) * n * x) = 2 * K.pi * (q / m * n * x) := by
  rw [div_mul_eq_div_div_swap]
  calc
    _ = (u * u⁻¹) * (2 * K.pi * (q / m * n * x)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hu, one_mul]

/-- An axial character with nonzero frequency is killed exactly. -/
theorem area_axis (hs : s.Valid) {f : K4 → KC} (lf : LiftsOn f (strip s))
    {q : K} (hq : IntK (q / s.axial)) (hq0 : q ≠ 0)
    (h : ∀ X u, f (X + shift4 0 u 0) = KC.phase (s.α ^ 2 * s.cu * q * u) * f X) :
    area s f = 0 := by
  have hu : s.α ^ 2 * s.cu ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mon_pos _).ne') hs.frame.drift.cu_ne
  refine area_zero_of_line lf (hq.mul (loops_int s)) (mul_ne_zero
    (div_ne_zero hq0 hs.clk.axial_pos.ne') (loops_pos s).ne') 1 ?_
  intro X x
  have ee : s.α ^ 2 * s.cu * q * (extent s 1 * x) =
      2 * K.pi * (q / s.axial * loops s * x) := twist hu _ _ _ _
  rw [xlate_one, h, KC.wave, ee]

omit [GenericTheory] in
/-- The corresponding transverse cancellation (also a line integral
identity on its own). -/
theorem transverse (hs : s.Valid) {t : K} (ht : IntK (t / s.mesh)) (ht0 : t ≠ 0) :
    ∫ᶻ x, KC.phase (s.α * s.ct * t * (extent s 0 * x)) ∂unitZ = 0 := by
  have hy : s.α * s.ct ≠ 0 := mul_ne_zero (mon_pos _).ne' hs.frame.drift.ct_ne
  calc
    _ = ∫ᶻ x, KC.wave (t / s.mesh * loops s * x) ∂unitZ :=
      integralZ_congr fun x _ => congrArg KC.phase (twist hy t s.mesh _ _)
    _ = 0 := integral_wave (ht.mul (loops_int _))
      (mul_ne_zero (div_ne_zero ht0 hs.clk.mesh_pos.ne') (loops_pos _).ne')

theorem area_flo (hs : s.Valid) {f : K4 → KC} (lf : LiftsOn f (strip s))
    {ν : Freq} (hn : s.OnMesh ν) (hne : ν ≠ 0) (hf : Flo (s.frame.lab ν) f) :
    area s f = 0 := by
  by_cases hq : ν.2 = 0
  · have hy : s.α * s.ct ≠ 0 := mul_ne_zero (mon_pos _).ne' hs.frame.drift.ct_ne
    have ht : ν.1 ≠ 0 := fun h => hne (Prod.ext h hq)
    have hb : (s.frame.lab ν).b = s.α * s.ct * ν.1 := by
      change s.α * (_ + s.cz * ν.2) = _
      rw [hq, mul_zero, add_zero, ← mul_assoc]
      rfl
    refine area_zero_of_line lf (hn.1.mul (loops_int s)) (mul_ne_zero
      (div_ne_zero ht hs.clk.mesh_pos.ne') (loops_pos s).ne') 0 ?_
    intro X x
    rw [xlate_zero, hf _ _ _ _ IntK.zero, ph, mul_zero, mul_zero, mul_zero, add_zero,
      add_zero, hb, KC.wave, ← twist hy]
    rfl
  · refine area_axis hs lf hn.2 hq ?_
    intro X u
    rw [hf _ _ _ _ IntK.zero, ph, mul_zero, mul_zero, mul_zero, zero_add, add_zero]
    rfl

/-! ## Stationary products have area `pave` -/

omit [Request] [Design] [Forecast] in
private theorem unitZ_wrap {f : K → KC} (lf : Lifts f) (hf : PeriodicZ f)
    {n : K} (hn : IntK n) (hn0 : n ≠ 0) :
    ∫ᶻ x, f (n*x) ∂unitZ = integralZ unitZ f := by
  have per : PeriodicZ (fun x => f (n*x)) := by
    intro x k hk
    beta_reduce
    rw [mul_add]
    exact hf _ _ (cartInt_k.mpr (hn.mul (cartInt_k.mp hk)))
  calc
    _ = ∫ᶻ y, (∫ᶻ x, f (y+n*x) ∂unitZ) ∂unitZ := by
      refine (unitZ_const (A := K) _).symm.trans (integralZ_congr fun y _ => ?_)
      rw [← unitZ_translate (y / n) per (((LiftsOn.const _).mul LiftsOn.id).post lf)]
      exact integralZ_congr fun x _ => by rw [mul_add, mul_div_cancel₀ _ hn0, add_comm]
    _ = ∫ᶻ x, (∫ᶻ y, f (y+n*x) ∂unitZ) ∂unitZ :=
      integralZ_swap_finite ((LiftsOn.id.fst.add
        ((LiftsOn.const _).mul LiftsOn.id.snd)).post lf)
    _ = _ := by
      simp only [unitZ_translate _ hf lf, unitZ_const]

omit [IntegrationTheory] [GenericTheory] in
theorem short_strip {A : Type} [Zero A] {f : K4 → A}
    (hh : ∀ X, f X ≠ 0 → X ∈ strip s) :
    Short f := by
  refine ⟨_, fun X h => (length s).of_abs_le ?_⟩
  rw [abs_of_pos (depth_pos s)]
  obtain ⟨hl,hr⟩ := hh X h
  rw [depth, abs_le, neg_sub]
  exact ⟨le_trans (sub_le_self _ (right_pos s).le) hl,
    le_trans hr (by rw [le_sub_iff_add_le, add_le_iff_nonpos_right]; exact (left_neg s).le)⟩

omit [GenericTheory] in
private theorem nint_slice {f : K4 → KC} (lf : Lifts f) (hf : Still f)
    (hh : ∀ X, f X ≠ 0 → X ∈ strip s) (p : K4) :
    depth s • (∫ᶻ x, f (ray s (side 2 p x)) ∂unitZ) =
      nint f (2 * K.pi * (loops s * p 3)) := by
  symm
  unfold nint
  have lh : Lifts (fun x => f (section4 x (2 * K.pi * (loops s * p 3)))) :=
    (liftsOn_section .id (.const _)).post lf
  have lh' := lh.restrict (boxZ (left s) (right s)).set
  rw [volumeZ_eq_boxZ (a := left s) (b := right s) lh, boxZ_eq_unitZ lh', Cart.content_k]
  · refine congrArg (depth s • ·) (integralZ_congr fun x _ => ?_)
    rw [hf.flo.from_section (ray s _), ph_zero, one_smul, ray_two, side_self]
    rw [← mul_assoc]
    rw [ray]
    simp only [show (3 : Fin 4) ≠ 2 by decide, ite_false, zero_add]
    rfl
  · exact fun _ => (left_lt s).le
  · intro x hx
    rw [boxZ_set_k, Set.uIcc_of_le (left_lt s).le]
    exact hh _ hx

theorem area_pave {f : K4 → KC} (lf : Lifts f) (hf : Still f)
    (hh : ∀ X, f X ≠ 0 → X ∈ strip s) :
    area s f = pave f := by
  have li := lifts_nint_turn lf (short_strip hh)
  rw [area, slice (pull_lifts (lf.restrict _)) 2, ← integralZ_smul]
  simp only [nint_slice lf hf hh]
  have lk : Lifts (fun p : K4 => nint f (2 * K.pi * (loops s * p 3))) :=
    ((LiftsOn.const (loops s)).mul (LiftsOn.id.apply 3)).post li
  rw [slice (lk.restrict _) 3]
  simp only [side_self, unitZ_const]
  exact unitZ_wrap li hf.nint_periodic (loops_int s) (loops_pos s).ne'

/-! ## Stokes with long-face loss -/

section
omit [GenericTheory] [IntegrationTheory]

private theorem chord (s : Stage) (i) (p x) :
    HasDifZ (fun y => ray s (side i p y)) x 1 (extent s i • (Pi.single i (1 : K) : K4)) := by
  let L : K →ₗ[K] K4 := LinearMap.single K (fun _ => K) i
  have h : HasDifZ (fun y => L (extent s i * y)) x 1 (extent s i • L 1) := by
    rw [← map_smul]
    exact (HasDifZ.id.const_smul _).linear L
  have g := (HasDifZ.const (ray s (side i p 0))).add h
  rw [zero_add] at g
  rw [funext (ray_side s i p)]
  exact g

end

variable [ArcTheory]

omit [GenericTheory] in
private theorem slice_ftc {f : K4 → KC} (i : Fin 4)
    (lf : LiftsOn f (strip s)) (ld : LiftsOn (Cal.D i f) (strip s))
    (hf : ∀ X ∈ strip s, HolAt f X) {p : K4} (hp : p ∈ unitZ.set) :
    extent s i • (∫ᶻ x, Cal.D i f (ray s (side i p x)) ∂unitZ) =
      f (ray s (side i p 1)) - f (ray s (side i p 0)) := by
  let c x := ray s (side i p x)
  have lc : LiftsOn c (Set.uIcc 0 1) :=
    ((LiftsOn.pair (.const p) .id).post (side_lifts i)).post (ray_lifts s)
  have mc : Set.MapsTo c (Set.uIcc 0 1) (strip s) := by
    rw [Set.uIcc_of_le zero_le_one, ← unitZ_set_k]
    exact fun _ h => ray_maps s (side_in i hp h)
  rw [← integralZ_smul]
  refine integralZ_eq_sub (lf.comp lc mc) (.smul (.const _) (ld.comp lc mc)) ?_
  intro x hx
  have hol := hf _ (mc (Set.uIoo_subset_uIcc_self hx))
  change HasDifZ _ x 1 (extent s i • difZ f (c x) (Pi.single i 1))
  rw [← hol.difZ_dir_smul]
  exact (chord s i p x).comp hol

private theorem area_D (i : Fin 4) {f : K4 → KC}
    (lf : LiftsOn f (strip s)) (ld : LiftsOn (Cal.D i f) (strip s))
    (hf : ∀ X ∈ strip s, HolAt f X) (hne : extent s i ≠ 0) :
    area s (Cal.D i f) = (depth s / extent s i) •
      (∫ᶻ p, f (ray s (side i p 1)) - f (ray s (side i p 0)) ∂unitZ) := by
  rw [area, slice (pull_lifts ld) i]
  nth_rw 1 [← div_mul_cancel₀ (depth s) hne, mul_smul]
  refine congrArg (_ • ·) ?_
  rw [← integralZ_smul]
  exact integralZ_congr fun _ hp => slice_ftc i lf ld hf hp

omit [ArcTheory] [GenericTheory] [IntegrationTheory] in
private theorem face_lifts {f : K4 → KC} (lf : LiftsOn f (strip s)) (i) :
    LiftsOn (fun p => f (ray s (side i p 1)) - f (ray s (side i p 0))) unitZ.set :=
  .sub ((pull_lifts lf).comp ((LiftsOn.id.pair (.const 1)).post (side_lifts i))
    (fun _ h => side_in i h bit_one))
    ((pull_lifts lf).comp ((LiftsOn.id.pair (.const 0)).post (side_lifts i))
    (fun _ h => side_in i h bit_zero))

/-- Stokes with flux data on the radial faces. Any contributions from
the other six faces are so small they can use the bulk estimate. -/
theorem stokes (hs : s.Valid) {F : K4 → Fin 4 → KC} {w : ℝ} {v : KC}
    (lf : LiftsOn F (strip s)) (ld : ∀ i, LiftsOn (Cal.D i (fun x => F x i)) (strip s))
    (hf : ∀ X ∈ strip s, HolAt F X)
    (pb : ∀ X ∈ strip s, Price (w - s.fy (s.v 231.7)) (F X))
    (pl : ∀ X : K4, X 2 = left s → Price w (F X 2))
    (pr : ∀ X : K4, X 2 = right s → Price w (F X 2 - v)) :
    Price w (area s (div F) - v) := by
  let f i X := F X i
  rw [area_sum s Finset.univ (fun i => Cal.D i (f i))]
  have eq : v = ∑ i : Fin 4, if i = 2 then v else 0 := by simp
  rw [eq, ← Finset.sum_sub_distrib]
  apply Price.sum
  intro i _
  have ex : extent s 2 = depth s := rfl
  have neq : extent s i ≠ 0 := by
    by_cases hi : i = 2
    · rw [hi, ex]; exact (depth_pos s).ne'
    · exact (long hs hi).ne_zero
  rw [area_D (f := f i) _ (lf.apply i) (ld i) (fun _ h => (hf _ h).apply i) neq]
  split
  next hi =>
    subst i
    rw [ex, div_self (depth_pos s).ne', one_smul, ← unitZ_const (A := K4) v, ← integralZ_sub]
    refine cost ((face_lifts (lf.apply 2) 2).sub (.const v)) (fun p _ => ?_)
    rw [sub_right_comm]
    refine (pr _ ?_).sub (pl _ ?_)
    · rw [ray_two, side_self, mul_one, depth, add_sub_cancel]
    · rw [ray_two, side_self, mul_zero, add_zero]
  next hi =>
    rw [sub_zero]
    have ratio : Price (s.fy (s.v 231.7)) (depth s / extent s i) := by
      dprice s.weight_pos [long hs hi, length s]
    rw [← add_sub_cancel (s.fy (s.v 231.7)) w]
    exact ratio.smul (cost (face_lifts (lf.apply i) i) (fun p hp =>
      ((pb _ (ray_maps s (side_in i hp bit_one))).apply i).sub
      ((pb _ (ray_maps s (side_in i hp bit_zero))).apply i)))

end Panorama

/-! ## Axial characters and beats -/

/-- The axial component of Floquet equivariance. The argument q here
is in physical frequency units. -/
@[expose] def Axle (q : K) {A : Type} [SMul KC A] (f : K4 → A) : Prop :=
  ∀ X u, f (X + shift4 0 u 0) = KC.phase (s.α ^ 2 * s.cu * q * u) • f X

namespace Axle
variable {s} {q r : K}
variable {A : Type}

theorem of_flo [SMul KC A] {ν : Freq} {f : K4 → A}
    (hf : Flo (s.frame.lab ν) f) : Axle s ν.2 f := by
  intro X u
  rw [hf _ _ _ _ IntK.zero, ph, mul_zero, mul_zero, mul_zero, zero_add, add_zero]
  rfl

theorem zero_iff [MulAction KC A] {f : K4 → A} :
    Axle s 0 f ↔ ∀ X u, f (X + shift4 0 u 0) = f X := by
  simp only [Axle, mul_zero, zero_mul, KC.phase_zero, one_smul]

theorem smul [MulAction KC A] {f : K4 → KC} {g : K4 → A}
    (hf : Axle s q f) (hg : Axle s r g) :
    Axle s (q+r) (fun X => f X • g X) := by
  intro X u
  beta_reduce
  rw [hf, hg, smul_eq_mul, mul_smul, smul_comm (f X), mul_add, add_mul, KC.phase_add, mul_smul]

theorem weight {R : Type} [SMul KC A] [SMul R A] [SMulCommClass KC R A]
    {f : K4 → R} {g : K4 → A} (hg : Axle s q g)
    (hf : ∀ X u, f (X + shift4 0 u 0) = f X) :
    Axle s q (fun X => f X • g X) := by
  intro X u
  beta_reduce
  rw [hf, hg, smul_comm _ (f X)]

theorem pair {f g : MF} (hf : Axle s q f) (hg : Axle s r g) :
    Axle s (q+r) (fun X => EE.pair (f X) (g X)) := by
  intro X u
  beta_reduce
  rw [hf, hg, EE.smul_pair, EE.pair_smul, mul_add, add_mul, KC.phase_add, smul_eq_mul]
  exact (mul_assoc ..).symm

theorem D [ArcTheory] {f : K4 → KC} (hf : Axle s q f) (reg : Reg f) (i) :
    Axle s q (Cal.D i f) := by
  intro X u
  let L : KC →ₗ[K] KC := KC.phase (s.α ^ 2 * s.cu * q * u) • LinearMap.id
  refine Eq.trans ?_ ((reg.holAt X).difZ_linear L (Pi.single i 1))
  refine difZ_congr_line (.of_forall fun t => ?_)
  rw [add_right_comm, hf]
  rfl

end Axle

theorem t_shift (X u) : s.frame.t (X + shift4 0 u 0) = s.frame.t X := by
  rw [Frame.t_add]
  change _ + (_ * 0 + _ * (_ * 0)) = _
  rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero]

theorem plume_shift {b : Book} (v : Speed b) (m X u) :
    plume s v m (X + shift4 0 u 0) = plume s v m X := by
  rw [plume, t_shift]; rfl

theorem tone_shift (k X u) : tone s k (X + shift4 0 u 0) = tone s k X := by
  rw [tone, t_shift]; rfl

private theorem sound_neg (k) : s.sound (-k) = -s.sound k := by
  simp only [Stage.sound, Clk.tone, Beat.pair_neg, Prod.fst_neg, Prod.snd_neg, neg_mul, neg_add]

private theorem sound_add (k l) : s.sound (k+l) = s.sound k + s.sound l := by
  simp only [Stage.sound, Clk.tone, Beat.pair_add, Prod.fst_add, Prod.snd_add, add_mul]
  exact add_add_add_comm ..

theorem tone_zero (X) : tone s 0 X = 1 := by
  simp only [tone, Stage.sound, Clk.tone, Beat.pair_zero, Prod.fst_zero, Prod.snd_zero,
    zero_mul, add_zero, KC.phase_zero]

theorem tone_add (k l X) : tone s (k+l) X = tone s k X * tone s l X := by
  rw [tone, sound_add, add_mul, KC.phase_add]; rfl

/-- The frequency of one beat. -/
abbrev solo (k : Beat) : Freq := (s.sound k, 0)

private theorem solo_neg (k) : solo s (-k) = -(solo s k) := Prod.ext (sound_neg s k) (neg_zero.symm)

theorem reg_tone [ElemTheory] (k) : Reg (tone s k) :=
  s.frame.reg_phase _

theorem flo_tone (k) : Flo (s.frame.lab (solo s k)) (tone s k) :=
  s.frame.flo_phase _

theorem price_tone (k X) : Price 0 (tone s k X) := Price.phase _

theorem lifts_tone (k) : Lifts (tone s k) :=
  ((LiftsOn.const _).mul s.frame.reg_t.lifts).phase

theorem D_tone [ElemTheory] (k X i) :
    Cal.D i (tone s k) X =
      tone s k X * KC.I * ((s.sound k * s.frame.t (Pi.single i 1) : K) : KC) :=
  (((HasDifZ.id (x := X) (v := Pi.single i 1)).linear s.frame.tLin).const_smul
    (s.sound k)).phase.difZ

private theorem flo_test {k} {f : K4 → KC} {ν : Freq} (hf : Flo (s.frame.lab ν) f) :
    Flo (s.frame.lab (ν - solo s k)) (fun X => tone s (-k) X * f X) := by
  rw [sub_eq_neg_add, ← solo_neg, Frame.lab_add]
  exact (flo_tone s _).mul hf

private theorem still_test {k} {f : K4 → KC} (hf : Flo (s.frame.lab (solo s k)) f) :
    Still (fun X => tone s (-k) X * f X) := by
  have h := flo_test s (k := k) hf
  have e : s.frame.lab 0 = 0 := by
    simpa only [add_zero, left_eq_add] using s.frame.lab_add 0 0
  rw [sub_self, e] at h
  exact h.still

/-! ## Testing -/

section

open Panorama

/-- Box integral of one low-frequency test. -/
@[expose] def test (k : Beat) (f : K4 → KC) : KC :=
  area s (fun X => tone s (-k) X * f X)

section
variable (k : Beat)

theorem test_congr {f g : K4 → KC} (h : Set.EqOn f g (strip s)) :
    test s k f = test s k g :=
  area_congr s (fun _ hX => by rw [h hX])

theorem test_zero : test s k (fun _ => 0) = 0 := by
  simp only [test, mul_zero, area_zero]

theorem test_add (f g : K4 → KC) :
    test s k (fun X => f X + g X) = test s k f + test s k g := by
  simp only [test, mul_add]; exact area_add ..

theorem test_sub (f g : K4 → KC) :
    test s k (fun X => f X - g X) = test s k f - test s k g := by
  simp only [test, mul_sub]; exact area_sub ..

theorem test_mul (c : KC) (f : K4 → KC) :
    test s k (fun X => c * f X) = c * test s k f := by
  rw [test, test, ← area_mul]
  exact area_congr s (fun _ _ => mul_left_comm ..)

theorem test_sum {ι : Type} (t : Finset ι) (f : ι → K4 → KC) :
    test s k (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, test s k (f i) := by
  simp only [test, Finset.mul_sum]
  exact area_sum s t _

theorem test_tone (j) (f : K4 → KC) :
    test s k (fun X => tone s j X * f X) = test s (k-j) f :=
  area_congr s (fun _ _ => by rw [← mul_assoc, ← tone_add, neg_sub, sub_eq_neg_add])

end

variable {s} [IntegrationTheory] [GenericTheory]

theorem test_integral (k) {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite] {f : A → K4 → KC}
    (lf : LiftsOn (Function.uncurry f) (μ.set ×ˢ strip s)) :
    test s k (fun X => ∫ᶻ a, f a X ∂μ) = ∫ᶻ a, test s k (f a) ∂μ := by
  simp only [test, ← integralZ_const_mul_c]
  exact area_integral ((LiftsOn.id.snd.post (lifts_tone s _)).mul lf)

theorem price_test (k) {f : K4 → KC} {p : ℝ} (lf : LiftsOn f (strip s))
    (pf : ∀ X ∈ strip s, Price p (f X)) :
    Price (p - s.fy 2) (test s k f) :=
  price_area (((lifts_tone s _).restrict _).mul lf)
    (fun X h => by rw [← zero_add p]; exact (price_tone ..).mul (pf X h))

theorem price_test_of_axial (k) {f : K4 → KC} {p : ℝ} (lf : LiftsOn f (strip s))
    (pf : ∀ X ∈ strip s, ∀ N, IntK N → 0 < N → Price p (axial s N f X)) :
    Price (p - s.fy 2) (test s k f) := by
  refine price_area_of_axial (((lifts_tone s _).restrict _).mul lf) ?_
  intro X h
  simp only [axial, tone_shift, integralZ_const_mul_c]
  rw [← zero_add p]
  exact (price_tone ..).mul (pf X h _ (loops_int s) (loops_pos s))

theorem test_axis (hs : s.Valid) (k) {f : K4 → KC} (lf : LiftsOn f (strip s))
    {q : K} (hq : IntK (q / s.axial)) (hne : q ≠ 0) (hf : Axle s q f) :
    test s k f = 0 :=
  area_axis hs (((lifts_tone s _).restrict _).mul lf) hq hne (hf.weight (tone_shift s _))

theorem test_miss (hs : s.Valid) {k} {f : K4 → KC} (lf : LiftsOn f (strip s))
    {ν : Freq} (hn : s.OnMesh (ν - solo s k)) (hne : ν ≠ solo s k) (hf : Flo (s.frame.lab ν) f) :
    test s k f = 0 :=
  area_flo hs (((lifts_tone s _).restrict _).mul lf) hn (sub_ne_zero.mpr hne) (flo_test s hf)

theorem test_match {k} {f : K4 → KC} (lf : Lifts f)
    (hf : Flo (s.frame.lab (solo s k)) f) (hh : ∀ X, f X ≠ 0 → X ∈ strip s) :
    test s k f = pave (fun X => tone s (-k) X * f X) :=
  area_pave ((lifts_tone s _).mul lf) (still_test s hf)
    (fun X h => hh X (right_ne_zero_of_mul h))

/-! ## Integration by parts on matched and unmatched modes -/

variable [ArcTheory] [TransferTheory] [FilterTheory]
variable {V : K4 → Fin 4 → KC}

theorem test_div_axis (hs : s.Valid) (k) (reg : Reg V)
    {q} (hq : IntK (q / s.axial)) (hne : q ≠ 0) (hf : Axle s q V) :
    test s k (div V) = 0 := by
  rw [test_sum s k Finset.univ (fun i => Cal.D i (fun x => V x i))]
  refine Finset.sum_eq_zero fun i _ => ?_
  have f : Axle s q (fun x => V x i) := fun X u => congrFun (hf X u) i
  exact test_axis hs k (((reg.apply i).D i).lifts.restrict _) hq hne (f.D (reg.apply i) i)

theorem test_div_miss (hs : s.Valid) {k} (reg : Reg V)
    {ν} (hn : s.OnMesh (ν - solo s k)) (hne : ν ≠ solo s k) (hf : Flo (s.frame.lab ν) V) :
    test s k (div V) = 0 := by
  rw [test_sum s k Finset.univ (fun i => Cal.D i (fun x => V x i))]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact test_miss hs (((reg.apply i).D i).lifts.restrict _) hn hne
    ((hf.apply i).D (reg.apply i).holAt i)

section
omit [IntegrationTheory] [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]

private theorem exterior {X} (hx : X ∉ strip s) : (strip s)ᶜ ∈ nhdsZ X := by
  rw [mem_nhdsZ]
  rcases not_and_or.mp hx with h|h
  · have hp := sub_pos.mpr (lt_of_not_ge h)
    obtain ⟨p,hl⟩ := exists_low hp.ne'
    refine ⟨p, fun Y hy g => ?_⟩
    have d : |Y 2 - X 2| < |left s - X 2| := ((mem_disc.mp hy).apply 2).abs_lt hl
    rw [abs_of_pos hp, abs_lt] at d
    exact (sub_lt_sub_iff_right _ |>.mp d.2).not_ge g.1
  · have hp := sub_pos.mpr (lt_of_not_ge h)
    obtain ⟨p,hl⟩ := exists_low hp.ne'
    refine ⟨p, fun Y hy g => ?_⟩
    have d : |Y 2 - X 2| < |X 2 - right s| := ((mem_disc.mp hy).apply 2).abs_lt hl
    rw [abs_of_pos hp, abs_lt, neg_sub] at d
    exact (sub_lt_sub_iff_right _ |>.mp d.1).not_ge g.2

private theorem strip_D {f : K4 → KC} (hh : ∀ X, f X ≠ 0 → X ∈ strip s) (i X)
    (h : Cal.D i f X ≠ 0) : X ∈ strip s := by
  by_contra hx
  apply h
  refine (difZ_congr ?_ _).trans (difZ_const (0 : KC) X _)
  filter_upwards [exterior hx] with Y hy
  exact not_ne_iff.mp (mt (hh Y) hy)

end

variable [ElemTheory]

private theorem test_D {f : K4 → KC} {k} (reg : Reg f)
    (hf : Flo (s.frame.lab (solo s k)) f) (hh : ∀ X, f X ≠ 0 → X ∈ strip s) (i) :
    test s k (Cal.D i f) = KC.I * (s.sound k : KC) *
      pave (fun X => tone s (-k) X * (s.frame.t (Pi.single i 1) • f X)) := by
  let g X := tone s (-k) X * f X
  have rg : Reg g := (reg_tone s _).mul reg
  have sg : Short g := short_strip fun X h => hh X (right_ne_zero_of_mul h)
  rw [test_match (reg.D i).lifts (hf.D reg.holAt _) (strip_D hh i)]
  rw [← pave_const_mul]
  refine sub_eq_zero.mp ?_
  rw [← pave_sub, ← pave_D rg sg (still_test s hf) i]
  apply congrArg pave
  funext X
  have e : Cal.D i g X = Cal.D i (tone s (-k)) X * f X + tone s (-k) X * Cal.D i f X :=
    ((reg_tone s _).holAt _).difZ_mul (reg.holAt X) _
  rw [e, D_tone, sound_neg, neg_mul, KC.ofK_neg, KC.ofK_mul, KC.smul_def]
  ring

theorem test_div_match {k} (reg : Reg V) (hf : Flo (s.frame.lab (solo s k)) V)
    (hh : ∀ X, V X ≠ 0 → X ∈ strip s) :
    test s k (div V) = KC.I * (s.sound k : KC) * moment s k V := by
  rw [test_sum s k Finset.univ (fun i => Cal.D i (fun x => V x i))]
  let leg (X : K4) (i) := tone s (-k) X * (s.frame.t (Pi.single i 1) • V X i)
  have e : moment s k V = pave (fun X => ∑ i, leg X i) := by
    unfold moment
    apply congrArg pave
    funext X
    simp [leg, Fin.sum_univ_four, Frame.t, mul_add, Stage.frame]
  rw [e, pave_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => test_D (reg.apply i) (hf.apply i)
    (fun X h => hh X (fun e => h (congrFun e i))) i)

end

/-! ## Application to the flux identity -/

open Panorama
open T.Glide (Adapted)

section
omit [Request] [Design] [Forecast]

theorem pair_lifts {A R : Type} [Reps A R] {f g : A → KM} {u : Set A}
    (hf : LiftsOn f u) (hg : LiftsOn g u) :
    LiftsOn (fun x => EE.pair (f x) (g x)) u :=
  .sum fun i _ => .sum fun j _ => .mul (hf.entry i j) (hg.entry i j)

theorem price_pair {a b : KM} {p q : ℝ} (ha : Price p a) (hb : Price q b) :
    Price (p+q) (EE.pair a b) :=
  .sum fun i _ => .sum fun j _ => .mul (ha.entry i j) (hb.entry i j)

theorem lifts_D [TransferTheory] [FilterTheory]
    {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B R]
    [AddCommGroup R] [Module ℝ R] [RepsCart B R] {f : K4 → B} {U : Set K4} {w : ℝ}
    (hf : Adapted w U f) (thick : ∀ x ∈ U, disc w x ⊆ U) (i : Fin 4) :
    LiftsOn (Cal.D i f) U :=
  (hf.lifts.difZ_local (fun x h => ⟨thick x h,hf.hol x h⟩)).comp (f := fun x => (x,Pi.single i 1))
    (.pair .id (.const _)) (fun _ h => ⟨h,trivial⟩)

private def entry (i j : Fin 4) : KM →ₗ[K] KC where
  toFun a := a i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dm_eq [ArcTheory] {f : MF} {X} (hf : HolAt f X) (k) :
    EE.Spot.dm f X k = Cal.D k f X :=
  Matrix.ext fun i j => hf.difZ_linear (entry i j) (Pi.single k 1)

theorem nice_m {f : MF} {X} (hf : HolAt f X) : Cal.niceM f X :=
  fun i j => hf.linear (entry i j)

end

/-- Bulk and face data for the recovery flux test. -/
structure Flow (g T : MF) (d : ℝ) (v : KC) : Prop where
  regular : ∃ U w, strip s ⊆ U ∧ (∀ X ∈ U, disc w X ⊆ U) ∧
    Adapted w U g ∧ Adapted w U T
  metric : ∀ X ∈ strip s, EE.Spot.IsMetricAt g X
  sym : SymF T
  pg : ∀ X ∈ strip s, Price (-s.fy (s.v 215)) (g X)
  bulk : ∀ X ∈ strip s, Price d (T X)
  earns : ∀ X ∈ strip s, Price (d + s.fy (s.v 231.4)) (Raw.div g T X)
  west : ∀ X : K4, X 2 = left s → Price (d + s.fy (s.v 231.4)) (T X)
  east : ∀ X : K4, X 2 = right s → ∀ j,
    Price (d + s.fy (s.v 231.4)) (2 * (T X * g X) 2 j - if j = 1 then v else 0)

namespace Flow
open scoped XPay

variable {s} {g T : MF} {d : ℝ} {v : KC} (h : Flow s g T d v)

private def push (s : Stage) (g T : MF) (j : Fin 4) (k : Beat) (X : K4) (i : Fin 4) :=
  tone s (-k) X * (2 * (T X * g X) i j)

include h

variable [ArcTheory] [TransferTheory] [FilterTheory]

omit [ArcTheory] in
theorem lifts_pair_D (j : Fin 4) :
    LiftsOn (fun X => EE.pair (T X) (Cal.D j g X)) (strip s) := by
  obtain ⟨U,w,r,F,a,b⟩ := h.regular
  exact (pair_lifts b.lifts (lifts_D a F j)).mono r

variable [ElemTheory]

omit [ArcTheory] in
private theorem push_reg (j : Fin 4) (k : Beat) :
    LiftsOn (push s g T j k) (strip s) ∧
    (∀ i, LiftsOn (Cal.D i (fun X => push s g T j k X i)) (strip s)) ∧
    ∀ X ∈ strip s, HolAt (push s g T j k) X := by
  obtain ⟨U,w,r,F,a,b⟩ := h.regular
  obtain ⟨n,e⟩ := reg_tone s (-k)
  let W := max w n
  have sub (X : K4) : disc W X ⊆ disc w X :=
    fun _ hx => (mem_disc.mp hx).mono (le_max_left ..)
  have thick (X) (h : X ∈ U) : disc W X ⊆ U := (sub X).trans (F X h)
  have band (i) : Adapted W U (fun X => push s g T j k X i) := by
    constructor
    · refine .mul (e.lifts.restrict _) (.mul (.const _) ?_)
      simp only [Matrix.mul_apply]
      exact .sum fun _ _ => .mul (b.lifts.entry ..) (a.lifts.entry ..)
    · intro X hx
      have hh := ((b.hol X hx).mul (a.hol X hx)).mono (sub X)
      refine .mul ((e.hol X).mono ?_) (.mul (.const _) (hh.linear (entry i j)))
      exact fun _ hy => (mem_disc.mp hy).mono (le_max_right ..)
  exact ⟨.pi fun i => (band i).lifts.mono r,
    fun i => (lifts_D (band i) thick i).mono r,
    fun X hx => ⟨W, hol_pi_iff.mpr fun i => (band i).hol X (r hx)⟩⟩

variable [RecoveryKit]

omit [TransferTheory] [FilterTheory] in
private theorem identity {X} (hx : X ∈ strip s) (j : Fin 4) (k : Beat) :
    div (push s g T j k) X - tone s (-k) X * EE.pair (T X) (Cal.D j g X) =
      tone s (-k) X * (2 * ∑ i, Raw.div g T X i * g X i j) +
        ∑ i, Cal.D i (tone s (-k)) X * (2 * (T X * g X) i j) := by
  obtain ⟨U,w,r,-,a,b⟩ := h.regular
  have A : HolAt g X := ⟨_, a.hol X (r hx)⟩
  have B : HolAt T X := ⟨_, b.hol X (r hx)⟩
  let M Y := T Y * g Y
  have e (i) : Cal.D i (fun x => push s g T j k x i) X =
      Cal.D i (tone s (-k)) X * (2 * M X i j) +
        tone s (-k) X * (2 * EE.Spot.dm M X i i j) := by
    have H : HolAt (fun x => M x i j) X :=
      (B.mul A).linear (entry i j)
    refine ((reg_tone s _).holAt X |>.difZ_mul ((HolAt.const 2).mul H) (Pi.single i 1)).trans ?_
    rw [(HolAt.const 2).difZ_mul H, difZ_const, zero_mul, zero_add]
    rfl
  have a := RecoveryKit.flux (h.metric X hx) (nice_m B)
    (.of_forall h.sym) j
  rw [dm_eq A] at a
  simp only [div, e, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, a]
  dsimp only [M]
  ring

omit h [TransferTheory] [FilterTheory] [ArcTheory] [RecoveryKit] in
private theorem motion (hs : s.Valid) {k} (hk : Price (s.fy (s.v 232)) (s.sound k)) (X i) :
    Price (s.fy (s.v 231.4)) (Cal.D i (tone s (-k)) X) := by
  rw [D_tone, sound_neg]
  have p : Price (-s.fy 1) (s.frame.t (Pi.single i 1)) := by
    have q (j) : Price 0 ((Pi.single i 1 : K4) j) := by
      by_cases h : j = i
      · rw [h, Pi.single_eq_same]
        exact .one
      · rw [Pi.single_eq_of_ne h]
        exact .zero
    have a : Price (s.fy ((1-s.β)/2)) s.frame.α := .mon _
    unfold Frame.t
    dprice s.weight_pos [q 0, q 3, a, hs.frame.drift.ct_price, hs.frame.drift.τ_price]
  exact (((price_tone ..).mul .I).mul (hk.neg.mul p).ofK).mono (by xpay s.weight_pos [])

section
omit h [Request] [Design] [Forecast] [ArcTheory] [ElemTheory] [RecoveryKit]
    [TransferTheory] [FilterTheory]

private theorem free {a b : KC} {p} (ha : Price 0 a) (hb : Price p b) : Price p (a * b) := by
  simpa only [zero_add] using ha.mul hb

private theorem twice {a : KC} {p} (ha : Price p a) : Price p (2 * a) :=
  free (.ofNat 2) ha

end

omit [TransferTheory] [FilterTheory] in
private theorem price_identity (hs : s.Valid) {k} (hk : Price (s.fy (s.v 232)) (s.sound k))
    (j X) (hx : X ∈ strip s) :
    Price (d + s.fy (s.v 231.35))
      (div (push s g T j k) X - tone s (-k) X * EE.pair (T X) (Cal.D j g X)) := by
  rw [h.identity hx]
  refine Price.add (free (price_tone ..) (twice (.sum fun i _ => ?_))) (.sum fun i _ => ?_)
  · refine (((h.earns _ hx).apply i).mul ((h.pg _ hx).entry i j)).mono ?_
    rw [add_assoc, add_le_add_iff_left]
    xpay s.weight_pos []
  · refine ((motion hs hk X i).mul (twice (((h.bulk _ hx).mul (h.pg _ hx)).entry i j))).mono ?_
    rw [add_left_comm _ d, add_le_add_iff_left]
    xpay s.weight_pos []

variable [IntegrationTheory] [GenericTheory]

private theorem price_witness (hs : s.Valid) {k} (hk : Price (s.fy (s.v 232)) (s.sound k))
    (j : Fin 4) {z : KC}
    (edge : ∀ X : K4, X 2 = right s →
      Price (d + s.fy (s.v 231.30)) (tone s (-k) X * (if j = 1 then v else 0) - z)) :
    Price (d + s.fy (s.v 231.30)) (test s k (fun X => EE.pair (T X) (Cal.D j g X)) - z) := by
  obtain ⟨F,G,H⟩ := h.push_reg j k
  have ldiv : LiftsOn (div (push s g T j k)) (strip s) :=
    .sum (f := fun i => Cal.D i (fun X => push s g T j k X i)) (fun i _ => G i)
  have p := price_area
    (ldiv.sub (((lifts_tone s _).restrict _).mul (h.lifts_pair_D j)))
    (h.price_identity hs hk j)
  rw [area_sub] at p
  rw [test, ← sub_sub_sub_cancel_left z _ (area s (div (push s g T j k)))]
  refine Price.sub (stokes hs F G H ?_ ?_ ?_) (p.mono ?_)
  · intro X hx
    refine price_pi_iff.mpr fun i => free (price_tone ..) (twice ?_)
    refine (((h.bulk X hx).mul (h.pg X hx)).entry i j).mono ?_
    rw [add_sub_assoc, add_le_add_iff_left]
    xpay s.weight_pos []
  · intro X hx
    have hy : X ∈ strip s := ⟨hx.ge,hx.le.trans (left_lt _).le⟩
    refine free (price_tone ..) (twice ((((h.west X hx).mul (h.pg X hy)).entry 2 j).mono ?_))
    rw [add_assoc, add_le_add_iff_left]
    xpay s.weight_pos []
  · intro X hx
    have g' := free (price_tone s (-k) X) (h.east X hx j)
    rw [mul_sub] at g'
    unfold push
    rw [← sub_add_sub_cancel _ (tone s (-k) X * (if j = 1 then v else 0)) z]
    refine Price.add (g'.mono ?_) (edge X hx)
    rw [add_le_add_iff_left]
    xpay s.weight_pos []
  · rw [add_sub_assoc, add_le_add_iff_left]
    xpay s.weight_pos []

/-- Identifies the quiet-edge leakage from the zero-mode axial test. -/
theorem leak (hs : s.Valid)
    (hz : Price (d + s.fy (s.v 231.30))
      (test s 0 (fun X => EE.pair (T X) (Cal.D 1 g X)))) :
    Price (d + s.fy (s.v 231.30)) v := by
  have silent : Price (s.fy (s.v 232)) (s.sound 0) := by
    simp only [Stage.sound, Clk.tone, Beat.pair_zero, Prod.fst_zero, Prod.snd_zero,
      zero_mul, add_zero]
    exact .zero
  rw [← sub_sub_cancel (test s 0 _) v]
  refine hz.sub (h.price_witness hs silent 1 (fun X _ => ?_))
  rw [neg_zero, tone_zero, ite_eq_left rfl, one_mul, sub_self]
  exact .zero

/-- Once the leakage is estimated, all low-frequency flux tests are small. -/
theorem quiet (hs : s.Valid) (hv : Price (d + s.fy (s.v 231.30)) v)
    {k} (hk : Price (s.fy (s.v 232)) (s.sound k)) (j : Fin 4) :
    Price (d + s.fy (s.v 231.30)) (test s k (fun X => EE.pair (T X) (Cal.D j g X))) := by
  rw [← sub_zero (test ..)]
  refine h.price_witness hs hk j (fun X _ => ?_)
  rw [sub_zero]
  exact free (price_tone ..) (by split; exact hv; exact .zero)

end Flow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery
