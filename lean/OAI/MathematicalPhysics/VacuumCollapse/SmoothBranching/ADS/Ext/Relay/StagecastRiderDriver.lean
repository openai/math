module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.DawnHub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Curtain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Aim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Relay environment

Obtain the estimates and round profiling in `Stagecast.Truck`.
First pantry and scales; then estimates under motion; then getting
the guaranties; finally meeting the requirements at dawn and at
each step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
# Relay environment: pantry and its scales

For constructing the environment. In this part:
obtain absolute inequalities for annulus scales, small nominal
parameters for round profiling, and location at main and satellite.
All from preparation (`Province.Pantry`) together with
an ordinary smallness threshold, set independently of the stage.

-/

section
open ZoomCalc Stage Silo

open Ultra ZoomCalc.Cart
open scoped Matrix

namespace Province.Cargo

variable [Zoom]

theorem size_apply [GenericAPI.SizeTheory]
    {A I : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Finite I]
    {v : I → A} {r : K} (h : size v ≤ r) (i) : size (v i) ≤ r := by
  obtain ⟨h, h'⟩ := size_le_iff.mp h
  exact size_le_iff.mpr ⟨h, fun j => h' ⟨i, j⟩⟩

theorem band_eps {x} (hx : x ∈ Geod.Round.band) :
    |AxK.srad x - 3| ≤ 0.45 :=
  (show |AxK.srad x - 3| ≤ 0.01 from hx).trans (by norm_num)

theorem band_space {x} (hx : x ∈ Geod.Round.band) (i : Fin 3) :
    |x i.succ| ≤ 4 := by
  have b := (abs_le.mp (band_eps hx)).2
  have : |x i.succ| ≤ AxK.srad x := by
    have nn : ∀ j, 0 ≤ ksp x j * ksp x j := fun j => mul_self_nonneg _
    rw [AxK.srad, ← sq_le_sq₀ (abs_nonneg _) (K.sqrt_nonneg _),
      dotProduct, K.sq_sqrt (Finset.sum_nonneg (fun j _ => nn j)), sq_abs, sq]
    exact Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)
  karith [this, b]

end Province.Cargo

variable [Request] [Design] [Forecast] [Block]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory]

/-- Smallness threshold; components will be used independently. -/
def riderLimit : ℝ :=
  min 1e-100
    (min (min (T.Glide.Loop.L .main) (T.Glide.Loop.L .main)⁻¹)
      (min T.Glide.Cap.C⁻¹ (min roundC⁻¹ Geod.Round.offer.choose_spec.choose)))

omit [Aperture] [Vista] [T.Bridge.Outlook] [Bell] in
theorem riderLimit_pos [T.Glide.Loop.Layout] : 0 < riderLimit := by
  have h := T.Glide.Loop.Layout.L_pos .main
  exact lt_min (by norm_num) (lt_min (lt_min h (inv_pos.mpr h)) (lt_min
    (inv_pos.mpr (one_pos.trans_le T.Glide.Cap.one_le))
    (lt_min (inv_pos.mpr (one_pos.trans_le roundC_lower))
      Geod.Round.offer.choose_spec.choose_spec.pos)))

variable [AlmanacTables] [Zoom] [Desk] [Calendar]

namespace Province

def LateRate (p : Province) : Prop :=
  Calendar.dw = 1 ∨ ∀ x y,
    |p.hall.off x - p.hall.off y| ≤ season.pow (-(s 477 : ℝ)) * size (x-y)

structure Cargo (p : Province) : Prop extends p.Pantry where
  limit : p.hall.d ≤ K.real riderLimit
  rate : p.LateRate

namespace Cargo

variable {p : Province} (h : p.Cargo)
include h

theorem ceiling {r : ℝ} (hr : riderLimit ≤ r) :
    Calendar.scale ≤ K.real r :=
  h.d_eq ▸ h.limit.trans (K.real_strictMono.monotone hr)

theorem below {r : ℝ} (hr : riderLimit ≤ r⁻¹) :
    K.real r * Calendar.scale ≤ 1 := by
  have m := h.ceiling hr
  rw [map_inv₀] at m
  have hp := inv_pos.mp (Calendar.stamp_scale.pos.trans_le m)
  exact (le_inv_mul_iff₀ hp).mp (m.trans_eq (mul_one _).symm)

theorem small : K.real roundC * p.hall.d ≤ 1 :=
  h.d_eq.symm ▸ h.below (min_le_of_right_le
    (min_le_of_right_le (min_le_of_right_le (min_le_left ..))))

theorem tiny : Calendar.scale ≤ 1e-100 := by
  refine (h.ceiling (min_le_left ..)).trans ?_
  norm_num [map_ofNat, one_div]

theorem d_small : p.hall.d ≤ 1e-100 :=
  h.d_eq.symm ▸ h.tiny

theorem tinyPow {a : ℝ} (ha : 1 ≤ a) :
    season.pow a ≤ 1e-100 :=
  (season.anti ha).trans (season.one.trans_le h.tiny)

theorem absorb {a b : ℝ} {c : K}
    (hc : c ≤ 1e100) (ha : b + 1 ≤ a) :
    c * season.pow a ≤ season.pow b := by
  refine season.absorb ?_ ha
  calc
    _ ≤ 1e100 * 1e-100 := mul_le_mul hc h.tiny Calendar.stamp_scale.pos.le (by norm_num)
    _ ≤ 1 := by norm_num

theorem boost {m n : ℕ} {c : K}
    (hc : c ≤ 1e100) (ha : n < m) :
    c * p.hall.d ^ m ≤ p.hall.d ^ n := by
  rw [← h.pow_d, ← h.pow_d]
  exact h.absorb hc (by exact_mod_cast ha)

theorem service {g} (hg : Geod.Round.Profile season_mh p.hall.s (p.hall.d ^ s 295) g) :
    Geod.Round.Service (K.real roundC) season_mh p.hall.s (p.hall.d ^ s 295) g := by
  apply Geod.Round.offer.choose_spec.choose_spec.service _ hg
  refine ((season.anti (by price [])).trans_eq season.one).trans (h.ceiling ?_)
  exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right ..)))

theorem cap : K.real T.Glide.Cap.C * p.hall.d ≤ 1 :=
  h.d_eq.symm ▸ h.below (min_le_of_right_le (min_le_of_right_le (min_le_left ..)))

theorem offR :
    season.pow (0.951 * T.hVal) ≤ p.hall.ann.offR ∧ p.hall.ann.offR ≤ season.pow (0.949 * T.hVal) := by
  obtain ⟨_, he⟩ := h.echo
  have ⟨hl, hu⟩ := (he.off_main rfl).1
  let a := 0.95 * T.hVal
  have hp : 0 < season.pow a := season.pos a
  have hb : T.Glide.Cap.limit * Calendar.scale ≤ 1 :=
    h.d_eq ▸ h.cap
  constructor
  · have hc := one_pos.trans_le he.slim.constant
    have hd := (le_div_iff₀' hc).mpr hb
    refine ((season.anti (by dsimp [a]; price [])).trans_eq (season.add 1 a)).trans ?_
    rw [season.one]
    exact (le_div_iff₀ hp).mp (hd.trans hl)
  · exact ((div_le_iff₀ hp).mp hu).trans (season.absorb hb (by dsimp [a]; price []))

theorem short : p.hall.ann.len ≤ p.hall.h := by
  obtain ⟨_, he⟩ := h.echo
  rw [he.position.len, T.Glide.Belt.len, mul_comm, h.h_eq]
  exact season.absorb
    (h.below (min_le_of_right_le (min_le_of_left_le (min_le_right ..)))) (by price [])

theorem len :
    season.pow (1.0001 * T.hVal) ≤ p.hall.ann.len ∧
    p.hall.ann.len ≤ season.pow (0.9999 * T.hVal) := by
  obtain ⟨_, he⟩ := h.echo
  constructor
  · rw [he.position.len, T.Glide.Belt.len, mul_comm _ (K.real _)]
    refine ((season.anti (by price [])).trans_eq (season.add 1 T.DVal)).trans ?_
    rw [season.one]
    exact mul_le_mul_of_nonneg_right
      (h.ceiling (min_le_of_right_le (min_le_of_left_le (min_le_left ..))))
      (season.pos _).le
  · exact (h.short.trans_eq h.h_eq).trans (season.anti (by price []))

theorem quiet :
    p.hall.d ^ s 603 * 1000 ≤ p.hall.ann.a * p.hall.ann.quiet := by
  obtain ⟨_, he⟩ := h.echo
  rw [he.position.depth, ite_eq_left rfl, he.quiet, ← h.pow_d, mul_comm _ 1000]
  exact (h.absorb (by norm_num) (by price [])).trans_eq
    (season.add (1.9 * T.hVal) (s 580))

theorem rescale (x : K4) :
    |AxK.srad x - season.rad| = season.s * |p.hall.R x - 0.005| := by
  have hr : K.real ridgeR = 0.005 := by norm_num [ridgeR, map_ofNat]
  have hs : 0 < season.s := season.pos _
  rw [Hall.R, h.s_eq]
  conv => rhs; lhs; rw [← abs_of_pos hs]
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ hs.ne', T.Magnitude.rad,
    hr, ← sub_sub]
  rfl

theorem tiny_region {x} (hx : T.Bridge.Tiny season x) :
    |p.hall.R x - 0.005| ≤ 1e-14 ∧ |x 3| ≤ 0.1 := by
  constructor
  · have he := hx.1
    rw [h.rescale] at he
    exact ((le_of_mul_le_mul_left he (season.pos _)).trans
      (h.tinyPow (by price []))).trans (by norm_num)
  · exact (hx.2.trans (h.tinyPow (by price []))).trans (by norm_num)

theorem level_width :
    2 * p.hall.d ^ s 603 ≤ 0.1 * (p.hall.ann.a * p.hall.ann.wide) := by
  obtain ⟨_, he⟩ := h.echo
  have hr := he.regular
  have g : p.hall.ann.quiet ≤ p.hall.ann.wide := by
    karith [hr.quiet_small, hr.near_small, hr.quiet.pos]
  karith [pow_pos h.d_pos (s 603), h.quiet, hr.a.pos * g]

theorem level_tiny {x} (hx : p.hall.level x ≤ 0.1 * (p.hall.ann.a * p.hall.ann.wide)) :
    |p.hall.R x - 0.005| ≤ 1e-14 ∧ |x 3| ≤ 0.1 ∧ p.hall.off x ≤ -1 := by
  obtain ⟨_, hs, _⟩ := h.sector
  obtain ⟨he, h'⟩ := hs.main hx
  exact ⟨(h.tiny_region he).1, (h.tiny_region he).2, h'.trans (by norm_num)⟩

theorem main_tiny {x} (hx : p.hall.level x ≤ 2 * p.hall.d ^ s 603) :
    |p.hall.R x - 0.005| ≤ 1e-14 ∧ |x 3| ≤ 0.1 ∧ p.hall.off x ≤ -1 :=
  h.level_tiny (hx.trans h.level_width)

theorem quiet_tiny {x} (hx : p.hall.ann.Quiet (p.hall.ann.pitch x)) :
    |p.hall.R x - 0.005| ≤ 1e-14 ∧ |x 3| ≤ 0.1 ∧ p.hall.off x ≤ -1 := by
  obtain ⟨_, e⟩ := h.echo
  have r := e.regular
  apply h.level_tiny
  rw [Hall.level, T.Glide.Ann.level, T.Glide.Ann.x, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ r.a.pos.le
  karith [(abs_lt.mp hx).2, (abs_le.mp r.pdag).1, r.quiet_small, r.near_small, r.quiet.pos]

theorem satellite_tiny {x} (hx : -1 ≤ p.hall.off x) :
    |p.hall.R x - 0.005| ≤ 1e-14 ∧ |x 3| ≤ 0.1 := by
  obtain ⟨_, hs, _⟩ := h.sector
  exact h.tiny_region (hs.satellite hx).1

/-! ## Profile

Jet verification for Kerr proximity. Assume the metric matches venue
up to the small jet residual.
-/

theorem spin : Geod.Round.spin p.hall.s = season.spin := by
  rw [h.s_eq, Geod.Round.spin, T.Magnitude.spin, ← K.sqrt_real, map_ofNat]

theorem Far {x} (hx : Geod.Round.clear p.hall.s x) : T.Bridge.Far season x := by
  have sp : 0 < season.s := season.pos _
  have su : season.s ≤ 1e-100 := h.tinyPow (by price [])
  rw [T.Bridge.Far, h.rescale]
  rcases hx with hx | hx
  · change 0.001 ≤ |p.hall.R x - 0.005| at hx
    karith [sp, sp * hx, abs_nonneg (x 3)]
  · karith [su, hx, sp * abs_nonneg (p.hall.R x - 0.005)]

theorem spike_bound {x} (hx : x ∈ Geod.Round.band) {n : ℕ} (hn : n ≤ 3) :
    p.hall.d ^ s 649 +
      season.pow (1.999 * T.hVal) / (season.pow (1.001 * T.hVal) + |x 3|) ^ n ≤
    10 * season_mh ^ 1999 / (season_mh ^ 1001 + |x 3|) ^ n := by
  let t := season.pow (1.001 * T.hVal) + |x 3|
  have pt : 0 < t := add_pos_of_pos_of_nonneg (season.pos _) (abs_nonneg _)
  have ut : t ≤ 5 :=
    (add_le_add (h.tinyPow (by price [])) (band_space hx 2)).trans (by norm_num)
  have un := (pow_le_pow_left₀ pt.le ut n).trans (pow_le_pow_right₀ (by norm_num) hn)
  rw [season_mh, season.pow_nat, season.pow_nat,
    show T.hVal / 1000 * ((1999 : ℕ) : ℝ) = 1.999 * T.hVal by push_cast; karith,
    show T.hVal / 1000 * ((1001 : ℕ) : ℝ) = 1.001 * T.hVal by push_cast; karith,
    ← h.pow_d, le_div_iff₀ (pow_pos pt _), add_mul,
    div_mul_cancel₀ _ (pow_pos pt _).ne']
  have f : (t ^ n) * season.pow (s 649) ≤ season.pow (1.999 * T.hVal) :=
    h.absorb (un.trans (by norm_num)) (by price [])
  karith [f, season.pos (1.999 * T.hVal)]

def sharpWidth (x : K4) := season.s + |AxK.srad x - 3| + |x 3|

theorem sharp_bound {x : K4} {a b : ℝ} {n : ℕ}
    (hden : season.pow a ≤ 1e3 * (sharpWidth x) ^ n)
    (ht : b + a + 1 ≤ 2 * T.hVal - s 290)
    (hu : b + 1 ≤ s 649) :
    p.hall.d ^ s 649 + season.pow (2 * T.hVal - s 290) / (sharpWidth x) ^ n ≤ season.pow b := by
  have pp : 0 < sharpWidth x :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (season.pos _) (abs_nonneg _)) (abs_nonneg _)
  have e : 2 * (season.pow (2 * T.hVal - s 290) / (sharpWidth x) ^ n) ≤ season.pow b := by
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos pp _)]
    have f := h.absorb (c := 2000) (by norm_num) ht
    rw [season.add b a] at f
    karith [f, season.pos b * hden]
  rw [← h.pow_d]
  karith [e, h.absorb (c := 2) (by norm_num) hu]

theorem sharp_polar {x : K4} (hx : 0.09 ≤ |x 3|) {n : ℕ} (hn : n ≤ 2) :
    p.hall.d ^ s 649 + season.pow (2 * T.hVal - s 290) / (sharpWidth x) ^ n ≤ p.hall.s ^ 2 := by
  rw [h.s_eq, sq, ← season.add]
  apply h.sharp_bound (a := 0) _ (by price []) (by price [])
  rw [season.zero]
  have hd : 0.09 ≤ sharpWidth x :=
    hx.trans (le_add_of_nonneg_left (add_nonneg (season.pos _).le (abs_nonneg _)))
  have e : (0.09 : K) ^ 2 ≤ 0.09 ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  karith [e.trans (pow_le_pow_left₀ (by norm_num) hd _)]

theorem sharp_away {x : K4} {b : ℝ} {n : ℕ}
    (ht : b + T.sVal * n + 1 ≤ 2 * T.hVal - s 290)
    (hu : b + 1 ≤ s 649) :
    p.hall.d ^ s 649 + season.pow (2 * T.hVal - s 290) / (sharpWidth x) ^ n ≤ season.pow b := by
  apply h.sharp_bound _ ht hu
  rw [← season.pow_nat]
  have e : season.pow T.sVal ≤ sharpWidth x :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  exact (pow_le_pow_left₀ (season.pos _).le e _).trans
    (le_mul_of_one_le_left (pow_nonneg ((season.pos _).le.trans e) _) (by norm_num))

theorem profile [GenericAPI.SizeTheory] {g : Cloth K}
    (hb : Geod.Breathes g Geod.Round.band)
    (hs : ∀ x, (g x).IsSymm)
    (hj : ∀ x ∈ Geod.Round.band, ∀ n ≤ 3, ∀ v, size v ≤ 1 →
      size (iterZ n (g - KerrK.bl season.spin) x v) ≤
        p.hall.d ^ s 649 + size (iterZ n (p.venue - KerrK.bl season.spin) x v)) :
    Geod.Round.Profile season_mh p.hall.s (p.hall.d ^ s 295) g := by
  obtain ⟨_, e⟩ := h.view
  have sharp (x : K4) (hx : x ∈ Geod.Round.band) (hc : Geod.Round.clear p.hall.s x)
      (n : ℕ) (hn : n ≤ 3) (v) (hv : size v ≤ 1) :
      size (iterZ n (g - KerrK.bl (Geod.Round.spin p.hall.s)) x v) ≤
        p.hall.d ^ s 649 + season.pow (2 * T.hVal - s 290) / (sharpWidth x) ^ n := by
    rw [h.spin]
    refine (hj _ hx n hn v hv).trans ?_
    gcongr
    exact e.range.sharp (band_eps hx) (h.Far hc) n hn v (size_apply hv)
  constructor
  · exact season.pos _
  · rw [h.s_eq, season.mh_pow]
    exact season.anti (by price [])
  · rw [h.s_eq, season_mh, season.pow_nat]
    exact season.anti (by price [])
  · rw [← h.pow_d]
    exact season.anti (by price [])
  · rw [← h.pow_d, ← season.zero]
    exact season.anti (by price [])
  · exact hb
  · exact fun x _ => hs x
  · intro x hx n hn v hv
    rw [h.spin]
    refine (hj _ hx n hn v hv).trans (le_trans ?_ (h.spike_bound hx hn))
    gcongr
    exact (e.span rfl).through (band_eps hx) n hn v (size_apply hv)
  · intro x hx hc
    constructor
    · intro v hv
      refine (sharp x hx hc 1 (by decide) v hv).trans ?_
      conv => rhs; rw [h.s_eq, ← h.pow_d, ← season.add]
      exact h.sharp_away (by price []) (by price [])
    · intro v hv
      refine (sharp x hx hc 2 (by decide) v hv).trans ?_
      rw [← season.zero]
      exact h.sharp_away (by price []) (by price [])
  · intro x hx n hz hn v hv
    exact (sharp x hx (.inr hz) n (hn.trans (by decide)) v hv).trans (h.sharp_polar hz hn)

end Cargo
end Province
end

/-!
# Absolute estimates on metric errors under motion

For constructing the relay environment.

Work relative to a stationary axisymmetric reference. Given
a nomination, in particular the guarantee on drift, the metric
*error* is uniformly tiny through six orders. Here we check
absolute size and motion estimates for such an error,
taking care also of rotations and time translations.

-/

section
open ZoomCalc Stage Silo

open ZoomCalc.Cart
open scoped Matrix

namespace Wheels

variable [Zoom]

abbrev X := K × K4
abbrev M := KMat 4 4

/-- A field in parameter and spacetime that's absolutely bounded by
`e` through six orders. -/
structure Mild (f : X → M) (e : K) : Prop where
  nonneg : 0 ≤ e
  width : ∃ r, UniformZ r f
  bound (n : ℕ) : n ≤ 6 → ∀ x v, (∀ i, size (v i) ≤ 1) → size (iterZ n f x v) ≤ e

variable {f : X → M} {e : K} {n : ℕ}

theorem Mild.hol (h : Mild f e) (x) : HolAt f x :=
  h.width.elim fun _ m => m.holAt x

variable [GenericAPI.SizeTheory]

section Size
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem size_sub_le (a b : A) : size (a - b) ≤ size a + size b := by
  rw [sub_eq_add_neg, ← size_neg b]
  exact size_add_le ..

theorem size_triangle (a b c : A) : size (a - c) ≤ size (a - b) + size (b - c) :=
  (congrArg size (sub_add_sub_cancel a b c)).symm.trans_le (size_add_le ..)

theorem size_sum {I : Type} (s : Finset I) (y : I → A) :
    size (∑ i ∈ s, y i) ≤ ∑ i ∈ s, size (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, size_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (size_add_le ..).trans (by gcongr)

/-- Rescale to a unit test vector. -/
theorem unit {x : A} {r : K} (h : size x ≤ r) :
    ∃ y, size y ≤ 1 ∧ x = r • y := by
  rcases ((size_nonneg _).trans h).eq_or_lt with hr | hr
  · have e := size_eq_zero.mp (le_antisymm (h.trans_eq hr.symm) (size_nonneg _))
    exact ⟨0, size_zero.trans_le zero_le_one, by rw [smul_zero, e]⟩
  refine ⟨r⁻¹ • x, ?_, (smul_inv_smul₀ hr.ne' _).symm⟩
  rwa [size_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]

end Size

section Boxes

variable {v : K4} {m : M} {x : X} {r : K}

theorem box : size v ≤ r ↔ ∀ i, |v i| ≤ r :=
  ⟨fun h i => (size_le_iff.mp h).2 ⟨i, ()⟩,
   fun h => size_le_iff.mpr ⟨(abs_nonneg _).trans (h 0), fun i => h i.1⟩⟩

theorem matrix : size m ≤ r ↔ ∀ i j, |m i j| ≤ r :=
  ⟨fun h i j => (size_le_iff.mp h).2 ⟨i, j, ()⟩,
   fun h => size_le_iff.mpr ⟨(abs_nonneg _).trans (h 0 0), fun i => h i.1 i.2.1⟩⟩

theorem pair : size x ≤ r ↔ |x.1| ≤ r ∧ size x.2 ≤ r := by
  rw [size_le_iff, size_le_iff]
  constructor
  · exact fun ⟨a, h⟩ => ⟨h (.inl ()), a, fun i => h (.inr i)⟩
  · rintro ⟨h, a, g⟩
    exact ⟨a, fun | .inl _ => h | .inr i => g i⟩

end Boxes

namespace Mild

variable [ArcTheory]

theorem four (h : Mild f e) (hn : n ≤ 6) (x) {v : Fin n → X}
    (hv : ∀ i, size (v i) ≤ 4) :
    size (iterZ n f x v) ≤ 1e4 * e := by
  choose y hy m using fun i => unit (hv i)
  rw [funext m, (h.hol x).iterZ_dir_const_smul, size_smul, abs_of_pos (by positivity)]
  have c : (4 : K) ^ n ≤ 1e4 :=
    (pow_le_pow_right₀ (by norm_num) hn).trans (by norm_num)
  exact mul_le_mul c (h.bound n hn x y hy) (size_nonneg _) (by norm_num)

theorem one_small (h : Mild f e) (hn : n ≤ 6) (x) {v : Fin n → X}
    (i : Fin n) {r : K} (hi : size (v i) ≤ r) (hv : ∀ j, j ≠ i → size (v j) ≤ 4) :
    size (iterZ n f x v) ≤ r * (1e4 * e) := by
  obtain ⟨y, hy, m⟩ := unit hi
  have l := ((h.hol x).iterZMultilinear n).map_update_smul v i r y
  rw [← m, Function.update_eq_self] at l
  have hr := (size_nonneg _).trans hi
  rw [← (h.hol x).iterZMultilinear_apply, l, size_smul, abs_of_nonneg hr]
  refine mul_le_mul_of_nonneg_left (h.four hn _ fun j => ?_) hr
  by_cases g : j = i
  · rw [g, Function.update_self]
    exact hy.trans (by norm_num)
  · rw [Function.update_of_ne g]
    exact hv _ g

theorem swing (h : Mild f e) (hn : n ≤ 6) (x) {v w : Fin n → X} {r : K}
    (hv : ∀ i, size (v i) ≤ 4) (hw : ∀ i, size (w i) ≤ 4)
    (hd : ∀ i, size (v i - w i) ≤ r) (hr : 0 ≤ r) :
    size (iterZ n f x v - iterZ n f x w) ≤ 6 * (r * (1e4 * e)) := by
  have l := ((h.hol x).iterZMultilinear n).map_sub_map_piecewise v w Finset.univ
  simp only [HolAt.iterZMultilinear_apply, Finset.piecewise_univ, Finset.mem_univ, true_implies] at l
  rw [l]
  refine (size_sum ..).trans ((Finset.sum_le_sum
    (g := fun _ => r * (1e4 * e)) ?_).trans ?_)
  · intro i _
    apply h.one_small hn _ i
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      exact hd i
    · intro j g
      rw [ite_eq_right (Ne.symm g)]
      split
      · exact hv j
      · exact hw j
  · have := h.nonneg
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

variable [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem roll (h : Mild f e) (hn : n + 1 ≤ 6) {x y} {v : Fin n → X} {r : K}
    (hv : ∀ i, size (v i) ≤ 4) (hr : size (x - y) ≤ r) :
    size (iterZ n f x v - iterZ n f y v) ≤ r * (1e4 * e) := by
  let val (t : K) := iterZ n f (y + t • (x - y)) v
  let der (t : K) := iterZ (n + 1) f (y + t • (x - y)) (Fin.cons (x - y) v)
  have lifts : LiftsOn val (Set.Icc 0 1) := by
    obtain ⟨_, hw⟩ := h.width
    exact (hw.lifts.iterZ_local (fun a _ => ⟨Set.subset_univ _, hw.hol a⟩) n).comp
      (.pair (.add (.const _) (.smul .id (.const _))) (.const _)) (fun _ _ => ⟨trivial, trivial⟩)
  have deriv (t) : HasDifZ val t 1 (der t) := by
    simp only [der, iterZ_succ, Fin.cons_succ, Fin.cons_zero]
    apply (((h.hol _).holAt_iterZ_const n v).hasDifZ _).congr_line
    exact .of_forall fun z => by unfold val; rw [smul_eq_mul, mul_one, add_smul, add_assoc]
  apply matrix.mpr
  intro i j
  obtain ⟨t, _, eq⟩ := mean_valueZ zero_lt_one (lifts.entry i j)
    (f' := fun t => der t i j) (fun t _ => ((deriv t).apply i).apply j)
  simp only [val, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, mul_one] at eq
  rw [Matrix.sub_apply, eq]
  refine matrix.mp (h.one_small hn _ 0 ?_ ?_) i j
  · rwa [Fin.cons_zero]
  · intro i'
    cases i' using Fin.cases with
    | zero => simp
    | succ i' => rw [Fin.cons_succ]; exact fun _ => hv _

end Mild

/-! ## Tick and tuck -/

variable {a b c : M} {x : K4} {φ T p q : K}

omit [GenericAPI.SizeTheory] in
theorem sum4 {g : Fin 4 → K} (h : ∀ i, |g i| ≤ p) :
    |∑ i, g i| ≤ 4 * p := by
  simpa using (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

theorem mulMat (ha : size a ≤ p) (hb : size b ≤ q) :
    size (a * b) ≤ 4 * (p * q) := by
  apply matrix.mpr
  intro i j
  rw [Matrix.mul_apply]
  apply sum4
  intro k
  rw [abs_mul]
  exact mul_le_mul (matrix.mp ha i k) (matrix.mp hb k j)
    (abs_nonneg _) ((size_nonneg _).trans ha)

theorem trans (ha : size a ≤ p) : size aᵀ ≤ p :=
  matrix.mpr fun _ _ => matrix.mp ha _ _

theorem rotation (φ : K) : size (AxK.rotM φ) ≤ 1 := by
  apply matrix.mpr
  intro i j
  have z : |(0 : K)| ≤ 1 := by norm_num
  have u : |(1 : K)| ≤ 1 := by norm_num
  have sn := (abs_neg φ.sin).trans_le φ.abs_sin_le_one
  fin_cases i <;> fin_cases j <;>
    first | exact z | exact u | exact φ.abs_cos_le_one | exact φ.abs_sin_le_one | exact sn

variable [AxK.Theory]

theorem rotation_step (h : |φ| ≤ p) : size (AxK.rotM φ - 1) ≤ p := by
  apply matrix.mpr
  intro i j
  rw [← AxK.Theory.rotM_zero, Matrix.sub_apply]
  have c := (φ.abs_cos_sub_cos_le 0).trans ((congrArg _ (sub_zero φ)).trans_le h)
  have s' := (φ.abs_sin_sub_sin_le 0).trans ((congrArg _ (sub_zero φ)).trans_le h)
  have sn : |-φ.sin - -K.sin 0| ≤ p := by rwa [← neg_sub', abs_neg]
  have z (x : K) : |x - x| ≤ p := by
    rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans h
  fin_cases i <;> fin_cases j <;> first | exact z 0 | exact z 1 | exact c | exact s' | exact sn

theorem rot (φ : K) (hx : size x ≤ 1) : size (AxK.rot φ x) ≤ 4 := by
  rw [← AxK.Theory.rotM_mulVec, box]
  intro i
  apply le_trans (b := 4 * (1 * 1)) _ (by norm_num)
  rw [Matrix.mulVec, dotProduct]
  apply sum4
  intro j
  rw [abs_mul]
  exact mul_le_mul (matrix.mp (rotation φ) i j) (box.mp hx j) (abs_nonneg _) zero_le_one

theorem turn (h : |φ| ≤ p) (hx : ∀ i : Fin 3, |x i.succ| ≤ 4) :
    size (AxK.rot φ x - x) ≤ 16 * p := by
  have row (z : K) (i) : AxK.rotM z i 0 = if i = 0 then 1 else 0 := by
    fin_cases i <;> rfl
  have hz (i) : (AxK.rotM φ - 1) i 0 = 0 := by
    rw [← AxK.Theory.rotM_zero, Matrix.sub_apply, row, row, sub_self]
  have hp := (abs_nonneg _).trans h
  have m := rotation_step h
  rw [← AxK.Theory.rotM_mulVec,
    show AxK.rotM φ *ᵥ x - x = (AxK.rotM φ - 1) *ᵥ x by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec],
    box, show 16 * p = 4 * (p * 4) by karith]
  intro i
  rw [Matrix.mulVec, dotProduct]
  apply sum4
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [hz, zero_mul, abs_zero]
    exact mul_nonneg hp (by norm_num)
  | succ j =>
    rw [abs_mul]
    exact mul_le_mul (matrix.mp m i j.succ) (hx j) (abs_nonneg _) hp

theorem ticket (h : |φ| ≤ p) (ht : |T| ≤ p)
    (hx : x ∈ Geod.Round.band) : size (tick φ T x - x) ≤ 17 * p := by
  rw [tick, AxK.Theory.shiftT_eq_add_smul, add_sub_right_comm]
  have dt : size AxK.dt ≤ 1 := by
    rw [box, AxK.Theory.dt_eq]
    intro i
    rw [Pi.single_apply]
    split <;> norm_num
  refine (size_add_le ..).trans ?_
  rw [size_smul]
  karith [turn h (Province.Cargo.band_space hx), ht, abs_nonneg T * dt]

theorem tug (h : |φ| ≤ p) (ha : size a ≤ q) :
    size ((AxK.rotM φ)ᵀ * a * AxK.rotM φ - a) ≤ 20 * q * p := by
  let R := AxK.rotM φ
  have m := rotation_step h
  have alg : Rᵀ * a * R - a = (R - 1)ᵀ * a * R + a * (R - 1) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, one_mul, sub_mul, mul_sub, mul_one,
      sub_add_sub_cancel]
  rw [alg]
  exact (size_add_le ..).trans
    ((add_le_add (mulMat (mulMat (trans m) ha) (rotation φ)) (mulMat ha m)).trans (by karith))

omit [AxK.Theory] in
theorem price_of_small
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {v : A} (hv : size v ≤ 1) : Price 0 v := by
  rw [← price_size]
  apply Price.of_mon
  rwa [mon_zero, abs_of_nonneg (size_nonneg _)]

theorem pre_tick {g : K4 → M} {w} (h : UniformZ w g) (φ T) :
    UniformZ w (fun x => g (tick φ T x)) := by
  simp only [tick, AxK.Theory.shiftT_eq_add_smul, ← AxK.Theory.rotM_mulVec]
  apply (h.translate _).pre_linear (Matrix.mulVecLin _)
  intro y hy
  have pr := price_of_small (rotation φ)
  change High w (_ *ᵥ y)
  refine high_pi_iff.mpr fun i => ?_
  rw [Matrix.mulVec, dotProduct]
  exact .sum fun j _ => (((pr.apply i).apply j).mul_high (hy.apply j)).mono (zero_add w).ge

def grab (φ : K) : M →ₗ[K] M :=
  (LinearMap.mulRight K (AxK.rotM φ)).comp (LinearMap.mulLeft K (AxK.rotM φ)ᵀ)

theorem tucked {g : K4 → M} {w} (h : UniformZ w g) (φ T) :
    UniformZ w (tuck φ T g) :=
  (pre_tick h φ T).linear' (grab φ)

omit [GenericAPI.SizeTheory] in
theorem tuck_zero (g : K4 → M) : tuck 0 0 g = g := by
  funext y
  rw [tuck, tick, AxK.Theory.rot_zero, AxK.Theory.shiftT_zero, AxK.Theory.rotM_zero,
    Matrix.transpose_one, one_mul, mul_one]

namespace Mild
variable [ArcTheory]

theorem tuck_iter (h : Mild f e) (n : ℕ) (s φ T x v) :
    iterZ n (tuck φ T (fun y => f (s, y))) x v =
      grab φ (iterZ n f (s, tick φ T x) (fun i => (0, AxK.rot φ (v i)))) := by
  obtain ⟨_, hw⟩ := h.width
  refine ((pre_tick (hw.fix_fst s) φ T).holAt x |>.iterZ_linear (grab φ) n v).trans ?_
  congr 1
  refine iterZ_change (P := fun x => (s, tick φ T x)) ?_ f x
  intro i y z
  apply Prod.ext
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd, tick, AxK.Theory.shiftT_eq_add_smul,
      ← AxK.Theory.rotM_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
    exact add_right_comm ..

theorem tuck_bound (h : Mild f e) (hn : n ≤ 6) (s φ T x)
    {v} (hv : ∀ i : Fin n, size (v i) ≤ 1) :
    size (iterZ n (tuck φ T (fun y => f (s, y))) x v) ≤ 2e5 * e := by
  rw [h.tuck_iter]
  refine (mulMat (mulMat (trans (rotation φ)) (h.four hn _ ?_)) (rotation φ)).trans
    (by karith [h.nonneg])
  exact fun i => pair.mpr ⟨by norm_num, rot φ (hv i)⟩

theorem motion [TransferTheory] [FilterTheory] [IntegrationTheory]
    (h : Mild f e) (hn : n ≤ 5)
    {s s' : K} (hs : |s'-s| ≤ p) (hp : |φ| ≤ p) (ht : |T| ≤ p)
    (hx : x ∈ Geod.Round.band)
    {v} (hv : ∀ i : Fin n, size (v i) ≤ 1) :
    size (iterZ n (fun y => f (s, y)) x v -
      iterZ n (tuck φ T (fun y => f (s', y))) x v) ≤ 2e6 * e * p := by
  let y : X := (s, x)
  let z : X := (s', tick φ T x)
  let u : Fin n → X := fun i => (0, v i)
  let w : Fin n → X := fun i => (0, AxK.rot φ (v i))
  have plain : iterZ n (fun y => f (s, y)) x v = iterZ n f y u := by
    refine iterZ_change (P := fun x => (s, x)) ?_ f x
    intro i x t
    unfold u
    ext <;> simp
  have nn := (abs_nonneg _).trans hp
  have step : size (z - y) ≤ 17 * p :=
    pair.mpr ⟨hs.trans (by karith [nn]), ticket hp ht hx⟩
  have bu i : size (u i) ≤ 4 :=
    pair.mpr ⟨by norm_num [u], (hv i).trans (by norm_num)⟩
  have bw i : size (w i) ≤ 4 :=
    pair.mpr ⟨by norm_num [w], rot φ (hv i)⟩
  have walk i : size (w i - u i) ≤ 16 * p := by
    apply pair.mpr
    constructor
    · simpa [w, u] using (show 0 ≤ 16 * p by positivity)
    · exact turn hp (fun _ => (box.mp (hv i) _).trans (by norm_num))
  have hn' : n ≤ 6 := hn.trans (by decide)
  rw [plain, h.tuck_iter, ← size_neg, neg_sub]
  refine (size_triangle _ (iterZ n f z w) _).trans ?_
  refine ((add_le_add
    (tug hp (h.four hn' z bw))
    ((size_triangle _ (iterZ n f y w) _).trans
      (add_le_add (h.roll (by omega) bw step)
        (h.swing hn' y bw bu walk (by positivity))))).trans ?_)
  karith [h.nonneg * nn]

end Mild
end Wheels
end

/-!
# Relay environment: returning jet bounds

Construction of `Province.Depot` from preparation with small scale.

We subtract the fixed reference venue; even the pulled
metric amounts to the reference plus pulled error, by the
symmetries. Thus pulls, differences, motion can use
`Wheels.Mild`. Near the annulus we know how the repaired metric
differs from the venue; this also gives estimates with
annulus metric as reference there. Lastly apply the scale
comparison for round profiling.
-/

section
open ZoomCalc Stage Silo

open Ultra ZoomCalc.Cart
open scoped Matrix

variable [Request] [Design] [Forecast] [Block]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory]

namespace Province

variable [AlmanacTables] [Zoom] [Desk] [Calendar]

open Wheels

namespace Cargo
variable {p : Province} {g : K → Cloth K} {w : ℝ}

/-- Nomination error. -/
def diff (p : Province) (g : K → Cloth K) : X → Wheels.M :=
  fun y => g y.1 y.2 - p.venue y.2

variable (h : p.Cargo)
include h

theorem width : UniformZ (Calendar.dw * s 579.75) p.venue := by
  obtain ⟨_, e⟩ := h.view
  exact e.firm.width

theorem err : p.hall.err = p.hall.d ^ s 650 := by
  rw [Hall.err, ite_eq_left h.lane]

theorem eps : 0 < p.hall.err :=
  h.err.symm ▸ pow_pos h.d_pos _

theorem taut : Taut (Calendar.dw * s 579.75) p.hall p.venue (fun _ => p.venue) := by
  obtain ⟨_, e⟩ := h.view
  refine ⟨h.width.pre_snd, fun _ => e.firm.symm, ?_, fun _ _ _ => rfl⟩
  intro n hn x v hv hv' i j
  simp only [sub_self, iterZ_const_zero, Matrix.zero_apply, abs_zero]
  exact h.eps.le

theorem absorbs {c : K} (hc : c ≤ 1e100) :
    c * p.hall.err ≤ p.hall.d ^ s 649 := by
  rw [h.err]
  exact h.boost hc (by eprice [])

theorem quiet_band {x} (hx : |p.hall.level x| ≤ p.hall.d ^ s 603) :
    ∀ᶠ y in nhdsZ x, |p.hall.level y| ≤ p.hall.ann.a * p.hall.ann.quiet / 3 := by
  obtain ⟨_, e⟩ := h.echo
  have r := e.regular
  let d := p.hall.ann.quiet / 8
  let b := d * p.hall.ann.len / 100
  have hb : 0 < b := div_pos (mul_pos (div_pos r.quiet.pos (by norm_num)) r.len.pos) (by norm_num)
  obtain ⟨q, hq⟩ := exists_low hb.ne'
  filter_upwards [disc_mem_nhdsZ q] with y hy
  · have step (i) : |y i - x i| ≤ b :=
      (((mem_disc.mp hy).apply i).abs_lt hq).le.trans_eq (abs_of_pos hb)
    have k : |p.hall.ann.pitch y - p.hall.ann.pitch x| ≤ d :=
      (r.pitch_lip y x b step).trans
        ((div_le_iff₀ r.len.pos).mpr (by dsimp [b]; karith))
    have l : |p.hall.level y - p.hall.level x| ≤ p.hall.ann.a * d := by
      unfold Hall.level T.Glide.Ann.level T.Glide.Ann.x
      rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos r.a.pos]
      exact mul_le_mul_of_nonneg_left k r.a.pos.le
    dsimp [d] at l
    karith [hx, l, h.quiet, r.a.pos * r.quiet.pos, abs_sub_abs_le_abs_sub (p.hall.level y) (p.hall.level x)]

variable [GenericAPI.SizeTheory]

theorem mild_of (hw : UniformZ w (Function.uncurry g))
    {b} (hb : Drift p.venue g b) (hb' : b ≤ p.hall.err) :
    Mild (diff p g) p.hall.err := by
  refine ⟨h.eps.le, ⟨_, (hw.mono' (le_max_left ..)).sub'
    ((h.width.mono' (le_max_right ..)).pre_snd)⟩, ?_⟩
  intro n hn x v hv
  apply matrix.mpr
  exact fun i j => (hb _ hn x v (fun k => (pair.mp (hv k)).1)
    (fun k => box.mp (pair.mp (hv k)).2) i j).trans hb'

theorem mild (hg : Taut w p.hall p.venue g) : Mild (diff p g) p.hall.err :=
  h.mild_of hg.width hg.drift le_rfl

variable [ArcTheory]

theorem near (hg : Taut w p.hall p.venue g) (vx : K × K4)
    (hx : |p.hall.level vx.2| ≤ p.hall.d ^ s 603)
    (n : ℕ) (hn : n ≤ 6) (hs : Fin n → K × K4) (hs' : ∀ i, size (hs i) ≤ 1) :
    size (iterZ n (fun z : K × K4 => g z.1 z.2 - p.hall.ann.gCart z.2) vx hs) ≤ p.hall.d ^ s 649 := by
  obtain ⟨_, b⟩ := h.budget
  let r := fun _ : K => repairK p.hall.ann p.venue
  have m : Mild (diff p r) p.hall.err :=
    h.mild_of b.width.pre_snd b.drift (by karith [h.eps])
  have k := h.mild hg
  have eq : ∀ᶠ z in nhdsZ vx,
      g z.1 z.2 - p.hall.ann.gCart z.2 = diff p g z - diff p r z := by
    filter_upwards [LimZ.id.snd.tendsto.eventually (h.quiet_band hx)] with z hz
    rw [← b.central z.2 hz, diff, diff, sub_sub_sub_cancel_right]
  rw [iterZ_congr eq, (k.hol vx).iterZ_sub (m.hol vx)]
  exact (size_sub_le ..).trans
    ((add_le_add (k.bound _ hn _ _ hs') (m.bound _ hn _ _ hs')).trans
      ((two_mul _).symm.trans_le (h.absorbs (by norm_num))))

omit h [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory] in
theorem jet_change {y z} (a : Event p 0 y w) (hc : Change y z) (v) :
    Geod.Round.jetClose (y.nom v) (z.nom v) (mon (y.slip.x * y.slip.page.v 220)) := by
  intro x _ j hj t ht
  have u : UniformZ (y.slip.x * c 99) (y.nom v - z.nom v) :=
    ((a.taut.width.mono' (a.width.trans (by eprice [y.slip.pos]))).fix_fst v).sub'
      (hc.width.fix_fst v)
  have b := price_size.mpr ((u.hol x).price_iterZ_disc'
    (fun _ _ => hc.price v _) mem_disc_self j (price_of_small ht))
  exact (le_abs_self _).trans ((b.high (by eprice [y.slip.pos, hj])).abs_lt_mon.le)

variable [AxK.Theory]

omit [GenericAPI.SizeTheory] [ArcTheory] in
theorem invariant (φ T) : tuck φ T p.venue = p.venue := by
  have rot : (AxK.rotM φ)ᵀ * AxK.rotM φ = 1 := by
    rw [AxK.Theory.transpose_rotM, ← AxK.Theory.rotM_add, neg_add_cancel, AxK.Theory.rotM_zero]
  funext x
  rw [tuck, tick, (h.toric _).time, (h.toric _).axial, ← mul_assoc, ← mul_assoc, rot, one_mul,
    mul_assoc, rot, mul_one]

omit [ArcTheory] [GenericAPI.SizeTheory] in
theorem tuck_diff (g) (v φ T) :
    tuck φ T (fun x => diff p g (v, x)) =
      tuck φ T (g v) - p.venue := by
  funext x
  rw [Pi.sub_apply, ← h.invariant φ T, tuck, tuck, tuck, diff, mul_sub, sub_mul]

theorem bound (hg : Taut w p.hall p.venue g) (v φ T x)
    {n} (hn : n ≤ 6) (t) (ht : size t ≤ 1) :
    size (iterZ n (tuck φ T (g v) - p.venue) x t) ≤ 2e5 * p.hall.err := by
  rw [← h.tuck_diff]
  exact (h.mild hg).tuck_bound hn v φ T x (size_apply ht)

omit [ArcTheory] in
theorem hol (hg : Taut w p.hall p.venue g) (v φ T x) :
    HolAt (tuck φ T (g v) - p.venue) x :=
  ((tucked (hg.width.fix_fst v) φ T).holAt x).sub (h.width.holAt x)

theorem offset (hg : Taut w p.hall p.venue g) (v φ T) {f : Cloth K} {x}
    (hf : HolAt (p.venue + f) x)
    {n} (hn : n ≤ 6) (t) (ht : size t ≤ 1) :
    size (iterZ n (tuck φ T (g v) + f) x t) ≤
      2e5 * p.hall.err + size (iterZ n (p.venue + f) x t) := by
  rw [show tuck φ T (g v) + f =
    fun y => (tuck φ T (g v) - p.venue) y + (p.venue + f) y by
      funext y
      rw [Pi.add_apply, Pi.sub_apply, Pi.add_apply, ← add_assoc, sub_add_cancel],
    (h.hol hg v φ T x).iterZ_add hf]
  exact (size_add_le ..).trans (by gcongr; exact h.bound hg v φ T x hn t ht)

theorem coarse (hg : Taut w p.hall p.venue g) (v x)
    (n : ℕ) (hn : n ≤ 6) (t) (ht : size t ≤ 1) :
    size (iterZ n (g v) x t) ≤ (p.hall.d ^ s 650)⁻¹ := by
  have b := h.offset hg v 0 0 (f := 0) (x := x)
    (by rw [add_zero]; exact h.width.holAt x) hn t ht
  rw [tuck_zero, add_zero, add_zero] at b
  obtain ⟨_, e⟩ := h.view
  have c := e.coarse x n (hn.trans (by decide)) t (size_apply ht)
  rw [ite_eq_left rfl] at c
  refine b.trans ((add_le_add_right c _).trans ?_)
  rw [h.err, ← h.pow_d]
  have neg : ∀ a, (season.pow a)⁻¹ = season.pow (-a) := fun a =>
    inv_eq_of_mul_eq_one_right (by rw [← season.add, add_neg_cancel, season.zero])
  rw [neg]
  have m : 2e5 * season.pow (s 650) ≤ season.pow (-(s 580 : ℝ)) :=
    h.absorb (by norm_num) (by eprice [])
  exact (add_le_add_left m _).trans
    ((two_mul _).symm.trans_le (h.absorb (by norm_num) (by eprice [])))

theorem compare {g' : K → Cloth K} {w'}
    (hg : Taut w p.hall p.venue g) (hg' : Taut w' p.hall p.venue g')
    (v v' φ T n x t) :
    iterZ n (g v - tuck φ T (g' v')) x t =
      iterZ n (g v - p.venue) x t -
      iterZ n (tuck φ T (g' v') - p.venue) x t := by
  have k := h.hol hg v 0 0 x
  rw [tuck_zero] at k
  rw [← k.iterZ_sub (h.hol hg' v' φ T x)]
  exact congrArg (fun f => iterZ n f x t) (sub_sub_sub_cancel_right _ _ _).symm

theorem jet_pull {g' : K → Cloth K} {w'}
    (hg : Taut w p.hall p.venue g) (hg' : Taut w' p.hall p.venue g') (v v' φ T) :
    Geod.Round.jetClose (g v) (tuck φ T (g' v')) (p.hall.d ^ s 649) := by
  intro x _ j hj t ht
  have hn : j ≤ 6 := hj.trans (by decide)
  rw [h.compare hg hg', ← tuck_zero (g v)]
  refine ((size_sub_le ..).trans (add_le_add
    (h.bound hg v 0 0 x hn t ht)
    (h.bound hg' v' φ T x hn t ht))).trans ?_
  rw [← add_mul]
  exact h.absorbs (by norm_num)

theorem jet_roll [TransferTheory] [FilterTheory] [IntegrationTheory]
    (hg : Taut w p.hall p.venue g) {v v' φ T δ}
    (hv : |v'-v| ≤ δ) (hp : |φ| ≤ δ) (ht : |T| ≤ δ) :
    Geod.Round.jetClose (g v) (tuck φ T (g v')) (p.hall.d ^ s 649 * δ) := by
  intro x hx j hj t b
  rw [h.compare hg hg, ← h.tuck_diff]
  exact ((h.mild hg).motion (hj.trans (by decide)) hv hp ht hx (size_apply b)).trans
    (mul_le_mul_of_nonneg_right (h.absorbs (by norm_num)) ((abs_nonneg _).trans hv))

theorem round_pull (hg : Taut w p.hall p.venue g)
    (hk : ∀ x ∈ Geod.Round.band, HolAt (KerrK.bl season.spin) x)
    (v φ T) :
    Geod.Round.Profile season_mh p.hall.s (p.hall.d ^ s 295) (tuck φ T (g v)) := by
  apply h.profile
  · have b := tucked (hg.width.fix_fst v) φ T
    exact ⟨w, b.lifts.restrict _, fun x _ => b.hol x⟩
  · intro x
    rw [Matrix.IsSymm, tuck, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (hg.symm _ _).eq, mul_assoc]
  · intro x hx n hn t ht
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact (h.offset hg v φ T ((h.width.holAt x).add (hk _ hx).neg)
      (hn.trans (by decide)) t ht).trans (add_le_add_left (h.absorbs (by norm_num)) _)

omit [AxK.Theory] in
theorem off_near {x y} (hx : size (x-y) ≤ p.hall.d ^ s 760) :
    |p.hall.off x - p.hall.off y| ≤ 0.01 := by
  rw [← h.pow_d] at hx
  rcases h.rate with dw|lip
  · have hp : Price (s 760) (season.pow (s 760)) := by
      have b := (Calendar.read_power (s 760)).2.exactPrice.price
      rw [dw, one_mul] at b
      exact b
    have k : Price (s 760) (x-y) := price_size.mp (hp.of_abs_le
      (by rwa [abs_of_nonneg (size_nonneg _), abs_of_pos (season.pos _)]))
    obtain ⟨_, exc⟩ := h.exclusion
    have hi := exc.width.high_sub exc.price (k.high (by price [] : (s 759 : ℝ) < s 760))
    have lo : Low 0 (0.01 : K) := by
      have lo := (ExactPrice.real (by norm_num : (0.01 : ℝ) ≠ 0)).low
      norm_num [map_ofNat] at lo ⊢
      exact lo
    exact ((hi.mono (by rw [dw]; price [])).abs_lt lo).le.trans (by norm_num)
  · refine ((lip x y).trans (mul_le_mul_of_nonneg_left hx (season.pos _).le)).trans ?_
    rw [← season.add]
    exact (h.tinyPow (by price [])).trans (by norm_num)

theorem depot [TransferTheory] [FilterTheory] [IntegrationTheory]
    (hk : ∀ x ∈ Geod.Round.band, HolAt (KerrK.bl season.spin) x) : p.Depot where
  toPantry := h.toPantry
  d_small := h.d_small
  quiet := h.quiet
  small := h.small
  taut := h.taut
  tuck := h.invariant
  offR := h.offR
  len := h.len
  short := h.short
  off_near := h.off_near
  cap := h.cap
  main_tiny' := h.main_tiny
  quiet_tiny := h.quiet_tiny
  satellite_tiny := h.satellite_tiny
  round hg v := by simpa only [tuck_zero] using h.round_pull hg hk v 0 0
  round_pull hg := h.round_pull hg hk
  service hp := h.service hp
  jet hg hg' v v' := by simpa only [tuck_zero] using h.jet_pull hg hg' v v' 0 0
  jet_pull hg hg' := h.jet_pull hg hg'
  jet_roll hg _ _ _ _ _ hv hp ht _ := h.jet_roll hg hv hp ht
  jet_sway hg _ _ _ hv _ := by
    have nn := (abs_nonneg _).trans hv
    simpa only [tuck_zero] using
      h.jet_roll hg hv (abs_zero.trans_le nn) (abs_zero.trans_le nn)
  jet_change a _ hc := jet_change a hc
  coarse hg := h.coarse hg
  near hg := h.near hg

end Cargo

end Province

/-! ## Rider registration

These conditions are enough; no references to particular years here.
Calls with the abstract parameters may use the Trust contract.
See `DawnCordial`, `Cordial` for proof obligations for running.
-/

variable [Margin]

@[instance_reducible] def riderPackage : Rider where
  admits p := p.Depot ∧ p.hall.d ≤ K.real Margin.ceiling

attribute [local instance] riderPackage

theorem riderTrust : Province.Trust where
  trusted h := h.admits

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.riderPackage SmoothBranching.ADS.Ext.Relay.riderTrust

/-!
# Meeting the conditions for the relay environment

Applicable on the main lane. We have to populate
`Province.OK` at dawn and in each step scenario on that
lane (`DawnCordial` and `Cordial`). Contracts from preparation
of the annulus and formulation of dawn/step conditions provide
`Pantry`. To permit `Cargo`, we request that the underlying
world has been taken at sufficiently small scale; the request is
then met on the actual lanes.
-/

section
open ZoomCalc Stage Silo

open Ultra ZoomCalc.Cart
open scoped Matrix

variable [Request] [Design] [Forecast] [Block]

theorem season_photon [Zoom] [Desk] [Calendar] :
    K.of (Calendar.visit photonWidth) = season.s :=
  ((season.read T.sVal).congr (.of_forall (Real.rpow_sub Calendar.visit_d_pos _ _))).of_eq

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory]

open Desk
variable [Margin]

/-- Scale ceiling imposed even for a late scenario. -/
def riderCheck (p : Input) : Prop :=
  letI : UIdx := p.world
  d ≤ min riderLimit Margin.ceiling

stage_ok riderCheck

section
omit [Aperture] [Vista] [T.Bridge.Outlook] [Bell]
variable [T.Glide.Loop.Layout]

theorem riderCheck_ev : Ev (d ≤ min riderLimit Margin.ceiling) := by
  filter_upwards [little_one_iff.mpr d_small (lt_min riderLimit_pos Margin.pos)] with u hu
  simpa only [abs_one, mul_one, abs_of_pos d_pos] using hu

variable [Script] [Play]

theorem riderCheckMain [MainEnv] : riderCheck.Main where
  done := riderCheck_ev.mono fun h _ _ => h

theorem riderCheckDisk [DiskEnv] : riderCheck.Disk where
  done _ := riderCheck_ev.mono fun h _ _ => h

end

attribute [local instance] riderPackage

variable [GenericAPI.SizeTheory] [ArcTheory] [AxK.Theory] [TransferTheory]
  [FilterTheory] [IntegrationTheory] [KerrK.Theory]

theorem Province.Pantry.ok [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province}
    (h : p.Pantry) (hc : Desk.Compact) (hm : Calendar.lane = .main) (h' : Conditions p.hall)
    (ht : Ev (Calendar.visit d ≤ min riderLimit Margin.ceiling)) (rate : p.LateRate) :
    p.OK := by
  have bound (a) (ha : min riderLimit Margin.ceiling ≤ a) : p.hall.d ≤ K.real a :=
    h.d_eq.symm ▸ Calendar.scale_read.le (.real _) (ht.mono fun h => h.trans ha)
  have hcargo : p.Cargo := ⟨h, bound _ (min_le_left ..), rate⟩
  refine ⟨hc, h', hm, fun _ => ?_, hcargo.depot ?_, bound _ (min_le_right ..)⟩
  · refine le_trans ?_ hcargo.quiet
    rw [← h.pow_d, ← h.pow_d]
    exact mul_le_mul_of_nonneg_right (season.anti (by price [])) (by norm_num)
  · have hs : 0 < season.s := season.pos _
    have hs' : season.s ≤ 1e-100 := hcargo.tinyPow (by price [])
    have spin : |season.spin| ≤ 1 / 2 := by
      rw [T.Magnitude.spin, abs_div, abs_mul, abs_of_pos hs]
      have hr : |K.real (Real.sqrt 3)| ≤ 2 := by
        rw [abs_le]
        have hh := K.real_strictMono.monotone (show Real.sqrt 3 ≤ 2 from
          (Real.sqrt_le_iff.mpr (by norm_num)))
        rw [map_ofNat] at hh
        have hl := K.real_strictMono.monotone (Real.sqrt_nonneg 3)
        rw [map_zero] at hl
        exact ⟨(by norm_num : (-2 : K) ≤ 0).trans hl, hh⟩
      refine (div_le_div_of_nonneg_right (mul_le_mul hr hs' hs.le (by norm_num)) (abs_nonneg _)).trans ?_
      norm_num
    intro x hx
    exact HolAt.comp (f := fun x => (season.spin, x)) (g := Function.uncurry KerrK.bl)
      ⟨0, KerrK.hol_bl spin (by linarith only [(abs_le.mp (Cargo.band_eps hx)).1])⟩
      ((HolAt.const _).pair HolAt.id)

variable [Room.Station.Backdrop] [T.Glide.Early]

theorem riderDawn [AirTheory] [Warden.DawnHub] [T.Bridge.Dawn]
    [T.Glide.Loop.Layout] [T.Glide.Early.Echo] [T.Glide.Early.More] :
    DawnCordial where
  ok := by
    let := Dawn.desk .main
    let := Dawn.calendar .main
    let := AlmanacTables.dummy
    have hs : season = .base := by
      change T.Magnitude.mk _ = T.Magnitude.mk mon
      refine congrArg _ (funext fun t => ?_)
      exact ((Reads.mon t).congr (.of_forall (stepR_eq t))).of_eq
    have dw : Calendar.dw = 1 :=
      letI := Dawn.fallback
      Calendar.dw_early (Play.desk_not_late .main 0)
    refine Province.Pantry.ok ?_ (Dawn.compact .main) rfl AirTheory.dawn riderCheck_ev (.inl dw)
    refine
      ⟨rfl, season_photon, rfl, Calendar.read_mass.of_eq,
        ite_eq_left rfl, rfl, ite_eq_left rfl, ?_, ?_, ?_, ?_, ⟨_, Warden.DawnHub.budget⟩, ?_⟩
    · rw [hs, dw]
      rw [← show T.Bridge.axle .main = 1 from ite_eq_left rfl]
      exact ⟨_, T.Bridge.Outlook.view .main⟩
    · rw [dw, one_mul]
      exact ⟨_, T.Bridge.Outlook.exclusion⟩
    · rw [hs]
      exact ⟨_, T.Bridge.Dawn.sector, rfl⟩
    · rw [hs, dw, one_mul]
      exact ⟨_, T.Glide.Early.Echo.dawn⟩
    · rw [hs]
      exact T.Glide.Early.More.bow

variable [AlmanacTables] [Script]

theorem riderStep [FrontTheory] [Warden.Entry] [T.Bridge.Curtain] [T.Bridge.Survey]
    [T.Bridge.Switch] [T.Glide.Echo] [T.Glide.Aim] [riderCheck.Read] : Cordial where
  ok := by
    intro _ _ _ _
    let := Scenario.calendar
    intro hm
    refine Province.Pantry.ok ?_ inferInstance hm FrontTheory.conditions
      (Scenario.good.mono fun h => riderCheck.Read.get _ h) (.inr T.Bridge.Switch.lip)
    refine
      ⟨rfl, season_photon, rfl, Calendar.read_mass.of_eq,
        ite_eq_left hm, hm, ite_eq_left hm, ?_, ⟨_, T.Bridge.Survey.exclusion⟩,
        ⟨_, T.Bridge.Curtain.sector hm, rfl⟩, ?_, ⟨_, Warden.Entry.budget⟩,
        T.Glide.Aim.bow hm⟩
    · rw [← show T.Bridge.nowAxle = 1 from ite_eq_left hm, ← hm]
      exact ⟨_, T.Bridge.Survey.view⟩
    · have he : Calendar.dw * T.Glide.annWidth Scenario.lane = Scenario.spineWidth := by
        by_cases h : Late
        · rw [Calendar.dw_late h, zero_mul, Scenario.spineWidth, ite_eq_left h]
        · rw [Calendar.dw_early h, one_mul, Scenario.spineWidth, ite_eq_right h]
      rw [← hm, he]
      exact ⟨_, T.Glide.Echo.holds⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.riderCheckMain
  SmoothBranching.ADS.Ext.Relay.riderCheckDisk SmoothBranching.ADS.Ext.Relay.riderDawn SmoothBranching.ADS.Ext.Relay.riderStep

/-! ## Initialization clearance from the relay environment -/

section
open ZoomCalc Stage Silo

open Ultra ZoomCalc.Cart
open scoped Matrix

variable [Request] [Design] [Forecast] [Block]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory]

open Room.Zones

variable [Margin] [Rider] [Province.Trust]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

namespace Province.OK
variable {p : Province} (h : p.OK)
include h

theorem ann_reg : p.hall.ann.Regular (s 610) := by
  obtain ⟨_, he⟩ := h.depot.echo
  apply he.regular.mono
  rcases Calendar.dw_cases with h | ⟨h, _⟩
  · rw [h, zero_mul]
    positivity
  · rw [h, one_mul, T.Glide.annWidth]
    price []

variable (y : Slip)

theorem hush_stable [ArcTheory] {x} (hx : x ∈ (hush p.hall y).away) :
    disc (s 650) x ⊆ (hush p.hall y).away := by
  intro z hz
  change High (s 650) (z - x) at hz
  have e : High (s 640) (p.hall.level z - p.hall.level x) :=
    D.Door.high_level h.ann_reg (hz.mono (by price []))
  constructor
  · rcases hx.1 with a|a
    · rcases le_total 0 (p.hall.level z) with b|b
      · exact .inl b
      exact .inr (e.of_abs_le (by
        rw [abs_of_nonpos b, abs_of_nonpos (sub_nonpos.mpr (b.trans a))]
        linarith only [a]))
    · exact .inr (sub_add_cancel (p.hall.level z) _ ▸ e.add a)
  · obtain ⟨_, exc⟩ := h.depot.exclusion
    have hi : High 0 (p.hall.off z - p.hall.off x) := by
      refine (exc.width.high_sub exc.price hz).mono ?_
      rcases Calendar.dw_cases with h|⟨h, _⟩ <;> rw [h] <;> price []
    intro t ht
    obtain ⟨u, hu, hu'⟩ := exists_between ht
    have ht' : 0 < K.real (t - u) := (map_zero K.real).symm.trans_lt
      (K.real_strictMono (sub_pos.mpr hu'))
    have l := (le_abs_self _).trans_lt (hi.abs_lt (ExactPrice.real (sub_pos.mpr hu').ne').low)
    rw [abs_of_pos ht', map_sub] at l
    linarith only [l, hx.2 _ hu]

theorem hush_polar {x : KV 4} (hx : 2 ≤ |x 3|) :
    x ∈ (hush p.hall y).away ∧ ¬(hush p.hall y).near x := by
  have big : 0.1 < |x 3| := lt_of_lt_of_le (by norm_num) hx
  have hd := h.depot.d_pos
  have ha := h.ann_reg
  refine ⟨⟨.inl ?_, ?_⟩, fun near => big.not_ge (h.depot.quiet_tiny ?_).2.1⟩
  · by_contra! hm
    exact big.not_ge (h.depot.main_tiny (hm.le.trans (by positivity))).2.1
  · intro t ht
    have ho : p.hall.off x < -1 :=
      lt_of_not_ge fun hz => big.not_ge (h.depot.satellite_tiny hz).2
    have ht' := K.real_strictMono ((by norm_num : (0 : ℝ) < 0.15).trans ht)
    rw [map_zero] at ht'
    exact ho.le.trans ((by norm_num : (-1 : K) ≤ 0).trans ht'.le)
  · change High (s 620) (p.hall.ann.a * (p.hall.ann.pitch x - p.hall.ann.pdag)) at near
    have b := ha.a.inv.mul_high near
    rw [inv_mul_cancel_left₀ ha.a.pos.ne'] at b
    have c := (b.mul_price ha.quiet.inv).mono (show 0 ≤ _ from by price [])
    have d : Low 0 ((1 : K) / 2) := by
      simpa [map_ofNat] using (ExactPrice.real (by norm_num : (1 : ℝ) / 2 ≠ 0)).low
    have e := c.abs_lt d
    rw [← div_eq_mul_inv, abs_div, abs_of_pos ha.quiet.pos, (div_lt_iff₀ ha.quiet.pos)] at e
    apply (abs_sub_le _ p.hall.ann.pdag _).trans_lt
    linarith only [e, ha.quiet.pos, ha.pdag]

theorem lamp [ArcTheory] : Lamp p.hall (Calendar.slip 0) := by
  have plumb {t α : ℝ} (ht : s 700 ≤ t) (ha : 1000 * s 620 ≤ α) (hm : 1000 * α ≤ t) :
      (hush p.hall (Calendar.slip 0)).Plumb p.hall.ann t (s 610) α :=
    ⟨lt_of_lt_of_le (by price []) ha, hm, (show (_ : ℝ) ≤ s 620 from by price []),
      ha, h.ann_reg, rfl, mon_pos _, (Price.mon (Desk.xw 0 * 10)).mono (by
        have := Desk.xw_pos 0
        positivity),
      fun _ hx => (disc_anti (by price [ht])).trans (h.hush_stable _ hx)⟩
  have ok {t : ℝ} (ht : s 700 ≤ t) : (hush p.hall (Calendar.slip 0)).OK p.hall.h t := by
    refine ⟨(plumb ht le_rfl (by price [ht])).clear, h.conditions.coins.h.low.mono ?_⟩
    rcases Calendar.dw_cases with h|⟨h, _⟩ <;> rw [h] <;> price [ht]
  exact ⟨h.hush_polar _, h.hush_stable _, fun ht => ok (by exact_mod_cast ht),
    fun ht ha hm => plumb (by exact_mod_cast ht) (by exact_mod_cast ha) (by exact_mod_cast hm)⟩

end Province.OK
end

theorem riderLamp [ArcTheory] : LampTheory where
  lamp h _ := h.lamp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.riderLamp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
