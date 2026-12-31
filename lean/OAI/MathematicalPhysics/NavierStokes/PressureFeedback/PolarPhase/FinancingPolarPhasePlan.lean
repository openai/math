module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase.Axes
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Wick
import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Financing a polar phase plan

Conditions purely on the numerical plan. No space-dependent
conditions; no modes or gates to inspect. In particular the novel
pitch condition tests **pairs of angles**. We assign one horizontal
polar testing vector ("wand") per angle, with some lower bound on
its pairing with that angle's wave. Order all angles by these
response magnitudes (divided by wavelengths). In pairwise checks
the tester can tolerate every lower or equal magnitude (except for
the angle under test), giving a triangular label-space estimate.

We apply these criteria to finance the various demands of EP/P.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PolarPhase

open Analysis.AsymptoticField Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] [p : Params]

namespace Plan
open NonlinearStack Polar

variable {I : Type} {J : ℕ}

/-- Budget constants and tester data. -/
structure Fund (I : Type) (J : ℕ) where
  H : ℝ
  minH : ℝ
  maxDa : ℝ
  overhead : ℝ
  crew : Slot J → ℝ
  rich : I → ℝ
  wand : I → AsymptoticVector3

variable (s : Plan I J) (f : Fund I J)

/-- Single-angle wand response (absolute, before wavelength). -/
abbrev power (k : I) := ‖s.wave k ⬝ᵥ f.wand k‖

/-- Wand response after wavelength. -/
abbrev energy (k : I) := s.power f k / ‖s.waveLength k‖

/-- All numerical tests to pass. -/
structure Funded : Prop where
  terms : s.terms.OK
  ell_pos (i) : 0 < s.terms.ell i
  dx_pos (j) : 0 < s.dx j
  da_pos (k) : 0 < s.da k
  dx (j) : ‖s.dx j‖ ∈ Icc f.minH f.H
  wave (k) : ‖s.wave k‖ ≤ 1
  bounds :
    pr 407 ≤ f.minH ∧ f.minH ≤ f.H ∧ f.maxDa ≤ pr 400
  crew (i) :
    pr 361 ≤ Real.exp (f.crew i) ∧
    Real.exp (f.crew i) ≤ f.maxDa ∧
    Real.exp (100000 * f.crew i) ≤ Real.exp (s.terms.p i) ∧
    Real.exp (100000 * f.crew i) ≤ Real.exp f.overhead
  rate (k) :
    1 ≤ ‖s.da k‖ ∧ ‖s.da k‖ ≤ f.rich k ∧
    pr 310 * f.rich k ≤ Real.exp (f.crew (s.slot k))
  window (i) :
    1 < Real.exp (s.terms.a i) ∧
    (pr 490)⁻¹ ≤ ‖s.terms.ell i‖ ∧
    ‖s.terms.ell i‖ * f.H * Real.exp (s.terms.a i) ≤ (pr 402)⁻¹
  spacing {i j : Slot J} : i < j →
    ‖s.terms.ell j.castSucc‖ *
      Real.exp (f.crew i + s.terms.a j.castSucc) ≤ ‖s.terms.ell i.castSucc‖
  integral (k) : 2 * cpi / s.waveLength k * s.wave k 1 ∈ cInt
  horizontal (k) : f.wand k 2 = 0
  wand (k) : ‖f.wand k‖ ≤ 1
  power (k) : (pr 401.5)⁻¹ ≤ s.power f k
  pair {k l} : l ≠ k → s.energy f l ≤ s.energy f k →
    f.rich l * ‖s.wave l ⬝ᵥ f.wand k‖ / ‖s.waveLength l‖ < s.energy f k

/-! ## Descent -/

/-- Polar coefficients of the phase lift (in turns). -/
def slope (k : I) : AsymptoticVector3 := (s.waveLength k)⁻¹ • s.wave k

namespace Funded

variable {s f} (h : s.Funded f) {b : Banner I J} (hb : Surface s b)
include h hb

open Arg

lemma affine (k : I) {a x} (hx : x ∈ sector a) :
    let u := fun y => s.slope k ⬝ᵥ polar a y
    b.theta x k - u x ∈ cInt ∧
      ∀ j, b.grad k x j = dirDerivWithin univ (asymptoticUnitVec j) u x := by
  dsimp only
  rw [hb.uses.theta, hb.uses.grad]
  constructor
  · rw [theta, atPhase, slope, smul_dotProduct, smul_eq_mul, ← mul_sub]
    have eq : s.wave k ⬝ᵥ coord x - s.wave k ⬝ᵥ polar a x =
        s.wave k 1 * (phi x - arg a x) := by
      simp [coord, polar, dotProduct, Fin.sum_univ_three]; ring
    rw [eq]
    convert mul_mem (h.integral k) (phi_diff hx) using 1
    have n := h.ell_pos (s.slot k).castSucc
    field_simp [cpi_ne_zero, n.ne']
  · intro j
    rw [polar_gradient hx, grad, slope, cov_smul]

lemma lift (k) {a} {D} (hd : D ⊆ sector a) : b.Lift k D :=
  ⟨_, ((RegularOn.const (s.slope k)).dot (regular a)).mono (inter_subset_left.trans hd),
    fun _ hx => (h.affine hb k (hd hx.1)).1, fun _ hx => (h.affine hb k (hd hx.1)).2⟩

open Metric

lemma halo_lift {x} (hx : x ∈ b.W) (k) {D}
    (hd : D ⊆ ball x (pr 290)⁻¹) : b.Lift k D := by
  obtain ⟨_, ha⟩ := cover (hb.annulus.zone hx)
  exact h.lift hb k fun _ hy => ha.halo (mem_ball_iff_norm.mp (hd hy))

variable [Separated p]

lemma chart {x} (hx : x ∈ b.W) : ∃ u v, VorticityClearance.Ticket.Chart b x u v := by
  obtain ⟨n, hn⟩ := cover (hb.annulus.zone hx)
  have o := patch hn (hb.annulus.height x hx)
  have w : VorticityClearance.Ticket.chartDirs ⊆ elbow :=
    closedBall_subset_closedBall (by trop [])
  have near : VorticityClearance.Ticket.front x ⊆ ball x (pr 290)⁻¹ :=
    ball_subset_ball (by trop [])
  have sub : VorticityClearance.Ticket.front x ⊆ sector (rays n) :=
    fun _ hy => (o.front _ (near hy)).1
  refine ⟨_, _, (regular _).mono sub,
    fun _ hy => (o.jet _ (near hy)).mono_set w, fun _ _ => rfl,
    fun _ hy => vol (sub hy) (o.front _ (near hy)).2, o.back,
    fun _ hy => (o.jet' _ hy).mono_set w, fun _ hy => left (sub hy), o.right, ?_⟩
  intro k
  refine ⟨s.slope k, 0, ?_⟩
  simp only [add_zero]
  exact fun _ hy => h.affine hb k (sub hy)

/-! ## Costs of one wave -/

lemma reg (k) : RegularOn (b.grad k) zone := by
  rw [hb.uses.grad]
  exact (RegularOn.const _).smul (price_cov (h.wave k)).reg

lemma jet (k) {x} (hx : x ∈ zone) :
    JetBound elbow (b.grad k) x (pr 291 / ‖s.waveLength k‖) := by
  rw [hb.uses.grad]
  exact ((JetBound.const _).smul ((price_cov (h.wave k)).jet _ hx)).mono (by trop [])

omit h hb in
/-- From a jet price on the annulus to a global Lipschitz price. -/
lemma zone_lip {u : AsymptoticVector3 → AsymptoticVector3} (hu : RegularOn u zone) {r : ℝ}
    (hj : ∀ x ∈ zone, JetBound elbow u x r)
    {x y} (hx : x ∈ zone) (hy : y ∈ zone) :
    ‖u y - u x‖ ≤ ‖y - x‖ * (r * pr 291) := by
  rcases lt_or_ge ‖y - x‖ (pr 290)⁻¹ with d | d
  · rw [← div_inv_eq_mul r]
    refine hu.lip_of_cjet zone_open ?_ (inv_pos.mpr (Real.exp_pos _)) hj
    intro t ht
    exact zone_near hx (mem_ball_iff_norm.mp (seg_ball (mem_ball_iff_norm.mpr d) ht))
  · trop [d, (hj _ hx).norm, (hj _ hy).norm]

lemma grad_at (k j) {x} (hx : x ∈ b.W) :
    ‖b.grad k x j‖ ≤ pr 291 / ‖s.waveLength k‖ :=
  (norm_le_pi_norm ..).trans (h.jet hb k (hb.annulus.zone hx)).norm

omit h [Separated p] in
lemma axial (k x) : b.grad k x 2 = s.slope k 2 := by
  rw [hb.uses.grad, grad, slope, Pi.smul_apply, cov_two]; rfl

omit [Separated p] in
lemma near {v} (hv : ‖b.dx * v‖ ≤ 1) : ‖v‖ ≤ (pr 407)⁻¹ := by
  refine Banner.xdirs_le (B := b) (Real.exp_pos _) (fun j => ?_) hv
  rw [hb.uses.dx]
  trop [h.bounds, (h.dx j).1]

lemma ok : b.OK where
  dx := hb.uses.dx.symm ▸ h.dx_pos
  da := hb.uses.da.symm ▸ h.da_pos
  w_add hx hy := by
    refine hb.annulus.thick _ hx ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    trop [h.near hb hy.le]
  ne := hb.annulus.ne
  lift k := by
    refine ⟨fun n => sector (rays n), ?_,
      fun _ => ⟨sector_open _, h.lift hb k subset_rfl⟩⟩
    intro x hx
    obtain ⟨n, hn⟩ := cover (hb.annulus.zone hx)
    exact mem_iUnion.mpr ⟨n, hn.mem⟩
  reg k := (h.reg hb k).mono hb.annulus.zone
  jet k := ⟨_, fun _ hx =>
    (h.jet hb k (hb.annulus.zone hx)).mono_set fun _ hv =>
      mem_elbow.mpr (by trop [h.near hb hv])⟩
  ell := hb.uses.ell.symm ▸ h.ell_pos
  core := hb.annulus.core_open
  shift := hb.gates.shift
  gate := hb.gates.gate
  cylinder := hb.gates.cylinder

omit hb in
lemma wave_rate (k) :
    ‖s.da k‖ ≤ f.maxDa ∧ f.rich k ≤ Real.exp (f.crew (s.slot k)) := by
  constructor <;> trop [h.rate k, h.crew (s.slot k)]

/-! ## Solver rates -/

lemma slow {dx : AsymptoticVector3} {d} (hd : 1 ≤ ‖d‖)
    (hv : ∀ j, ‖Banner.diag d j * dx j‖ ≤ f.H) (i) :
    b.Slow dx d i (s.terms.a i.castSucc) where
  pos := Real.one_lt_exp_iff.mp (h.window _).1
  label j := by
    rw [hb.uses.ell, mul_assoc]
    trop [hv j, h.window i.castSucc]
  earlier k j e x hx := by
    rw [hb.uses.slot] at e
    rw [hb.uses.ell, hb.uses.da]
    trop [h.spacing e, h.rate k, Banner.diag_bound hd j, h.grad_at hb k j hx]

lemma fast {d} (hd : 1 ≤ ‖d‖) (i) {c} (hc : f.crew i ≤ c) :
    b.Fast d i c where
  nn := le_trans (Real.exp_le_exp.mp (by trop [h.crew i])) hc
  own k j e x hx := by
    rw [hb.uses.slot] at e
    subst i
    rw [hb.uses.ell, hb.uses.da]
    refine le_trans ?_ (Real.exp_le_exp.mpr hc)
    trop [h.rate k, Banner.diag_bound hd j, h.grad_at hb k j hx]

lemma slow_static (i) : b.Slow b.dx 1 i (s.terms.a i.castSucc) := by
  refine h.slow hb norm_one.ge (fun j => ?_) i
  rw [hb.uses.dx, Banner.diag_one, one_mul]
  exact (h.dx j).2

/-! ## Lower bound from wand responses -/

variable [Fintype I]

/-- Wind tested by a mode. -/
def wind (b : Banner I J) (m : I → 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ∑ k, m k • b.grad k x

omit [Fintype I] h [Separated p] in
lemma hit {x : AsymptoticVector3} (hx : x ∈ zone) (k) (u) :
    b.grad k x ⬝ᵥ vec x u = (s.waveLength k)⁻¹ * (s.wave k ⬝ᵥ u) := by
  rw [hb.uses.grad, grad, smul_dotProduct, dual hx]
  rfl

omit h hb p [Separated p] in
private lemma dominant (z : I → 𝓡) (k : I) {r} (hr : 0 < r)
    (hk : r ≤ ‖z k‖) (hz : ∀ l, l ≠ k → ‖z l‖ < r) :
    r ≤ ‖∑ i, z i‖ := by
  classical
  let A := Finset.univ.erase k
  have g : ‖∑ i ∈ A, z i‖ < r := by
    rcases A.eq_empty_or_nonempty with e | ne
    · simpa [e]
    exact (ne.norm_sum_le_sup'_norm z).trans_lt
      ((Finset.sup'_lt_iff ne).mpr fun i hi => hz _ (Finset.mem_erase.mp hi).1)
  rw [← Finset.add_sum_erase _ z (Finset.mem_univ k)]
  change r ≤ ‖z k + ∑ i ∈ A, z i‖
  trop [hk, g]

omit [Fintype I] hb [Separated p] in
lemma energy_pos (k) : 0 < s.energy f k := by
  trop [h.power k, h.window (s.slot k).castSucc]

/-- The energy test. Holds even over the whole annulus.
For **each active angle** in the combination, the horizontal
frequency dominates its wand energy up to the coordinate price.
Using the most energetic active angle, all other terms are
strictly smaller when tested by that wand. -/
lemma lower {x} (hx : x ∈ zone)
    {m : I → 𝓡} (hi : ∀ k, m k ∈ cInt) (hr : ∀ k, ‖m k‖ ≤ f.rich k)
    {j} (hj : m j ≠ 0) :
    s.energy f j ≤ ‖hor (wind b m x)‖ * pr 291 := by
  obtain ⟨k, hk, top⟩ := Set.exists_max_image {k | m k ≠ 0} (s.energy f)
    (Set.toFinite _) ⟨j, hj⟩
  let v := vec x (f.wand k)
  have v₀ : v 2 = 0 := (vec_two ..).trans (h.horizontal k)
  calc
    _ ≤ s.energy f k := top _ hj
    _ ≤ ‖wind b m x ⬝ᵥ v‖ := by
      rw [wind, sum_dotProduct]
      apply dominant _ k (h.energy_pos k)
      · rw [smul_dotProduct, hit hb hx]
        trop [one_le_norm_int (hi k) hk]
      · intro l ne
        by_cases hl : m l = 0
        · simpa [hl] using h.energy_pos k
        · rw [smul_dotProduct, hit hb hx]
          trop [hr l, h.pair ne (top l hl)]
    _ ≤ _ := by
      rw [dotProduct_hor, v₀, mul_zero, add_zero]
      have hv : ‖hor v‖ ≤ pr 291 := (norm_hor_le _).trans
        (((price_vec (h.wand k)).jet _ hx).norm)
      exact (norm_dotProduct_le ..).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

/-- If active angle k has a good slot-level power, the
slot-normalized pitch is high. -/
lemma high {x} (hx : x ∈ zone) {i}
    {m : I → 𝓡} (hi : ∀ k, m k ∈ cInt) (hr : ∀ k, ‖m k‖ ≤ f.rich k)
    {k} (e : s.slot k = i) (hk : m k ≠ 0) :
    s.power f k ≤ ‖hor (LayerMatching.pitch b i m x)‖ * pr 291 := by
  change s.power f k ≤ ‖hor (b.ell _ • wind b m x)‖ * pr 291
  subst i
  rw [hb.uses.ell, map_smul]
  trop [h.lower hb hx hi hr hk, h.window (s.slot k).castSucc]

lemma reg_wind (m) : RegularOn (wind b m) zone :=
  RegularOn.sum fun k _ => (RegularOn.const _).smul (h.reg hb k)

lemma jet_wind {m : I → 𝓡} {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ k, m k ≠ 0 → ‖m k‖ * (pr 291 / ‖s.waveLength k‖) ≤ r)
    {x} (hx : x ∈ zone) : JetBound elbow (wind b m) x r :=
  JetBound.sum hr fun k _ => ((JetBound.const _).smul (h.jet hb k hx)).mono <|
    (em (m k = 0)).elim (fun hz => by rw [hz, norm_zero, zero_mul]; exact hr) (hm k)

lemma reg_pitch (i m) : RegularOn (LayerMatching.pitch b i m) zone :=
  (RegularOn.const _).smul (h.reg_wind hb m)

/-- Jet cost at the last slot's price, with room for the
Lipschitz estimate. -/
lemma jet_pitch {i} {m : I → 𝓡}
    (hr : ∀ k, ‖m k‖ ≤ f.rich k) (hi : ∀ k, i < s.slot k → m k = 0)
    {x} (hx : x ∈ zone) :
    JetBound elbow (LayerMatching.pitch b i m) x (Real.exp (f.crew i) / pr 291) := by
  refine ((JetBound.const _).smul (h.jet_wind hb
    (r := Real.exp (f.crew i) / pr 291 / ‖s.terms.ell i.castSucc‖)
    (by trop []) ?_ hx)).mono (by rw [hb.uses.ell]; trop [])
  intro k hk
  rcases lt_or_eq_of_le (not_lt.mp (mt (hi k) hk)) with lt | rfl
  · trop [hr k, h.rate k, h.spacing lt, h.window i.castSucc, h.crew i]
  · trop [hr k, h.rate k]

/-! ## Deep solver warrant

For this step alone, request that a nonzero licensed mode actually
uses an angle with high enough single-wand power. -/

lemma warrant (hi : Fintype.card I ≤ 128) (hj : J < 128) {D g v : ℝ}
    (hd : 1 ≤ D) (hg : g ≤ p.B 361) (hv : f.overhead ≤ v)
    (license : ∀ i x θ m, x ∈ b.W → LayerMatching.Licensed b i m x θ →
     (∀ k, b.slot k ≠ i → m k = 0) → m ≠ 0 →
     ∃ k, s.slot k = i ∧ m k ≠ 0 ∧ Real.exp (-f.crew i) * pr 291 ≤ s.power f k) :
    LayerMatching.Warrant b D g v where
  ok := h.ok hb
  open_W := hb.annulus.region
  inset := hb.annulus.inset
  angles := hi
  slots := hj
  dx j := by rw [hb.uses.dx]; trop [h.bounds, (h.dx j).1]
  da k := by rw [hb.uses.da]; exact (h.rate k).1
  D_pos := one_pos.trans_le hd
  ell i := by rw [hb.uses.ell]; trop [h.bounds, h.window i]
  terms := by
    refine ⟨_, h.terms, hb.uses.ell.symm, h.slow_static hb, fun i =>
      ⟨_, hg.trans (Real.exp_le_exp.mp (h.crew i).1),
        Real.exp_le_exp.mp (h.crew i).2.2.1,
        (Real.exp_le_exp.mp (h.crew i).2.2.2).trans hv, ?_⟩⟩
    have one (j) : 1 ≤ LayerMatching.load D j := by rw [LayerMatching.load]; split <;> trop [hd]
    constructor
    · intro k e
      rw [hb.uses.slot] at e
      rw [hb.uses.da, ← e]
      trop [h.rate k]
    · intro k e x hx j
      rw [hb.uses.slot] at e
      rw [hb.uses.ell, ← e]
      trop [one j, h.crew (s.slot k), h.grad_at hb k j hx]
    · intro k e x hx y hy j
      have d := h.near hb hy.le
      have hx' := hb.annulus.zone hx
      have g := zone_lip (h.reg hb k) (fun _ => h.jet hb k) hx'
        (zone_near hx' (y := y) (by trop [d]))
      rw [hb.uses.slot] at e
      rw [hb.uses.ell, ← e, ← Pi.sub_apply]
      trop [one j, h.crew (s.slot k), h.bounds, d, g, norm_le_pi_norm (b.grad k y - b.grad k x) j]
    · intro m ne int supp size x hx θ gate
      obtain ⟨_, _, in₁, in₂⟩ := hb.annulus.inset
      have wx := in₂ (in₁ hx)
      obtain ⟨k, e, n, power⟩ := license _ _ _ _ wx gate supp ne
      rw [hb.uses.da] at size
      have g := h.high hb (hb.annulus.zone wx) int
        (fun l => (size l).trans (h.rate l).2.1) e n
      have v : Real.exp (-f.crew i) ≤ ‖hor (LayerMatching.pitch b i m x)‖ := by trop [power, g]
      rw [norm_asymptoticVector2, le_max_iff] at v
      exact v.elim (fun d => ⟨0, by decide, d⟩) (fun d => ⟨1, by decide, d⟩)

/-! ## Wave matching

For a nonzero mode, let F be the horizontal frequency at one
point of the box. This easily beats the spatial cost H, and
F·[401.7] covers the full gradient on elbow jets (cost [291]).
Hence the horizontal frequency is constant within the box and
even the horizontal-part jet costs F on those much narrower
widths.
-/

open WaveMatch

omit h hb [Fintype I] in
private lemma width {d H : ℝ} (hd : pr 402 ≤ d) (hh : pr 407 ≤ H)
    {v} (hv : v ∈ widths d H) : ‖v‖ ≤ (pr 402)⁻¹ := by
  rw [norm_asymptoticVector3]; trop [hd, hh, hv.1, hv.2]

private lemma crude {m : I → 𝓡} (hr : ∀ k, ‖m k‖ ≤ f.rich k)
    {x} (hx : x ∈ zone) : ‖hor (wind b m x)‖ ≤ pr 500 := by
  refine (norm_hor_le _).trans (h.jet_wind hb (Real.exp_pos _).le ?_ hx).norm
  intro k _
  trop [hr k, h.wave_rate k, h.crew (s.slot k), h.bounds, h.window (s.slot k).castSucc]

omit h hb [Fintype I] in
private lemma sharp {d H F} (hd : pr 402 ≤ d) (hh : pr 407 ≤ H)
    {x} (hx : x ∈ zone) {g : AsymptoticVector3 → AsymptoticVector3} (hg : RegularOn g zone)
    (hj : ∀ y ∈ zone, JetBound elbow g y (F * pr 401.7))
    (eq : ‖hor (g x)‖ = F) (hF : F ∈ Ioc H (pr 500)) :
    OkSlope d H (pr 500) (box d H x) g := by
  have sub : widths d H ⊆ elbow :=
    fun _ hv => mem_elbow.mpr (by trop [width hd hh hv])
  have region : box d H x ⊆ zone :=
    fun _ hy => zone_near hx (by trop [width hd hh hy])
  have pos : 0 < F := by trop [hh, hF.1]
  have sharp (y) (hy : y ∈ box d H x) : ‖hor (g y)‖ = F := by
    have small := norm_hor_le (g y - g x)
    rw [map_sub] at small
    trop [small, pos, eq, zone_lip hg hj hx (region hy), width hd hh hy]
  refine Or.inr ⟨F, hF, ?_, sharp⟩
  intro y hy
  have jet := hj y (region hy)
  refine ⟨?_, ((jet.mono_set sub).apply 2).mono (by trop [pos, hd])⟩
  have j' := jet.clm hor
  refine JetBound.of_dirDerivWithin j'.reg (sharp y hy).le fun v hv => ?_
  exact ((j'.dirDerivWithin_ball (inv_pos.mpr (Real.exp_pos _)) v).mono_set sub).mono
    (by trop [pos, width hd hh hv, opNorm_hor_le])

lemma reach {d H} (hd : pr 402 ≤ d) (hh : H ∈ Icc f.minH f.H) :
    SupplementaryPaths.Ticket b d H := by
  have hh' := h.bounds.1.trans hh.1
  constructor
  · intro x hx y hy
    apply hb.annulus.thick x hx
    rw [mem_ball_iff_norm]
    trop [width hd hh' hy]
  · intro k x hx
    refine h.halo_lift hb hx k (fun y hy => ?_)
    rw [mem_ball_iff_norm]
    trop [width hd hh' hy]
  · refine ⟨pr 500, ?_⟩
    intro x hx m hi hm
    by_cases e : ∀ k, m k = 0
    · refine Or.inl ?_
      simp only [e, zero_smul, Finset.sum_const_zero, Function.comp_def, map_zero, Pi.zero_apply]
      exact fun _ _ =>
        ⟨(JetBound.const _).mono (by trop [hh']), (JetBound.const _).mono (by trop [hd])⟩
    have hz := hb.annulus.zone hx
    rw [hb.uses.da] at hm
    have hr := fun k => (hm k).trans (h.rate k).2.1
    have g {k} (hk : m k ≠ 0) := h.lower hb hz hi hr hk
    have big : H < ‖hor (wind b m x)‖ := by
      obtain ⟨k, hk⟩ := not_forall.mp e
      trop [g hk, h.power k, h.window (s.slot k).castSucc, hh', hh.2]
    apply sharp hd hh' hz (h.reg_wind hb m) _ rfl ⟨big, h.crude hb hr hz⟩
    intro y hy
    refine h.jet_wind hb (by trop []) ?_ hy
    intro k hk
    trop [g hk, h.power k, hm k, h.wave_rate k, h.bounds]

theorem quote : Quote b s.terms f.crew f.H f.minH f.maxDa where
  ok := h.ok hb
  dx := hb.uses.dx.symm ▸ h.dx
  da k := by
    rw [hb.uses.da]
    exact ⟨(h.rate k).1, (h.wave_rate k).1⟩
  grad k x hx := by
    rw [hb.uses.ell, hb.uses.slot]
    exact h.jet hb k (hb.annulus.zone hx)
  fast hd i := h.fast hb hd i (Real.exp_le_exp.mp (by trop [h.crew i]))
  fast_local hd i _ hc := h.fast hb hd i hc
  slow := h.slow hb
  reach := h.reach hb

/-! ## Horizontal darts for RX -/

theorem triangular
    (hp : ∀ k, (pr 370)⁻¹ ≤ s.power f k)
    (hr : ∀ k, Real.exp (2.56 * p.B 360) ≤ f.rich k)
    {T} (ht : Set.Nonempty T) :
    ∃ k ∈ T, ∃ a, VorticityClearance.Ticket.Dart b k T a := by
  obtain ⟨k, hk, max⟩ := Set.exists_max_image T (s.energy f) (Set.toFinite _) ht
  let c := (s.waveLength k)⁻¹ * (s.wave k ⬝ᵥ f.wand k)
  have e : ‖c‖ = s.energy f k := by trop []
  have ne : c ≠ 0 := norm_pos_iff.mp ((h.energy_pos k).trans_eq e.symm)
  have pv := price_vec (h.wand k)
  refine ⟨k, hk, fun x => c⁻¹ • vec x (f.wand k), ?_⟩
  constructor
  · exact (RegularOn.const _).smul (pv.reg.mono hb.annulus.zone)
  · intro x hx
    rw [VorticityClearance.length, hb.uses.slot, hb.uses.ell]
    have sub : VorticityClearance.Ticket.pitchDirs ⊆
      elbow := closedBall_subset_closedBall (by trop [])
    exact ((JetBound.const _).smul ((pv.jet _ (hb.annulus.zone hx)).mono_set sub)).mono
      (by trop [e, hp k])
  · intro x _
    rw [Pi.smul_apply, vec_two, h.horizontal, smul_zero]
  · intro x hx
    rw [smul_dotProduct, dotProduct_comm, hit hb (hb.annulus.zone hx)]
    exact inv_mul_cancel₀ ne
  · intro x hx l hl n
    rw [smul_dotProduct, dotProduct_comm, hit hb (hb.annulus.zone hx)]
    trop [e, h.pair n (max l hl), hr l]

end Funded
end Plan
end PressureFeedback.PolarPhase

end

end OAI.MathematicalPhysics.NavierStokes
