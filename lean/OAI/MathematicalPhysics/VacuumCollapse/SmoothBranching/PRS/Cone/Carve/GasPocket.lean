module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.GasAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Cabin.Norms
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Retarded uniqueness through a singularity

Following the brightness analysis of `Render.Gas`, we establish
the local uniqueness we need. It's especially useful to have
uniqueness for two fields even if the equation and bounds only
hold on the unit shell.

For a speed bound B, the past of a point (for either propagation
direction) lies in every open pocket `rad x + B |q| < R` about the
origin containing the point. Here q is the Cartesian time.
Consequently a homogeneous solution bounded on the pocket, with
zero initial data there, vanishes there, in either of two cases:

* Backward trajectories are controlled by a gentle chamber. They
  either hit the launch or trap, in which latter case the
  brightness amplification factor grows exponentially backwards.
* The metric is constant in the pocket. Straight lines hit the
  launch except for a sparse set and we can use continuity.

We also use the two cases in combination.
Here `Retarded` records local uniqueness; the resulting global uniqueness
for the true background also supports identifying any explicit
brightness (`Genuine`). For square-root launch, on a quiet pocket the
auxiliary output, variation and interior forcing all vanish, and
`Haven.same_output` and `Haven.same_dOutput` transfer from there
to the true metric. Finally, `Prism` packages outputs even for growing
directions, with `Haven.patch` implementing the local-to-global principle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Ultra Cyl Set Render Render.Gas
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter

variable {B R S : ℝ} {g g' : Tensor} {u v : Light} {x : V 4} {p : V 3}

def pocket (B R : ℝ) : Set (V 4) :=
  {x | x ≠ 0 ∧ radius B x < R}

theorem continuous_radius : Continuous (radius B) :=
  continuous_rad.add (continuous_const.mul (continuous_apply 0).abs)

theorem isOpen_pocket : IsOpen (pocket B R) :=
  isOpen_compl_singleton.inter (isOpen_lt continuous_radius continuous_const)

theorem pocket_mono (hle : R ≤ S) : pocket B R ⊆ pocket B S :=
  fun _ hx => ⟨hx.1, hx.2.trans_le hle⟩

theorem rad_le_radius (h : 0 ≤ B) (x) : rad x ≤ radius B x :=
  le_add_of_nonneg_right (mul_nonneg h (abs_nonneg _))

theorem radius_le (h : 0 ≤ B) (x) : radius B x ≤ (1 + B) * rad x := by
  rw [radius, add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm x 0).trans (norm_le_rad x)) h)

theorem pocket_ell (h : 0 ≤ B) (hx : x ∈ pocket B R) : ell x < Real.log R :=
  Real.log_lt_log (rad_pos_iff.mpr hx.1) ((rad_le_radius h x).trans_lt hx.2)

theorem rad_launch (y : V 3) : rad (tx 0 y) = rad y := by
  rw [rad_tx, zero_pow (by decide), zero_add, Real.sqrt_sq (rad_nonneg _)]

theorem launch_ne {y : V 3} : tx 0 y ≠ 0 ↔ y ≠ 0 := by
  rw [← rad_pos_iff, rad_launch, rad_pos_iff]

theorem launch_pocket {y : V 3} :
    tx 0 y ∈ pocket B R ↔ y ≠ 0 ∧ rad y < R := by
  change tx 0 y ≠ 0 ∧ rad (tx 0 y) + B * |(0 : ℝ)| < R ↔ _
  rw [launch_ne, rad_launch, abs_zero, mul_zero, add_zero]

theorem on_shell_ne (hp : rad p = 1) : p ≠ 0 :=
  rad_pos_iff.mp (hp.symm ▸ one_pos)

abbrev DiffAt (u : Light) (x : V 4) (p : V 3) : Prop :=
  DifferentiableAt ℝ (Function.uncurry u) (x, p)

structure Tested (u : Light) (B R : ℝ) : Prop where
  diff {x : V 4} {p : V 3} : x ∈ pocket B R → rad p = 1 → DiffAt u x p
  bounded : ∃ C, ∀ x p, x ∈ pocket B R → rad p = 1 → |u x p| ≤ C

def Blank (u : Light) (B R : ℝ) : Prop :=
  ∀ ⦃x p⦄, x ∈ pocket B R → rad p = 1 → x 0 = 0 → u x p = 0

def HomogeneousOn (g : Tensor) (u : Light) (B R : ℝ) : Prop :=
  ∀ ⦃x p⦄, x ∈ pocket B R → rad p = 1 → transport (met g) u x p = 0

def Black (u : Light) (B R : ℝ) : Prop :=
  ∀ ⦃x p⦄, x ∈ pocket B R → rad p = 1 → u x p = 0

/-- Local uniqueness for the brightness equation, using only
the equation and bounds on the unit momentum shell. -/
structure Retarded (g : Tensor) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  kill {u : Light} {R : ℝ} :
    Tested u B R → Blank u B R → HomogeneousOn g u B R → Black u B R

theorem Tested.sub (hu : Tested u B R) (hv : Tested v B R) : Tested (u - v) B R where
  diff hx hp := (hu.diff hx hp).sub (hv.diff hx hp)
  bounded := by
    obtain ⟨C, hC⟩ := hu.bounded
    obtain ⟨D, hD⟩ := hv.bounded
    exact ⟨_, fun x p hx hp => (abs_sub _ _).trans (add_le_add (hC x p hx hp) (hD x p hx hp))⟩

theorem met_germ (h : g =ᶠ[𝓝 x] g') : met g =ᶠ[𝓝 x] met g' :=
  h.mono (fun _ => congrArg EAlg.mat)

theorem jet_germ {g g' : Bichar.Met} (h : g =ᶠ[𝓝 x] g') : jet g x = jet g' x := by
  funext i
  rw [jet, jet, pd, pd, h.fderiv_eq]

theorem uncur_germ (h : u =ᶠ[𝓝 x] v) :
    Function.uncurry u =ᶠ[𝓝 (x, p)] Function.uncurry v :=
  ((continuous_fst.continuousAt (x := (x, p))).eventually h).mono fun _ he => congrFun he _

theorem transport_germ {g g' : Bichar.Met} (hg : g =ᶠ[𝓝 x] g') (h : u =ᶠ[𝓝 x] v) (p) :
    transport g u x p = transport g' v x p := by
  rw [transport, transport, jet_germ hg, hg.eq_of_nhds, h.eq_of_nhds, (uncur_germ h).fderiv_eq]

theorem transport_sub (g : Bichar.Met) (hu : DiffAt u x p) (hv : DiffAt v x p) :
    transport g (u - v) x p = transport g u x p - transport g v x p := by
  rw [transport, transport, transport,
    show Function.uncurry (u - v) = Function.uncurry u - Function.uncurry v from rfl,
    fderiv_sub hu hv, sub_apply, Pi.sub_apply, Pi.sub_apply, mul_sub]
  abel

theorem Retarded.compare (h : Retarded g B) (hu : Tested u B R) (hv : Tested v B R)
    (htr : ∀ y p, y ≠ 0 → rad y < R → rad p = 1 → u (tx 0 y) p = v (tx 0 y) p)
    (heq : ∀ x p, x ∈ pocket B R → rad p = 1 →
      transport (met g) u x p = transport (met g) v x p) :
    ∀ x p, x ∈ pocket B R → rad p = 1 → u x p = v x p := by
  refine fun x p hx hp => sub_eq_zero.mp (h.kill (hu.sub hv) ?_ ?_ hx hp)
  · intro x p hx hp ht
    have he : tx 0 (sp x) = x := by simpa only [ht] using tx_sp x
    rw [←he] at hx ⊢
    obtain ⟨hy, hR⟩ := launch_pocket.mp hx
    exact sub_eq_zero.mpr (htr _ p hy hR hp)
  · intro x p hx hp
    rw [transport_sub _ (hu.diff hx hp) (hv.diff hx hp), heq _ _ hx hp, sub_self]

open Damping Damping.Driver

/-- Allow a hole where u is already dark. -/
def Escape (g : Tensor) (u : Light) (B R : ℝ) : Prop :=
  ∀ ⦃x p⦄, x ∈ pocket B R → rad p = 1 →
    transport (met g) u x p = 0 ∨ ∀ᶠ x' in 𝓝 x, ∀ p', rad p' = 1 → u x' p' = 0

theorem HomogeneousOn.escape (h : HomogeneousOn g u B R) : Escape g u B R :=
  fun _ _ hx hp => .inl (h hx hp)

/-- Conservation on one ray segment. -/
private theorem conservation (hu : Tested u B R) (he : Escape g u B R)
    (z : ℝ → Pt) (j α : ℝ → ℝ) {t : ℝ}
    (hx : ∀ s ∈ uIcc 0 t, (z s).1 ∈ pocket B R)
    (hp : ∀ s, rad (z s).2 = 1)
    (hz : ∀ s ∈ uIcc 0 t, HasDerivAt z (α s • raw g (z s)) s)
    (hpos : ∀ s ∈ uIcc 0 t, 0 < j s)
    (hj : ∀ s ∈ uIcc 0 t, HasDerivAt j (α s * Driver.rate g (z s) * j s) s) :
    u (z 0).1 (z 0).2 / j 0 = u (z t).1 (z t).2 / j t := by
  let b := Function.uncurry u
  suffices h : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r => b (z r) / j r) 0 s by
    apply (sub_eq_zero.mp _).symm
    change b (z t) / j t - b (z 0) / j 0 = 0
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt h intervalIntegrable_const).symm
  intro s hs
  rcases he (hx s hs) (hp s) with h|h
  · have hd : DifferentiableAt ℝ b (z s) := hu.diff (hx s hs) (hp s)
    have hd' : fderiv ℝ b (z s) (raw g (z s)) = Driver.rate g (z s) * b (z s) :=
      sub_eq_zero.mp h
    have hf : HasDerivAt (fun r => b (z r))
        (α s * (Driver.rate g (z s) * b (z s))) s := by
      have h' := hd.hasFDerivAt.comp_hasDerivAt s (hz s hs)
      rw [map_smul, hd'] at h'
      exact h'
    convert! hf.div (hj s hs) (hpos s hs).ne' using 1
    ring
  · apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    exact ((hz s hs).continuousAt.fst.eventually h).mono fun r hr =>
      show u (z r).1 (z r).2 / j r = 0 by rw [hr _ (hp r), zero_div]

/-! ## Damped metric -/

namespace Backward

/-- A backward parameter t stays behind launch. -/
private def Behind (q : ℝ → ℝ) (t : ℝ) : Prop :=
  (0 ≤ t ∧ q t ≤ 0) ∨ (t ≤ 0 ∧ 0 ≤ q t)

private theorem march {q : ℝ → ℝ} (hc : Continuous q) {T : ℝ} (hT : 0 ≤ T) :
    ∃ t, Behind q t ∧ (q t = 0 ∨ |t| = T) := by
  rcases le_total (q 0) 0 with h|h
  · rcases le_total (q T) 0 with h'|h'
    · exact ⟨T, .inl ⟨hT, h'⟩, .inr (abs_of_nonneg hT)⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hT hc.continuousOn (show 0 ∈ _ from ⟨h, h'⟩)
    exact ⟨t, .inl ⟨ht.1, he.le⟩, .inl he⟩
  · have ht := neg_nonpos.mpr hT
    rcases le_total 0 (q (-T)) with h'|h'
    · exact ⟨-T, .inr ⟨ht, h'⟩, .inr ((abs_neg _).trans (abs_of_nonneg hT))⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc ht hc.continuousOn (show 0 ∈ _ from ⟨h', h⟩)
    exact ⟨t, .inr ⟨ht.2, he.ge⟩, .inl he⟩

private theorem confined {q r q' r' : ℝ → ℝ}
    (dq : ∀ t, HasDerivAt q (q' t) t)
    (dr : ∀ t, HasDerivAt r (r' t) t)
    (hpos : 0 ≤ q') (h : ∀ t, |r' t| ≤ B * q' t)
    {s t : ℝ} (ht : Behind q t) (hs : s ∈ uIcc 0 t) :
    r s + B * |q s| ≤ r 0 + B * |q 0| := by
  have hq := monotone_of_hasDerivAt_nonneg dq hpos
  rcases ht with ⟨ht, hqt⟩|⟨ht, hqt⟩
  · have ha : Antitone (fun t => r t - B * q t) :=
      antitone_of_hasDerivAt_nonpos (fun t => (dr t).sub ((dq t).const_mul B))
        (fun t => sub_nonpos.mpr (le_trans (le_abs_self _) (h t)))
    rw [uIcc_of_le ht] at hs
    rw [abs_of_nonpos ((hq hs.2).trans hqt), abs_of_nonpos ((hq ht).trans hqt),
      mul_neg, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact ha hs.1
  · have ha : Monotone (fun t => r t + B * q t) :=
      monotone_of_hasDerivAt_nonneg (fun t => (dr t).add ((dq t).const_mul B))
        (fun t => neg_le_iff_add_nonneg.mp ((abs_le.mp (h t)).1))
    rw [uIcc_of_ge ht] at hs
    rw [abs_of_nonneg (hqt.trans (hq hs.1)), abs_of_nonneg (hqt.trans (hq ht))]
    exact ha hs.2

private theorem stay {D : Driver} (h : D.Ready g) (hb : SpeedLimit B g)
    {z : Pt} (hz₀ : z.1 ∈ pocket B R) (hp₀ : rad z.2 = 1)
    {s t : ℝ} (ht : Behind (fun t => (D.flow g t z).1 0) t) (hs : s ∈ uIcc 0 t) :
    (D.flow g s z).1 ∈ pocket B R := by
  have hz : z ∈ domain := ⟨hz₀.1, on_shell_ne hp₀⟩
  let X t := (D.flow g t z).1
  let α t := D.pace g (D.flow g t z) * rad (X t)
  let v t := Bichar.tang (met g (X t)) (D.flow g t z).2
  have hx (t) : X t ≠ 0 := (h.flow_mem hz t).1
  have dX (t) : HasDerivAt X (α t • v t) t :=
    (hasFDerivAt_fst.comp_hasDerivAt t (h.flow_deriv hz t)).congr_deriv
      (smul_smul (D.pace g (D.flow g t z)) (rad (X t)) (v t))
  have dq (t) : HasDerivAt (fun s => X s 0) (α t) t :=
    (hasDerivAt_pi.mp (dX t) 0).congr_deriv (mul_one _)
  have dr (t) : HasDerivAt (fun s => rad (X s)) (α t * (dir (X t) ⬝ᵥ v t)) t := by
    have := (differentiableAt_rad (hx t)).hasFDerivAt.comp_hasDerivAt t (dX t)
    rwa [map_smul, fderiv_rad (hx t)] at this
  have ha (t) : 0 ≤ α t := mul_nonneg (h.pace_pos (h.flow_mem hz t)).le (rad_nonneg _)
  have hq := confined (B := B) dq dr ha ?_ ht hs
  · change radius B _ ≤ radius B (D.flow g 0 z).1 at hq
    rw [h.flow_zero hz] at hq
    exact ⟨hx s, hq.trans_lt hz₀.2⟩
  · intro t
    rw [abs_mul, abs_of_nonneg (ha _), mul_comm B]
    refine mul_le_mul_of_nonneg_left ((abs_dotProduct_le _ _).trans ?_) (ha _)
    rw [rad_dir (hx _), one_mul]
    exact hb.bound _ _ (hx _) ((h.flow_rad hz t).trans hp₀)

variable {D : Driver} {K C : ℝ} {z : Pt}

/-- Exponential amplification estimate; the weak linear lower bound
also suffices. -/
private theorem amplify (h : D.Ready g) (hc : D.Control g C) (hk : D.Slow g 0 K)
    (hz : z ∈ domain) (hp : rad z.2 = 1)
    {t : ℝ} (ht : Behind (fun t => (D.flow g t z).1 0) t) :
    |t| - (K + 2 * C) ≤ D.J g t z := by
  have hs : z ∈ Driver.shell := ⟨hz.1, show rad z.2 ∈ Icc _ _ by rw [hp]; constructor <;> norm_num⟩
  have hq : 0 ≤ -t * (D.flow g t z).1 0 :=
    ht.elim (fun ht => mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.1) ht.2)
      (fun ht => mul_nonneg (neg_nonneg.mpr ht.1) ht.2)
  have hout := (abs_le.mp (hc.outward (h.flow_mem hz t) _ hq)).1
  rw [radialChange, ← h.flow_add hz, neg_add_cancel, h.flow_zero hz, abs_neg] at hout
  have hj := (abs_le.mp (hk.J hs t)).1
  rw [radialChange, Nat.cast_zero, zero_add] at hj
  refine le_trans ?_ (Real.log_le_self (h.J_pos hz t).le)
  linarith only [hout, hj, abs_nonneg t]

theorem dark (h : D.Ready g) (hc : D.Control g C) (hk : D.Slow g 0 K)
    (hb : SpeedLimit B g)
    (hu : Tested u B R) (h₀ : Blank u B R) (he : Escape g u B R) : Black u B R := by
  intro x p hx hp
  by_contra hn
  obtain ⟨M, hM⟩ := hu.bounded
  obtain ⟨T, hT⟩ := exists_gt (max 0 (M / |u x p| + (K + 2 * C)))
  let z : Pt := (x, p)
  have hz : z ∈ domain := ⟨hx.1, on_shell_ne hp⟩
  let path s := D.flow g s z
  have hcont : Continuous (fun s => (path s).1 0) :=
    (continuous_apply _).comp
      (continuous_iff_continuousAt.mpr (fun s => (h.flow_deriv hz s).continuousAt)).fst
  obtain ⟨t, ht, halt⟩ := march hcont (le_trans (le_max_left ..) hT.le)
  have hx' := fun {s} => stay (z := z) (s := s) h hb hx hp ht
  have ht' := hx' right_mem_uIcc
  have hp' (s) : rad (path s).2 = 1 := (h.flow_rad hz _).trans hp
  have hcons := conservation hu he path (fun s => D.J g s z) (fun s => D.pace g (path s))
    (fun _ => hx') hp' (fun s _ => h.flow_deriv hz s)
    (fun s _ => h.J_pos hz s) (fun s _ => h.J_deriv hz s)
  rw [show path 0 = z from h.flow_zero hz, h.J_zero hz, div_one] at hcons
  change (path t).1 ∈ _ at ht'
  rcases halt with hh | hh
  · rw [h₀ ht' (hp' t) hh, zero_div] at hcons
    exact hn hcons
  · have hJ : M / |u x p| < D.J g t z :=
      lt_of_lt_of_le (lt_sub_iff_add_lt.mpr (hh.symm ▸ (lt_of_le_of_lt (le_max_right ..) hT)))
        (amplify h hc hk hz hp ht)
    rw [div_lt_iff₀ (abs_pos.mpr hn), mul_comm] at hJ
    rw [eq_div_iff (h.J_pos hz t).ne'] at hcons
    have hh := hM _ _ ht' (hp' t)
    rw [← hcons, abs_mul, abs_of_pos (h.J_pos hz t)] at hh
    exact hJ.not_ge hh

end Backward

/-! ## Constant metric -/

namespace Flat
open SmoothBranching.Extensions

private theorem span {s t : ℝ} (hs : s ∈ uIcc 0 (-t)) : |s| + |t + s| = |t| := by
  rcases mem_uIcc.mp hs with ⟨a, b⟩ | ⟨a, b⟩
  · rw [abs_of_nonneg a, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonpos b, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

private theorem jet_zero {G : Mat 4 4} (h : met g =ᶠ[𝓝 x] fun _ => G) :
    jet (met g) x = 0 := by
  rw [jet_germ h]
  funext i
  simp [jet, pd]

private theorem push_eq (G : Mat 4 4) (p : V 3) : push G 0 p = 0 := by
  funext i
  simp [push, bil]

variable {G : Mat 4 4}

private theorem eq_zero
    (hb : SpeedLimit B g)
    (hf : ∀ x ∈ pocket B R, met g x = G)
    (hu : Tested u B R)
    (h₀ : Blank u B R)
    (he : Escape g u B R)
    (hx : x ∈ pocket B R) (hp : rad p = 1)
    (hd : x ≠ x 0 • Bichar.tang G p) :
    u x p = 0 := by
  let l := Bichar.tang G p
  let t := -(x 0)
  let a (s : ℝ) := x + s • l
  have hl : rad l ≤ B := by
    simpa only [hf x hx] using hb.bound x p hx.1 hp
  have aq (s) : a s 0 = x 0 + s := congrArg (x 0 + ·) (mul_one _)
  have anz (s) : a s ≠ 0 := by
    intro hz
    have := aq s
    rw [hz, Pi.zero_apply] at this
    apply hd
    have hs : x 0 = -s := eq_neg_of_add_eq_zero_left this.symm
    rw [hs, neg_smul]
    exact eq_neg_of_add_eq_zero_left hz
  have rp (s) := rad_pos_iff.mpr (anz s)
  have ha (s) (hs : s ∈ uIcc 0 t) : a s ∈ pocket B R := by
    refine ⟨anz s, lt_of_le_of_lt ?_ hx.2⟩
    rw [radius, radius, aq, ← span hs, mul_add, ← add_assoc]
    gcongr
    refine (rad_add_le _ _).trans ?_
    rw [rad_smul, mul_comm B]
    gcongr
  have hj (s) (hs : s ∈ uIcc 0 t) : jet (met g) (a s) = 0 :=
    jet_zero (mem_of_superset (isOpen_pocket.mem_nhds (ha s hs)) (fun _ => hf _))
  have da (s) : HasDerivAt a l s :=
    (((hasDerivAt_id' s).smul_const l).const_add x).congr_deriv (one_smul _ _)
  have hcons := conservation hu he (fun s => (a s, p))
    (fun s => rad (a s) ^ 2) (fun s => (rad (a s))⁻¹)
    ha (fun _ => hp) ?_ (fun s _ => pow_pos (rp s) _) ?_
  · change u (a 0) p / _ = u (a t) p / _ at hcons
    have ht := (aq t).trans (add_neg_cancel _)
    rw [h₀ (ha _ right_mem_uIcc) hp ht, zero_div,
      div_eq_zero_iff, or_iff_left (pow_pos (rp 0) _).ne'] at hcons
    simpa only [a, zero_smul, add_zero] using hcons
  · intro s hs
    apply ((da s).prodMk (hasDerivAt_const s p)).congr_deriv
    simp [raw, turn, gain, hf _ (ha s hs), hj s hs, push_eq,
      inv_smul_smul₀ (rp s).ne', l]
  · intro s hs
    have dr : HasDerivAt (fun r => rad (a r)) (dir (a s) ⬝ᵥ l) s := by
      have := (differentiableAt_rad (anz s)).hasFDerivAt.comp_hasDerivAt s (da s)
      rwa [fderiv_rad (anz s)] at this
    apply (dr.pow 2).congr_deriv
    simp [Driver.rate, hf _ (ha s hs), hj s hs, Gas.rate, gain, push_eq, l]
    field_simp [(rp s).ne']

theorem dark (hb : SpeedLimit B g)
    (hf : ∀ x ∈ pocket B R, met g x = G)
    (hu : Tested u B R)
    (h₀ : Blank u B R)
    (he : Escape g u B R) : Black u B R := by
  intro x p hx hp
  by_contra hn
  have hevent : ∀ᶠ y in 𝓝 x, y = y 0 • Bichar.tang G p := by
    have hc : ContinuousAt (fun y => u y p) x :=
      (hu.diff hx hp).continuousAt.comp (f := fun y => (y, p))
        (continuousAt_id.prodMk_nhds continuousAt_const)
    filter_upwards [hc.eventually_ne hn, isOpen_pocket.mem_nhds hx] with y hne hy
    by_contra hd
    exact hne (eq_zero hb hf hu h₀ he hy hp hd)
  have ht : Tendsto (tx (x 0)) (𝓝[≠] (sp x)) (𝓝 x) := by
    have hc : ContinuousAt (tx (x 0)) (sp x) := continuousAt_const.tx continuousAt_id
    rw [ContinuousAt, tx_sp] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  obtain ⟨w, hw, h⟩ := (eventually_mem_nhdsWithin.and (ht.eventually hevent)).exists
  have hw' : tx (x 0) w = x := h.trans hevent.self_of_nhds.symm
  exact hw (by simpa using congrArg sp hw')

end Flat

/-! ## Combining -/

theorem Tested.mono (hu : Tested u B R) (hle : S ≤ R) : Tested u B S where
  diff hx hp := hu.diff (pocket_mono hle hx) hp
  bounded := hu.bounded.imp fun _ h x p hx => h x p (pocket_mono hle hx)

variable {k n : ℕ} {d f : Seed}

theorem Shoal.germ (h : Shoal B R d f) (hx : R / 2 < radius B x) :
    d.1 =ᶠ[𝓝 x] f.1 :=
  (continuous_radius.continuousAt.eventually (lt_mem_nhds hx)).mono h.agree

theorem Shoal.split (h : Shoal B R d f) (hx : x ≠ 0) :
    x ∈ pocket B R ∨ R / 2 < radius B x :=
  (lt_or_ge (radius B x) R).imp (fun hr => ⟨hx, hr⟩) fun hr =>
    (half_lt_self h.pos).trans_le hr

theorem Haven.dark [GasAPI] (h : Haven k n d f) (hb : SpeedLimit B f.1)
    (hu : Tested u B R)
    (h₀ : Blank u B R)
    (he : Escape f.1 u B R) : Black u B R := by
  have hm := h.modeled.mono fun _ => Gentle.base
  have hr := driver_sound.ready hm
  obtain ⟨_, _, hc⟩ := driver_sound.control hm
  obtain ⟨_, _, hk⟩ := driver_sound.slow (lower_modeled h.modeled (Nat.zero_le _))
  exact Backward.dark (ev_const.mp hr) (ev_const.mp hc) (ev_const.mp hk) hb hu h₀ he

theorem Haven.retarded_aux [GasAPI] (h : Haven k n d f) (hb : SpeedLimit B f.1) :
    Retarded f.1 B where
  nonneg := hb.nonneg
  kill hu h₀ he := h.dark hb hu h₀ he.escape

/-- True brightness has local uniqueness even when damping estimates
would not be available for the true metric. Indeed any homogeneous
solution vanishes in the inner pocket by flat uniqueness; elsewhere
the auxiliary equation agrees with the true equation. -/
theorem Haven.shoal_retarded [GasAPI] (h : Haven k n d f) (hs : Shoal B R d f) :
    Retarded d.1 B where
  nonneg := hs.speed.nonneg
  kill := by
    intro u S hu h₀ he
    obtain ⟨G, hG⟩ := hs.flat
    have hsmall : pocket B (min R S) ⊆ pocket B R := pocket_mono (min_le_left ..)
    have hsmall' : pocket B (min R S) ⊆ pocket B S := pocket_mono (min_le_right ..)
    have hb : Black u B (min R S) :=
      Flat.dark hs.speed
        (fun x hx => congrArg EAlg.mat (hG x hx.1 (hsmall hx).2))
        (hu.mono (min_le_right ..))
        (fun _ _ hx => h₀ (hsmall' hx))
        (fun _ _ hx hp => .inl (he (hsmall' hx) hp))
    refine h.dark hs.speed' hu h₀ ?_
    intro x p hx hp
    rcases hs.split hx.1 with hxr|hxr
    · have hx' : x ∈ pocket B (min R S) := ⟨hx.1, lt_min hxr.2 hx.2⟩
      exact .inr (mem_of_superset (isOpen_pocket.mem_nhds hx') fun _ hy _ => hb hy)
    · left
      rw [← transport_germ (met_germ (hs.germ hxr)) (.refl ..)]
      exact he hx hp

/-- Every modeled metric respects a sufficiently large speed limit. -/
theorem modeled_speed {G : Hy Tensor} (h : Modeled Base G)
    {N : Hy ℝ} (hN : ∀ c : ℝ, Ev (c ≤ N)) :
    Ev (SpeedLimit N G) := by
  suffices he : Ev (∀ x p, x ≠ 0 → rad p = 1 → rad (Bichar.tang (met G x) p) ≤ N) from
    filter_all _ => ⟨¡(hN 0), ¡he⟩
  refine ev_forall.mpr fun x => ev_forall.mpr fun p =>
    ev_imp.mpr fun hx => ev_imp.mpr fun hp => ?_
  obtain ⟨m, hm, hg⟩ := (Cabin.modeled_point h hx).1
  have hg : Near (𝓝 (EAlg.mat m)) (met G x) :=
    hg.map EAlg.mat.continuous.continuousAt
  obtain ⟨p₀, hp₀, ht⟩ := (isCompact_rad_eq 1).ultrafilter_le_nhds (ultra.map @p)
    (le_principal_iff.mpr hp)
  change Tendsto (@p) uf (𝓝 p₀) at ht
  have hc := (Bichar.cd_tang (n := 0) hm (on_shell_ne hp₀)).continuousAt
  have ht' := continuous_rad.continuousAt.tendsto.comp
    (hc.tendsto.comp (Tendsto.prodMk_nhds hg ht))
  have hle := ht'.eventually_le_const (lt_add_one _)
  exact filter_all _ => le_trans ¡hle ¡(hN _)

theorem Haven.retarded [GasAPI] (h : Haven k n d f) : ∃ B, Retarded d.1 B := by
  rcases h.either with rfl | ⟨B, R, hs⟩
  · obtain ⟨N, hN, _, _⟩ := exists_large_scale
    have he := modeled_speed (h.modeled.mono fun _ => Gentle.base) hN
    exact ev_const.mp (he.mono fun hb => ⟨_, h.retarded_aux hb⟩)
  · exact ⟨B, h.shoal_retarded hs⟩

variable {b : Launch} {F : Light}

theorem ShellReading.tested (hu : ShellReading g b F u) (h : 0 ≤ B) :
    Tested u B R where
  diff hx := hu.diff _ _ hx.1
  bounded := (hu.bounded (Real.log R)).imp fun _ hb _ _ hx => hb _ _ hx.1 (pocket_ell h hx).le

theorem Haven.compare [GasAPI] (h : Haven k n d f)
    (hu : ShellReading d.1 b F u) (hv : ShellReading d.1 b F v) :
    ∀ x p, x ≠ 0 → rad p = 1 → u x p = v x p := by
  obtain ⟨B, hb⟩ := h.retarded
  intro x p hx hp
  refine hb.compare (hu.tested hb.nonneg) (hv.tested hb.nonneg)
    ?_ ?_ x p ⟨hx, lt_add_one _⟩ hp
  · intro y q hy _ hq
    rw [hu.trace y q hy hq, hv.trace y q hy hq]
  · intro y q hy hq
    rw [hu.forced y q hy.1 hq, hv.forced y q hy.1 hq]

/-! ## Locality on pockets for solved outputs -/

theorem reading (hu : SolWith g b F u) : ShellReading g b F u where
  diff _ _ hx _ := (hu.phase.contDiffAt hx).differentiableAt (by simp)
  trace y p _ _ := congrFun (hu.trace y) p
  forced x p hx hp := hu.forced x p hx (on_shell_ne hp)
  bounded _ := by
    obtain ⟨_, hc⟩ := hu.reg
    exact ⟨_, fun _ _ _ _ _ => PhaseBall.abs_le hc⟩

/-- A shell reading with the profile convention, including at the puncture. -/
structure Standard (g : Tensor) (b : Launch) (F u : Light) : Prop
    extends ShellReading g b F u where
  zero : u 0 = 0
  profile : ∀ x, Profile 2 (u x)

theorem standard (hu : SolWith g b F u) : Standard g b F u :=
  ⟨reading hu, hu.phase.at_zero, hu.phase.profile⟩

theorem Haven.unique [GasAPI] (h : Haven k n d f)
    (hu : Standard d.1 b F u) (hv : Standard d.1 b F v) : u = v := by
  funext x
  by_cases hx : x = 0
  · subst x; rw [hu.zero, hv.zero]
  exact (hu.profile x).ext (hv.profile x) (by decide) fun p =>
    h.compare hu.toShellReading hv.toShellReading x p hx

theorem Haven.solve_eq [GasAPI] (h : Haven k n d f) (hu : SolWith d.1 b F u) :
    solveWith d.1 b F = u :=
  h.unique (standard (solveWith_spec ⟨_, hu⟩)) (standard hu)

theorem Retarded.local_eq {b' : Launch} {F' : Light}
    (h : Retarded g B)
    (hu : Standard g b F u) (hv : Standard g b' F' v)
    (hb : ∀ y, y ≠ 0 → rad y < R → b y = b' y)
    (hf : EqOn F F' (pocket B R)) :
    EqOn u v (pocket B R) := by
  intro x hx
  refine (hu.profile x).ext (hv.profile x) (by decide) fun p hp =>
    h.compare (hu.tested h.nonneg) (hv.tested h.nonneg) ?_ ?_ x p hx hp
  · intro y q hy hR hq
    rw [hu.trace _ _ hy hq, hv.trace _ _ hy hq, hb _ hy hR]
  · intro y q hy hq
    rw [hu.forced _ _ hy.1 hq, hv.forced _ _ hy.1 hq, hf hy]

theorem Retarded.local_zero (h : Retarded g B)
    (hu : SolWith g b F u)
    (hb : ∀ y, y ≠ 0 → rad y < R → b y = 0)
    (hf : EqOn F 0 (pocket B R)) :
    EqOn u 0 (pocket B R) :=
  h.local_eq (standard hu) (standard (.zero g)) hb hf

theorem dForce_congr {m m' : Tensor}
    (hg : g =ᶠ[𝓝 x] g') (hu : u =ᶠ[𝓝 x] v) (hm : m =ᶠ[𝓝 x] m') :
    dForceLight g u m x = dForceLight g' v m' x := by
  unfold dForceLight
  have h (p : V 3) (t : ℝ) :=
    transport_germ (met_germ (hg.add (hm.const_smul t))) hu p
  by_cases hx : x = 0
  · simp [hx]
  simp only [puncture_eq _ hx, h]

theorem dForce_quiet (g : Tensor) (hu : u =ᶠ[𝓝 x] 0) (m : Tensor) :
    dForceLight g u m x = 0 := by
  rw [dForce_congr (.refl ..) hu (.refl ..), dForceLight_zero, Pi.zero_apply]

theorem stress_congr (hg : g x = g' x) (hu : u x = v x) :
    stressOf g u x = stressOf g' v x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [stressOf_apply _ _ hx, stressOf_apply _ _ hx, hg, hu]

theorem stress_quiet (g : Tensor) (hu : u x = 0) : stressOf g u x = 0 := by
  rw [stress_congr (v := 0) rfl hu, stressOf_zero, Pi.zero_apply]

theorem dStress_congr {m m' : Tensor} {u' v' : Light} (hg : g x = g' x) (hu : u x = u' x)
    (hm : m x = m' x) (hv : v x = v' x) :
    dStressOf g u m v x = dStressOf g' u' m' v' x := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [dStressOf_apply _ _ _ _ hx, hg, hu, hm, hv]

theorem dStress_quiet (g m : Tensor) (hu : u x = 0) (hv : v x = 0) :
    dStressOf g u m v x = 0 := by
  rw [dStress_congr (u' := 0) (v' := 0) rfl hu rfl hv, dStressOf_zero, Pi.zero_apply]

theorem transport_quiet (g : Tensor) (hu : u =ᶠ[𝓝 x] 0) (p) : transport (met g) u x p = 0 := by
  rw [transport_germ (.refl ..) hu]
  simp [transport, show Function.uncurry (0 : Light) = 0 from rfl]

theorem pocket_germ {E : Type*} {u v : V 4 → E}
    (h : EqOn u v (pocket B R)) (hx : x ∈ pocket B R) : u =ᶠ[𝓝 x] v :=
  mem_of_superset (isOpen_pocket.mem_nhds hx) h

theorem Shoal.transfer (hs : Shoal B R d f)
    (h : SolWith f.1 b F u) (hu : EqOn u 0 (pocket B R)) :
    SolWith d.1 b F u where
  reg := h.reg
  trace := h.trace
  forced x p hx hp := by
    rw [← h.forced _ _ hx hp]
    rcases hs.split hx with hxr|hxr
    · rw [transport_quiet _ (pocket_germ hu hxr), transport_quiet _ (pocket_germ hu hxr)]
    · exact transport_germ (met_germ (hs.germ hxr)) (.refl ..) p

/-! ## Transfer from the auxiliary metric -/

variable {e : Seed}

abbrev Salty (e : Seed) : Prop := (srcG 1 8).mem e

theorem input_mem (he : Salty e) : (phaseGauge 2 1).mem (e.2 ^ 2) := by
  obtain ⟨_, h⟩ := phase_mem_lower (srcG_mem.mp he).2 (show 1 ≤ 8 by decide)
  rw [sq]
  exact ⟨_, PhaseBall.mul h h⟩

theorem bounds_sol {C : ℝ} (h : Bounds 1 k d C) :
    Sol d.1 (d.2 ^ 2) (output 1 d).1 :=
  h.sound.sol (input_mem h.mem)

theorem out_formula (d : Seed) :
    (output 1 d).2 = stressOf d.1 (output 1 d).1 := rfl

theorem dout_formula (d e : Seed) :
    (dOutput 1 d e).2 = dStressOf d.1 (output 1 d).1 e.1 (dOutput 1 d e).1 := rfl

namespace Haven
variable [StabilityAPI] (h : Haven k n d f)
include h

theorem fake_bounds_zero : ∃ C, Bounds 1 0 f C :=
  h.fake_bounds (le_trans (by decide) h.high) (le_trans (by decide) h.high')

theorem fake_sol : Sol f.1 (f.2 ^ 2) (output 1 f).1 := by
  obtain ⟨_, hb⟩ := h.fake_bounds_zero
  exact bounds_sol hb

theorem fake_law : OutputLaw 8 1 f := by
  obtain ⟨_, hb⟩ := h.fake_bounds_zero
  exact hb.law

variable [GasAPI]

theorem fake_zero (hs : Shoal B R d f) :
    EqOn (output 1 f).1 0 (pocket B R) := by
  refine (h.retarded_aux hs.speed').local_zero h.fake_sol ?_ (fun _ _ => rfl)
  intro y _ hy
  rw [← h.trace, Pi.pow_apply, hs.off _ hy, zero_pow (by decide)]

theorem fake_true_sol : Sol d.1 (d.2 ^ 2) (output 1 f).1 := by
  rcases h.either with rfl | ⟨B, R, hs⟩
  · exact h.fake_sol
  rw [h.trace]
  exact hs.transfer h.fake_sol (h.fake_zero hs)

/-- Auxiliary brightness solves the true equation, since in the
hole it vanishes by retarded uniqueness for the auxiliary equation.
So true brightness is defined; use uniqueness again (this time for
the true equation) to identify them. -/
theorem same_output : output 1 d = output 1 f := by
  have hl : (output 1 d).1 = (output 1 f).1 := h.solve_eq h.fake_true_sol
  refine Prod.ext hl ?_
  rw [out_formula, out_formula, hl]
  rcases h.either with rfl | ⟨B, R, hs⟩
  · rfl
  funext x
  by_cases hx : x = 0
  · simp [hx]
  rcases hs.split hx with hxr|hxr
  · rw [stress_quiet _ (h.fake_zero hs hxr), stress_quiet _ (h.fake_zero hs hxr)]
  · exact stress_congr (hs.agree _ hxr) rfl

theorem sol : Sol d.1 (d.2 ^ 2) (output 1 d).1 := by
  rw [h.same_output]
  exact h.fake_true_sol

omit [StabilityAPI] in
theorem genuine_eq (hg : Genuine d) : grav d.1 = stressSeed d := by
  obtain ⟨U, hU, heq⟩ := hg
  have hl : (output 1 d).1 = U := h.solve_eq hU
  subst U
  exact heq

theorem fake_d_zero (hs : Shoal B R d f) (he : Salty e) :
    EqOn (dOutput 1 f e).1 0 (pocket B R) := by
  refine (h.retarded_aux hs.speed').local_zero (h.fake_law.linearization he) ?_ ?_
  · intro y _ hy
    simp [dInput, ← h.trace, hs.off _ hy]
  · intro x hx
    exact dForce_quiet _ (pocket_germ (h.fake_zero hs) hx) _

theorem same_force (m : Tensor) :
    dForceLight d.1 (output 1 d).1 m = dForceLight f.1 (output 1 f).1 m := by
  rcases h.either with rfl | ⟨B, R, hs⟩
  · rfl
  rw [h.same_output]
  funext x
  by_cases hx : x = 0
  · simp [hx, dForceLight]
  rcases hs.split hx with hxr|hxr
  · have hz := pocket_germ (h.fake_zero hs) hxr
    rw [dForce_quiet _ hz, dForce_quiet _ hz]
  · exact dForce_congr (hs.germ hxr) (.refl ..) (.refl ..)

theorem fake_true_d (he : Salty e) :
    SolWith d.1 (dInput 1 d.2 e.2) (dForceLight d.1 (output 1 d).1 e.1) (dOutput 1 f e).1 := by
  rw [h.trace, h.same_force]
  have hf := h.fake_law.linearization he
  rcases h.either with rfl | ⟨B, R, hs⟩
  · exact hf
  exact hs.transfer hf (h.fake_d_zero hs he)

/-- Here both the transport forcing and differentiated launch vanish
in the hole, so the auxiliary brightness variation vanishes there, too. -/
theorem same_dOutput (he : Salty e) : dOutput 1 d e = dOutput 1 f e := by
  have hl : (dOutput 1 d e).1 = (dOutput 1 f e).1 := h.solve_eq (h.fake_true_d he)
  refine Prod.ext hl ?_
  rcases h.either with rfl | ⟨B, R, hs⟩
  · rfl
  rw [dout_formula, dout_formula, hl, h.same_output]
  funext x
  by_cases hx : x = 0
  · simp [hx]
  rcases hs.split hx with hxr|hxr
  · have hu := h.fake_zero hs hxr
    have hv := h.fake_d_zero hs he hxr
    rw [dStress_quiet _ _ hu hv, dStress_quiet _ _ hu hv]
  · exact dStress_congr (hs.agree _ hxr) rfl rfl rfl

theorem dsol (he : Salty e) :
    SolWith d.1 (dInput 1 d.2 e.2) (dForceLight d.1 (output 1 d).1 e.1) (dOutput 1 d e).1 := by
  rw [h.same_dOutput he]
  exact h.fake_true_d he

theorem dadd {e' : Seed} (he : Salty e) (he' : Salty e') :
    dOutput 1 d (e + e') = dOutput 1 d e + dOutput 1 d e' := by
  rw [h.same_dOutput (srcG_valid.add_mem he he'), h.same_dOutput he, h.same_dOutput he']
  exact h.fake_law.add he he'

theorem dsmul (he : Salty e) (c : ℝ) :
    dOutput 1 d (c • e) = c • dOutput 1 d e := by
  rw [h.same_dOutput (srcG_valid.smul_mem c he), h.same_dOutput he]
  exact h.fake_law.smul he c

theorem light_zero (hs : Shoal B R d f) :
    EqOn (output 1 d).1 0 (pocket B R) := by
  rw [h.same_output]; exact h.fake_zero hs

theorem dlight_zero (hs : Shoal B R d f) (he : Salty e) :
    EqOn (dOutput 1 d e).1 0 (pocket B R) := by
  rw [h.same_dOutput he]; exact h.fake_d_zero hs he

theorem stress_zero (hs : Shoal B R d f) (hx : radius B x < R) :
    stressSeed d x = 0 := by
  by_cases hx' : x = 0
  · simp [hx']
  exact stress_quiet _ (h.light_zero hs (x := x) ⟨hx', hx⟩)

theorem dstress_zero (hs : Shoal B R d f) (he : Salty e) (hx : radius B x < R) :
    dStressSeed d e x = 0 := by
  by_cases hx' : x = 0
  · simp [hx']
  have hx : x ∈ pocket B R := ⟨hx', hx⟩
  exact dStress_quiet _ _ (h.light_zero hs hx) (h.dlight_zero hs he hx)

theorem force_blind (hs : Shoal B R d f) {m m' : Tensor}
    (hm : ∀ x, R / 2 < radius B x → m x = m' x) :
    dForceLight d.1 (output 1 d).1 m = dForceLight d.1 (output 1 d).1 m' := by
  funext x
  by_cases hx : x = 0
  · simp [hx, dForceLight]
  rcases hs.split hx with hxr|hxr
  · have hu := pocket_germ (h.light_zero hs) hxr
    rw [dForce_quiet _ hu, dForce_quiet _ hu]
  · exact dForce_congr (.refl ..) (.refl ..)
      ((continuous_radius.continuousAt.eventually (lt_mem_nhds hxr)).mono hm)

theorem dstress_blind (hs : Shoal B R d f) {m m' : Tensor}
    (hm : ∀ x, R / 2 < radius B x → m x = m' x) (v : Light) :
    dStressOf d.1 (output 1 d).1 m v = dStressOf d.1 (output 1 d).1 m' v := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  rcases hs.split hx with hxr|hxr
  · rw [dStressOf_apply _ _ _ _ hx, dStressOf_apply _ _ _ _ hx,
      show (output 1 d).1 x = 0 from h.light_zero hs hxr]
    simp
  · exact dStress_congr rfl rfl (hm _ hxr) rfl

theorem blind (hs : Shoal B R d f) {e' : Seed}
    (hm : ∀ x, R / 2 < radius B x → e.1 x = e'.1 x)
    (hb : d.2 * e.2 = d.2 * e'.2) :
    dStressSeed d e = dStressSeed d e' := by
  have hl : (dOutput 1 d e).1 = (dOutput 1 d e').1 := by
    change solveWith _ (_ • (d.2 * e.2)) (dForceLight _ (output 1 d).1 _) =
      solveWith _ (_ • (d.2 * e'.2)) (dForceLight _ (output 1 d).1 _)
    rw [h.force_blind hs hm, hb]
  change (dOutput 1 d e).2 = (dOutput 1 d e').2
  rw [dout_formula, dout_formula, hl, h.dstress_blind hs hm]

end Haven

/-! ## Growing solutions by patching -/

/-- The output for a possibly growing direction e in physical (non-weighted
but still cylinder-normalized) variables. -/
structure Prism (d e : Seed) (Z : Light × Tensor) : Prop where
  beam : Standard d.1 (dInput 1 d.2 e.2) (dForceLight d.1 (output 1 d).1 e.1) Z.1
  trace (y : V 3) : Z.1 (tx 0 y) = dInput 1 d.2 e.2 y
  forced (x : V 4) (p : V 3) : x ≠ 0 → p ≠ 0 →
    transport (met d.1) Z.1 x p = dForceLight d.1 (output 1 d).1 e.1 x p
  formula : Z.2 = dStressOf d.1 (output 1 d).1 e.1 Z.1

variable {Z Z' : Light × Tensor} {e' e'' : Seed}

theorem Haven.prism [GasAPI] [StabilityAPI] (h : Haven k n d f) (he : Salty e) :
    Prism d e (dOutput 1 d e) :=
  ⟨standard (h.dsol he), (h.dsol he).trace, (h.dsol he).forced, rfl⟩

theorem Haven.unique_prism [GasAPI] (h : Haven k n d f)
    (hz : Prism d e Z) (hz' : Prism d e Z') : Z = Z' := by
  have he := h.unique hz.beam hz'.beam
  exact Prod.ext he (by rw [hz.formula, hz'.formula, he])

structure SameOn (B R : ℝ) (e e' : Seed) : Prop where
  metric : EqOn e.1 e'.1 (pocket B R)
  launch (y : V 3) : y ≠ 0 → rad y < R → e.2 y = e'.2 y

theorem SameOn.mono (h : SameOn B R e e') (hle : S ≤ R) : SameOn B S e e' :=
  ⟨h.metric.mono (pocket_mono hle), fun _ hy hr => h.launch _ hy (hr.trans_le hle)⟩

theorem SameOn.symm (h : SameOn B R e e') : SameOn B R e' e :=
  ⟨h.metric.symm, fun _ hy hr => (h.launch _ hy hr).symm⟩

theorem SameOn.trans (h : SameOn B R e e') (h' : SameOn B R e' e'') :
    SameOn B R e e'' :=
  ⟨h.metric.trans h'.metric, fun _ hy hr => (h.launch _ hy hr).trans (h'.launch _ hy hr)⟩

theorem SameOn.input (h : SameOn B R e e') (d : Seed) (y) (hy : y ≠ 0) (hr : rad y < R) :
    dInput 1 d.2 e.2 y = dInput 1 d.2 e'.2 y := by
  simp [dInput, h.launch _ hy hr]

theorem SameOn.force (h : SameOn B R e e') (d : Seed) :
    EqOn (dForceLight d.1 (output 1 d).1 e.1) (dForceLight d.1 (output 1 d).1 e'.1)
      (pocket B R) :=
  fun _ hx => dForce_congr (.refl ..) (.refl ..) (pocket_germ h.metric hx)

theorem Retarded.primary (hb : Retarded d.1 B)
    (hz : Prism d e Z) (hz' : Prism d e' Z') (he : SameOn B R e e') :
    EqOn Z.1 Z'.1 (pocket B R) :=
  hb.local_eq hz.beam hz'.beam (he.input _) (he.force _)

theorem Retarded.secondary (hb : Retarded d.1 B)
    (hz : Prism d e Z) (hz' : Prism d e' Z') (he : SameOn B R e e') :
    EqOn Z.2 Z'.2 (pocket B R) := by
  rw [hz.formula, hz'.formula]
  exact fun _ hx => dStress_congr rfl rfl (he.metric hx) (hb.primary hz hz' he hx)

def Cuttable (B : ℝ) (e : Seed) : Prop :=
  ∀ R, ∃ e', Salty e' ∧ SameOn B R e e'

/-- Exhaust by pockets, and patch increasing domains of
agreement with regular unweighted solutions for truncated variations.
The patched solution has a local bound (including in the inward
direction), so still belongs to the uniqueness class. -/
theorem Haven.patch [GasAPI] [StabilityAPI] (h : Haven k n d f)
    (hb : Retarded d.1 B) (he : Cuttable B e) : ∃ Z, Prism d e Z := by
  choose a ha hs using he
  let U' R := (dOutput 1 d (a R)).1
  have hp R := h.prism (ha R)
  let cut (x : V 4) := radius B x + 1
  let U x := U' (cut x) x
  have hcut (x) (hx : x ≠ 0) : x ∈ pocket B (cut x) := ⟨hx, lt_add_one _⟩
  have heq (R) : EqOn U (U' R) (pocket B R) := by
    intro x hx
    exact hb.primary (hp (cut x)) (hp R)
      (((hs _).symm.mono (min_le_left _ _)).trans ((hs _).mono (min_le_right _ _)))
      ⟨hx.1, lt_min (lt_add_one _) hx.2⟩
  have hz : U 0 = 0 := (hp _).beam.zero
  have htr (y) : U (tx 0 y) = dInput 1 d.2 e.2 y := by
    by_cases hy : y = 0
    · obtain ⟨_, hc⟩ := h.src
      have hz' := hc.2.1.at_zero
      simp [hy, hz, dInput, hz']
    have hr := (launch_pocket.mp (hcut _ (launch_ne.mpr hy))).2
    exact ((hp _).trace _).trans ((hs _).symm.input d y hy hr)
  have hf (x p) (hx : x ≠ 0) (hne : p ≠ 0) :
      transport (met d.1) U x p = dForceLight d.1 (output 1 d).1 e.1 x p := by
    rw [transport_germ (.refl ..) (pocket_germ (heq _) (hcut x hx)),
      (hs _).force d (hcut x hx)]
    exact (hp _).forced x p hx hne
  refine ⟨(U, dStressOf d.1 (output 1 d).1 e.1 U),
    ⟨?_, hz, fun x => (hp _).beam.profile x⟩, htr, hf, rfl⟩
  refine ⟨?_, fun y p _ _ => congrFun (htr y) p,
    fun x p hx hp => hf x p hx (on_shell_ne hp), ?_⟩
  · intro x p hx hr
    exact ((hp _).beam.diff x p hx hr).congr_of_eventuallyEq
      (uncur_germ (pocket_germ (heq _) (hcut x hx)))
  · intro L
    let R := (1 + B) * Real.exp L + 1
    obtain ⟨C, hc⟩ := (hp R).beam.bounded L
    refine ⟨C, fun x p hx hl hr => ?_⟩
    have hm : x ∈ pocket B R :=
      ⟨hx, (lt_add_of_le_of_pos
        ((radius_le hb.nonneg x).trans (mul_le_mul_of_nonneg_left
          ((exp_ell hx).symm.le.trans (Real.exp_le_exp.mpr hl))
          (add_nonneg zero_le_one hb.nonneg))) one_pos)⟩
    change |U x p| ≤ C
    rw [heq R hm]
    exact hc x p hx hl hr

/-! ### Identifying a growing solution -/

variable {Ω : V 4 → ℝ} {C : ℝ}

namespace OutwardWeight

variable {M : Type*} [MulAction (V 4 → ℝ) M] (h : OutwardWeight k Ω C)
include h

theorem undo (m : M) : Ω • Ω⁻¹ • m = m := by
  have he : Ω * Ω⁻¹ = 1 := funext fun x => mul_inv_cancel₀ (h.pos x).ne'
  rw [← mul_smul, he, one_smul]

theorem undo' (m : M) : Ω⁻¹ • Ω • m = m := by
  rw [← mul_smul, mul_comm, mul_smul, h.undo]

theorem bounded (L : ℝ) : ∃ K, ∀ x, x ≠ 0 → ell x ≤ L → Ω x ≤ K := by
  obtain ⟨y, hy⟩ := exists_ne (0 : V 4)
  refine ⟨Real.exp (C * max 0 (L - ell y)) * Ω y, fun x hx hl =>
    (h.growth x y hx hy).trans ?_⟩
  have := h.nonneg
  have := h.pos y
  gcongr

end OutwardWeight

theorem Prism.solution (hz : Prism d (dress Ω e) Z) (h : OutwardWeight 8 Ω C)
    (hreg : (phaseGauge 2 1).mem (Ω⁻¹ • Z.1)) :
    SolRel Ω d e (Ω⁻¹ • Z.1) where
  reg := hreg
  trace y := by rw [h.undo]; exact hz.trace y
  forced x p hx hp := by rw [h.undo]; exact hz.forced x p hx hp

theorem SolRel.standard (hv : SolRel Ω d e v) (h : OutwardWeight 8 Ω C) :
    Standard d.1 (dInput 1 d.2 (dress Ω e).2) (dForceLight d.1 (output 1 d).1 (Ω • e.1))
      (Ω • v) := by
  obtain ⟨r, hr⟩ := hv.reg
  refine ⟨⟨?_, fun y p _ _ => congrFun (hv.trace y) p,
    fun x p hx hp => hv.forced _ _ hx (on_shell_ne hp), ?_⟩,
    by simp [hr.1.at_zero], fun x => (hr.1.profile x).smul _⟩
  · intro x p hx _
    have hΩ := (h.reg x hx).differentiableAt (by norm_num)
    have hΩ' : DifferentiableAt ℝ (fun z => Ω z.1) (x, p) :=
      hΩ.comp (x, p) differentiableAt_fst
    exact hΩ'.smul ((hr.1.contDiffAt hx).differentiableAt (by simp))
  · intro L
    obtain ⟨K, hK⟩ := h.bounded L
    refine ⟨K * r, fun x p hx hl _ => ?_⟩
    change |Ω x * v x p| ≤ _
    rw [abs_mul, abs_of_pos (h.pos x)]
    have hk := hK x hx hl
    exact mul_le_mul hk (PhaseBall.abs_le hr) (abs_nonneg _) ((h.pos x).le.trans hk)

theorem halo_spec (hv : SolRel Ω d e v) : SolRel Ω d e (halo Ω d e) := by
  rw [halo]
  split
  · next hd =>
      rcases d with ⟨g, b⟩
      change b = 0 at hd
      subst b
      exact ⟨phaseGauge_valid.zero_mem, by simp [dInput], by
        simp [output_one, transport_quiet _ (.refl ..)]⟩
  · exact Classical.epsilon_spec ⟨_, hv⟩

/-- Weighted output. -/
def pair (Ω : V 4 → ℝ) (d e : Seed) : Light × Tensor := (halo Ω d e, dg Ω d e)

theorem pair_prism (hv : SolRel Ω d e v) (h : OutwardWeight 8 Ω C) :
    Prism d (dress Ω e) (Ω • pair Ω d e) where
  beam := (halo_spec hv).standard h
  trace := (halo_spec hv).trace
  forced := (halo_spec hv).forced
  formula := dg_eq h.pos d e

theorem Prism.origin (hz : Prism d e Z) : Z.1 0 = 0 ∧ Z.2 0 = 0 :=
  ⟨hz.beam.zero, by rw [hz.formula]; simp⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve
