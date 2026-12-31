module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.EnergyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.GrowOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Wave estimates in the gate (Aj2.1 / Ic2)

* `Profile` involves only a periodic reference cone, its pin ray, and damping of the
  wave equation at that ray.
* `Regime` describes actual coefficients on ancient or expanding finite slabs, approaching
  the profile at the deep end and in particular making the gate outflow.
* `Ancient.uniqueness` gives normalized constraint uniqueness for a linear wave.
* `Approx.smoothing` proves all-order smoothing of solutions obtained by finite-regularity
  compactness, given smooth approximants of controlled data size.

For the ancient branch fields we apply these estimates via the Einstein gate adapter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

@[expose] public section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficients of the variable wave equation, as used for comparison to the periodic profile. -/
def coeff (g : V 4 → Mat 4 4) (a : V 4 → Jet1 E →L[ℝ] E) (x : V 4) : Coeff E :=
  (g x, grad g x, a x)

/-- Uniform hyperbolicity, deep matching and outflow. -/
structure Regime (R : Region) (d : ι → Set (V 4)) (g : ι → V 4 → Mat 4 4)
    (a : ι → V 4 → Jet1 E →L[ℝ] E) : Prop where
  smooth : ∀ i, ∀ x ∈ d i, ContDiffAt ℝ 1 (g i) x
  compact : ∃ C : Set (Coeff E), IsCompact C ∧ (∀ p ∈ C, GoodWave p.1) ∧
    ∀ i, ∀ x ∈ d i, coeff (g i) (a i) x ∈ C
  deep : ∃ p : V 4 → Coeff E, Profile R p ∧
    ∀ ε > 0, ∃ T, ∀ i, ∀ x ∈ d i, x 0 ≤ T → dist (coeff (g i) (a i) x) (p x) ≤ ε
  outflow : ∀ i, ∀ x ∈ d i, x ∉ R.inflow →
    ∀ v, (waveCone (g i x)).causal v → fderiv ℝ R.rho x v ≤ 0

/-- Part of the linearization of a quasilinear wave equation contributing to
attenuation: feed just the first derivatives to the drift term. -/
def driftCoeff (F : V 4 × Jet1 E → E) (u : V 4 → E) (x : V 4) : Jet1 E →L[ℝ] E :=
  (drift F (x, u x, grad u x)).comp (ContinuousLinearMap.snd ..)

/-- Solutions on longer and longer finite slabs. The feed and low order control are in
`Tame`. We require coefficient jets slow-growing when evaluated on the solution jets.
Coefficients (e.g. gauge sources) may also vary from slab to slab. -/
structure Approx (b : Band) (R : Region) (q : ℕ → V 4 × E → Mat 4 4)
    (F : ℕ → V 4 × Jet1 E → E) (u : ℕ → V 4 → E) : Prop where
  lo : Tendsto b.lo atTop atBot
  tame : Tame b R u
  smooth_q : ∀ n, ∀ x ∈ b.zone R 0 n, ContDiffAt ℝ ∞ (q n) (x, u n x)
  smooth_F : ∀ n, ∀ x ∈ b.zone R 0 n, ContDiffAt ℝ ∞ (F n) (x, u n x, grad (u n) x)
  slow_q : ∀ m, SlowOn (b.zone R 0) (fun n x => jnorm m (q n) (x, u n x))
  slow_F : ∀ m, SlowOn (b.zone R 0) (fun n x => jnorm m (F n) (x, u n x, grad (u n) x))
  wave : ∀ n, ∀ x ∈ b.zone R 0 n, ∀ᶠ y in 𝓝 x,
    wavePrincipal (q n (y, u n y)) (u n) y = F n (y, u n y, grad (u n) y)
  regime : Regime R (b.zone R 0) (fun n x => q n (x, u n x)) (fun n => driftCoeff (F n) (u n))

/-- Bounded (through one derivative) ancient solution with vanishing feed. -/
structure Ancient (R : Region) (hi : ℝ) (g : V 4 → Mat 4 4)
    (a : V 4 → Jet1 E →L[ℝ] E) (u : V 4 → E) : Prop where
  smooth : ∀ x ∈ R.band hi 0, ContDiffAt ℝ 2 u x
  bounded : ∃ M, ∀ x ∈ R.band hi 0, ‖(u x, grad u x)‖ ≤ M
  vanish : ∀ x ∈ R.band hi 0, x ∈ R.inflow → (u x, grad u x) = 0
  wave : ∀ x ∈ R.band hi 0, wavePrincipal (g x) u x = a x (u x, grad u x)
  regime : Regime R (fun _ : Unit => R.band hi 0) (fun _ => g) (fun _ => a)

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Region}

/-- Combining `Regime` with the periodic profile estimate, used for both results. -/
theorem current [BulkAPI] [FiniteDimensional ℝ E] {ι : Type} {d : ι → Set (V 4)}
    {g : ι → V 4 → Mat 4 4} {a : ι → V 4 → Jet1 E →L[ℝ] E} (h : Regime R d g a)
    (site : ∀ i, d i ⊆ R.K) {m : ℕ} (U : ι → Word m → V 4 → E)
    (smooth : ∀ i, ∀ x ∈ d i, ∀ I, ContDiffAt ℝ 2 (U i I) x)
    (swap : ∀ i, ∀ x ∈ d i, Stencil (fun I => grad (U i I) x))
    {e : ι → V 4 → ℝ} (err : ∀ i, ∀ x ∈ d i, ‖towerErr (g i) (a i x) (U i) x‖ ≤ e i x) :
    ∃ (K δ T : ℝ) (J : ι → V 4 → V 4), 0 < K ∧ 0 < δ ∧
      (∀ i, ∀ x ∈ d i, CurrentBounds K δ (x 0 ≤ T) ‖towerJet (U i) x‖ (e i x) (J i) x) ∧
      ∀ i, ∀ x ∈ d i, x ∉ R.inflow → fderiv ℝ R.rho x (J i x) ≤ 0 := by
  obtain ⟨C, hC, good, compact⟩ := h.compact
  obtain ⟨p, hp, deep⟩ := h.deep
  obtain ⟨K, δ, ε, J, hK, hδ, hε, flux⟩ := BulkAPI.bulk hp m hC good
  obtain ⟨T, hT⟩ := deep ε hε
  have bound (i) (x) (hx : x ∈ d i) :=
    flux (site i hx) (compact i x hx) (h.smooth i x hx) (smooth i x hx) (swap i x hx)
  refine ⟨K, δ, T, fun i => J (g i) (U i), hK, hδ, ?_, ?_⟩
  · intro i x hx
    exact ((bound i x hx).1.mono (hT i x hx)).monoErr hK.le (by simpa using err i x hx)
  · exact fun i x hx out => h.outflow i x hx out _ (bound i x hx).2

/-! ## Uniqueness -/

/-- Linear uniqueness with zero inflow on an infinite slab. Use the current at order zero. -/
public theorem Ancient.uniqueness [BulkAPI] [EnergyAPI] [FiniteDimensional ℝ E]
    {hi : ℝ} {g : V 4 → Mat 4 4} {a : V 4 → Jet1 E →L[ℝ] E} {u : V 4 → E}
    (h : Ancient R hi g a u) : ∀ x ∈ R.target hi, u x = 0 := by
  let U : Word 0 → V 4 → E := fun _ => u
  have err (x) (hx : x ∈ R.band hi 0) : ‖towerErr g (a x) U x‖ ≤ 0 := by
    rw [norm_le_zero_iff]
    funext i
    simp [towerErr, slot, towerJet, U, h.wave x hx]
  obtain ⟨K, δ, T, J, hK, hδ, flux, out⟩ := current h.regime (fun _ _ hx => hx.2)
    (fun _ => U) (fun _ x hx _ => h.smooth x hx) (fun _ _ _ _ _ j => Fin.elim0 j) (fun _ => err)
  intro y hy
  have vanish : ‖towerJet U y‖ = 0 := by
    refine EnergyAPI.vanish (R := R) (hi := hi) (s := fun x => ‖towerJet U x‖)
      hK hδ (fun x hx => flux () x hx.symm) (fun x hx => out () x hx.symm) ?_ ?_
      y ⟨hy.2.le, hy.1⟩ hy.2
    · obtain ⟨M, hM⟩ := h.bounded
      refine ⟨M, fun x hx => ?_⟩
      rw [abs_norm]; unfold towerJet
      simpa [U] using hM x hx.symm
    · intro x hx hin
      rw [norm_eq_zero]
      exact funext fun _ => h.vanish x hx.symm hin
  exact congrArg Prod.fst (congrFun (norm_eq_zero.mp vanish) default)

/-! ## Smoothing -/

variable {b : Band} {q : ℕ → V 4 × E → Mat 4 4} {F : ℕ → V 4 × Jet1 E → E}
    {u : ℕ → V 4 → E}

/-- The allowance for the commutation error pays only linearly in highest derivatives;
all lower factors have pointwise slow bounds. -/
theorem slow_error (h : Approx b R q F u) {m : ℕ}
    (sq : SlowSq b R (fun n => jnorm m (u n)))
    (low : ∀ r : ℝ, 0 < r → SlowOn (b.zone R r) (fun n => jnorm (m - 3) (u n)))
    (C : ℝ) (d : ℕ) :
    SlowSq b R (fun n x => C * (2 + jnorm m (q n) (x, u n x) +
      jnorm m (F n) (x, u n x, grad (u n) x) + jnorm (m - 3) (u n) x) ^ d *
      (1 + jnorm m (u n) x)) := by
  refine ((SlowSq.const 1).add sq).mul ?_ ?_
  · intro n x hx
    have le (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hu := h.tame.smooth n x hx
    have hu' := hu.continuousAt
    have hd := (hu.grad (k := 0) (by simp)).continuousAt
    have hq := ((h.smooth_q n x hx).of_le (le m)).continuousAt_jnorm
    have hF := ((h.smooth_F n x hx).of_le (le m)).continuousAt_jnorm
    have jets := ((continuousAt_const (y := (2 : ℝ))).add
      (hq.comp (x := x) (continuousAt_id.prodMk hu'))).add
      (hF.comp (x := x) (continuousAt_id.prodMk (hu'.prodMk hd)))
    exact continuousAt_const.mul ((jets.add (hu.of_le (le _)).continuousAt_jnorm).pow d)
  · intro r hr
    have jets := (((SlowOn.const 2).add (h.slow_q m)).add (h.slow_F m)).mono
      (b.zone_anti hr.le)
    exact (SlowOn.const C).mul ((jets.add (low r hr)).pow d)

/-- To raise slow slice L² bounds from m to m+1 use the current at derivative order m.
The wave error only needs previous bounds (plus slow coefficient jets), so is acceptable
in the integrated estimate. -/
theorem step [CommAPI] [BulkAPI] [EnergyAPI] [FiniteDimensional ℝ E]
    (h : Approx b R q F u) : Step b R u := by
  intro m hm sq low
  obtain ⟨C, d, -, bounds⟩ := CommAPI.bounds E hm
  have hpro (n) (x) (hx : x ∈ b.zone R 0 n) :=
    bounds (h.tame.smooth n x hx) (h.smooth_q n x hx) (h.smooth_F n x hx) (h.wave n x hx)
  let U (n) (I : Word m) := prolong I (u n)
  obtain ⟨K, δ, T, J, hK, hδ, flux, out⟩ := current h.regime (fun _ _ hx => hx.2) U
    (fun n x hx I => ((hpro n x hx).smooth I).of_le (by decide))
    (fun n x hx => (hpro n x hx).stencil) (fun n x hx => (hpro n x hx).err)
  have gain : SlowSq b R (fun n x => ‖towerJet (U n) x‖) := by
    refine EnergyAPI.finite hK hδ flux out (slow_error h sq low C d) ?_ ?_
    · refine (h.tame.feed (m + 1)).of_le fun n x hx => ?_
      rw [abs_norm]
      exact (hpro n x hx.1).norm_le
    · intro n x hx
      refine (continuousAt_pi.mpr fun I => ?_).norm
      have hs := (hpro n x hx).smooth I
      exact hs.continuousAt.prodMk (hs.grad (k := 0) (by simp)).continuousAt
  refine ((sq.add gain).const_mul C).of_le ?_ ?_
  · exact fun n x hx =>
      ((h.tame.smooth n x hx).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_jnorm
  · intro n x hx
    rw [abs_of_nonneg (jnorm_nonneg ..)]
    exact (hpro n x hx).jnorm_le

/-- All-order smoothing and subexponential bounds. -/
public theorem Approx.smoothing [CommAPI] [BulkAPI] [EnergyAPI] [BootAPI]
    [FiniteDimensional ℝ E] (h : Approx b R q F u) {v : V 4 → E}
    (lim : ∀ x ∈ R.target b.hi, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Smooth R b.hi v :=
  BootAPI.boot h.tame (step h) h.lo lim

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
