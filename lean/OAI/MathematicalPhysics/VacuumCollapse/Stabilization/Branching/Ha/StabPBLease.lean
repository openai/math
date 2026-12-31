module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBArmor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.HaCure
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Consequences of stability of the two auxiliary equations

See Ha3–5; used also to recover vacuum after playback (see Vu1) and elsewhere.

* `BarrierAPI`: vanishing of C, vacuum, and linearization.
* `LeaseAPI`: persistence of auxiliary stability, and solving with bounded
  smooth forcing, with or without retarded support.
* `SiegeAPI`: some further consequences in I. In particular,
  a long-time estimate for both auxiliary equations when the coefficients
  are varied near a periodic station.

Statements are in terms of the unregularized operators of `Core`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra
open scoped ENat
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

/-! ## Repetition -/

section

variable {P : ℝ} {n : ℕ} {u : Ground G} {K : Set (V 3)}

private lemma tx_period {E : Type*} {f : V 4 → E}
    (h : Function.Periodic f (tx P 0)) (n : ℕ) :
    Function.Periodic f (tx (n * P) 0) := by
  rw [← smul_zero (n : ℝ) (A := V 3), tx_smul, Nat.cast_smul_eq_nsmul]
  exact h.nsmul n

private lemma repeat_zephyr {B : ℝ}
    (h : ∃ ν < B, Gear.Zephyr P ν (met u) K) (hn : 0 < n) :
    ∃ ν < B, Gear.Zephyr (n * P) ν (met u) K := by
  obtain ⟨ν, hν, hz⟩ := h
  exact ⟨ν, hν, { hz with
    one := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hz.one
    period := tx_period hz.period _ }⟩

private lemma repeat_damped {s : Scene} (h : s.Damped P u K) (n : ℕ) :
    s.Damped (n * P) u K := by
  obtain ⟨e, hp, he⟩ := h
  exact ⟨e, tx_period hp _, he⟩

lemma ArmorI.repeat {θ i} (h : ArmorI θ i u P) (hn : 0 < n) :
    ArmorI θ i u (n * P) :=
  ⟨repeat_damped h.damped _, repeat_zephyr h.zephyr hn, h.stable⟩

lemma ArmorE.repeat {θ e ξ r} (h : ArmorE θ e ξ r u P) (hn : 0 < n) :
    ArmorE θ e ξ r u (n * P) :=
  ⟨⟨repeat_damped h.guard.damped _, repeat_zephyr h.guard.zephyr hn, h.guard.zero⟩, h.stable⟩

end

/-! ## Clearing the physical constraint -/

/-- Here the no-past-wave condition is used directly: no damping or
ray frequency assumption is needed to clear a chamber, by applying
the condition to solutions assembled from the constraint C. For E this
uses the homogeneous inflow obtained from overlap. -/
class BarrierAPI : Prop where
  clear {i u k P} (hi : HallI i u k P) (hk : 1000000 ≤ k)
      (ha : i.shrink.Armored u ki shopI)
      (hf : ∀ t x, x ∈ ki → i.shrink.F u t x = 0) :
    (∀ t x, x ∈ ki → i.shrink.C u t x = 0) ∧
    (∀ z : V 4, sp z ∈ ki → weft .i u z = 0)

  clear_pair {i e ξ r u v k P} (hi : HallI i u k P) (he : HallE e ξ r v k P)
      (hk : 1000000 ≤ k)
      (hai : i.shrink.Armored u ki shopI)
      (hae : (e.expand ξ).Armored v (ke r) (shopE r))
      (hc : Cipher i e k P)
      (hf : ∀ t x, x ∈ ki → i.shrink.F u t x = 0)
      (hp : Pairing e ξ r u v)
      (ho : (e.expand ξ).output v = 0) :
    (∀ t x, x ∈ ki → i.shrink.C u t x = 0) ∧
    (∀ t x, x ∈ ke r → (e.expand ξ).C v t x = 0) ∧
    VacPair r u v

  tangent {θ i e ξ r u v k P} (h : Fort θ i e ξ r u v k P)
      (hk : 1000000 ≤ k)
      {du dv : Ground G} {dξ}
      (hdu : Profile 500 du) (hdv : Profile 500 dv)
      (hi : (Iso 500 univ).mem du) (he : (Iso 500 univ).mem dv)
      (hf : ∀ t x, x ∈ ki → i.shrink.dF u du t x = 0)
      (hp : Variation e ξ r u v du dv dξ)
      (ho : e.readA dv + dξ = 0) :
    (∀ t x, x ∈ ki → i.shrink.dC u du t x = 0) ∧
    (∀ t x, x ∈ ke r → (e.expand ξ).dC v dv t x = 0) ∧
    VacVariation r u v du dv

namespace HallI

export BarrierAPI (clear clear_pair)
end HallI

namespace Fort

export BarrierAPI (tangent)

lemma clear [BarrierAPI] {θ i e ξ r u v k P} (h : Fort θ i e ξ r u v k P)
    (hk : 1000000 ≤ k) :
    (∀ t x, x ∈ ki → i.shrink.C u t x = 0) ∧
    (∀ t x, x ∈ ke r → (e.expand ξ).C v t x = 0) ∧
    VacPair r u v :=
  h.hallI.clear_pair h.hallE hk h.armorI.stable h.armorE.stable
    h.cipher h.west_eq h.pair h.out_zero

end Fort

/-! ## Legality of auxiliary solves; persistence -/

/-- Bounded inversion on a chamber K with homogeneous inflow Z. Not
asserting uniqueness of the solution outside K. Force and solution
regularity are given globally (no equation required outside K). -/
structure Scene.Lease (s : Scene) (θ : Turf) (u : Ground G) (K Z : Set (V 3))
    (k : ℕ∞) : Prop where
  solve (a : Aux) (n : ℕ) (hlo : 500 ≤ n) (hn : (n : ℕ∞) + 3000 ≤ k) (hS : n ≤ θ.S)
      (f : Ground X) (hf : Profile n f)
      (hi : (Iso n univ).mem f)
      (hz : ∀ t x, x ∈ Z → f t x = 0) :
    ∃ w : Ground X, Profile (n - 200 : ℕ) w ∧
      (Iso (n - 200) univ).mem w ∧
      (∀ t x, x ∈ Z → w t x = 0) ∧
      (∀ t x, x ∈ K → s.aux a u w t x = f t x) ∧
      ((∃ T, ∀ t ≤ T, f t = 0) → ∃ T, ∀ t ≤ T, w t = 0)
  zero (a : Aux) (w : Ground X)
      (hw : Profile 100 w) (hi : (Iso 100 univ).mem w)
      (hz : ∀ t x, x ∈ Z → w t x = 0)
      (he : ∀ t x, x ∈ K → s.aux a u w t x = 0) :
    ∀ t x, x ∈ K → w t x = 0

/-- For persistence, note the fixed chamber geometries (radius, period).
In E this is just about the auxiliary part of stability; the Guard
for the varied station is a separate hypothesis. -/
class LeaseAPI : Prop where
  leaseI {i u k P} {θ : Turf} (hi : HallI i u k P)
      (hk : 1000000 ≤ k) (ha : ArmorI θ i u P) (hθ : θ.Valid) :
    i.shrink.Lease θ u ki ∅ k

  leaseE {e ξ r v k P} {θ : Turf} (he : HallE e ξ r v k P)
      (hk : 1000000 ≤ k) (ha : ArmorE θ e ξ r v P) (hθ : θ.Valid) :
    (e.expand ξ).Lease θ v (ke r) (ke 0.133) k

  persistI {θ i u P} (ha : ArmorI θ i u P)
      (hi : HallI i u 1000000 P) (hθ : θ.Valid)
      {i' : Hy Setup} {u' : Hy (Ground G)}
      (he : Ev (HallI i' u' 1000000 P))
      (hu : u' - u ≺₀g[Iso 1000000 univ] 1)
      (hc : i.Approx 1000000 i') :
    Ev (ArmorI θ i' u' P)

  persistE {θ e ξ r v P} (ha : ArmorE θ e ξ r v P)
      (hi : HallE e ξ r v 1000000 P) (hθ : θ.Valid)
      {e' : Hy Setup} {ξ' : Hy (Slots ℝ)} {v' : Hy (Ground G)}
      (he : Ev (HallE e' ξ' r v' 1000000 P))
      (hv : v' - v ≺₀g[Iso 1000000 univ] 1)
      (hc : e.Approx 1000000 e')
      (hx : ξ' - ξ ≺₀g[slotsGauge] 1)
      (hg : Ev (Guard θ e' ξ' r v' P)) :
    Ev (ArmorE θ e' ξ' r v' P)

namespace HallI

export LeaseAPI (leaseI)
end HallI

namespace HallE

export LeaseAPI (leaseE)
end HallE

namespace ArmorI

export LeaseAPI (persistI)
end ArmorI

namespace ArmorE

export LeaseAPI (persistE)
end ArmorE

/-! ## Shrinking chamber estimates -/

/-- Estimate on a slab whose initial time is on the period grid.
Allows shrinking to radius 0.1324 (Vu). The forcing can be measured
either directly or with the normalizer applied. -/
def Scene.Kick (s : Scene) (u : Ground G) (P C β : ℝ) : Prop :=
  ∀ (a : Aux) (w : Ground X) {R : ℝ}, (R = 0.1324 ∨ R = 0.133) →
  ∀ {m : ℤ} {t B ε : ℝ}, m * P < t →
    (∀ z : V 4, z 0 ∈ Icc (m * P) t → rad (sp z) ≤ R →
      ContDiffAt ℝ 200 w.uncurry z) →
    (∀ x, rad x ≤ R → jnorm 100 w.uncurry (tx (m * P) x) ≤ B) →
    ((∀ z : V 4, z 0 ∈ Icc (m * P) t → rad (sp z) ≤ R →
        jnorm 100 (s.aux a u w).uncurry z ≤ ε) ∨
     (∀ z : V 4, z 0 ∈ Icc (m * P) t → rad (sp z) ≤ R →
        jnorm 100 (a.N u (s.aux a u w)).uncurry z ≤ ε)) →
    ∀ x, rad x ≤ R →
      ‖w.j1 t x‖ ≤ C * (B * Real.exp (β * (t - m * P)) + ε)

/-- Growth allowed in the past, tested just at starts of periods.
Used only with functions known to be this differentiable. -/
def GridRate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ) (n : ℕ) (w : Ground E) : Prop :=
  ∃ B : ℝ, ∀ m : ℤ, m ≤ 0 → ∀ x ∈ ki,
    jnorm n w.uncurry (tx (m * P) x) ≤ B * Real.exp (-2 * (m * P))

class SiegeAPI : Prop where
  /-- Robust estimate. The actual coefficients need not be periodic.
  Asking here only for variations that keep the setup fixed (the effect
  of varying the other inputs is controlled through u and env). -/
  kick {θ i u k P} (hi : HallI i u k P)
      (hk : 1000000 ≤ k) (ha : ArmorI θ i u P) (hθ : θ.Valid) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ β < (-2 : ℝ),
      i.shrink.Kick u P C β ∧
      (∀ (s : Scene) (v : Ground G), s.setup = i →
        Profile 500000 v →
        Profile 500000 (s.env v) →
        (∀ z, jnorm 500000 (Ground.uncurry (v - u)) z ≤ δ) →
        (∀ z, jnorm 500000 (Ground.uncurry (s.env v - i.shrink.env u)) z ≤ δ) →
        s.Kick v P C β)

  /-- Auxiliary past uniqueness even if solving on a smaller
  backward-invariant set carrying the sensors. -/
  blackout {θ i u k P} (hi : HallI i u k P)
      (hk : 1000000 ≤ k) (ha : ArmorI θ i u P) (hθ : θ.Valid)
      {H : Set (V 4)} (hc : IsClosed H) (hs : H ⊆ sp ⁻¹' ki)
      (hp : ∀ z ∈ H, PDE.PastStep (met u) H z) (hr : i.sensors ⊆ H)
      (a : Aux) (w : Ground X) (hw : ∀ z ∈ H, ContDiffAt ℝ 2 w.uncurry z)
      (he : ∀ z ∈ H, (i.shrink.aux a u w).uncurry z = 0)
      (hcd : ∀ m : ℤ, m ≤ 0 → ∀ x ∈ ki, ContDiffAt ℝ 100 w.uncurry (tx (m * P) x))
      (hg : GridRate P 100 w) :
    ∀ z ∈ H, w.j1.uncurry z = 0

  /-- Linearized vacuum conclusion with growth tested only on
  the grid. -/
  «seal» {θ i u k P} (hi : HallI i u k P)
      (hk : 1000000 ≤ k) (ha : ArmorI θ i u P) (hθ : θ.Valid)
      (hf : ∀ t x, x ∈ ki → i.shrink.F u t x = 0)
      (v : Ground G) (hv : ∀ z : V 4, sp z ∈ ki → ContDiffAt ℝ 200 v.uncurry z)
      (he : ∀ t x, x ∈ ki → i.shrink.dF u v t x = 0)
      (hg : GridRate P 200 v) :
    (∀ t x, x ∈ ki → i.shrink.dC u v t x = 0) ∧
    (∀ z : V 4, sp z ∈ ki → dWeft .i u v z = 0)

  /-- A retarded metric variation forced by B is pure gauge, on
  such a set, by constructing the gauge vector field on the full
  chamber and using domain of dependence. -/
  pure {θ i u k P} (hi : HallI i u k P)
      (hk : 1000000 ≤ k) (ha : ArmorI θ i u P) (hθ : θ.Valid)
      (hf : ∀ t x, x ∈ ki → i.shrink.F u t x = 0)
      {H : Set (V 4)} (hc : IsClosed H) (hs : H ⊆ sp ⁻¹' ki)
      (hp : ∀ z ∈ H, PDE.PastStep (met u) H z) (hr : i.sensors ⊆ H)
      (a : Ground X) (hcd : Profile 1000 a)
      (hz : ∃ T, ∀ t, T ≤ |t| → a t = 0)
      (v : Ground G) (hv : ∀ z ∈ H, ContDiffAt ℝ 3 v.uncurry z)
      (hw : ∃ T, ∀ z ∈ H, z 0 ≤ T → v.uncurry z = 0)
      (he : EqOn (NE u (i.shrink.dF u v)).uncurry (i.shrink.B u a).uncurry H) :
    ∃ w : Ground X, Profile 2 w ∧ (∃ T, ∀ t ≤ T, w t = 0) ∧
      EqOn v.uncurry (i.shrink.J u w).uncurry H

namespace HallI

export SiegeAPI (kick blackout «seal» pure)
end HallI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
