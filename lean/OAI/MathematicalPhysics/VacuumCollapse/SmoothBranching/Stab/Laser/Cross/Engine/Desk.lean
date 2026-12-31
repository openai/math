module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Phase

/-!
# Crossing amplitude

Construct the amplitude, working to any polynomial accuracy. See also [V] M3,
in particular the use of a translation mode.

`W` is the amplitude operator (the conjugated probe operator without its
eikonal-defect term). To leading order we have

    W = W₀ + K J,
    J = m ∂θ + b₀ fast.

The small parameters b and k = K⁻¹ are not ordered; `K b` can even be quite
large! To run a regular iteration gaining ρ per step, we need W to act to
leading order as W₀ on suitable lifts of slow profiles, i.e., we need to
correct a slow profile into the (approximate) kernel of J.

* Direct case. Use the translation mode Z times a slow scalar unknown.
  The `fast` operator on Z gains k by translation symmetry. Commuting
  `fast` with the scalar multiplier produces (modulo k) a term in ∂θZ
  with slow coefficient — just what we need to close the equation on the
  scalar.
* Transpose case. J has an angle derivative on the outside, except for
  the rank-one potential. We *pretend* it too is of that form,
  introducing a new scalar unknown. This lets us write down a solvable
  system with no mean obstruction. The mismatch with our pretense is
  proved small via a flux identity with the translation mode.

We also use a ripple primitive for nonconstant defect; the `fast` term
is harmless there thanks to the gain k.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Desk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix TensorRing.Gen Ultra.Grow

open Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open A
open scoped Tally

variable {ι : Type} {S : Stage}
local notation "β" => S.ω.sub
local notation "K" => S.K
local notation "k" => S.K⁻¹

variable (d : Desk ι S)

abbrev b₀ : A S := C (-Complex.I) * R d.b

theorem mute_b₀ : Mute d.b₀ := by tally []

theorem D_b₀ i : D i d.b₀ = 0 := by
  simp only [b₀, R, D_mul, D_C, zero_mul, mul_zero, add_zero]

variable [Fintype ι]

/-- Conjugated amplitude operator. -/
def W (τ : Bool) (φ) (f : ι → A S) (u) :=
  d.b₀ * d.P τ f u +
  (R d.σ * ds (f u) + ∑ i, d.V' φ i * d.grad i (f u)) +
  ∑ v, d.M τ φ u v * f v

/-- Leading slow transport. -/
def W₀ (τ : Bool) (f : ι → A S) (u) :=
  d.L (f u) + ∑ v, d.M₀ τ u v * f v

/-- Leading fast transport (factor K removed). -/
def J (τ : Bool) (f : ι → A S) (u) :=
  d.m * D 0 (f u) + d.b₀ * d.fast τ f u

theorem flash_J τ f u : Flash (d.J τ f u) := by
  unfold J
  tally [d.flash_fast τ f u]

variable {f g : ι → A S} {r : Hy ℝ} {φ : A S} {τ : Bool}

theorem W₀_sub τ u : d.W₀ τ (f - g) u = d.W₀ τ f u - d.W₀ τ g u := by
  simp only [W₀, L, flow, Pi.sub_apply, ds, dx, D_sub]
  tensor_ring over ℂ

namespace Ready

variable {d} (h : Ready d)
include h

theorem W_add τ φ u :
    d.W τ φ (f + g) u = d.W τ φ f u + d.W τ φ g u := by
  simp only [W, h.split, slow_add, fast_add, Pi.add_apply, ds, D_add, grad_add]
  tensor_ring over ℂ

theorem W_tight (hf : ∀ u, Tight (f u)) τ φ u : Tight (d.W τ φ f u) := by
  rw [W, h.split]
  unfold grad
  tally [hf, d.tight_slow hf, d.tight_fast hf]

theorem W₀_mild (hf : ∀ u, Mild .b r (f u)) τ u : Mild .c r (d.W₀ τ f u) := by
  unfold W₀ L flow
  tally [hf, h.V₀, h.M₀]

theorem W_diff (hp : d.Phase φ) (hf : ∀ u, Mild .b r (f u))
    (ht : τ = true → S.W.Flat) (u) :
    Mild .c (d.ρ * r) (d.W τ φ f u - d.W₀ τ f u - R K * d.J τ f u) := by
  have e : d.W τ φ f u - d.W₀ τ f u - R K * d.J τ f u =
      d.b₀ * d.slow τ f u +
      (∑ i, (d.V' φ i - d.V₀ i) * d.grad i (f u)) +
      ∑ v, (d.M τ φ u v - d.M₀ τ u v) * f v := by
    rw [W, W₀, J, h.split, eq_sub_iff_add_eq.mpr (h.leading (f u)).symm]
    tensor_ring! over ℂ
  rw [e]
  tally [h.slow_mild ht hf, h.V_diff hp, h.M_diff hp, hf, h.grad_bound (hf u), h.rates]

/-- On the oscillatory part one ripple suffices to improve the defect. -/
theorem W_ripple (hp : d.Phase φ) (hf : ∀ u, Mild .c r (f u))
    (ht : τ = true → S.W.Flat) (u) :
    Mild .c (d.ρ * r) (d.W τ φ (fun u => d.ripple (f u)) u - (f u - mean (f u))) := by
  let g := fun u => d.ripple (f u)
  have hg (u) : Mild .b (k * r) (g u) := h.ripple_gain (hf u)
  have e : d.W τ φ g u - (f u - mean (f u)) =
      d.W τ φ g u - d.W₀ τ g u - R K * d.J τ g u +
      d.W₀ τ g u + R K * d.b₀ * d.fast τ g u := by
    rw [J, ← h.ripple_eq]
    unfold g
    tensor_ring! over ℂ
  rw [e]
  tally [h.W_diff hp hg ht, h.W₀_mild hg, h.fast_mild ht hg, h.rates]

end Ready

/-- Specification for a lift of `f` into approximate kernel. -/
structure Lift (τ : Bool) (r : Hy ℝ) (f q : ι → A S) : Prop where
  tight u : Tight (q u)
  flash u : Flash (q u - f u)
  small u : Mild .b (d.ρ * r) (q u - f u)
  defect u : Mild .c (k * d.ρ * r) (d.J τ q u)

/-! ## Lift for forward operator -/

/-- Slow scalar defect. -/
def direct (f : ι → A S) (y : A S) :=
  d.m * y + d.b₀ * ((∑ i, d.t₀ i * dx i y) + ∑ v, d.ℓ v * f v)

variable {y : A S}

namespace Ready

variable {d} (h : Ready d)
include h

theorem direct_mute (hf : ∀ u, Mute (f u)) (hy : Mute y) : Mute (d.direct f y) := by
  unfold direct
  tally [hf, hy, h.guard.mute_m, h.mute_t₀, h.mute_ℓ]

/-- Scalar Neumann series. -/
theorem direct_solve (hf : ∀ u, Mild .b r (f u)) (hm : ∀ u, Mute (f u))
    (ht : ∀ u, Tight (f u)) :
    ∃ y, Mute y ∧ Tight y ∧
      (∀ p : Fire S, Hot β p (d.ρ * r / p.d) y) ∧
      (∀ p : Fire S, Hot β p (k * d.ρ * r / p.d ^ 2) (d.direct f y)) := by
  let P := fun ε : Hy ℝ =>
      (∃ y, Mute y ∧ Tight y ∧
        (∀ p : Fire S, Hot β p (d.ρ * r / p.d) y) ∧
        ∀ p : Fire S, Hot β p (ε * r / p.d ^ 2) (d.direct f y))
  suffices hit : ∃ ε, P ε ∧ ε ≲[β] k * d.ρ by
    obtain ⟨ε, ⟨y, a, b, c, hf⟩, hε⟩ := hit
    exact ⟨y, a, b, c, fun p => by tally [hf, hε]⟩
  apply iterate P h.small h.small.pos (by ugrow [S.ω.K_poly])
  · refine ⟨0, .zero, .zero, fun _ => .zero, fun p => ?_⟩
    unfold direct
    tally [h.guard.m_hot, h.t₀, h.ℓ, hf, h.rates]
  rintro ε _ hε ⟨y, my, ty, hy, hd⟩
  let z := d.n * d.direct f y
  have hz (p : Fire S) : Hot β p (ε * r / p.d) z := by
    unfold z
    tally [hd, h.guard.n_hot]
  refine ⟨y - z, ?_, ?_, fun p => ?_, fun p => ?_⟩
  · unfold z
    tally [my, h.guard.mute_n, h.direct_mute hm my]
  · unfold z direct
    tally [ty, ht]
  · tally [hy, hz, hε]
  have e : d.direct f (y - z) = -(d.b₀ * ∑ i, d.t₀ i * dx i z) := by
    have c : d.m * z = d.direct f y := by rw [←one_mul (d.direct f y), ←h.guard.mn, mul_assoc]
    rw [direct, mul_sub, c]
    simp only [direct, dx, D_sub]
    tensor_ring over ℂ
  rw [e]
  tally [hz, h.t₀, h.rates]

theorem lift_forward (hZ : d.Translation)
    (hf : ∀ u, Mild .b r (f u)) (hm : ∀ u, Mute (f u)) (ht : ∀ u, Tight (f u)) :
    ∃ q, d.Lift false r f q := by
  obtain ⟨y, my, ty, hy, hd⟩ := h.direct_solve hf hm ht
  let q := fun u => f u + d.Z u * y
  have e u : q u - f u = d.Z u * y := add_sub_cancel_left ..
  refine ⟨q, ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩⟩
  · unfold q
    tally [ht, ty]
  · rw [e]
    tally [h.flash_Z]
  · rw [e]
    apply (h.flash_Z u).mul_right.tame
    intro p
    tally [h.Z_hot, hy, h.rates]
  apply (d.flash_J false q u).tame
  intro p
  have fact : d.J false q u =
      D 0 (d.Z u) * (d.direct f y + d.b₀ * ∑ i, (d.t i - d.t₀ i) * dx i y) +
      d.b₀ * d.fast false d.Z u * y := by
    have prime v : D 0 (q v) = D 0 (d.Z v) * y := by
      unfold q
      rw [D_add, (hm v).d_zero, zero_add, D_mul, my.d_zero,
        mul_zero, add_zero]
    simp only [J, fast, H, prime]
    simp only [q, direct, dx, D_mul, my.d_zero]
    tensor_ring! over ℂ
  rw [fact]
  tally [h.Z_hot, hd, h.diff_t, hy, h.fast_Z hZ, h.rates]

end Ready

/-! ## Lift for transpose

Flat case only. We use two unknowns: the lifted profile q and an auxiliary
scalar v. Writing ′ for ∂θ, the latter is designed so that v′ approximately
equals Z′·q. We use this substitution to "integrate" J, and write down
an additional scalar equation designed using a flux pairing with Z. The
important point is this larger system is perturbative. Only after solving
do we deduce that our substitution works. -/

def pair (q : ι → A S) := ∑ u, D 0 (d.Z u) * q u

def mismatch (q : ι → A S) (v : A S) := d.pair q - D 0 v

def current (q : ι → A S) (u) := d.m * q u - d.b₀ * d.HT q u

/-- First equation (defect). -/
def first (f q : ι → A S) (v : A S) (u) :=
  d.current q u + d.b₀ * d.ℓ u * v -
  (d.m * f u - d.b₀ * mean (d.HT f u))

/-- Smaller terms in second equation. -/
def lower (q : ι → A S) (v : A S) :=
  -(∑ u, d.Z u * d.current q u) +
  d.b₀ * d.c * d.pair q +
  d.b₀ * ∑ i, dx i (d.t₀ i * v)

def second (q : ι → A S) (v : A S) := d.m * v + d.lower q v

variable {q q' : ι → A S} {v v' : A S} {ε : Hy ℝ}

theorem lower_sub :
    d.lower (q - q') (v - v') = d.lower q v - d.lower q' v' := by
  simp only [lower, pair, current, Pi.sub_apply, HT_sub, mul_sub, dx, D_sub]
  tensor_ring! over ℂ

theorem tight_first (hf : ∀ u, Tight (f u)) (hq : ∀ u, Tight (q u)) (hv : Tight v) u :
    Tight (d.first f q v u) := by
  unfold first current
  tally [hf, hq, hv, d.tight_HT hf, d.tight_HT hq]

theorem tight_second (hq : ∀ u, Tight (q u)) (hv : Tight v) :
    Tight (d.second q v) := by
  unfold second lower pair current
  tally [hq, hv, d.tight_HT hq]

theorem flash_first (hq : ∀ u, Flash (q u - f u)) (hv : Flash v) u :
    Flash (d.first f q v u) := by
  have e : d.first f q v u =
      d.current (q - f) u + d.b₀ * (d.ℓ u * v - D 0 (prim (d.HT f u))) := by
    simp only [first, current, Pi.sub_apply, HT_sub, mean]
    tensor_ring! over ℂ
  rw [e]
  simp only [current, Pi.sub_apply]
  tally [hq, hv, d.flash_HT (f := q - f) hq]

namespace Ready

variable {d} (h : Ready d)
include h

theorem flash_second (hv : Flash v) : Flash (d.second q v) := by
  unfold second lower pair
  tally [hv, h.flash_Z]

theorem pair_hot (ha : S.W.Flat) (p : Fire S) (hq : ∀ u, Hot β p r (q u)) :
    Hot β p (d.ρ * r) (d.pair q) := by
  unfold pair
  tally [ha, h.Z_hot, hq]

theorem lower_hot (ha : S.W.Flat) (p : Fire S)
    (hq : ∀ u, Hot β p r (q u)) (hv : Hot β p r v) :
    Hot β p (d.ρ * r) (d.lower q v) := by
  unfold lower current
  tally [ha, h.guard.m_hot, hq, h.HT_hot p hq, h.Z_hot,
    h.pair_hot ha p hq, h.c, h.t₀, hv, h.rates]

end Ready

/-- Invariant at prescribed defect scale. -/
structure State (r : Hy ℝ) (f q : ι → A S) (v : A S) (ε : Hy ℝ) : Prop where
  tight_q u : Tight (q u)
  tight_v : Tight v
  flash_q u : Flash (q u - f u)
  flash_v : Flash v
  hot_q (p : Fire S) u : Hot β p (d.ρ * r) (q u - f u)
  hot_v (p : Fire S) : Hot β p (d.ρ * r) v
  first (p : Fire S) u : Hot β p (ε * r) (d.first f q v u)
  second (p : Fire S) : Hot β p (ε * r) (d.second q v)

namespace Ready

variable {d} (h : Ready d)
include h

theorem start (ha : S.W.Flat) (hf : ∀ u, Mild .b r (f u)) (ht : ∀ u, Tight (f u)) :
    d.State r f f 0 d.ρ where
  tight_q := ht
  tight_v := .zero
  flash_q _ := by rw [sub_self]; exact .zero
  flash_v := .zero
  hot_q _ _ := by rw [sub_self]; exact .zero
  hot_v _ := .zero
  first p u := by
    rw [first, current, mul_zero, add_zero, sub_sub_sub_cancel_left]
    tally [ha, h.HT_hot p (fun u => (hf u).hot p), h.rates]
  second p := by
    rw [second, mul_zero, zero_add]
    exact h.lower_hot ha p (fun u => (hf u).hot p) .zero

theorem improve (ha : S.W.Flat) (ht : ∀ u, Tight (f u)) (hs : d.State r f q v ε)
    (hε : ε ≲[β] d.ρ) :
    ∃ q' v', d.State r f q' v' (d.ρ * ε) := by
  let x := fun u => d.n * d.first f q v u
  let y := d.n * d.second q v
  have hx (p : Fire S) (u) : Hot β p (ε * r) (x u) := by
    unfold x
    tally [ha, h.guard.n_hot, hs.first]
  have hy (p : Fire S) : Hot β p (ε * r) y := by
    unfold y
    tally [ha, h.guard.n_hot, hs.second]
  refine ⟨q - x, v - y, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u
    rw [Pi.sub_apply]
    unfold x
    tally [hs.tight_q, d.tight_first ht hs.tight_q hs.tight_v]
  · unfold y
    tally [hs.tight_v, d.tight_second hs.tight_q hs.tight_v]
  · intro u
    rw [Pi.sub_apply, sub_right_comm]
    unfold x
    tally [hs.flash_q, d.flash_first hs.flash_q hs.flash_v]
  · unfold y
    tally [hs.flash_v, h.flash_second (q := q) hs.flash_v]
  · intro p u
    rw [Pi.sub_apply, sub_right_comm]
    tally [hs.hot_q, hx, hε]
  · intro p
    tally [hs.hot_v, hy, hε]
  · intro p u
    have e : d.m * x u = d.first f q v u := by
      unfold x; rw [←mul_assoc, h.guard.mn, one_mul]
    have e' : d.first f (q - x) (v - y) u = d.b₀ * (d.HT x u - d.ℓ u * y) := by
      rw [first, current, Pi.sub_apply, HT_sub, mul_sub, e, first, current]
      tensor_ring! over ℂ
    rw [e']
    tally [ha, h.HT_hot p (hx p), h.ℓ, hy, h.rates]
  · intro p
    have e : d.m * y = d.second q v := by
      unfold y; rw [←mul_assoc, h.guard.mn, one_mul]
    have e' : d.second (q - x) (v - y) = -d.lower x y := by
      rw [second, lower_sub, mul_sub, e, second]
      tensor_ring! over ℂ
    rw [e']
    tally [h.lower_hot ha p (hx p) (hy p)]

theorem state (ha : S.W.Flat) (hf : ∀ u, Mild .b r (f u)) (ht : ∀ u, Tight (f u)) :
    ∃ q v, d.State r f q v (k * d.ρ) := by
  obtain ⟨ε, ⟨q, v, hs⟩, hε⟩ :=
    iterate (fun e => ∃ q v, d.State r f q v e) h.small h.small.pos
      (goal := k * d.ρ) (by ugrow [S.ω.K_poly])
      ⟨_, _, h.start ha hf ht⟩
      (by rintro ε _ he ⟨q, v, hs⟩; exact h.improve ha ht hs he)
  exact ⟨q, v, { hs with
    first := fun p u => by tally [hs.first, hε]
    second := fun p => by tally [hs.second, hε] }⟩

/-! ### Flux and the mismatch equation -/

theorem J_current u :
    d.J true q u = D 0 (d.current q u) + d.b₀ * d.ℓ u * d.pair q := by
  simp only [J, fast, current, pair, D_sub, D_mul, D_C, b₀, h.guard.mute_m.d_zero]
  tensor_ring! over ℂ

theorem J_first (hm : ∀ u, Mute (f u)) u :
    d.J true q u = D 0 (d.first f q v u) + d.b₀ * d.ℓ u * d.mismatch q v := by
  rw [h.J_current, mismatch, first]
  simp only [D_sub, D_add, D_mul, D_C, b₀, (h.mute_ℓ _).d_zero, h.guard.mute_m.d_zero,
    (hm _).d_zero, mute_mean.d_zero]
  tensor_ring! over ℂ

/-- Pairing the leading fast operator with the translation mode. -/
theorem pair_flux :
    (∑ u, d.Z u * d.J true q u) =
      D 0 ((∑ u, d.Z u * d.current q u) - d.b₀ * d.c * d.pair q) -
      d.m * d.pair q -
      d.b₀ * (∑ i, dx i (d.t i * d.pair q)) +
      d.b₀ * (∑ u, d.fast false d.Z u * q u) := by
  simp only [h.J_current, D_sub, D_sum, D_mul, b₀, D_C]
  simp only [current, HT, fast, H, pair, dx, D_sum, D_mul]
  tensor_ring! over ℂ

/-- The mismatch should vanish: this formula will force the estimate. -/
theorem mismatch_eq :
    d.m * d.mismatch q v =
      -(∑ u, d.Z u * d.J true q u) - D 0 (d.second q v) -
      d.b₀ * (∑ i, dx i (d.t₀ i * d.mismatch q v)) -
      d.b₀ * (∑ i, dx i ((d.t i - d.t₀ i) * d.pair q)) +
      d.b₀ * (∑ u, d.fast false d.Z u * q u) := by
  have comm (i) : D 0 (dx i (d.t₀ i * v)) = dx i (d.t₀ i * D 0 v) := by
    rw [dx, D_comm, D_mul, (h.mute_t₀ i).d_zero, zero_mul, zero_add]
  rw [h.pair_flux, mismatch, second, lower]
  rw [D_sub, D_add, D_add, D_add, D_neg]
  have ed :
      D 0 (d.b₀ * ∑ i, dx i (d.t₀ i * v)) =
        d.b₀ * ∑ i, dx i (d.t₀ i * D 0 v) := by
    rw [D_mul, D_b₀, zero_mul, zero_add, D_sum]
    simp only [comm]
  rw [ed, D_mul (x := d.m), h.guard.mute_m.d_zero]
  simp only [mul_sub, sub_mul, dx, D_sub]
  tensor_ring! over ℂ

theorem mismatch_hot (hZ : d.Translation) (ha : S.W.Flat)
    (hf : ∀ u, Mild .b r (f u)) (hm : ∀ u, Mute (f u))
    (hs : d.State r f q v (k * d.ρ)) (p : Fire S) :
    Hot β p (k * d.ρ * r) (d.mismatch q v) := by
  have hq (u) : Hot β p r (q u) := by
    rw [←sub_add_cancel (q u) (f u)]
    tally [hs.hot_q, hf, h.rates]
  let P (ε : Hy ℝ) := Hot β p (ε * r) (d.mismatch q v)
  have improve {ε a : Hy ℝ} (h₁ : d.ρ * ε ≲[β] a) (h₂ : k * d.ρ ≲[β] a)
      (he : Hot β p (ε * r) (d.mismatch q v)) : P a := by
    have hj (u) : Hot β p (a * r) (d.J true q u) := by
      rw [h.J_first (v := v) hm]
      tally [ha, hs.first, h.ℓ, he, h.rates, h₁, h₂]
    unfold P
    rw [←one_mul (d.mismatch ..), ←h.guard.mn, mul_comm d.m, mul_assoc, h.mismatch_eq]
    tally [ha, h.guard.n_hot, h.Z_hot, hj, hs.second, he, h.t₀, h.diff_t,
      h.pair_hot ha p hq, h.fast_Z hZ, hq, h.rates, h₁, h₂]
  change P (k * d.ρ)
  by_contra hn
  have start : P d.ρ := by
    unfold P mismatch
    tally [h.pair_hot ha p hq, hs.hot_v]
  obtain ⟨ε, he, hε⟩ :=
    iterate P h.small h.small.pos (goal := k * d.ρ) (by ugrow [S.ω.K_poly]) start
      (by
        intro ε _ _ he
        rcases (β).total (d.ρ * ε) (k * d.ρ) with hr|hr
        · exact (hn (improve hr (.refl _) he)).elim
        · exact improve (.refl _) hr he)
  exact hn (improve (ε := ε) (by ugrow [hε, h.ρ1]) (.refl _) he)

theorem lift_transpose (hZ : d.Translation) (ha : S.W.Flat)
    (hf : ∀ u, Mild .b r (f u)) (hm : ∀ u, Mute (f u)) (ht : ∀ u, Tight (f u)) :
    ∃ q, d.Lift true r f q := by
  obtain ⟨q, v, hs⟩ := h.state ha hf ht
  refine ⟨q, ⟨hs.tight_q, hs.flash_q, fun u => (hs.flash_q u).tame_flat ha
    (fun p => hs.hot_q p u), fun u => ?_⟩⟩
  apply (d.flash_J true q u).tame_flat ha
  intro p
  rw [h.J_first (v := v) hm]
  tally [ha, hs.first, h.ℓ, h.mismatch_hot hZ ha hf hm hs p, h.rates]

end Ready

/-! ## Amplitude iteration -/

/-- Desired amplitude estimates, launch and support. -/
structure Packet (r : Hy ℝ) (launch : Bool) (f : ι → A S) : Prop where
  mild u : Mild .b r (f u)
  tight u : Tight (f u)
  starts u : Starts (f u) (fun y => data launch d.kick y u)

namespace Ready

variable {d} (h : Ready d)
include h

theorem lift (hZ : d.Translation) (ha : τ = true → S.W.Flat)
    (hf : ∀ u, Mild .b r (f u)) (hm : ∀ u, Mute (f u)) (ht : ∀ u, Tight (f u)) :
    ∃ q, d.Lift τ r f q := by
  cases τ
  · exact h.lift_forward hZ hf hm ht
  · exact h.lift_transpose hZ (ha rfl) hf hm ht

theorem lift_W (ha : τ = true → S.W.Flat) (hp : d.Phase φ)
    (hq : ∀ u, Mild .b r (q u)) (hl : d.Lift τ r f q) (u) :
    Mild .c (d.ρ * r) (d.W τ φ q u - d.W₀ τ f u) := by
  have e : d.W τ φ q u - d.W₀ τ f u =
      (d.W τ φ q u - d.W₀ τ q u - R K * d.J τ q u) + R K * d.J τ q u +
        d.W₀ τ (q - f) u := by
    rw [W₀_sub, sub_add_cancel, sub_add_sub_cancel]
  rw [e]
  tally [h.W_diff hp hq ha, hl.defect, h.W₀_mild (f := q - f) hl.small]

theorem respond (hZ : d.Translation) (ha : τ = true → S.W.Flat) (hp : d.Phase φ)
    (launch : Bool) (hr : Ev (0 < r)) (hr' : launch = true → Ev (r = 1))
    (F : ι → A S) (hF : ∀ u, Mild .c r (F u)) (hFt : ∀ u, Tight (F u)) :
    ∃ x, d.Packet r launch x ∧
      ∀ u, Mild .c (d.ρ * r) (d.W τ φ x u - F u) := by
  obtain ⟨f, hf, hm, ht, hs, he⟩ := h.solves.system (F := fun u => mean (F u)) launch hr hr'
    (fun u => (hF u).mean) (fun _ => mute_mean) (fun u => (hFt u).mean)
    (h.M₀ τ) (h.mute_M₀ τ)
  change ∀ u, d.W₀ τ f u = mean (F u) at he
  obtain ⟨q, hl⟩ := h.lift hZ ha hf hm ht
  have hq (u) : Mild .b r (q u) := by
    rw [←sub_add_cancel (q u) (f u)]
    tally [hl.small, hf, h.ρ1]
  let y := fun u => d.ripple (F u)
  refine ⟨q + y, ⟨fun u => ?_, fun u => (hl.tight u).add (d.ripple_tight (hFt u)), fun u => ?_⟩,
    fun u => ?_⟩
  · have hy : Mild .b (k * r) (y u) := h.ripple_gain (hF u)
    rw [Pi.add_apply]
    tally [hq, hy, h.k1]
  · rw [Pi.add_apply, ←sub_add_cancel (q u) (f u), add_comm (_ - _)]
    exact ((hs u).add (hl.flash u).rested).add (d.ripple_flash _).rested
  have e : d.W τ φ (q + y) u - F u =
      (d.W τ φ q u - d.W₀ τ f u) +
      (d.W τ φ y u - (F u - mean (F u))) := by
    rw [h.W_add, he]
    tensor_ring over ℂ
  rw [e]
  exact (h.lift_W ha hp hq hl u).add (h.W_ripple hp hF ha u)

/-- Amplitude to any polynomial accuracy. -/
theorem amplitude (hZ : d.Translation) (ha : τ = true → S.W.Flat) (hp : d.Phase φ)
    (hr : 1 ≲[S.ω.poly] r) :
    ∃ x, d.Packet 1 true x ∧ ∀ u, Mild .c r (d.W τ φ x u) := by
  let P := fun r : Hy ℝ => ∃ x, d.Packet 1 true x ∧ ∀ u, Mild .c r (d.W τ φ x u)
  suffices hit : ∃ ε, P ε ∧ ε ≲[β] r by
    obtain ⟨ε, ⟨x, hx, he⟩, hε⟩ := hit
    exact ⟨x, hx, fun u => (he u).mono hε⟩
  apply iterate P h.small (.of_forall zero_lt_one) hr
  · obtain ⟨x, hx, he⟩ :=
      h.respond hZ ha hp true (.of_forall zero_lt_one) (fun _ => .of_forall rfl)
        (fun _ => 0) (fun _ => .zero) (fun _ => .zero)
    simp only [sub_zero] at he
    exact ⟨x, hx, fun u => by tally [he, h.ρ1]⟩
  rintro ε hε hε' ⟨x, hx, he⟩
  obtain ⟨y, hy, he'⟩ :=
    h.respond hZ ha hp false hε (by simp) (fun u => -d.W τ φ x u)
      (fun u => (he u).neg) (fun u => (h.W_tight hx.tight τ φ u).neg)
  refine ⟨x + y, ⟨fun u => (hx.mild u).add ((hy.mild u).mono hε'),
    fun u => (hx.tight u).add (hy.tight u),
    fun u => (hx.starts u).add (hy.starts u)⟩, fun u => ?_⟩
  rw [h.W_add, add_comm, ←sub_neg_eq_add]
  exact he' u

end Ready

/-! ## Residual and conjugation -/

/-- Exponent per unit phase. -/
def freq : A S := C Complex.I * R d.b⁻¹

/-- Residual of the probe after removing the exponential. -/
def residual (τ : Bool) (φ : A S) (f : ι → A S) (u) :=
  d.W τ φ f u + d.freq * d.E φ * f u

omit [Fintype ι] in
theorem grad_freq i : d.grad i d.freq = 0 := by
  rw [freq, R, ←C_mul, grad_C]

omit [Fintype ι] in
theorem grad_two i : d.grad i 2 = 0 := by
  unfold grad dx
  rw [D_ofNat, D_ofNat, mul_zero, add_zero]

namespace Ready

variable {d} (h : Ready d)
include h

theorem freq_cancel : d.b₀ * d.freq = 1 := by
  have hi : C (S := S) (-Complex.I) * C Complex.I = 1 := by
    rw [← C_mul, neg_mul, Complex.I_mul_I, neg_neg, C_one]
  rw [b₀, freq, mul_mul_mul_comm, hi, R_inverse, mul_one]
  exact h.wave.pos.mono fun h => mul_inv_cancel₀ h.ne'

/-- Conjugation identity. -/
theorem conjugate (τ : Bool) (φ : A S) (f : ι → A S)
    (e : A S) (he : ∀ i, D i e = d.freq * D i φ * e) u :
    d.b₀ * d.P τ (fun v => e * f v) u + R d.σ * ds (e * f u)
      = e * d.residual τ φ f u := by
  have hg (i) : d.grad i e = d.freq * d.grad i φ * e := by
    simp only [grad, dx, he]
    tensor_ring over ℂ
  cases τ
  · simp only [residual, E, W, Desk.V', M, Desk.absorption, P, δ, ds, D_mul, he,
      grad_mul, grad_add, hg, grad_freq]
    tensor_ring! over ℂ [h.freq_cancel, h.symm]
  · have hs (i j l) : d.grad l (d.a i j) = d.grad l (d.a j i) := by rw [h.symm]
    simp only [residual, E, W, Desk.V', M, Desk.absorption, P, δ, ds, D_mul, he,
      grad_mul, grad_add, grad_sum, hg, grad_freq, grad_two]
    tensor_ring! over ℂ [h.freq_cancel, h.symm, hs]

/-- Crossing solution to given accuracy. -/
theorem solution (hZ : d.Translation) (ha : τ = true → S.W.Flat)
    (hr : 1 ≲[S.ω.poly] r) :
    ∃ φ f, d.Phase φ ∧ d.Packet 1 true f ∧
      ∀ u, Mild .c r (d.residual τ φ f u) := by
  obtain ⟨φ, hp, he⟩ := h.phase (r := d.b * r) (by ugrow [hr, h.wave.lower])
  obtain ⟨f, hf, hw⟩ := h.amplitude hZ ha hp hr
  refine ⟨φ, f, hp, hf, fun u => ?_⟩
  unfold residual freq
  tally [hw, he, hf.mild]

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Desk
