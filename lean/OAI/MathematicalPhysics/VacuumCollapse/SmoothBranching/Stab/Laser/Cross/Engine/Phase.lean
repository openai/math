module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Tally
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Crossing coefficients and phase construction

Our smooth algebra estimates isolate the WKB iteration. We specify its hypotheses
in this algebra first (later also the translation-mode estimate). We also construct
the phase correction.

Small parameters:

* `K` is the **large** laser frequency, `k` its reciprocal.
* `b` is the probe wavelength.
* `ρ` dominates `k`, `b` and the size parameter of laser corrections.

We can thus iterate with gain `ρ`. Meanwhile some estimates need the particular
parameter (especially `k`). See the estimates in `Phase`. We solve out the mean
phase defect by the slow transport, oscillatory part by a periodic primitive.
Here the crossing speed, up to a harmless guard, is twice the principal cross-term
between the fast phase and slow eikonal. It only needs to be inverted on lit spots
and used on angle derivatives; this avoids imposing transversality elsewhere.

We prepare for the amplitude construction as well:

* `M` is the matrix in the leading transport after conjugation, `M₀` the
  counterpart with just the slow background and phase.
* `P` is the physical wave operator or transpose. `Ready.split` separates it
  into slow-scale and fast-scale operators (at fixed fast angle). The fast
  operator, after factoring out K, enjoys the same tame estimates as the slow one.
  It exposes the rank-one term of the crossing calculation.
* `Translation` gives an important cancellation for this fast operator on Z.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open A
open scoped Tally

namespace A

variable {S : Stage}

def scalars (S : Stage) : ℂ →+* A S where
  toFun c := C c
  map_one' := C_one
  map_zero' := C_zero
  map_add' _ _ := C_add
  map_mul' _ _ := C_mul

instance : Algebra ℂ (A S) := (scalars S).toAlgebra

end A

namespace Stage

variable (S : Stage)

abbrev K : Hy ℝ := S.ω.K

theorem mid : Mid S.ω S.K⁻¹ :=
  ⟨by ugrow [S.ω.K_pos], by ugrow [S.ω.K_sub], by ugrow [S.ω.K_poly]⟩

theorem cancel : R (S := S) S.K * R S.K⁻¹ = 1 :=
  R_inverse (S.ω.K_pos.mono fun h => mul_inv_cancel₀ h.ne')

end Stage

/-- Crossing coefficients.

* `a`, `B`, `U`: principal, first-order and regular potential terms.
* `Z`, `ℓ`: singular potential uses the fast derivative of `Z` and the functional `ℓ`.
* `G`: gradient of the fast phase.
* `a₀`, `B₀`, `Ψ`: for slow eikonal and transports.
* `kick`: initial amplitude.
-/
structure Desk (ι : Type) (S : Stage) where
  σ : ℝ
  b : Hy ℝ
  ρ : Hy ℝ
  a : Fin 4 → Fin 4 → A S
  B : Fin 4 → ι → ι → A S
  U : ι → ι → A S
  Z : ι → A S
  ℓ : ι → A S
  G : Fin 4 → A S
  a₀ : Fin 4 → Fin 4 → A S
  B₀ : Fin 4 → ι → ι → A S
  Ψ : A S
  kick : Hy (V 4 → ι → ℂ)

namespace Desk
open scoped TensorRing.Gen

variable {ι : Type} {S : Stage}
local notation "β" => S.ω.sub
local notation "K" => S.K
local notation "k" => S.K⁻¹

variable (d : Desk ι S)

/-- Slow transport velocity. -/
def V₀ (i) := 2 * ∑ j, d.a₀ i j * dx j d.Ψ

/-- Advection along the probe. -/
def L (x) := flow d.σ d.V₀ x

/-- Fast-phase transport velocities. -/
def t (i) := 2 * ∑ j, d.a i j * d.G j
def t₀ (i) := 2 * ∑ j, d.a₀ i j * d.G j

/-- Null defect coefficient. -/
def c := R K * ∑ i, ∑ j, d.a i j * d.G i * d.G j

/-- Leading crossing speed. -/
def raw := ∑ i, d.t₀ i * dx i d.Ψ

variable [Fintype ι]

/-- Main estimates on the desk. The translation-mode estimate will be a separate
hypothesis for the amplitude construction. -/
structure Ready : Prop where
  /- scales -/
  wave : Mid S.ω d.b
  small : Mid S.ω d.ρ
  bρ : d.b ≲[β] d.ρ
  kρ : k ≲[β] d.ρ
  /- real and symmetric data -/
  real_a i j : bar (d.a i j) = d.a i j
  real_G i : bar (d.G i) = d.G i
  real_a₀ i j : bar (d.a₀ i j) = d.a₀ i j
  real_Ψ : bar d.Ψ = d.Ψ
  symm i j : d.a i j = d.a j i
  symm₀ i j : d.a₀ i j = d.a₀ j i

  /- angle-independent -/
  mute_a₀ i j : Mute (d.a₀ i j)
  mute_B₀ i u v : Mute (d.B₀ i u v)
  mute_Ψ : Mute d.Ψ
  mute_G i : Mute (d.G i)
  mute_ℓ u : Mute (d.ℓ u)
  /- slow background -/
  a₀ i j : Tame .base .a 1 (d.a₀ i j)
  aligned i j : Align .base i j (d.a₀ i j)
  B₀ i u v : Tame .base .b 1 (d.B₀ i u v)
  Ψ : Tame .base .φ 1 d.Ψ
  eik : R d.σ * ds d.Ψ + ∑ i, ∑ j, d.a₀ i j * dx i d.Ψ * dx j d.Ψ = 0
  solves : Solves d.σ d.V₀ d.kick
  /- fast estimates -/
  flash_a i j : Flash (d.a i j - d.a₀ i j)
  diff_a i j : Mild .a (k * d.ρ) (d.a i j - d.a₀ i j)
  diff_B i u v : Mild .b d.ρ (d.B i u v - d.B₀ i u v)
  U u v : Mild .c 1 (d.U u v)
  flash_Z u : Flash (d.Z u)
  Z u : Mild .a d.ρ (d.Z u)
  ℓ (p : Fire S) u : Hot β p (1 / p.d ^ 2) (d.ℓ u)
  G (p : Fire S) i : Hot .base p (1 / p.X i) (d.G i)
  c (p : Fire S) : Hot β p (1 / p.d) d.c
  speed (p : Fire S) : Engine.G.Lower β (1 / p.d) (p.top d.raw)

namespace Ready

variable {d} (h : Ready d)
include h

theorem ρ1 : d.ρ ≲[β] 1 := h.small.small.bound

theorem k1 : k ≲[β] 1 := h.kρ.trans h.ρ1

theorem b1 : d.b ≲[β] 1 := h.bρ.trans h.ρ1

theorem rates : k ≲[β] d.ρ ∧ d.b ≲[β] d.ρ ∧ d.ρ ≲[β] 1 := ⟨h.kρ, h.bρ, h.ρ1⟩

theorem V₀ i : Tame .base .a 1 (d.V₀ i) := by
  unfold Desk.V₀
  tally [h.a₀, h.Ψ]

theorem mute_V₀ i : Mute (d.V₀ i) := by
  unfold Desk.V₀
  tally [h.mute_a₀, h.mute_Ψ]

theorem a i j : Mild .a 1 (d.a i j) := by
  rw [←sub_add_cancel (d.a ..) (d.a₀ i j)]
  tally [h.diff_a, h.a₀, h.k1, h.ρ1]

theorem B i u v : Mild .b 1 (d.B i u v) := by
  rw [←sub_add_cancel (d.B ..) (d.B₀ i u v)]
  tally [h.diff_B, h.B₀, h.ρ1]

theorem align i j : Align β i j (d.a i j) := by
  rw [←sub_add_cancel (d.a ..) (d.a₀ i j)]
  exact (Align.of_flash ((h.diff_a i j).mono (by ugrow [h.k1, h.ρ1])) (h.flash_a i j)).add
    (h.aligned i j).widen

theorem t (p : Fire S) i : Hot β p (p.X i / p.d) (d.t i) := by
  unfold Desk.t
  tally [fun i j => (h.align i j).hot p, h.G]

theorem t₀ (p : Fire S) i : Hot .base p (p.X i / p.d) (d.t₀ i) := by
  unfold Desk.t₀
  tally [fun i j => (h.aligned i j).hot p, h.G]

theorem diff_t (p : Fire S) i :
    Hot β p (k * d.ρ * p.w / p.d) (d.t i - d.t₀ i) := by
  simp only [Desk.t, Desk.t₀, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  tally [fun i j => (h.diff_a i j).hot_flash (h.flash_a i j) p, h.G]

theorem mute_t₀ i : Mute (d.t₀ i) := by
  unfold Desk.t₀
  tally [h.mute_a₀, h.mute_G]

theorem real_t i : bar (d.t i) = d.t i := by
  unfold Desk.t
  tally [h.real_a, h.real_G]

theorem real_c : bar d.c = d.c := by
  unfold Desk.c
  tally [h.real_a, h.real_G]

theorem real_raw : bar d.raw = d.raw := by
  unfold Desk.raw Desk.t₀
  tally [h.real_a₀, h.real_G, h.real_Ψ]

theorem mute_raw : Mute d.raw := by
  unfold Desk.raw
  tally [h.mute_t₀, h.mute_Ψ]

theorem raw (p : Fire S) : Hot β p (1 / p.d) d.raw := by
  unfold Desk.raw
  tally [h.t₀, h.Ψ]

end Ready

/-- Guarded (invertible) speed matches the leading speed at lit spots. -/
structure Guard (m n : A S) : Prop where
  mute_m : Mute m
  mute_n : Mute n
  real_m : bar m = m
  real_n : bar n = n
  mn : m * n = 1
  raw : Matches m d.raw
  m_hot (p : Fire S) : Hot β p (1 / p.d) m
  n_hot (p : Fire S) : Hot β p p.d n

def guardPair :=
  Classical.epsilon (fun pair : A S × A S => d.Guard pair.1 pair.2)

/-- Crossing speed. -/
def m := d.guardPair.1

/-- Its inverse. -/
def n := d.guardPair.2

theorem Ready.guard {d : Desk ι S} (h : Ready d) : d.Guard d.m d.n := by
  obtain ⟨m, n, h₁, h₂, h₃, h₄, e, hm, hn⟩ :=
    A.speed_guard h.mute_raw h.real_raw h.raw h.speed
  exact Classical.epsilon_spec (p := fun pair : A S × A S => d.Guard pair.1 pair.2)
    ⟨⟨m, n⟩, h₁, h₂, h₃, h₄, e, hm, fun p => hm.hot (h.raw p), hn⟩

/-! ## Physical derivatives -/

/-- Spacetime derivative after fast phase substitution. -/
def grad (i) (x : A S) := dx i x + R K * d.G i * D 0 x

section
omit [Fintype ι]

variable (i : Fin 4) (x y : A S)

theorem grad_add : d.grad i (x + y) = d.grad i x + d.grad i y := by
  simp only [grad, dx, D_add, mul_add]
  exact add_add_add_comm ..

theorem grad_mul : d.grad i (x * y) = d.grad i x * y + x * d.grad i y := by
  simp only [grad, dx, D_mul]
  tensor_ring over ℂ

theorem grad_of_mute {x : A S} (hx : Mute x) : d.grad i x = dx i x := by
  rw [grad, hx.d_zero, mul_zero, add_zero]

def gradAdd : A S →+ A S where
  toFun := d.grad i
  map_add' := d.grad_add i
  map_zero' := (d.grad_of_mute i .zero).trans (D_zero _)

theorem grad_neg : d.grad i (-x) = -d.grad i x := map_neg (d.gradAdd i) _

theorem grad_sub : d.grad i (x - y) = d.grad i x - d.grad i y :=
  map_sub (d.gradAdd i) _ _

theorem grad_sum {α : Type*} (s : Finset α) (f : α → A S) :
    d.grad i (∑ u ∈ s, f u) = ∑ u ∈ s, d.grad i (f u) :=
  map_sum (d.gradAdd i) _ _

theorem grad_C (c : Hy ℂ) : d.grad i (C c) = 0 :=
  (d.grad_of_mute i .const).trans (D_C _)

end

variable {x y : A S} {l : Level} {r r' : Hy ℝ}

namespace Ready

variable {d} (h : Ready d)
include h

theorem grad_Ψ (i) : d.grad i d.Ψ = dx i d.Ψ := d.grad_of_mute i h.mute_Ψ

theorem real_grad (hx : bar x = x) (i) : bar (d.grad i x) = d.grad i x := by
  unfold grad
  tally [h.real_G, hx]

theorem grad_sharp (hx : Mild l r x) (hx' : Mild l (k * r) (D 0 x))
    (i) (hl : l ≠ .c := by decide) : Mild l.next r (d.grad i x) := by
  apply Tame.add (hx.loss _ hl)
  apply Flash.tame flash_D.mul_left
  intro p
  tally [h.G, hx'.hot_flash flash_D, p.wt_cost hl]

theorem grad_bound (hx : Mild l r x) (i) (hl : l ≠ .c := by decide) :
    Mild l.next (K * r) (d.grad i x) :=
  h.grad_sharp (hx.mono (by ugrow [S.ω.K_sub]))
    (hx.angle.mono (by ugrow [S.ω.K_pos])) i hl

theorem raw_alt : d.raw = ∑ i, d.V₀ i * d.G i := by
  unfold Desk.raw Desk.V₀ Desk.t₀
  tensor_ring over ℂ [h.symm₀]

/-- The fast part of advection is simply angular differentiation at the guarded
speed, times K. -/
theorem leading (x : A S) :
    R d.σ * ds x + ∑ i, d.V₀ i * d.grad i x =
      d.L x + R K * (d.m * D 0 x) := by
  rw [h.guard.raw.mul flash_D, h.raw_alt]
  unfold grad L flow
  tensor_ring! over ℂ

end Ready

/-! ## Phase iteration -/

/-- Hamilton-Jacobi defect. -/
def E (x) := R d.σ * ds x + ∑ i, ∑ j, d.a i j * d.grad i x * d.grad j x

/-- Desired phase properties, aside from defect. -/
structure Phase (φ : A S) : Prop where
  real : bar φ = φ
  rested : Rested (φ - d.Ψ)
  diff : Mild .φ (k * d.ρ) (φ - d.Ψ)
  prime : Mild .φ (k * (k * d.ρ)) (D 0 φ)

/-- The pure oscillatory solver (primitive times reciprocal speed). -/
def ripple (x) := R k * d.n * prim x

omit [Fintype ι] in
theorem ripple_flash (x) : Flash (d.ripple x) := by
  unfold ripple
  tally []

omit [Fintype ι] in
theorem ripple_tight (hx : Tight x) : Tight (d.ripple x) := by
  unfold ripple
  tally [hx]

namespace Ready

variable {d} (h : Ready d)
include h

theorem ripple_real (hx : bar x = x) : bar (d.ripple x) = d.ripple x := by
  unfold ripple
  tally [h.guard.real_n, hx]

theorem ripple_eq (x) :
    R K * (d.m * D 0 (d.ripple x)) = x - mean x := by
  simp only [Desk.ripple, D_mul, R, D_C, h.guard.mute_n.d_zero, mean]
  tensor_ring! over ℂ [h.guard.mn, S.cancel]

theorem ripple_gain (hx : Mild l.next r x) (hl : l ≠ .c := by decide) :
    Mild l (k * r) (d.ripple x) := by
  apply (d.ripple_flash x).tame
  intro p
  unfold Desk.ripple
  cases l
  case c => contradiction
  all_goals tally [h.guard.n_hot, hx.hot_prim]

variable {φ : A S}

theorem phase_start : d.Phase d.Ψ where
  real := h.real_Ψ
  rested := by rw [sub_self]; exact .zero
  diff := by rw [sub_self]; exact .zero
  prime := by rw [h.mute_Ψ.d_zero]; exact .zero

theorem phase_E (hx : bar x = x) : bar (d.E x) = d.E x := by
  unfold Desk.E
  tally [hx, h.real_a, h.real_grad hx]

theorem defect_start : Mild .a (k * d.ρ) (d.E d.Ψ) := by
  have e : d.E d.Ψ = ∑ i, ∑ j, (d.a i j - d.a₀ i j) * dx i d.Ψ * dx j d.Ψ := by
    simp only [Desk.E, h.grad_Ψ, sub_mul, Finset.sum_sub_distrib]
    rw [eq_sub_iff_add_eq, add_right_comm, h.eik, zero_add]
  rw [e]
  tally [h.diff_a, h.Ψ]

theorem phase_bound (hp : d.Phase φ) : Mild .φ 1 φ := by
  rw [←sub_add_cancel φ d.Ψ]
  tally [hp.diff, h.Ψ, h.rates]

theorem grad_diff (hp : d.Phase φ) (i) :
    Mild .a (k * d.ρ) (d.grad i φ - dx i d.Ψ) := by
  rw [←h.grad_Ψ, ←grad_sub]
  exact h.grad_sharp hp.diff (by
    rw [D_sub, h.mute_Ψ.d_zero, sub_zero]; exact hp.prime) i

theorem grad_phase (hp : d.Phase φ) (i) : Mild .a 1 (d.grad i φ) := by
  rw [←sub_add_cancel (d.grad i φ) (dx i d.Ψ)]
  tally [h.grad_diff hp, h.Ψ, h.rates]

end Ready

/-- Full transport velocity for the corrected phase. -/
def V' (φ) (i) := 2 * ∑ j, d.a i j * d.grad j φ

namespace Ready

variable {d} (h : Ready d) {φ : A S}
include h

theorem V_diff (hp : d.Phase φ) (i) :
    Mild .a (k * d.ρ) (d.V' φ i - d.V₀ i) := by
  have e : d.V' φ i - d.V₀ i =
      2 * ∑ j, ((d.a i j - d.a₀ i j) * d.grad j φ +
        d.a₀ i j * (d.grad j φ - dx j d.Ψ)) := by
    unfold Desk.V' Desk.V₀
    tensor_ring over ℂ
  rw [e]
  tally [h.grad_diff hp, h.grad_phase hp, h.diff_a, h.a₀]

theorem defect_change (φ x : A S) :
    d.E (φ + x) = d.E φ + (d.L x + R K * (d.m * D 0 x)) +
      ∑ i, ((d.V' φ i - d.V₀ i) * d.grad i x +
        ∑ j, d.a i j * d.grad i x * d.grad j x) := by
  rw [←h.leading]
  simp only [Desk.E, Desk.V', grad_add, ds, D_add]
  tensor_ring over ℂ [h.symm]

omit h [Fintype ι] in
theorem L_add (d : Desk ι S) (x y : A S) : d.L (x + y) = d.L x + d.L y := by
  simp only [Desk.L, flow, dx, ds, D_add]
  tensor_ring over ℂ

theorem phase_step (hp : d.Phase φ) (he : Mild .a r (d.E φ)) (hr : Ev (0 < r))
    (hr' : r ≲[β] k * d.ρ) :
    ∃ φ', d.Phase φ' ∧ Mild .a (d.ρ * r) (d.E φ') := by
  let F := -d.E φ
  have hF : Mild .a r F := he.neg
  have hR : bar F = F := by unfold F; tally [h.phase_E hp.real]
  obtain ⟨u, hu, hm, hru, hs, hu_eq⟩ :=
    h.solves.scalar hr hF.mean mute_mean (by tally [hR])
  have hv : Mild .φ (k * r) (d.ripple F) := h.ripple_gain hF
  let x := u + d.ripple F
  have hx : Mild .φ r x := by unfold x; tally [hu, hv, h.k1]
  have hx' : Mild .φ (k * r) (D 0 x) := by
    unfold x
    rw [D_add, hm.d_zero, zero_add]
    exact hv.angle
  refine ⟨φ + x, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold x; tally [hp.real, hru, h.ripple_real hR]
  · rw [add_sub_right_comm]
    exact hp.rested.add (hs.add (d.ripple_flash F).rested)
  · rw [add_sub_right_comm]; tally [hp.diff, hx, hr']
  · rw [D_add]; tally [hp.prime, hx', hr']
  rw [h.defect_change]
  have hc : d.E φ + (d.L x + R K * (d.m * D 0 x)) = d.L (d.ripple F) := by
    change d.L u = mean F at hu_eq
    unfold x
    rw [L_add, D_add, hm.d_zero, zero_add, hu_eq, h.ripple_eq]
    unfold F
    tensor_ring over ℂ
  rw [hc]
  apply Tame.add
  · unfold Desk.L flow
    tally [hv, h.V₀, h.kρ]
  tally [h.V_diff hp, h.grad_sharp hx hx', h.a, hr', h.k1]

end Ready

/-- Iterate an improvement by a fixed gain until a polynomially specified target.
The final rate need only be dominated by the target. -/
theorem iterate {ω : Scale} {ρ start goal : Hy ℝ}
    (p : Hy ℝ → Prop)
    (h : Mid ω ρ) (hs : Ev (0 < start)) (hg : start ≲[ω.poly] goal)
    (base : p start)
    (step : ∀ r : Hy ℝ, Ev (0 < r) → r ≲[ω.sub] start → p r → p (ρ * r)) :
    ∃ r : Hy ℝ, p r ∧ r ≲[ω.sub] goal := by
  obtain ⟨n, hn⟩ := h.poly_strict hg (by ugrow [hg, hs])
  refine ⟨ρ ^ n * start, ?_, hn.bound⟩
  clear hn
  induction n with
  | zero => simpa only [pow_zero, one_mul]
  | succ n ih =>
    simp only [pow_succ', mul_assoc]
    exact step _
      ((hs.and h.pos).mono fun ⟨a, b⟩ => mul_pos (pow_pos b n) a)
      (by simpa only [one_pow, one_mul] using (h.small.bound.pow n).mul (.refl start))
      ih

namespace Ready

variable {d} (h : Ready d)
include h

theorem phase (hr : 1 ≲[S.ω.poly] r) :
    ∃ φ, d.Phase φ ∧ Mild .a r (d.E φ) := by
  obtain ⟨_, ⟨φ, hp, he⟩, hgoal⟩ :=
    iterate (fun r => ∃ φ, d.Phase φ ∧ Mild .a r (d.E φ)) h.small
      (by ugrow [S.mid.pos, h.small.pos])
      (start := k * d.ρ) (goal := r)
      (by ugrow [S.mid.poly, h.small.poly, hr])
      ⟨_, h.phase_start, h.defect_start⟩
      (by rintro r hp hr ⟨φ, hφ, he⟩; exact h.phase_step hφ he hp hr)
  exact ⟨φ, hp, he.mono hgoal⟩

end Ready

/-! ## Zero-order matrix in transport for the amplitude -/

open Classical in
def δ (u v : ι) : A S := if u = v then 1 else 0

def absorption (φ : A S) (u v : ι) : A S :=
  (∑ i, ∑ j, d.a i j * d.grad i (d.grad j φ)) * δ u v +
  ∑ i, d.B i u v * d.grad i φ

def absorption₀ (u v : ι) : A S :=
  (∑ i, ∑ j, d.a₀ i j * dx i (dx j d.Ψ)) * δ u v +
  ∑ i, d.B₀ i u v * dx i d.Ψ

def M (τ : Bool) (φ) (u v : ι) :=
  match τ with
  | false => d.absorption φ u v
  | true => (∑ i, d.grad i (d.V' φ i)) * δ u v - d.absorption φ v u

def M₀ (τ : Bool) (u v : ι) :=
  match τ with
  | false => d.absorption₀ u v
  | true => (∑ i, dx i (d.V₀ i)) * δ u v - d.absorption₀ v u

omit [Fintype ι] in
theorem tame_delta (u v : ι) : Tame .base .φ 1 (δ (S := S) u v) := by
  unfold δ
  split
  · exact .one
  · exact .zero

omit [Fintype ι] in
theorem mute_delta (u v : ι) : Mute (δ (S := S) u v) := by
  unfold δ
  split
  · exact .one
  · exact .zero

namespace Ready

variable {d} (h : Ready d) {φ : A S}
include h

theorem absorption₀ u v : Tame .base .b 1 (d.absorption₀ u v) := by
  unfold Desk.absorption₀
  tally [h.a₀, h.Ψ, h.B₀, tame_delta (S := S) u v]

theorem mute_absorption₀ u v : Mute (d.absorption₀ u v) := by
  unfold Desk.absorption₀
  tally [h.mute_a₀, h.mute_Ψ, h.mute_B₀, mute_delta (S := S) u v]

theorem M₀ τ u v : Tame .base .b 1 (d.M₀ τ u v) := by
  cases τ
  · exact h.absorption₀ u v
  · simp only [Desk.M₀]
    tally [h.absorption₀, h.V₀, tame_delta (S := S) u v]

theorem mute_M₀ τ u v : Mute (d.M₀ τ u v) := by
  cases τ
  · exact h.mute_absorption₀ u v
  · simp only [Desk.M₀]
    tally [h.mute_absorption₀, h.mute_V₀, mute_delta (S := S) u v]

theorem grad_step (hx : Mild .a (k * d.ρ) (x - y)) (hy : Mute y) (i) :
    Mild .b d.ρ (d.grad i x - dx i y) := by
  rw [←grad_of_mute d i hy, ←grad_sub]
  tally [h.grad_bound hx i]

theorem absorption_diff (hp : d.Phase φ) u v :
    Mild .b d.ρ (d.absorption φ u v - d.absorption₀ u v) := by
  have e : d.absorption φ u v - d.absorption₀ u v =
      (∑ i, ∑ j,
        (d.a i j * (d.grad i (d.grad j φ) - dx i (dx j d.Ψ)) +
          (d.a i j - d.a₀ i j) * dx i (dx j d.Ψ))) * δ u v +
      ∑ i, (d.B i u v * (d.grad i φ - dx i d.Ψ) +
        (d.B i u v - d.B₀ i u v) * dx i d.Ψ) := by
    unfold Desk.absorption Desk.absorption₀
    tensor_ring over ℂ
  rw [e]
  tally [h.a, h.B, h.Ψ, h.diff_a, h.diff_B,
    h.grad_diff hp,
    fun i j => h.grad_step (h.grad_diff hp j) (h.mute_Ψ.D _) i,
    tame_delta (S := S) u v, h.k1]

theorem M_diff (hp : d.Phase φ) τ u v :
    Mild .b d.ρ (d.M τ φ u v - d.M₀ τ u v) := by
  cases τ
  · exact h.absorption_diff hp u v
  · rw [Desk.M, Desk.M₀, sub_sub_sub_comm, ← sub_mul, ← Finset.sum_sub_distrib]
    tally [fun i => h.grad_step (h.V_diff hp i) (h.mute_V₀ i) i,
      h.absorption_diff hp, tame_delta (S := S) u v]

end Ready

/-! ## Form of the wave operators -/

/-- Full potential matrix. -/
def full (u v : ι) := d.U u v + R K * (D 0 (d.Z u) * d.ℓ v)

/-- Physical wave operator or its transpose. -/
def P (τ : Bool) (f : ι → A S) (u : ι) :=
  match τ with
  | false =>
      (∑ i, ∑ j, d.a i j * d.grad i (d.grad j (f u))) +
      (∑ i, ∑ v, d.B i u v * d.grad i (f v)) +
      ∑ v, d.full u v * f v
  | true =>
      (∑ i, ∑ j, d.grad j (d.grad i (d.a i j * f u))) -
      (∑ i, d.grad i (∑ v, d.B i v u * f v)) +
      ∑ v, d.full v u * f v

/-- Regular part: no fast differentiations, no singular potential. -/
def slow (τ : Bool) (f : ι → A S) (u : ι) :=
  match τ with
  | false =>
      (∑ i, ∑ j, d.a i j * dx i (dx j (f u))) +
      (∑ i, ∑ v, d.B i u v * dx i (f v)) +
      ∑ v, d.U u v * f v
  | true =>
      (∑ i, ∑ j, dx j (dx i (d.a i j * f u))) -
      (∑ i, dx i (∑ v, d.B i v u * f v)) +
      ∑ v, d.U v u * f v

def curvature := ∑ i, ∑ j, d.a i j * dx i (d.G j)
def mixing (u v : ι) := ∑ i, d.B i u v * d.G i

/-- Transport at laser frequency, including the null defect term. -/
def H (f : ι → A S) (u : ι) :=
  (∑ i, d.t i * dx i (f u)) +
  d.c * D 0 (f u) +
  d.curvature * f u +
  ∑ v, d.mixing u v * f v

/-- Its transpose in the calculus, including the angle. -/
def HT (f : ι → A S) (u : ι) :=
  -(∑ i, dx i (d.t i * f u)) -
  D 0 (d.c * f u) +
  d.curvature * f u +
  ∑ v, d.mixing v u * f v

/-- Fast remainder at scale K. -/
def fast (τ : Bool) (f : ι → A S) (u : ι) :=
  match τ with
  | false => d.H (fun v => D 0 (f v)) u + D 0 (d.Z u) * ∑ v, d.ℓ v * f v
  | true => -D 0 (d.HT f u) + d.ℓ u * ∑ v, D 0 (d.Z v) * f v

variable {f g : ι → A S}

namespace Ready

variable {d} (h : Ready d)
include h

theorem curvature (p : Fire S) : Hot β p (1 / p.d) d.curvature := by
  unfold Desk.curvature
  tally [fun i j => (h.align i j).hot p, h.G]

theorem mixing (p : Fire S) (u v : ι) : Hot β p (1 / p.d) (d.mixing u v) := by
  unfold Desk.mixing
  tally [h.B, h.G]

theorem split_forward (f : ι → A S) (u) :
    d.P false f u = d.slow false f u + R K * d.fast false f u := by
  simp only [P, slow, fast, Desk.H, grad, full, Desk.curvature, Desk.mixing, Desk.t, Desk.c,
    dx, R, D_add, D_mul, D_C, (h.mute_G _).d_zero]
  have comm (j : Fin 4) (x : A S) :
      D 0 (D j.succ.succ x) = D j.succ.succ (D 0 x) := D_comm ..
  simp only [comm]
  tensor_ring! over ℂ [h.symm]

theorem flux (i) (x) :
    d.grad i x = dx i x + R K * D 0 (d.G i * x) := by
  rw [grad, D_mul, (h.mute_G _).d_zero, zero_mul, zero_add, mul_assoc]

theorem flux₂ (i j) (x) :
    d.grad j (d.grad i x) = dx j (dx i x) +
      R K * D 0 (dx j (d.G i * x) + d.G j * d.grad i x) := by
  rw [h.flux j, D_add, mul_add, ←add_assoc, h.flux i]
  rw [show dx j = D j.succ.succ (S := S) from rfl,
    D_add, D_mul, show D j.succ.succ (R (S := S) K) = 0 from D_C _, zero_mul, zero_add,
    D_comm j.succ.succ 0]

theorem flux_HT (f : ι → A S) u :
    -d.HT f u =
      (∑ i, ∑ j, (dx j (d.G i * (d.a i j * f u)) +
        d.G j * d.grad i (d.a i j * f u))) -
      ∑ i, d.G i * (∑ v, d.B i v u * f v) := by
  have sym (i j k' : Fin 4) :
      D k'.succ.succ (d.a i j) = D k'.succ.succ (d.a j i) := by rw [h.symm]
  simp only [HT, Desk.curvature, Desk.mixing, Desk.t, Desk.c, grad, dx, R, D_mul, D_sum,
    D_ofNat, D_C, (h.mute_G _).d_zero]
  tensor_ring! over ℂ [h.symm, sym]

theorem split_transpose (f : ι → A S) (u) :
    d.P true f u = d.slow true f u + R K * d.fast true f u := by
  have fluxB (i) := h.flux i (∑ v, d.B i v u * f v)
  simp only [P, slow, fast, h.flux₂, fluxB, full, ← D_neg, h.flux_HT, D_sub, D_sum]
  tensor_ring! over ℂ

theorem split (τ : Bool) (f : ι → A S) (u) :
    d.P τ f u = d.slow τ f u + R K * d.fast τ f u := by
  cases τ
  · exact h.split_forward ..
  · exact h.split_transpose ..

theorem H_hot (p : Fire S) (hf : ∀ u, Hot β p r (f u)) (u) :
    Hot β p (r / p.d) (d.H f u) := by
  unfold H
  tally [hf, h.t, h.c, h.curvature, h.mixing]

theorem HT_hot (p : Fire S) (hf : ∀ u, Hot β p r (f u)) (u) :
    Hot β p (r / p.d) (d.HT f u) := by
  unfold HT
  tally [hf, h.t, h.c, h.curvature, h.mixing]

theorem slow_mild {τ : Bool} (ht : τ = true → S.W.Flat)
    (hf : ∀ u, Mild .b r (f u)) (u) :
    Mild .c r (d.slow τ f u) := by
  cases τ
  · simp only [slow]
    tally [fun i j => (h.a i j).second (h.align i j) (hf u), h.B, h.U, hf]
  · simp only [slow]
    tally [ht rfl, h.a, h.B, h.U, hf]

theorem slow_hot (τ : Bool) (p : Fire S) (hf : ∀ u, Hot β p r (f u)) (u) :
    Hot β p (r / p.d) (d.slow τ f u) := by
  cases τ <;> simp only [slow] <;>
    tally [fun i j => (h.align i j).hot p, h.B, h.U, hf]

theorem Z_hot (p : Fire S) u : Hot β p (d.ρ * p.w) (d.Z u) :=
  (h.Z u).hot_flash (h.flash_Z u) p

end Ready

theorem tight_H (hf : ∀ u, Tight (f u)) u : Tight (d.H f u) := by
  unfold H
  tally [hf]

theorem tight_HT (hf : ∀ u, Tight (f u)) u : Tight (d.HT f u) := by
  unfold HT
  tally [hf]

theorem flash_H (hf : ∀ u, Flash (f u)) u : Flash (d.H f u) := by
  unfold H
  tally [hf]

theorem flash_HT (hf : ∀ u, Flash (f u)) u : Flash (d.HT f u) := by
  unfold HT
  tally [hf]

theorem tight_slow (hf : ∀ u, Tight (f u)) τ u : Tight (d.slow τ f u) := by
  cases τ <;> simp only [slow] <;> tally [hf]

theorem tight_fast (hf : ∀ u, Tight (f u)) τ u : Tight (d.fast τ f u) := by
  cases τ
  · simp only [fast]; tally [hf, d.tight_H (fun u => (hf u).D 0)]
  · simp only [fast]; tally [hf, d.tight_HT hf]

theorem flash_fast (τ) (f : ι → A S) (u) : Flash (d.fast τ f u) := by
  cases τ
  · simp only [fast]
    tally [d.flash_H (f := fun u => D 0 (f u)) (fun _ => flash_D)]
  · simp only [fast]
    tally []

theorem H_add u : d.H (f + g) u = d.H f u + d.H g u := by
  simp only [H, Pi.add_apply, dx, D_add]
  tensor_ring over ℂ

theorem HT_add u : d.HT (f + g) u = d.HT f u + d.HT g u := by
  simp only [HT, Pi.add_apply, mul_add, dx, D_add]
  tensor_ring over ℂ

theorem HT_sub u : d.HT (f - g) u = d.HT f u - d.HT g u := by
  rw [eq_sub_iff_add_eq, ←HT_add, sub_add_cancel]

theorem slow_add τ u : d.slow τ (f + g) u = d.slow τ f u + d.slow τ g u := by
  cases τ <;>
    simp only [slow, Pi.add_apply, mul_add, Finset.sum_add_distrib, dx, D_add] <;>
    tensor_ring over ℂ

theorem fast_add τ u : d.fast τ (f + g) u = d.fast τ f u + d.fast τ g u := by
  cases τ
  · simp only [fast, Pi.add_apply, D_add]
    erw [d.H_add (f := fun u => D 0 (f u)) (g := fun u => D 0 (g u))]
    tensor_ring! over ℂ
  · simp only [fast, Pi.add_apply, HT_add, D_add]
    tensor_ring over ℂ

namespace Ready

variable {d} (h : Ready d)
include h

theorem fast_mild {τ : Bool} (ht : τ = true → S.W.Flat)
    (hf : ∀ u, Mild .b r (f u)) (u) :
    Mild .c r (d.fast τ f u) := by
  apply (d.flash_fast τ f u).tame
  intro p
  cases τ
  · simp only [fast]
    tally [h.H_hot p (fun u => (hf u).hot_angle p), h.Z_hot, h.ℓ, hf, h.ρ1]
  · simp only [fast]
    tally [ht rfl, h.HT_hot p (fun u => (hf u).hot p), h.Z_hot, h.ℓ, hf, h.ρ1]

end Ready

/-- Translation-mode estimate in algebra form: applying the wave operator to the
mode costs only one depth inverse. In particular it does not cost K. -/
def Translation : Prop :=
  ∀ (p : Fire S) (u : ι), Hot β p (d.ρ * p.w / p.d) (d.P false d.Z u)

theorem Ready.fast_Z {d : Desk ι S} (h : Ready d) (ht : d.Translation)
    (p : Fire S) (u) :
    Hot β p (k * d.ρ * p.w / p.d) (d.fast false d.Z u) := by
  have e : d.fast false d.Z u = R k * (d.P false d.Z u - d.slow false d.Z u) := by
    rw [h.split, add_sub_cancel_left, ←mul_assoc, mul_comm (R k), S.cancel, one_mul]
  rw [e]
  tally [ht p u, h.slow_hot false p (h.Z_hot p)]

end Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine
