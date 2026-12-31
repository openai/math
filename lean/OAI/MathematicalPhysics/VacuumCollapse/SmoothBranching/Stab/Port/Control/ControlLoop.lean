module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Demand
public import Mathlib.Analysis.Complex.Basic

/-!
# Closing a smooth loop of laser devices

Interface shared between the two stabilizations. Cf. Hk4–Hl4 of "Smooth branching...".

Narrow devices in feedback, coupled by smooth Green kernels (after taking
out any unstable tail) with self-interaction restricted to positive delays.
Invertibility criterion: an ideal loop on **scalar ports** must have zero
kernel, robustly to certain complex gain errors.

In addition to the profiles at the devices, a square state system is
allowed; e.g. keeping track of unstable modes. And we give control also of
**inhomogeneous** transfer on the state, to use at borders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra
open scoped ContDiff FastInstances

/-- Quantitative version of the collapse test. -/
def Device.Test (L : Device) (g : ℝ) (c : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ (s : ℝ) (y : Desk → ℝ) (f : V 2 → ℝ),
    ContDiff ℝ ∞ y → ContDiff ℝ ∞ f →
    (∀ w, jnorm 3 (fun p => y (s, p)) w ≤ 1) →
    (∀ w, jnorm 3 f w ≤ 1) →
    |(∫ p, L y (s, p) * f p) - g * c s * mixed (fun p => y (s, p)) * mixed f| ≤ ε

namespace Loop

abbrev Strip := Desk → ℂ
abbrev Cross := Desk × Desk → ℂ

section Smooth
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Smooth with bounded jets to all orders. -/
structure SmoothB (f : X → ℂ) : Prop where
  cd : ContDiff ℝ ∞ f
  bound (k : ℕ) : ∃ M, ∀ x, jnorm k f x ≤ M

structure Regular (f : X → ℂ) (M : ℝ) : Prop extends SmoothB f where
  cost (x : X) : jnorm 6 f x ≤ M

end Smooth

/-- Angular control, no time derivatives. -/
def Low (f : Strip) (M : ℝ) : Prop :=
  ∀ t w, jnorm 3 (fun p => f (t, p)) w ≤ M

def eyeAt (f : Strip) (t : ℝ) : ℂ := mixed fun p => f (t, p)
def eye (f : Strip) : ℂ := eyeAt f 0

def listen (K : Cross) : Strip :=
  fun l => eye fun p => K (l, p)

def testBoth (K : Cross) : ℂ := eye (listen K)

/-- Pairing with source density in proper coordinates, iterated for
convenience with time-dependent cutoffs. -/
def pushOn (T : Set ℝ) (K Z : Strip) : ℂ :=
  ∫ t in T, ∫ w, K (t, w) * Z (t, w)

def push (K Z : Strip) : ℂ := pushOn Set.univ K Z

def sent (K : Cross) (Z : Strip) : Strip :=
  fun l => push (fun p => K (l, p)) Z

def early (S : Cross) (Z : Strip) : Strip :=
  fun l => pushOn (Set.Iio l.1) (fun p => S (l, p)) Z

/-- One port, with its self kernel. Includes strength parameter,
gain and duty density for the collapse test. -/
structure Jack where
  L : Device
  h : ℝ
  δ : ℝ
  r : ℝ
  g : ℝ
  c : ℝ → ℝ
  S : Desk × Desk → ℂ

namespace Jack
variable (u : Jack)

def scaled : Device := fun y => (u.h ^ 4) • u.L y

/-- Physical density (real channel). -/
def emitReal (y : Desk → ℝ) : Desk → ℝ :=
  fun l => u.scaled (fun p => y (u.δ * p.1, p.2)) (l.1 / u.δ, l.2) / u.δ

/-- Physical density. -/
def emit (y : Strip) : Strip :=
  fun l => ⟨u.emitReal (fun p => (y p).re) l, u.emitReal (fun p => (y p).im) l⟩

def bias : ℂ := testBoth u.S * u.g

structure Ready (M ε : ℝ) : Prop where
  nice : u.L.Nice u.r
  pos : 0 < u.δ
  width : u.δ ≤ ε
  radius : u.r ≤ 1
  gain : |u.g| ≤ M
  clock : Device.Duty u.c
  test : Device.Test u.scaled u.g u.c ε
  regular : Regular u.S M
  small : ‖u.bias‖ ≤ 1/4

end Jack

/-- Couplings of a finite set of devices and finite state. All the
kernels smooth, treating any tails from earlier periods as part of K
and only true direct causal self-interaction by the S kernel. -/
structure Board (I J : Type) where
  active : Finset I
  jack : I → Jack
  K : I → I → Cross
  C : I → J → Strip
  E : J → I → Strip
  D : J → J → ℂ

variable {I J : Type} [Fintype J]

namespace Board

variable (a : Board I J)

structure Ready (M ε : ℝ) : Prop where
  jack (i : I) : i ∈ a.active → (a.jack i).Ready M ε
  K (i : I) : i ∈ a.active → ∀ i' ∈ a.active, Regular (a.K i i') M
  C (i : I) : i ∈ a.active → ∀ j, Regular (a.C i j) M
  E (j : J) : ∀ i ∈ a.active, Regular (a.E j i) M

def row (q : J → ℂ) (j : J) : ℂ := ∑ k, a.D j k * q k

/-- Ideal received signals given scalar ports `x` and state `q`. -/
def signal (x : I → ℂ) (q : J → ℂ) (i : I) : ℂ :=
  (∑ j, eye (a.C i j) * q j) +
    ∑ k ∈ a.active, testBoth (a.K i k) * ((a.jack k).g * x k)

structure Approx (τ : ℝ) (r : J → ℂ) (x : I → ℂ) (q : J → ℂ) : Prop where
  loop (i : I) : i ∈ a.active →
    ‖x i - a.signal x q i‖ ≤ 2 * ‖(a.jack i).bias‖ * ‖a.signal x q i‖ + τ
  edge (j : J) :
    ‖a.row q j - (∑ i ∈ a.active, eye (a.E j i) * ((a.jack i).g * x i)) - r j‖ ≤ τ

def size (x : I → ℂ) (q : J → ℂ) : ℝ :=
  max ‖fun i : {i // i ∈ a.active} => x i‖ ‖q‖

/-- No kernel, robustly, in the ideal scalar loop. -/
def Strong (τ : ℝ) : Prop :=
  ∀ x q, a.size x q = 1 → ¬ a.Approx τ 0 x q

def emits (y : I → Strip) (i : I) : Strip := (a.jack i).emit (y i)

def Data (f : I → Strip) : Prop :=
  ∀ i ∈ a.active, SmoothB (f i)

def Bound (y : I → Strip) (q : J → ℂ) (A : ℝ) : Prop :=
  (∀ i ∈ a.active, Low (y i) A) ∧ ‖q‖ ≤ A

/-- Actual loop equations with external offsets `f,r`. -/
structure Plays (f : I → Strip) (r : J → ℂ) (y : I → Strip) (q : J → ℂ) : Prop where
  cd (i : I) : i ∈ a.active → ContDiff ℝ ∞ (y i)
  bounded : ∃ A, a.Bound y q A
  loop (i : I) : i ∈ a.active →
    y i = f i + (∑ j, q j • a.C i j) +
      (∑ k ∈ a.active, sent (a.K i k) (a.emits y k)) +
      early (a.jack i).S (a.emits y i)
  edge (j : J) : a.row q j - (∑ i ∈ a.active, push (a.E j i) (a.emits y i)) = r j

/-- Smooth loop works, with low estimate and inhomogeneous transfer.
We don't require uniqueness of any other variables (e.g.,
singular fields) in actual applications. -/
structure Good (B η : ℝ) : Prop where
  solve (f r) : a.Data f → ∃ y q, a.Plays f r y q
  cost {f r y q A} : a.Plays f r y q → a.Data f → a.Bound f r A → a.Bound y q (B*A)
  transfer {r y q} : a.Plays 0 r y q → ‖r‖ ≤ 1 → ∃ x, a.Approx η r x q
  unique {f r y q y' q'} : a.Plays f r y q → a.Plays f r y' q' → q = q'
  smul {f r y q} (z : ℂ) : a.Plays f r y q → a.Plays (z • f) (z • r) (z • y) (z • q)

end Board

namespace Jack

variable (u : Jack)

/-- Playing just one self kernel, preserving past vanishing conditions. -/
structure Plays (f y : Strip) : Prop where
  cd : ContDiff ℝ ∞ y
  eqn : y = f + early u.S (u.emit y)
  past (t : ℝ) : (∀ l ∈ duty u.δ u.r, l.1 ≤ t → f l = 0) →
    ∀ l ∈ duty u.δ u.r, l.1 ≤ t → u.emit y l = 0

def Good (B : ℝ) : Prop :=
  ∀ f A, SmoothB f → Low f A → ∃ y, u.Plays f y ∧ Low y (B*A)

/-- High-order control for one port. -/
structure Tamed (b : Budget) (v : Hy Jack) : Prop where
  ready : Ev (∃ M, v.Ready M 1)
  gain : v.g ≲[b] 1
  strength : v.h ≲[b] 1
  inv : v.δ⁻¹ ≲[b] 1
  S : Tame b v.S
  device {y : Hy (Desk → ℝ)} : Tame b y → Tame b (v.L y)

end Jack

/-- High-order control for devices and kernels, to bootstrap. -/
structure Board.Tamed (b : Budget) (a : Hy (Board I J)) : Prop where
  card : Nat.cast a.active.card ≲[b] 1
  jack (i : Hy I) : Ev (i ∈ a.active) → Jack.Tamed b (a.jack i)
  K (i k : Hy I) : Ev (i ∈ a.active) → Ev (k ∈ a.active) → Tame b (a.K i k)
  C (i : Hy I) : Ev (i ∈ a.active) → ∀ j, Tame b (a.C i j)

class API : Prop where
  /-- Low-order threshold, depending on costs and scalar loop tolerances only. -/
  threshold (n : ℕ) {M τ η : ℝ} (hM : 1 ≤ M) (hτ : 0 < τ) (hη : 0 < η) :
    ∃ ε B : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < B ∧
      ∀ {I J : Type} [Fintype J], ∀ (a : Board I J),
        a.active.card ≤ n → Fintype.card J ≤ n →
        a.Ready M ε → a.Strong τ → a.Good B η
  threshold_self {M : ℝ} (hM : 1 ≤ M) :
    ∃ ε B : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < B ∧ ∀ u : Jack, u.Ready M ε → u.Good B
  /-- High-order estimates for the smooth loop. -/
  solve {I J : Type} [Fintype J] {b : Budget} {a : Hy (Board I J)} {B : Hy ℝ}
    (ta : Board.Tamed b a)
    (g : Ev (∃ η, a.Good B η))
    (c : B ≲[b] 1)
    {f : Hy (I → Strip)} (hf : Ev (a.Data f))
    (tf : ∀ i : Hy I, Ev (i ∈ a.active) → Tame b (f i))
    {r : Hy (J → ℂ)} (tr : ‖r‖ ≲[b] 1) :
    ∃ (y : Hy (I → Strip)) (q : Hy (J → ℂ)),
      Ev (a.Plays f r y q) ∧ ‖q‖ ≲[b] 1 ∧
      ∀ i : Hy I, Ev (i ∈ a.active) → Tame b (y i) ∧ Tame b (a.emits y i)
  solve_self {b : Budget} {u : Hy Jack} {B : Hy ℝ}
    (tu : Jack.Tamed b u)
    (g : Ev (u.Good B))
    (c : B ≲[b] 1)
    {f : Hy Strip} (hf : Ev (SmoothB f))
    (tf : Tame b f) :
    ∃ y : Hy Strip, Ev (u.Plays f y) ∧ Tame b y ∧ Tame b (u.emit y)

/-! ## Some helpers for applying the criterion -/

theorem SmoothB.of_compact {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : SmoothB f := by
  refine ⟨hf, fun k => ?_⟩
  choose M hM using fun j : ℕ => (hc.iteratedFDeriv (𝕜 := ℝ) j).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
  exact ⟨(Finset.range (k+1)).sup' (by simp) M, fun x =>
    jnorm_le_iff.mpr fun j hj => (hM j x).trans
      (Finset.le_sup' M (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩

end Loop

namespace Device

variable {L : Device} {g ε ε' : ℝ} {c : ℝ → ℝ}

lemma Test.mono (h : L.Test g c ε) (he : ε ≤ ε') : L.Test g c ε' :=
  fun s y f dy df by_ bf => (h s y f dy df by_ bf).trans he

lemma Test.smul (h : L.Test g c ε) (a : ℝ) :
    Test (fun y => a • L y) (a*g) c (|a| * ε) := by
  intro s y f dy df by_ bf
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, MeasureTheory.integral_const_mul,
    ← mul_sub, abs_mul] using
    mul_le_mul_of_nonneg_left (h s y f dy df by_ bf) (abs_nonneg a)

end Device

namespace Loop.Jack

variable {u : Jack} {M ε ε' : ℝ}

lemma Ready.weaken (h : u.Ready M ε) (he : ε ≤ ε') : u.Ready M ε' :=
  {h with width := h.width.trans he, test := h.test.mono he}

theorem demand (hp : 0 < u.δ) {y} (hy : ContDiff ℝ ∞ y) :
    u.L.Demands u.h u.δ u.r (u.emitReal y) y := by
  refine ⟨fun p => y (u.δ * p.1, p.2),
    hy.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd), ?_, ?_⟩
  · intro x _
    simp only [mul_div_cancel₀ _ hp.ne', Prod.mk.eta]
  · intro x
    rw [emitReal, mul_div_cancel₀ _ hp.ne']
    rfl

theorem demand_re (hp : 0 < u.δ) {y : Strip} (hy : ContDiff ℝ ∞ y) :
    u.L.Demands u.h u.δ u.r (fun l => (u.emit y l).re) (fun l => (y l).re) :=
  demand hp (Complex.reCLM.contDiff.comp hy)

theorem demand_im (hp : 0 < u.δ) {y : Strip} (hy : ContDiff ℝ ∞ y) :
    u.L.Demands u.h u.δ u.r (fun l => (u.emit y l).im) (fun l => (y l).im) :=
  demand hp (Complex.imCLM.contDiff.comp hy)

theorem Ready.support (h : u.Ready M ε) {y : Strip} (hy : ContDiff ℝ ∞ y) :
    Function.support (u.emit y) ⊆ duty u.δ u.r := by
  intro l hl
  by_contra hd
  apply hl
  apply Complex.ext
  · exact not_not.mp fun hn => hd ((demand_re h.pos hy).support h.nice h.pos hn)
  · exact not_not.mp fun hn => hd ((demand_im h.pos hy).support h.nice h.pos hn)

end Loop.Jack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control
