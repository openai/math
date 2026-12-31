module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Statement
public import OAI.Analysis.VectorCalculus.DifferentialForms
public import OAI.Analysis.Calculus.JetBounds.Derivative
public import OAI.Analysis.AsymptoticField.Saturation
import OAI.Analysis.VectorCalculus.DifferentialOperators

/-! # Algebra of accessible fields

Internal interface between the two halves of the proof:
* construct the engine to realize schedules, splitting for sums/brackets
* generate the desired fields specifically from harmonic gradients.

Each datum of a scene can require a different schedule. We keep these together
to ensure uniform bounds and Lipschitz dependence of pulse trains.

All reasoning here is at a fixed (sequence of) costs; a contradiction argument
will produce absolute cost exponents. `Cheap` is similar to `PolyGrowth` in
the scales library; here there is no distinguished scale n, and we work with
several comparison bases, which can themselves be bounded.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.PotentialSynthesis

open Analysis.AsymptoticField Set
open scoped ContDiff

section

/-! ## Definitions -/

open Metric
open scoped FastVector

/-- A comparison rate. -/
structure Rate where
  val : RepresentativeSequence ℝ
  two (i) : 2 ≤ val i

instance : CoeFun Rate fun _ => ℕ → ℝ := ⟨Rate.val⟩

section
variable {E F : Type*} [NormedAddCommGroup E]

/-- Polynomial bound at given base. -/
def Cheap (P : Rate) (x : RepresentativeSequence E) : Prop :=
  ∃ c : ℕ, Ev i, ‖x i‖ ≤ P i ^ c

variable [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jet budget. -/
def JB (b : ℝ) (f : E → F) (x : E) : Prop :=
  ∀ k, JetBoundAt k 2 b⁻¹ f x b

/-- Gevrey jets at a point, with polynomial bound at given base. -/
def JGood (P : Rate) (f : RepresentativeSequence (E → F)) (x : RepresentativeSequence E) : Prop :=
  ∃ c : ℕ, Ev i, JB (P i ^ c) (f i) (x i)

end

/-- Levels of estimates:
* K: exterior twist coefficient
* N: spatial jets on the interior
* M: spatial jets globally
* H: overall cost, including spacetime
* p: precision parameter tends to infinity; K can be taken as large as needed
  depending on p, and H ≤ K^p.
-/
structure Levels where
  K : Rate
  N : Rate
  M : Rate
  H : Rate
  p : RepresentativeSequence ℕ
  huge : ∀ n, Ev i, n ≤ p i
  order (i) : K i ≤ N i ∧ N i ≤ M i ∧ M i ≤ H i ∧ H i ≤ K i ^ p i

/-- Spatial weight, interpolating between interior and global budgets. -/
def Levels.mass (l : Levels) (i : ℕ) (x : R3) : ℝ :=
  min (l.M i) (max (l.N i) ‖x‖)

def Levels.weight (l : Levels) (x : RepresentativeSequence R3) : Rate where
  val i := l.mass i (x i)
  two i := le_min (l.M.two i) (le_max_of_le_left (l.N.two i))

/-- Accuracy multiplier for non-scorable velocities. -/
def Levels.prec (l : Levels) : RepresentativeSequence ℝ := fun i => l.H i ^ (2 * l.p i)

abbrev VF := R3 → R3

/-- A workspace with allowed pulse alphabet and exposure relation.
`rel i k x y` means y is an allowed excursion from x at coefficient k.

`near i n j a d`: request an affine-dependence bound for the combination of keys j
with coefficients a, with input cost d (analogous to distance). Applies when
the coefficient sum is zero. -/
structure Scene where
  l : Levels
  J : ℕ → Type
  populated : ∀ i, Nonempty (J i)
  support : RepresentativeSequence (Set R3)
  allowed : RepresentativeSequence (Set VF)
  rel : RepresentativeSequence (ℝ → R3 → R3 → Prop)
  near : ∀ i (n : ℕ), (Fin n → J i) → (Fin n → ℝ) → ℝ → Prop
  compact (i) : IsCompact (support i)
  zero (i) : 0 ∈ allowed i
  smul (i) : ∀ (a : ℝ), ∀ v ∈ allowed i, a • v ∈ allowed i
  refl (i) (x : R3) : rel i 0 x x
  trans {i} {a b : ℝ} {x y z : R3} :
    rel i a x y → rel i b y z → rel i (a + b) x z
  nonneg {i n j a d} : near i n j a d → 0 ≤ d

attribute [instance] Scene.populated

namespace Scene

variable (s : Scene)

abbrev Keys := ∀ i, s.J i
abbrev Fields := ∀ i, s.J i → VF

/-- Weighted spatial bound. -/
def Spatial (v : s.Fields) : Prop :=
  ∀ (j : s.Keys) (x : RepresentativeSequence R3), JGood (s.l.weight x) (fun i => v i (j i)) x

/-- Invariants for fields at every node. -/
structure Solid (v : s.Fields) : Prop where
  support : Ev i, ∀ j x, x ∉ s.support i → v i j x = 0
  solenoidal : Ev i, ∀ j, coordDivergence (v i j) = 0
  spatial : s.Spatial v

/-- Affine cost of overall budget in the requested combinations. -/
def Lip (v : s.Fields) : Prop :=
  ∃ c : ℕ, Ev i, ∀ n j a d, s.near i n j a d → ∑ k, a k = 0 → ∀ x,
    ‖∑ k, a k • v i (j k) x‖ ≤ s.l.H i ^ c * d

/-- Explicit bounded excursion. For pullbacks only; we require
joint estimates even at the smaller spatial weight. -/
structure Excursion (v : s.Fields) (F : ∀ i, s.J i → ℝ → VF) : Prop where
  init : Ev i, ∀ j, F i j 0 = id
  ode : Ev i, ∀ j x t, HasDerivAt (fun u => F i j u x) (v i j (F i j t x)) t
  spatial : ∀ (j : s.Keys) (x : RepresentativeSequence R3)
    (t : RepresentativeSequence ℝ), (Ev i, |t i| ≤ 1) →
    JGood (s.l.weight x) (fun i (p : ℝ × R3) => F i (j i) p.1 p.2 - p.2) (fun i => (t i, x i))
  exposed : Ev i, ∀ j t, |t| ≤ 1 → ∃ k, |k| ≤ s.l.K i ^ 8 ∧ ∀ x, s.rel i k x (F i j t x)

/-- Pullback by a motion, using the inverse-time formula. -/
def pull (F : ℝ → VF) (v : VF) : VF :=
  fun x => fderiv ℝ (F (-1)) (F 1 x) (v (F 1 x))

/-- Closure properties implemented by schedule splitting.

In a sum, summands are indexed `v i a j x` by sequence index i, summand
label a, data key j, spatial point x. The child premise quantifies over
selections of a sequence of summands (uniformity follows by saturation).
The weighted bound on a sum must be checked separately: we allow even
more summands than the interior budget.

Brackets use the convention [v,w] = Dw v - Dv w.
-/
structure Engine (R : s.Fields → Prop) : Prop where
  solid {v} : R v → s.Solid v
  congr {v w} : R v → (Ev i, v i = w i) → R w
  leaf {v} : s.Solid v → (Ev i, ∀ j, v i j ∈ s.allowed i) → s.Lip v → R v
  tiny {v} : s.Solid v →
    (Ev i, ∀ j x, ‖v i j x‖ ≤ (s.l.H i ^ (8 * s.l.p i))⁻¹) → R v
  add {v w} : R v → R w → R (v + w)
  scale {v} {a : RepresentativeSequence ℝ} : R v → Cheap s.l.N a → R (fun i j => a i • v i j)
  bracket {v w} : R v → R w → R (fun i j => lieBracket (v i j) (w i j))
  sum {α : ℕ → Type} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
      {v : ∀ i, α i → s.J i → VF} :
    Cheap s.l.H (fun i => (Fintype.card (α i) : ℝ)) →
    (∀ a : ∀ i, α i, R (fun i => v i (a i))) →
    s.Spatial (fun i j => ∑ a, v i a j) →
    R (fun i j => ∑ a, v i a j)
  conjugate {v w : s.Fields} {F} :
    R v → R w → s.Excursion v F → R (fun i j => pull (F i j) (w i j))

/-- Exterior exposure condition, a little stronger than required. -/
def twistRel (r W k : ℝ) (x y : R3) : Prop :=
  ‖y‖ = ‖x‖ ∧ (3 / 2 * r ≤ ‖x‖ → ‖x‖ ≤ 2 * W → y = twist k x)

/-- Quantitative synthesis scene, score support slightly closed in. -/
structure Ball (r W : RepresentativeSequence ℝ) : Prop where
  bounds : Ev i, 1 ≤ r i ∧ r i ≤ W i ∧ r i ≤ s.l.N i ∧ W i ≤ s.l.M i
  support : s.support = fun i => closedBall 0 (6 * W i)
  allowed : s.allowed = fun i => BasicOn (ball 0 (W i))
  rel : s.rel = fun i => twistRel (r i) (W i)

end Scene

end

section

/-! ## Cheap quantities -/

variable {P Q : Rate}
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {x y : RepresentativeSequence E} {a b : RepresentativeSequence ℝ}

namespace Rate

theorem one (P : Rate) (i) : 1 ≤ P i := one_le_two.trans (P.two i)

theorem pos (P : Rate) (i) : 0 < P i := zero_lt_one.trans_le (P.one i)

theorem pow_pos (P : Rate) (n : ℕ) : Ev i, 0 < P i ^ n :=
  holds_of_all fun i => _root_.pow_pos (P.pos i) n

theorem cheap_pow (P : Rate) (n : ℕ) : Cheap P (fun i => P i ^ n) :=
  ⟨n, (P.pow_pos n).mono fun _ hi => (Real.norm_of_nonneg hi.le).le⟩

theorem cheap (P : Rate) : Cheap P P := by
  simpa using P.cheap_pow 1

end Rate

namespace Cheap

theorem congr (h : Cheap P x) (e : Ev i, y i = x i) : Cheap P y := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  internal i
  rwa [e]

theorem const (x : E) : Cheap P (fun _ => x) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ one_lt_two
  exact ⟨n, holds_of_all fun i => hn.le.trans (pow_le_pow_left₀ zero_le_two (P.two i) n)⟩

theorem mono {z : RepresentativeSequence F} (h : Cheap P z)
    (e : Ev i, ‖x i‖ ≤ ‖z i‖) : Cheap P x := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  internal i
  exact e.trans hc

theorem bound (h : Cheap P a) : ∃ c : ℕ, Ev i, a i ≤ P i ^ c := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun _ hi => (Real.le_norm_self _).trans hi⟩

theorem of_norm_le (h : Cheap P a) (e : Ev i, ‖x i‖ ≤ a i) : Cheap P x :=
  h.mono (e.mono fun _ hi => hi.trans (Real.le_norm_self _))

theorem of_le (h : Cheap P a) (e : Ev i, 0 ≤ b i ∧ b i ≤ a i) : Cheap P b := by
  apply h.of_norm_le
  internal i
  exact (Real.norm_of_nonneg e.1).le.trans e.2

theorem norm (h : Cheap P x) : Cheap P (fun i => ‖x i‖) :=
  h.mono (holds_of_all fun _ => (norm_norm _).le)

theorem abs (h : Cheap P a) : Cheap P (fun i => |a i|) := h.norm

theorem neg (h : Cheap P x) : Cheap P (fun i => - x i) :=
  h.mono (holds_of_all fun _ => (norm_neg _).le)

theorem max (h : Cheap P a) (g : Cheap P b) : Cheap P (fun i => max (a i) (b i)) := by
  rcases holds_em (fun i => a i ≤ b i) with e | e
  · exact g.congr (e.mono fun _ hi => max_eq_right hi)
  · exact h.congr (e.mono fun _ hi => max_eq_left (le_of_not_ge hi))

theorem add (h : Cheap P x) (g : Cheap P y) : Cheap P (fun i => x i + y i) := by
  obtain ⟨n, hn⟩ := (h.norm.max g.norm).bound
  refine ⟨n + 1, ?_⟩
  internal i
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hn
  refine (norm_add_le ..).trans <| (add_le_add h₁ h₂).trans ?_
  rw [pow_succ', ← two_mul]
  exact mul_le_mul_of_nonneg_right (P.two i) (pow_nonneg (P.pos i).le _)

theorem sub (h : Cheap P x) (g : Cheap P y) : Cheap P (fun i => x i - y i) :=
  (h.add g.neg).congr (holds_of_all fun _ => sub_eq_add_neg ..)

theorem mul (h : Cheap P a) (g : Cheap P b) : Cheap P (fun i => a i * b i) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := g
  refine ⟨m + n, ?_⟩
  internal i
  rw [pow_add, norm_mul]
  exact mul_le_mul hm hn (norm_nonneg _) ((norm_nonneg _).trans hm)

theorem pow (h : Cheap P a) (n : ℕ) : Cheap P (fun i => a i ^ n) := by
  induction n with
  | zero => simpa using (Cheap.const (P := P) (1 : ℝ))
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem weaken (h : Cheap P x) (hp : Cheap Q P) : Cheap Q x := by
  obtain ⟨n, hn⟩ := h
  exact (hp.pow n).of_norm_le hn

theorem prodMk {z : RepresentativeSequence F} (h : Cheap P x) (g : Cheap P z) :
    Cheap P (fun i => (x i, z i)) :=
  (h.norm.max g.norm).of_norm_le (holds_of_all fun _ => le_rfl)

end Cheap

theorem Rate.of_le (h : Ev i, P i ≤ Q i) : Cheap Q P := by
  apply Q.cheap.of_le
  internal i
  exact ⟨(P.pos i).le, h⟩

namespace Levels

variable (l : Levels)

theorem KN : Cheap l.N l.K := Rate.of_le (holds_of_all fun i => (l.order i).1)
theorem NM : Cheap l.M l.N := Rate.of_le (holds_of_all fun i => (l.order i).2.1)
theorem MH : Cheap l.H l.M := Rate.of_le (holds_of_all fun i => (l.order i).2.2.1)

theorem NH : Cheap l.H l.N := l.NM.weaken l.MH
theorem KH : Cheap l.H l.K := l.KN.weaken l.NH

theorem N_weight {x : RepresentativeSequence R3} : Cheap (l.weight x) l.N :=
  Rate.of_le (holds_of_all fun i => le_min (l.order i).2.1 (le_max_left ..))

theorem weight_M {x : RepresentativeSequence R3} : Cheap l.M (l.weight x) :=
  Rate.of_le (holds_of_all fun _ => min_le_left ..)

theorem weight_H {x : RepresentativeSequence R3} : Cheap l.H (l.weight x) :=
  l.weight_M.weaken l.MH

theorem cheap_at_weight {x : RepresentativeSequence R3} (h : Cheap l.M x) : Cheap (l.weight x) x := by
  rcases holds_em (fun i => l.M i ≤ max (l.N i) ‖x i‖) with e | e
  · exact h.weaken (Rate.of_le (e.mono fun _ hi => le_min le_rfl hi))
  · apply (l.weight x).cheap.of_norm_le
    internal i
    exact le_min ((le_max_right ..).trans (le_of_not_ge e)) (le_max_right ..)

theorem cheap_weight {x : RepresentativeSequence R3} (hN : Cheap P l.N) (hx : Cheap P x) :
    Cheap P (l.weight x) := by
  apply (hN.max hx.norm).of_le
  exact holds_of_all fun i => ⟨((l.weight x).pos i).le, min_le_right ..⟩

/-- A point at cheap displacement has cheap weight. -/
theorem weight_trans {x y : RepresentativeSequence R3} (h : Cheap (l.weight x) (fun i => y i - x i)) :
    Cheap (l.weight x) (l.weight y) := by
  rcases holds_em (fun i => l.M i ≤ max (l.N i) ‖x i‖) with e | e
  · exact l.weight_M.weaken (Rate.of_le (e.mono fun _ hi => le_min le_rfl hi))
  · have hx : Cheap l.M x :=
      l.M.cheap.of_norm_le (e.mono fun _ hi => (le_max_right ..).trans (le_of_not_ge hi))
    apply l.cheap_weight l.N_weight
    exact (h.add (l.cheap_at_weight hx)).congr (holds_of_all fun _ => (sub_add_cancel ..).symm)

theorem mass_one (i x) : 1 ≤ l.mass i x :=
  (l.weight (fun _ => x)).one i

theorem prec_pos (i) : 0 < l.prec i := pow_pos (l.H.pos i) _

end Levels

end

section

/-! ## Polynomial-cost calculus

* `JGood P f x`: value Cheap w.r.t. P, smooth at x, uniform (in
  derivative order) Gevrey jets there with Cheap cost.
* `JReg`: same for positive-order terms only (value may be large).
* Arithmetic, derivatives, composition (`hf.post hg`: outer function second;
  `hg.comp_reg hf` when inner is only JReg).
* `JGood.uniform`: get a uniform bound for an internal family.
-/

open Filter
open scoped Topology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace JB

variable {b c : ℝ} {f : E → F} {x : E}

theorem mono (h : JB b f x) (h₀ : 0 < b) (h₁ : b ≤ c) : JB c f x :=
  fun k => ((h k).shrink (inv_anti₀ h₀ h₁)).weaken h₁

theorem mono_pow {m n : ℕ} (h : JB (b ^ m) f x) (hb : 1 ≤ b) (hmn : m ≤ n) :
    JB (b ^ n) f x :=
  h.mono (pow_pos (zero_lt_one.trans_le hb) _) (pow_le_pow_right₀ hb hmn)

theorem smooth (h : JB b f x) : ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun k => (h k).smooth

end JB

variable {f g : RepresentativeSequence (E → F)} {x y : RepresentativeSequence E}
variable {P Q : Rate}

namespace JGood

theorem val (h : JGood P f x) : Cheap P (fun i => f i (x i)) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun _ hi => (hi 0).norm_le⟩

theorem smooth (h : JGood P f x) : Ev i, ContDiffAt ℝ ∞ (f i) (x i) := by
  obtain ⟨c, hc⟩ := h
  exact hc.mono fun _ hi => hi.smooth

theorem congr_germ (h : JGood P f x) (e : Ev i, g i =ᶠ[𝓝 (x i)] f i) :
    JGood P g x := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  internal i
  exact fun k => (hc k).congr e

theorem congr (h : JGood P f x) (e : Ev i, ∀ z, g i z = f i z) : JGood P g x :=
  h.congr_germ (e.mono fun _ hi => Eventually.of_forall hi)

theorem congr_point (h : JGood P f x) (e : Ev i, y i = x i) : JGood P f y := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  internal i
  rwa [e]

theorem of {b A : RepresentativeSequence ℝ} (hb : Cheap P b) (hA : Cheap P A) (hb₀ : Ev i, 0 < b i)
    (h : Ev i, ∀ k, JetBoundAt k 2 (b i)⁻¹ (f i) (x i) (A i)) : JGood P f x := by
  obtain ⟨c, hc⟩ := (hb.max hA).bound
  refine ⟨c, ?_⟩
  internal i
  obtain ⟨hc₁, hc₂⟩ := max_le_iff.mp hc
  exact fun k => ((h k).shrink (inv_anti₀ hb₀ hc₁)).weaken hc₂

theorem of_jb {b : RepresentativeSequence ℝ} (hb : Cheap P b) (hb₀ : Ev i, 0 < b i)
    (h : Ev i, JB (b i) (f i) (x i)) : JGood P f x :=
  of hb hb hb₀ h

theorem weaken (h : JGood P f x) (hp : Cheap Q P) : JGood Q f x := by
  obtain ⟨c, hc⟩ := h
  exact of_jb (hp.pow c) (P.pow_pos c) hc

/-- Get two bounds with common cost exponent. -/
theorem pair {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {g : RepresentativeSequence (D → G)} {y : RepresentativeSequence D}
      (hf : JGood P f x) (hg : JGood Q g y) :
    ∃ c : ℕ, Ev i, JB (P i ^ c) (f i) (x i) ∧ JB (Q i ^ c) (g i) (y i) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b, ?_⟩
  internal i
  exact ⟨ha.mono_pow (P.one i) (le_max_left ..), hb.mono_pow (Q.one i) (le_max_right ..)⟩

theorem const {a : RepresentativeSequence F} (ha : Cheap P a) : JGood P (fun i _ => a i) x :=
  of P.cheap ha.norm (holds_of_all P.pos) (holds_of_all fun _ _ => .const _)

theorem zero : JGood P (fun _ _ => (0 : F)) x :=
  const (Cheap.const 0)

theorem id (hx : Cheap P x) : JGood P (fun _ y => y) x := by
  refine of (.const 1) (hx.norm.add (.const 1)) (holds_const.mpr zero_lt_one) ?_
  internal i
  intro k
  simpa only [inv_one, max_eq_right zero_le_one] using
    (JetBoundAt.id (x := x i) (k := k) (σ := 2) (r := 1))

theorem neg (hf : JGood P f x) : JGood P (fun i y => - f i y) x := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, hc.mono fun _ hi k => (hi k).neg⟩

theorem add (hf : JGood P f x) (hg : JGood P g x) :
    JGood P (fun i y => f i y + g i y) x := by
  obtain ⟨c, hc⟩ := hf.pair hg
  have b := P.cheap_pow c
  exact of b (b.add b) (P.pow_pos c) (hc.mono fun _ h k => (h.1 k).add (h.2 k))

theorem sub (hf : JGood P f x) (hg : JGood P g x) :
    JGood P (fun i y => f i y - g i y) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem prodMk {g : RepresentativeSequence (E → G)} (hf : JGood P f x) (hg : JGood P g x) :
    JGood P (fun i y => (f i y, g i y)) x := by
  obtain ⟨c, hc⟩ := hf.pair hg
  have b := P.cheap_pow c
  exact of b (b.add b) (P.pow_pos c) (hc.mono fun _ h k => (h.1 k).prodMk (h.2 k))

theorem fst {f : RepresentativeSequence (E → F × G)} (hf : JGood P f x) :
    JGood P (fun i y => (f i y).1) x := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, hc.mono fun _ h k => (h k).fst⟩

theorem snd {f : RepresentativeSequence (E → F × G)} (hf : JGood P f x) :
    JGood P (fun i y => (f i y).2) x := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, hc.mono fun _ h k => (h k).snd⟩

theorem map (L : F →L[ℝ] G) (hf : JGood P f x) :
    JGood P (fun i y => L (f i y)) x := by
  obtain ⟨c, hc⟩ := hf
  have b := P.cheap_pow c
  exact of b ((Cheap.const ‖L‖).mul b) (P.pow_pos c) (hc.mono fun _ h k => (h k).map L)

theorem bilin {D : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] {g : RepresentativeSequence (E → G)}
    (L : F →L[ℝ] G →L[ℝ] D) (hf : JGood P f x) (hg : JGood P g x) :
    JGood P (fun i y => L (f i y) (g i y)) x := by
  obtain ⟨c, hc⟩ := hf.pair hg
  have b := P.cheap_pow c
  exact of b ((Cheap.const ‖L‖).mul (b.mul b)) (P.pow_pos c)
    (hc.mono fun _ h k => (h.1 k).bilin L (h.2 k))

theorem clm_apply {g : RepresentativeSequence (E → F →L[ℝ] G)} (hg : JGood P g x) (hf : JGood P f x) :
    JGood P (fun i y => g i y (f i y)) x :=
  hg.bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hf

theorem smul {a : RepresentativeSequence (E → ℝ)} (ha : JGood P a x) (hf : JGood P f x) :
    JGood P (fun i y => a i y • f i y) x :=
  ha.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf

theorem const_smul {a : RepresentativeSequence ℝ} (hf : JGood P f x) (ha : Cheap P a) :
    JGood P (fun i y => a i • f i y) x :=
  (const ha).smul hf

theorem mul {a b : RepresentativeSequence (E → ℝ)} (ha : JGood P a x) (hb : JGood P b x) :
    JGood P (fun i y => a i y * b i y) x :=
  ha.smul hb

theorem fderiv (hf : JGood P f x) : JGood P (fun i => fderiv ℝ (f i)) x := by
  obtain ⟨c, hc⟩ := hf
  have b := P.cheap_pow c
  have b4 := (Cheap.const (4 : ℝ)).mul b
  have hp := P.pow_pos c
  refine of b4 (b4.mul b) ?_ ?_
  · exact hp.mono fun _ hi => mul_pos (by norm_num) hi
  internal i
  intro k
  rw [mul_inv_rev, ← div_eq_mul_inv]
  have := (hc (k + 1)).fderiv_quarter (inv_pos.mpr hp)
  rwa [div_inv_eq_mul] at this

private theorem comp_aux {b : ℝ} {f : E → F} {g : F → G} {x : E}
    (hg : JB b g (f x)) (hf : JB b f x) (hb : 1 ≤ b) (k : ℕ) :
    JetBoundAt k 2 (b ^ 3)⁻¹ (fun y => g (f y)) x b := by
  refine (hg k).comp' (hf k).smooth ?_
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  rw [show (b ^ 3)⁻¹ = (b ^ 2)⁻¹ * b⁻¹ by field_simp]
  have shrink : (b ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb)
  refine (jetSeminorm_shrink (by positivity) shrink).trans ?_
  refine (mul_le_mul_of_nonneg_left (hf k).hle (by positivity)).trans ?_
  field_simp
  exact le_rfl

@[elab_without_expected_type]
theorem post {g : RepresentativeSequence (F → G)}
    (hf : JGood P f x) (hg : JGood P g (fun i => f i (x i))) :
    JGood P (fun i y => g i (f i y)) x := by
  obtain ⟨c, hc⟩ := hg.pair hf
  have b := P.cheap_pow c
  refine of (b.pow 3) b ?_ ?_
  · exact (P.pow_pos c).mono fun _ hi => pow_pos hi _
  internal i
  exact comp_aux hc.1 hc.2 (one_le_pow₀ (P.one i))

theorem shift {a : RepresentativeSequence E} (hf : JGood P f (fun i => a i + x i)) :
    JGood P (fun i y => f i (a i + y)) x := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, hc.mono fun _ h k => (h k).shift⟩

end JGood

/-- Like `JGood` but permits large values, convenient e.g. when precomposing
with a motion on an unbounded space. -/
def JReg (P : Rate) (f : RepresentativeSequence (E → F)) (x : RepresentativeSequence E) : Prop :=
  JGood P (fun i y => f i y - f i (x i)) x

theorem JReg.center (hf : JReg P f x) :
    JGood P (fun i y => f i y - f i (x i)) x := hf

namespace JGood

theorem reg (hf : JGood P f x) : JReg P f x :=
  hf.sub (const hf.val)

@[elab_without_expected_type]
theorem comp_reg {g : RepresentativeSequence (F → G)}
    (hf : JReg P f x) (hg : JGood P g (fun i => f i (x i))) :
    JGood P (fun i y => g i (f i y)) x := by
  let a := fun i => f i (x i)
  have h : JGood P (fun i y => g i (a i + y)) (fun i => f i (x i) - f i (x i)) := by
    refine (hg.congr_point ?_).shift
    internal i
    simp [a]
  apply (hf.center.post h).congr
  internal i
  intro y
  simp [a]

end JGood

namespace JReg

@[elab_without_expected_type]
theorem post {g : RepresentativeSequence (F → G)}
    (hf : JReg P f x) (hg : JReg P g (fun i => f i (x i))) :
    JReg P (fun i y => g i (f i y)) x :=
  hg.center.comp_reg hf

theorem id : JReg P (fun _ y => y) x := by
  have h : Cheap P (fun i => - x i + x i) := by
    simpa using (Cheap.const (P := P) (0 : E))
  apply (JGood.id h).shift.congr
  internal i
  intro y
  rw [sub_eq_add_neg, add_comm]

theorem const (a : RepresentativeSequence F) : JReg P (fun i _ => a i) x := by
  unfold JReg
  simp only [sub_self]
  exact JGood.zero

theorem add (hf : JReg P f x) (hg : JReg P g x) :
    JReg P (fun i y => f i y + g i y) x :=
  (hf.center.add hg.center).congr (holds_of_all fun _ _ => add_sub_add_comm ..)

theorem prodMk {g : RepresentativeSequence (E → G)} (hf : JReg P f x) (hg : JReg P g x) :
    JReg P (fun i y => (f i y, g i y)) x :=
  hf.center.prodMk hg.center

theorem fst {f : RepresentativeSequence (E → F × G)} (hf : JReg P f x) :
    JReg P (fun i y => (f i y).1) x :=
  hf.center.fst

theorem snd {f : RepresentativeSequence (E → F × G)} (hf : JReg P f x) :
    JReg P (fun i y => (f i y).2) x :=
  hf.center.snd

theorem fderiv (hf : JReg P f x) : JGood P (fun i => fderiv ℝ (f i)) x :=
  hf.center.fderiv.congr (holds_of_all fun _ _ => (fderiv_sub_const _).symm)

end JReg

theorem JGood.reg_of_sub (hg : JReg P g x) (hf : JGood P (fun i y => f i y - g i y) x) :
    JReg P f x := by
  simpa only [sub_add_cancel] using hf.reg.add hg

section Uniform

variable {α : ℕ → Type*} [∀ i, Nonempty (α i)]

/-- Uniformization over an internal family. -/
theorem uniform_exists (p : (i : ℕ) → α i → ℕ → Prop)
    (hm : ∀ i a, Monotone (p i a))
    (h : ∀ a : ∀ i, α i, ∃ c, Ev i, p i (a i) c) :
    ∃ c, Ev i, ∀ a, p i a c := by
  obtain ⟨s, hs⟩ := (NClosed.const True).finite_subcover
    (fun c => NOpen.ev (fun i a => p i a c)) (fun a _ => h a)
  refine ⟨s.sup id, holds_all_dep.mpr fun a => ?_⟩
  obtain ⟨c, hc, hpc⟩ := hs a trivial
  internal i
  exact hm _ _ (Finset.le_sup (f := id) hc) hpc

omit [NormedSpace ℝ E] in
theorem Cheap.uniform (P : Rate) (x : (i : ℕ) → α i → E)
    (h : ∀ a : ∀ i, α i, Cheap P (fun i => x i (a i))) :
    ∃ c : ℕ, Ev i, ∀ a, ‖x i a‖ ≤ P i ^ c :=
  uniform_exists (fun i a c => ‖x i a‖ ≤ P i ^ c)
    (fun i _ _ _ e hb => hb.trans (pow_le_pow_right₀ (P.one i) e)) h

theorem JGood.uniform (P : Rate) (f : (i : ℕ) → α i → E → F) (x : (i : ℕ) → α i → E)
    (h : ∀ a : ∀ i, α i, JGood P (fun i => f i (a i)) (fun i => x i (a i))) :
    ∃ c : ℕ, Ev i, ∀ a, JB (P i ^ c) (f i a) (x i a) :=
  uniform_exists (fun i a c => JB (P i ^ c) (f i a) (x i a))
    (fun i _ _ _ e hb => JB.mono_pow hb (P.one i) e) h

theorem JGood.global (h : ∀ x, JGood P f x) :
    ∃ c : ℕ, Ev i, ∀ x, JB (P i ^ c) (f i) x :=
  uniform P (fun i _ => f i) (fun _ (a : E) => a) h

variable [∀ i, Fintype (α i)]

/-- A long sum with budgeted coefficient mass. -/
theorem JGood.sum_smul {f : (i : ℕ) → α i → E → F} {r : (i : ℕ) → α i → ℝ}
    (hr : Cheap P (fun i => ∑ a, |r i a|))
    (h : ∀ a : ∀ i, α i, JGood P (fun i => f i (a i)) x) :
    JGood P (fun i y => ∑ a, r i a • f i a y) x := by
  obtain ⟨c, hb⟩ := uniform P f (fun i _ => x i) h
  have b := P.cheap_pow c
  refine of b (hr.mul b) (P.pow_pos c) ?_
  internal i
  intro k
  simpa only [Finset.sum_mul, Real.norm_eq_abs] using
    JetBoundAt.sum (s := Finset.univ) (fun a _ => (hb a k).const_smul (r i a))

theorem JGood.sum {f : (i : ℕ) → α i → E → F}
    (hc : Cheap P (fun i => (Fintype.card (α i) : ℝ)))
    (h : ∀ a : ∀ i, α i, JGood P (fun i => f i (a i)) x) :
    JGood P (fun i y => ∑ a, f i a y) x := by
  simpa using sum_smul (r := fun _ _ => 1) (by simpa using hc) h

end Uniform

namespace Scene
open scoped FastVector
variable {s : Scene}

theorem Spatial.smooth {v} (hv : s.Spatial v) : Ev i, ∀ j, ContDiff ℝ ∞ (v i j) := by
  have h : Ev i, ∀ j x, ContDiffAt ℝ ∞ (v i j) x :=
    holds_all_dep.mpr fun j => holds_all.mpr fun x => (hv j x).smooth
  exact h.mono fun _ hi j => contDiff_iff_contDiffAt.mpr (hi j)

/-- Constant across keys. -/
theorem lip_const (s : Scene) (v : RepresentativeSequence VF) : s.Lip (fun i _ => v i) := by
  refine ⟨0, holds_of_all fun i n j a d hn ha x => ?_⟩
  simpa [← Finset.sum_smul, ha] using s.nonneg hn

theorem Engine.zero {R} (h : s.Engine R) : R 0 :=
  h.leaf ⟨holds_of_all fun _ _ _ _ => rfl, holds_of_all fun _ _ => coordDivergence_op.zero,
    fun _ _ => JGood.zero⟩ (holds_of_all fun i _ => s.zero i) (s.lip_const 0)

end Scene

end

end VorticityPreparation.PotentialSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
