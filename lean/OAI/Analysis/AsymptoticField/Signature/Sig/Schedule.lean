module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.Scalar
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.Integer
public import Mathlib.Analysis.Calculus.Deriv.Basic


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Signature.Sig

open Filter Set
open scoped Topology

section
variable [Scale]
variable {X Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-! ## Raw-field boxes

Unbundled: membership is a predicate; properties like convergence or
being an analytic disc are tested on the site domain `S`.
-/

/-- Pointwise disc. -/
def Plot (S : Set X) (f : 𝓡 → X → Y) : Prop :=
  ∀ x ∈ S, Disc fun z => f z x

/-- Uniform bound for a predicate. -/
def BoxBound (S : Set X) (B : (X → Y) → Prop) (C : ℝ) : Prop :=
  ∀ ⦃u⦄, B u → ∀ x ∈ S, ‖u x‖ ≤ C

/-- A disk closed and bounded for the uniform norm on `S`.
By closure, the predicate does not see values outside `S`. -/
structure BoxOn (S : Set X) (B : (X → Y) → Prop) : Prop where
  zero : B 0
  add : ∀ ⦃u v⦄, B u → B v → B (u + v)
  smul : ∀ ⦃a : 𝓡⦄ ⦃u⦄, ‖a‖ ≤ 1 → B u → B (a • u)
  bound : ∃ C, BoxBound S B C
  closed : ∀ ⦃u : ℕ → X → Y⦄ ⦃v⦄, (∀ n, B (u n)) → TendstoUniformlyOn u v atTop S → B v

section
variable {S : Set X} {B : (X → Y) → Prop}

theorem BoxOn.neg (h : BoxOn S B) {u} (hu : B u) : B (-u) := by
  simpa using h.smul (a := -1) (by simp) hu

theorem BoxOn.sub (h : BoxOn S B) {u v} (hu : B u) (hv : B v) : B (u - v) := by
  rw [sub_eq_add_neg]
  exact h.add hu (h.neg hv)

theorem BoxOn.congr (h : BoxOn S B) {u v} (hu : B u) (e : EqOn u v S) : B v :=
  h.closed (fun _ => hu) <| Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
    Eventually.of_forall fun _ _ hx => by rw [e hx, dist_self]; exact he

end

/-- A strict gain (we phrase range bounds as `B (δ⁻¹ • ...)`). -/
structure Gain (δ : 𝓡) : Prop where
  ne : δ ≠ 0
  small : ‖δ‖ < 1

variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-- A box supporting averaging. -/
structure LocalBox (S : Set X) (B : (X → Y) → Prop) : Prop extends BoxOn S B where
  ni : ∀ ⦃u⦄, B u → NearlyInternalOn u S
  avg : ∀ ⦃u : 𝓡 → X → Y⦄, (∀ t ∈ Icc 0 1, B (u t)) →
    NearlyInternalOn (fun p => u p.1 p.2) (Icc 0 1 ×ˢ S) →
    B (fun x => intervalIntegral 0 1 (fun t => u t x))

/-!
## Traversal Picard lemma

API. Use with `[Sig.SolveTheory]`.

We can solve the removed dynamics on any single timeline in a raw-field box.
The same lemma applies to a traversal of one letter or to an entire word
flattened into unit time (provided the hypotheses, including
preservation of near-internality, hold after gluing).
Durations and signs are already included in the RHS. For instance, we can solve
with time running backwards.

Conditions on the RHS:
* preserves the box with a strict gain;
* preserves nearly-internal families;
* preserves discs (open unit Col disc).

Then
* `solve_solution`: solves the ODE, stays in the box;
* `solution_unique` (thus reparametrization covariance);
* `ni_solve`, `plot_solve`: under appropriate joint hypotheses,
  the solution varies in nearly-internal families and disc families.

Keep in mind that the box must be centered at zero. Introduce a known offset
field (e.g. the initial state) and write the dynamics as an equation for
displacements.
-/

/-- Normalized time domain (for instance, a collar of the interval). -/
structure TimeSet (I : Set 𝓡) : Prop where
  conn : I.OrdConnected
  zero : 0 ∈ I
  norm : ∀ t ∈ I, ‖t‖ ≤ 1

theorem timeSet_unit : TimeSet (Icc 0 1) where
  conn := ordConnected_Icc
  zero := ⟨le_rfl, zero_le_one⟩
  norm _ ht := by simpa using AsymptoticField.norm_mono ht.1 ht.2

abbrev Op (X Y : Type) := (X → Y) → (X → Y)

/-- RHS on a normalized time domain, with durations and signs included. -/
structure Evo (S : Set X) (B : (X → Y) → Prop) (I : Set 𝓡) (δ : 𝓡)
    (F : 𝓡 → Op X Y) : Prop where
  box : LocalBox S B
  time : TimeSet I
  gain : Gain δ
  small : ∀ t ∈ I, ∀ ⦃u⦄, B u → B (δ⁻¹ • F t u)
  ni : ∀ ⦃Z : Type⦄ ⦃Z₀ : ℕ → Type⦄ [Model Z Z₀] ⦃D : Set Z⦄
    ⦃t : Z → 𝓡⦄ ⦃u : Z → X → Y⦄, MapsTo t D I → NearlyInternalOn t D →
    (∀ z ∈ D, B (u z)) → NearlyInternalOn (fun p => u p.1 p.2) (D ×ˢ S) →
    NearlyInternalOn (fun p => F (t p.1) (u p.1) p.2) (D ×ˢ S)
  plot : ∀ t ∈ I, ∀ ⦃u⦄, (∀ z, ‖z‖ < 1 → B (u z)) → Plot S u →
    Plot S (fun z => F t (u z))

/-- Solves the ODE with initial field `a`. -/
structure Solution (S : Set X) (B : (X → Y) → Prop) (I : Set 𝓡)
    (F : 𝓡 → Op X Y) (a : X → Y) (u : 𝓡 → X → Y) : Prop where
  mem : ∀ t ∈ I, B (u t)
  ni : NearlyInternalOn (fun p => u p.1 p.2) (I ×ˢ S)
  start : EqOn (u 0) a S
  deriv : ∀ t ∈ I, ∀ x ∈ S, HasDerivWithinAt (fun t => u t x) (F t (u t) x) I t

/-- Canonical solution (Picard iteration). -/
def solve (F : 𝓡 → Op X Y) (a : X → Y) (t : 𝓡) (x : X) : Y :=
  let update (u : 𝓡 → X → Y) := fun t x =>
    a x + intervalIntegral 0 t (fun r => F r (u r) x)
  limUnder atTop fun n => update^[n] 0 t x

/-- Picard lemma at `(X,Y)`; available via `[SolveTheory]` with `[ModelVectorSpace Y Y₀]`. -/
class SolveAPI (X Y : Type) [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] : Prop where
  solve_solution {S B I δ} {F : 𝓡 → Op X Y} {a} (h : Evo S B I δ F) (ha : B a) :
    Solution S B I F a (solve F a)
  solution_unique {S B I δ} {F : 𝓡 → Op X Y} {a u v} (h : Evo S B I δ F)
      (hu : Solution S B I F a u) (hv : Solution S B I F a v) :
    ∀ t ∈ I, EqOn (u t) (v t) S
  solution_small {S B I δ} {F : 𝓡 → Op X Y} {a u} (h : Evo S B I δ F)
      (hu : Solution S B I F a u) :
    ∀ t ∈ I, B (δ⁻¹ • (u t - a))
  /-- Preservation of discs; the box itself can vary. -/
  plot_solve {S : Set X} {B : 𝓡 → (X → Y) → Prop} {I : Set 𝓡}
      {δ : 𝓡} {F : 𝓡 → 𝓡 → Op X Y} {a}
      (h : ∀ z, ‖z‖ < 1 → Evo S (B z) I δ (F z))
      (ha : ∀ z, ‖z‖ < 1 → B z (a z)) (pa : Plot S a)
      (p : ∀ t ∈ I, ∀ ⦃u⦄, (∀ z, ‖z‖ < 1 → B z (u z)) → Plot S u →
        Plot S (fun z => F z t (u z))) :
    ∀ t ∈ I, Plot S (fun z => solve (F z) (a z) t)
  /-- Preservation of joint near-internality. Also allows varying site domain. -/
  ni_solve {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] {D : Set Z}
      {S : Z → Set X} {B : Z → (X → Y) → Prop} {I : Set 𝓡}
      {δ : 𝓡} {F : Z → 𝓡 → Op X Y} {a : Z → X → Y}
      (h : ∀ z ∈ D, Evo (S z) (B z) I δ (F z))
      (hb : ∃ C, ∀ z ∈ D, BoxBound (S z) (B z) C)
      (ha : ∀ z ∈ D, B z (a z))
      (na : NearlyInternalOn (fun p => a p.1 p.2) {p : Z × X | p.1 ∈ D ∧ p.2 ∈ S p.1})
      (n : ∀ ⦃u : Z → 𝓡 → X → Y⦄, (∀ z ∈ D, ∀ t ∈ I, B z (u z t)) →
        NearlyInternalOn (fun p => u p.1 p.2.1 p.2.2)
          {p : Z × 𝓡 × X | p.1 ∈ D ∧ p.2 ∈ I ×ˢ S p.1} →
        NearlyInternalOn (fun p => F p.1 p.2.1 (u p.1 p.2.1) p.2.2)
          {p : Z × 𝓡 × X | p.1 ∈ D ∧ p.2 ∈ I ×ˢ S p.1}) :
    NearlyInternalOn (fun p => solve (F p.1) (a p.1) p.2.1 p.2.2)
      {p : Z × 𝓡 × X | p.1 ∈ D ∧ p.2 ∈ I ×ˢ S p.1}
  /-- Time plots with just one RHS. Shorten to segments from zero to `t z`. -/
  plot_solve_time {S B I δ} {F : 𝓡 → Op X Y} {a} (h : Evo S B I δ F) (ha : B a)
      (t : 𝓡 → 𝓡) (ht : Disc t) (mt : ∀ z, ‖z‖ < 1 → t z ∈ I)
      (p : ∀ r ∈ Icc 0 1, ∀ ⦃u⦄, (∀ z, ‖z‖ < 1 → B (u z)) → Plot S u →
        Plot S (fun z => F (r * t z) (u z))) :
    Plot S (fun z => solve F a (t z))
  evo_affine {S B I δ} {F : 𝓡 → Op X Y} (h : Evo S B I δ F)
      {J : Set 𝓡} (hj : TimeSet J) (r d : 𝓡) (hd : ‖d‖ ≤ 1)
      (hm : MapsTo (fun s => r + s * d) J I) :
    Evo S B J δ (fun s u => d • F (r + s * d) u)
  solution_affine {S B I} {F : 𝓡 → Op X Y} {a u} (hu : Solution S B I F a u)
      {J : Set 𝓡} (r d : 𝓡) (hm : MapsTo (fun s => r + s * d) J I) :
    Solution S B J (fun s v => d • F (r + s * d) v) (u r) (fun s => u (r + s * d))

export SolveAPI (solve_solution solution_unique solution_small plot_solve ni_solve
  plot_solve_time evo_affine solution_affine)

end

class SolveTheory : Prop where
  inst [Scale] (X Y : Type) [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] [ModelVectorSpace Y Y₀] : SolveAPI X Y

attribute [instance] SolveTheory.inst

/-! ## The universal positive-duration schedule

Duration and path/map data on each traversal are separate.
This API doesn't address physical assembly or continuity of a path.
-/

section
variable [Scale]
variable {X Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-- One pair of traversals. The atom has an orientation label, a spare bit
and one parameter in the valuation ring (e.g. second leg duration). -/
abbrev Atom (X Y : Type) := O2 → Bool → 𝓡 → Op X Y

/-- An admissible atom on a box. It preserves plots, including in a shift of
the angle by less than one, and the increment is small with gain `δ`
uniformly in the parameters. The gain must beat the number of pairs. -/
structure Admissible (S : Set X) (B : (X → Y) → Prop) (δ : 𝓡)
    (A : Atom X Y) : Prop where
  box : LocalBox S B
  gain : Gain δ
  small : ∀ g b, ∀ ⦃q⦄, ‖q‖ ≤ 1 → ∀ ⦃u⦄, B u →
    B (δ⁻¹ • (A g b q u - u))
  periodic : ∀ g b, ∀ ⦃q⦄, ‖q‖ ≤ 1 → ∀ ⦃u⦄, B u →
    EqOn (A (O2.proper 1 * g) b q u) (A g b q u) S
  plot : ∀ g b, ∀ ⦃θ q : 𝓡 → 𝓡⦄ ⦃u⦄, Disc θ → Disc q → Plot S u →
    (∀ z, ‖z‖ < 1 → ‖θ z‖ < 1 ∧ ‖q z‖ ≤ 1 ∧ B (u z)) →
    Plot S (fun z => A (O2.proper (θ z) * g) b (q z) (u z))
  ni : ∀ ⦃Z : Type⦄ ⦃Z₀ : ℕ → Type⦄ [Model Z Z₀] ⦃D : Set Z⦄
    ⦃g : Z → O2⦄ ⦃b : Z → Bool⦄ ⦃q : Z → 𝓡⦄ ⦃u : Z → X → Y⦄,
    NearlyInternalOn g D → NearlyInternalOn b D → NearlyInternalOn q D →
    NearlyInternalOn (fun v => u v.1 v.2) (D ×ˢ S) →
    (∀ z ∈ D, ‖q z‖ ≤ 1 ∧ B (u z)) →
    NearlyInternalOn (fun v => A (g v.1) (b v.1) (q v.1) (u v.1) v.2) (D ×ˢ S)

/-- Trace of a hyperfinite list of step operators. -/
structure IsTrace (S : Set X) (B : (X → Y) → Prop) (n : 𝓡) (A : 𝓡 → Op X Y)
    (v : 𝓡 → X → Y) : Prop where
  mem : ∀ i ∈ irange 0 n, B (v i)
  ni : NearlyInternalOn (fun p => v p.1 p.2) (irange 0 n ×ˢ S)
  step : ∀ i ∈ irange 0 (n - 1), EqOn (v (i + 1)) (A i (v i)) S

/-- Schedule of `n` pairs. Before normalization, the two leg durations in
pair `i` are `1` and `w i`, respectively. The very last duration is zero.
Also tracks the total time `L` and normalized pair knot times `t`. -/
structure Schedule where
  n : 𝓡
  g : 𝓡 → O2
  b : 𝓡 → Bool
  w : 𝓡 → 𝓡
  n_int : n ∈ cInt
  n_ge : 1 ≤ n
  norm_n : 1 < ‖n‖
  g_last : g (n - 1) = 1
  b_last : b (n - 1) = false
  w_last : w (n - 1) = 0
  w_nonneg : ∀ i ∈ irange 0 (n - 1), 0 ≤ w i
  w_ge : ∀ i ∈ irange 0 (n - 1), i ≠ n - 1 → 1 ≤ w i
  norm_w : ∀ i ∈ irange 0 (n - 1), ‖w i‖ ≤ 1
  ni_g : NearlyInternalOn g (irange 0 (n - 1))
  ni_b : NearlyInternalOn b (irange 0 (n - 1))
  ni_w : NearlyInternalOn w (irange 0 (n - 1))
  L : 𝓡
  L_pos : 0 < L
  norm_L : ‖L‖ = ‖n‖
  t : 𝓡 → 𝓡
  ni_t : NearlyInternalOn t (irange 0 n)
  mono_t : StrictMonoOn t (irange 0 n)
  t_zero : t 0 = 0
  t_end : t n = 1
  t_step : ∀ i ∈ irange 0 (n - 1), t (i + 1) = t i + L⁻¹ + w i * L⁻¹

namespace Schedule

variable (s : Schedule)

abbrev idx : Set 𝓡 := irange 0 (s.n - 1)

theorem last_mem : s.n - 1 ∈ s.idx :=
  ⟨sub_mem s.n_int (one_mem _), sub_nonneg.mpr s.n_ge, le_rfl⟩

theorem mem_t (i) (hi : i ∈ irange 0 s.n) : s.t i ∈ Icc 0 1 :=
  ⟨s.t_zero.ge.trans (s.mono_t.monotoneOn
    ⟨zero_mem _, le_rfl, hi.2.1.trans hi.2.2⟩ hi hi.2.1),
   (s.mono_t.monotoneOn hi
    ⟨s.n_int, hi.2.1.trans hi.2.2, le_rfl⟩ hi.2.2).trans_eq s.t_end⟩

theorem norm_inv_L : ‖s.L⁻¹‖ < 1 := by
  rw [norm_inv, s.norm_L]
  exact inv_lt_one_of_one_lt₀ s.norm_n

def ops (A : Atom X Y) (q : 𝓡) (g : O2) (b : Bool) (i : 𝓡) : Op X Y :=
  A (g * s.g i) (xor b (s.b i)) (s.w i * q)

/-- For any admissible atom, endpoint independent of the initial orientation label
and extra bit: multiplying all labels on the left, and optionally flipping the bit
throughout the schedule, makes no difference to the endpoint operator.
Common initial state can be any member of the box
(under the step size condition, for NI traces staying in the box),
without prior symmetry.

Use for instance at `q = s.L⁻¹` when the atom plays a pair of legs
on the normalized schedule.
-/
def symm : Prop :=
  ∀ ⦃X Y : Type⦄ [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] [ModelVectorSpace Y Y₀]
    {S : Set X} {B : (X → Y) → Prop} {δ} {A : Atom X Y},
    Admissible S B δ A → ‖s.n‖ * ‖δ‖ < 1 →
    ∀ {q : 𝓡}, ‖q‖ < 1 → ∀ {g b g' b' v v'},
    IsTrace S B s.n (s.ops A q g b) v →
    IsTrace S B s.n (s.ops A q g' b') v' →
    EqOn (v 0) (v' 0) S → EqOn (v s.n) (v' s.n) S

end Schedule

end

class SymTheory : Prop where
  /-- Existence of a universal schedule with arbitrarily small exponent budget. -/
  exists_schedule [Scale] {R : ℝ} (h : 1 < R) :
    ∃ s : Schedule, ‖s.n‖ ≤ R ∧ s.symm

export SymTheory (exists_schedule)

/-!
## Applying endpoint symmetrization to timelines

Use with `[SolveTheory] [SymTheory] [FlowTheory]`. `symmetrize` packages
the main consequence of the abstract schedule theorem, directly applicable
to solutions on the unit interval. `Replays` expresses identification of
the RHS with the two given traversals on each schedule leg, with affine time
reparametrization. No control data, spacetime charts etc. enter the lemma:
work in coordinates with the imposed motion removed, so the instantaneous
dynamics is entirely determined by the traversed program.

In particular, no compatibility of state across seams other than
the `Solution` hypotheses is needed.
-/

section
variable [Scale]
variable {X Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-- One traversal, with orientation, spare bit and subtime in `[0,1]`. -/
abbrev Leg (X Y : Type) := O2 → Bool → 𝓡 → Op X Y

/-- Disc and NI criteria for a traversal RHS, independently of leg duration. -/
structure LegOK (S : Set X) (B : (X → Y) → Prop) (δ : 𝓡)
    (H : Leg X Y) : Prop where
  box : LocalBox S B
  gain : Gain δ
  small : ∀ g b, ∀ t ∈ Icc 0 1, ∀ ⦃u⦄, B u → B (δ⁻¹ • H g b t u)
  periodic : ∀ g b, ∀ t ∈ Icc 0 1, ∀ ⦃u⦄, B u →
    EqOn (H (O2.proper 1 * g) b t u) (H g b t u) S
  plot : ∀ g b, ∀ t ∈ Icc 0 1, ∀ ⦃θ : 𝓡 → 𝓡⦄ ⦃u⦄, Disc θ →
    (∀ z, ‖z‖ < 1 → ‖θ z‖ < 1) →
    (∀ z, ‖z‖ < 1 → B (u z)) → Plot S u →
    Plot S (fun z => H (O2.proper (θ z) * g) b t (u z))
  ni : ∀ ⦃Z : Type⦄ ⦃Z₀ : ℕ → Type⦄ [Model Z Z₀] ⦃D : Set Z⦄
    ⦃g : Z → O2⦄ ⦃b : Z → Bool⦄ ⦃t : Z → 𝓡⦄ ⦃u : Z → X → Y⦄,
    NearlyInternalOn g D → NearlyInternalOn b D → MapsTo t D (Icc 0 1) → NearlyInternalOn t D →
    (∀ z ∈ D, B (u z)) → NearlyInternalOn (fun v => u v.1 v.2) (D ×ˢ S) →
    NearlyInternalOn (fun v => H (g v.1) (b v.1) (t v.1) (u v.1) v.2) (D ×ˢ S)

/-- Flat-time RHS agrees with the two traversals on the corresponding slots
of the normalized schedule. -/
structure Replays (S : Set X) (B : (X → Y) → Prop)
    (s : Schedule) (g : O2) (b : Bool) (H K : Leg X Y)
    (F : 𝓡 → Op X Y) : Prop where
  first : ∀ i ∈ s.idx, ∀ t ∈ Icc 0 1, ∀ ⦃u⦄, B u →
    EqOn (F (s.t i + t * s.L⁻¹) u) (H (g * s.g i) (xor b (s.b i)) t u) S
  second : ∀ i ∈ s.idx, i ≠ s.n - 1 → ∀ t ∈ Icc 0 1, ∀ ⦃u⦄, B u →
    EqOn (F (s.t i + s.L⁻¹ + t * (s.w i * s.L⁻¹)) u)
      (K (g * s.g i) (xor b (s.b i)) t u) S

end

class FlowTheory : Prop where
  /-- Exact endpoint symmetry. Typically the comparison solution is the given
  solution transformed equivariantly, yielding invariance of the endpoint
  given corresponding initial invariance. -/
  symmetrize [Scale] {s : Schedule} (hs : s.symm)
    {X Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] [ModelVectorSpace Y Y₀]
    {S : Set X} {B : (X → Y) → Prop} {δ : 𝓡} {H K : Leg X Y}
    (hH : LegOK S B δ H) (hK : LegOK S B δ K)
    (hn : ‖s.n‖ * ‖δ‖ < 1)
    {g b g' b' F F'}
    (r : Replays S B s g b H K F)
    (r' : Replays S B s g' b' H K F')
    {a u u'}
    (hu : Solution S B (Icc 0 1) F a u)
    (hu' : Solution S B (Icc 0 1) F' a u') :
    EqOn (u 1) (u' 1) S

export FlowTheory (symmetrize)

end Signature.Sig

end

end OAI.Analysis.AsymptoticField
