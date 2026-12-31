module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Repair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Active
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorBall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Column.ColumnMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev

/-!
# Solving out the constraints (Rh3)

Proof of `SolveAPI`.

* Solve against an unknown RHS `b`, modulo columns, by the
  macroscopic right inverse (`Column`).
* Make up the columns by modulating colors; the linear residual
  is small at negative order.
* Contract in this low norm to solve the nonlinear problem, preserving
  active estimates (`Rh.Fix`).

All these steps are deterministic; the necessary statistics already
enter as hypotheses of `SolveAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

/-!
# Low-norm contraction (Rh3, last Picard argument)

Here is an abstract version allowing estimates at arbitrarily high Sobolev
orders. The compactness for an iteration with a *fixed* number of derivatives
is used only after iterating among arbitrarily regular fields.

* The external domain `X` (fields controlled at every standard order) is
  cut out by countably many internal tests. The contraction preserves `X`.
  Thus there is a point in `X` where the residual in low norm is smaller
  than every power of the inverse frequency: this follows from saturation
  applied to the iterates (`Tests.solve`).
* The iteration is also stable for less regular inputs in a compact set `K`
  (an appropriate higher norm ball), near `X` (within all powers in low
  norm). A fixed point near `X` now follows from classical contraction in
  the compact set intersected with a sufficiently small low norm ball
  (`Fix.solve`). Higher regularity can be bootstrapped subsequently.
* In the Sobolev version (`Fix.Step.solve`) the unknown is a Sobolev
  field with support and size restrictions. We bootstrap regularity up
  from the compact set using one degree of smoothing in the step.
* Finally, some estimates to be used in implementing such a step:
  coarse composition, Lipschitz remainders, a weak product gain.
-/

section
open scoped Ultra.Grow

open Ultra Stat

section Abstract

variable {E : Type*}

/-- Cut out by countably many internal tests. -/
def Tests (X : Hy E → Prop) : Prop :=
  ∃ p : Hy (ℕ → E → Prop), ∀ x : Hy E, X x ↔ ∀ n : ℕ, Ev (p n x)

namespace Tests

variable {X Y : Hy E → Prop}

theorem congr (h : Tests X) (e : ∀ x : Hy E, X x ↔ Y x) : Tests Y :=
  h.imp fun _ h1 x => (e x).symm.trans (h1 x)

theorem ev (p : Hy (E → Prop)) : Tests (fun x => Ev (p x)) :=
  ⟨fun _ => p, fun _ => ⟨fun h _ => h, fun h => h 0⟩⟩

theorem and (h : Tests X) (g : Tests Y) : Tests (fun x => X x ∧ Y x) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := g
  exact ⟨fun n x => p n x ∧ q n x, fun x => by simp only [hp, hq, ev_and, forall_and]⟩

theorem all {Z : ℕ → Hy E → Prop} (h : ∀ n, Tests (Z n)) :
    Tests (fun x => ∀ n, Z n x) := by
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice h
  refine ⟨fun k => p k.unpair.1 k.unpair.2, fun x =>
    ⟨fun g _ => (hp _ _).mp (g _) _, fun g n => (hp _ _).mpr fun m => ?_⟩⟩
  simpa only [Nat.unpair_pair] using g (Nat.pair n m)

theorem up_to {n : ℕ} {p : Hy (ℕ → Prop)}
    (h : ∀ k ≤ n, Ev (p k)) : Ev (∀ k ≤ n, p k) :=
  (Filter.eventually_all_finite (p := fun k i => @p i k) (Set.finite_Iic n)).mpr h

/-- An internal score can be minimized against countably many candidates. -/
theorem best (h : Tests X) (r : Hy (E → ℝ)) (v : ℕ → Hy E) (hv : ∀ n, X (v n)) :
    ∃ x : Hy E, X x ∧ ∀ n, Ev (r x ≤ r (v n)) := by
  obtain ⟨p, hp⟩ := h
  let q : Hy (ℕ → E → Prop) := fun n x => p n x ∧ r x ≤ r (v n)
  have finite (n : ℕ) : Ev (∃ x, ∀ i ≤ n, q i x) := by
    have e : Ev (∀ k ≤ n, ∀ i ≤ n, p i (v k)) :=
      up_to fun k _ => up_to fun i _ => (hp (v k)).mp (hv k) i
    filter_upwards [e] with _ e
    obtain ⟨k, hk, g⟩ := (Finset.Iic n).exists_min_image
      (fun i => r (v i)) ⟨n, Finset.mem_Iic.mpr le_rfl⟩
    exact ⟨v k, fun i hi => ⟨e k (Finset.mem_Iic.mp hk) i hi, g i (Finset.mem_Iic.mpr hi)⟩⟩
  obtain ⟨x, hx⟩ := sat q finite
  exact ⟨x, (hp x).mpr fun i => (ev_and.mp (hx i)).1, fun i => (ev_and.mp (hx i)).2⟩

variable [Freq]

/-- Iterate with a strictly decreasing (in powers) residual. -/
theorem solve (h : Tests X) (T : Hy (E → E)) (r : Hy (E → ℝ))
    (init : ∃ x : Hy E, X x ∧ r x ≲[poly] 1)
    (maps : ∀ x : Hy E, X x → X (T x))
    (decr : ∀ x : Hy E, X x → r (T x) ≺₀[subpow] r x) :
    ∃ x : Hy E, X x ∧ Tiny (r x) := by
  obtain ⟨x₀, hx₀, hr₀⟩ := init
  let v : ℕ → Hy E := Nat.rec x₀ (motive := fun _ => Hy E) (fun _ x => T x)
  have hv (n : ℕ) : X (v n) := Nat.rec hx₀ (fun _ hx => maps _ hx) n
  -- One admissible point dominates all standard contraction ratios.
  let gain : Hy (E → ℝ) := fun x => r (T x) / r x
  obtain ⟨y, hy, hgain⟩ := h.best (fun x => -|gain x|) v hv
  have gy : gain y ≺ₛ 1 := by
    unfold gain
    fgrow [decr y hy]
  have geometric (n : ℕ) : r (v n) ≲ₛ gain y ^ n * r x₀ := by
    induction n with
    | zero => simp only [pow_zero, one_mul]; exact .refl _
    | succ n ih =>
      have one : r (T (v n)) ≲ₛ gain (v n) * r (v n) := by
        unfold gain
        fgrow [decr (v n) (hv n)]
      simp only [pow_succ', mul_assoc]
      fgrow [one, ih, hgain n]
  -- One admissible point is at least as good as all standard iterates.
  obtain ⟨x, hx, hr⟩ := h.best (fun x => |r x|) v hv
  exact ⟨x, hx, tiny_of_decay gy hr₀ fun n => by fgrow [geometric n, hr n]⟩

theorem bound (f g : Hy (E → ℝ)) :
    Tests (fun x => f x ≲ₛ g x) :=
  ⟨fun n x => |f x| ≤ Freq.N ^ ((n : ℝ)+1)⁻¹ * |g x|, fun _ => bound_subpow_iff⟩

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {p : Hy (Gauge F)}

theorem gbound (hp : EvValid p) (f : Hy (E → F)) (g : Hy (E → ℝ)) :
    Tests (fun x => f x ≲g[subpow, p] g x) :=
  ((ev (fun x => p.mem (f x))).and (bound (fun x => p.norm (f x)) g)).congr fun _ =>
    hp.iff.symm

end Tests

variable [AddCommGroup E] [Module ℝ E]

namespace Fix

open Gauge Set

section Classical

variable {p : Gauge E} {K : Set E}

/-- A strict contraction on a nonempty compact set fixes some point. -/
theorem exact_of_compact (hp : p.Valid) (sep : p.Separated)
    (hk : p.Compact K) (ne : K.Nonempty) (T : E → E)
    (maps : MapsTo T K K)
    (lip : ∀ x ∈ K, ∀ y ∈ K, p.norm (T x - T y) ≤ p.norm (x - y) / 2) :
    ∃ x ∈ K, T x = x := by
  let C := {x : hp.Space | x.val ∈ K}
  have hc : IsCompact C := (hp.compact_iff.mp hk).2
  have : Nonempty C := by
    obtain ⟨x, hx⟩ := ne
    exact ⟨⟨⟨x, hk.mem hx⟩, hx⟩⟩
  let S (x : C) : C := ⟨⟨T x.val.val, hk.mem (maps x.property)⟩, maps x.property⟩
  have dist_le (x y : C) : dist (S x) (S y) ≤ dist x y / 2 := by
    simp only [Subtype.dist_eq, dist_eq_norm]
    exact lip _ x.property _ y.property
  have lS : LipschitzWith 1 S :=
    LipschitzWith.of_dist_le_mul fun x y => (dist_le x y).trans
      (by simp)
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc
  obtain ⟨x, _, h⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (lS.continuous.dist continuous_id).continuousOn
  refine ⟨_, x.property, sub_eq_zero.mp (sep (hp.ball_iff.mpr
    ⟨hp.sub_mem (S x).val.mem x.val.mem, ?_⟩))⟩
  have hle : dist (S x) x ≤ dist (S x) x / 2 :=
    (h (mem_univ (S x))).trans (dist_le _ _)
  have hz : dist (S x) x ≤ 0 := le_of_not_gt fun he => (half_lt_self he).not_ge hle
  rw [Subtype.dist_eq, dist_eq_norm] at hz
  exact hz

/-- Local contraction, starting with a sufficiently accurate approximate solution. -/
theorem local_fix (hp : p.Valid) (sep : p.Separated)
    (hk : p.Compact K) {x : E} (hx : x ∈ K)
    {T : E → E} {r : ℝ} (hr : p.norm (T x - x) ≤ r / 2)
    (maps : ∀ y ∈ K, p.norm (y - x) ≤ r → T y ∈ K)
    (lip : ∀ y ∈ K, p.norm (y - x) ≤ r → ∀ z ∈ K, p.norm (z - x) ≤ r →
      p.norm (T y - T z) ≤ p.norm (y - z) / 2) :
    ∃ y ∈ K, p.norm (y - x) ≤ r ∧ T y = y := by
  let L := K ∩ {y | p.norm (y - x) ≤ r}
  have cl : p.Compact L := by
    let a : hp.Space := ⟨x, hk.mem hx⟩
    have c : IsClosed {y | ‖y - a‖ ≤ r} :=
      isClosed_le (continuous_id.sub continuous_const).norm continuous_const
    exact hp.compact_iff.mpr
      ⟨fun _ hy => hk.mem hy.1, (hp.compact_iff.mp hk).2.inter_right c⟩
  have hr0 : 0 ≤ r := by linarith only [hr, hp.norm_nonneg (T x - x)]
  have hr' : p.norm (x - x) ≤ r := by rwa [sub_self, hp.norm_zero]
  have hTx := hk.mem (maps x hx hr')
  have mapsL : MapsTo T L L := by
    rintro y ⟨hy, hy'⟩
    have hTy := maps y hy hy'
    refine ⟨hTy, ?_⟩
    calc
      p.norm (T y - x) ≤ p.norm (T y - T x) + p.norm (T x - x) := by
        rw [← sub_add_sub_cancel (T y) (T x) x]
        exact hp.norm_add_le (hp.sub_mem (hk.mem hTy) hTx) (hp.sub_mem hTx (hk.mem hx))
      _ ≤ r / 2 + r / 2 := add_le_add ((lip y hy hy' x hx hr').trans
        (div_le_div_of_nonneg_right hy' zero_le_two)) hr
      _ = r := add_halves _
  obtain ⟨y, hy, e⟩ := exact_of_compact hp sep cl ⟨x, hx, hr'⟩ T mapsL
    (fun y hy z hz => lip y hy.1 hy.2 z hz.1 hz.2)
  exact ⟨y, hy.1, hy.2, e⟩

end Classical

variable [Freq]

/-- Slight thickening of the external iteration domain. -/
def Thick (p : Gauge E) (K : Hy (Set E)) (X : Hy E → Prop) (y : Hy E) : Prop :=
  Ev (y ∈ K) ∧ ∃ x : Hy E, X x ∧ (y - x) ≺₀g[poly, p] 1

/-- Low-norm contraction lemma. -/
theorem solve {p : Gauge E} {K : Hy (Set E)} {X : Hy E → Prop}
    (hp : p.Valid) (sep : p.Separated)
    (compact : Ev (p.Compact K)) (tests : Tests X)
    (sub : ∀ x : Hy E, X x → Ev (x ∈ K))
    (T : Hy (E → E))
    (init : ∃ x : Hy E, X x ∧ (T x - x) ≲g[poly, p] 1)
    (maps : ∀ x : Hy E, X x → X (T x))
    (stable : ∀ x : Hy E, Thick p K X x → Ev (T x ∈ K))
    (contract : ∀ y z : Hy E, Thick p K X y → Thick p K X z →
      T y - T z ≺₀g[subpow, p] p.norm (y - z)) :
    ∃ y : Hy E, Thick p K X y ∧ Ev (T y = y) := by
  have le (y : Hy E) (hy : X y) : Thick p K X y := by
    refine ⟨sub _ hy, y, hy, ?_⟩
    simp only [sub_self]
    exact hp.evValid.zero
  obtain ⟨x₀, hx₀, hinit⟩ := init
  obtain ⟨x, hx, hr⟩ := tests.solve T (fun x => p.norm (T x - x))
    ⟨x₀, hx₀, hp.evValid.norm hinit⟩ maps
    (fun y hy => hp.evValid.norm (contract (T y) y (le _ (maps y hy)) (le _ hy)))
  let r : Hy ℝ := 2 * p.norm (T x - x)
  have kx := sub x hx
  have thick (y : Hy E) (ky : Ev (y ∈ K)) (hy : Ev (p.norm (y - x) ≤ r)) : Thick p K X y := by
    refine ⟨ky, x, hx, hp.evValid.iff.mpr ⟨?_, ?_⟩⟩
    · filter_upwards [compact, ky, kx] with _ hk h1 h2 using hp.sub_mem (hk.mem h1) (hk.mem h2)
    · have : Ev (0 ≤ p.norm (y - x)) := Ev.of_forall (hp.norm_nonneg _)
      unfold r at hy
      fgrow [this, hy, hr]
  have km : Ev (∀ y ∈ K, p.norm (y - x) ≤ r → T y ∈ K) := by
    simp only [ev_forall, ev_imp]
    exact fun y ky hy => stable y (thick y ky hy)
  have kl : Ev (∀ y ∈ K, p.norm (y - x) ≤ r → ∀ z ∈ K, p.norm (z - x) ≤ r →
      p.norm (T y - T z) ≤ p.norm (y - z) / 2) := by
    simp only [ev_forall, ev_imp]
    intro y ky hy z kz hz
    have : Ev (0 ≤ p.norm (y - z)) := Ev.of_forall (hp.norm_nonneg _)
    fgrow [this, hp.evValid.norm (contract y z (thick y ky hy) (thick z kz hz))]
  have : Ev (∃ y ∈ K, p.norm (y - x) ≤ r ∧ T y = y) := by
    filter_upwards [compact, kx, km, kl] with _ hk h1 hm hl
    exact local_fix hp sep hk h1 (by simp [r]) hm hl
  simp only [ev_exists, ev_and] at this
  obtain ⟨y, ky, hy, e⟩ := this
  exact ⟨y, thick y ky hy, e⟩

end Fix

end Abstract

/-! ## Sobolev version -/

open Micro Function
open scoped FastInstances FastInstances.Normed

attribute [local irreducible] GBound
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

local notation "N" => Freq.N

section Picard

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Classical norm of a periodic Sobolev field. -/
abbrev size (s : ℝ) : (V 3 → E) → ℝ := (torGauge (sob s)).norm

variable [Freq]

/-- Coarse: bounded by some power of the frequency. -/
abbrev Coarse (s : ℝ) (b : Stage E) := Sob poly.Bound s b 1
/-- Smaller than every power of the frequency. -/
abbrev Faint (s : ℝ) (b : Stage E) := Sob poly.Little s b 1

namespace Fix

abbrev Supp (D : Hy (Set (V 3))) (b : Stage E) := Ev (support b ⊆ D)

/-- Also allow finite-regularity inputs near a paid field. -/
structure Near (s : ℝ) (D : Hy (Set (V 3))) (b : Stage E) : Prop where
  coarse : Coarse 6 b
  supp : Supp D b
  approx : ∃ b₀ : Stage E, Paid s b₀ ∧ Supp D b₀ ∧ Faint s (b - b₀)

/-- Estimates on the Picard step. -/
structure Step (s : ℝ) (D : Hy (Set (V 3))) (T : Hy ((V 3 → E) → V 3 → E)) : Prop where
  lo : s ≤ 0
  start : Paid s (T 0)
  active (b : Stage E) : Paid s b → Supp D b → Active (T b) 1
  supp (b : Stage E) : Near s D b → Supp D (T b)
  lip (b c : Stage E) : Near s D b → Near s D c →
    Sob subpow.Little s (T b - T c) (size s (b - c))
  smooth (k : ℕ) (b : Stage E) : 6 ≤ k → Near s D b → Coarse k b → Coarse (k + 1) (T b)

end Fix

variable {b : Stage E} {s : ℝ}

omit [Freq] in
theorem Sob.size {c : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [g : GRel R B]
    (h : Sob R s b c) : R (Rh.size s b) c :=
  (torGauge_evValid _).norm h

omit [Freq] in
theorem Sob.of_size {c : Hy ℝ} {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} [g : GRel R B]
    (hm : Ev ((torGauge (sob s)).mem b)) (h : R (Rh.size s b) c) :
    Sob R s b c :=
  (torGauge_evValid _).iff.mpr ⟨hm, h⟩

theorem coarse_of {c : Hy ℝ} (h : Active b c) (hc : c ≲[poly] 1) (s : ℝ) : Coarse s b :=
  (((h ⌈s⌉₊).mono subpow_le_poly).lower (Nat.le_ceil s)).trans
    (by simpa only [one_mul] using (Freq.tame.pow ⌈s⌉₊).1.mul hc)

theorem Active.coarse (h : Active b 1) (s : ℝ) : Coarse s b :=
  coarse_of h (.refl _) s

theorem Faint.fine (h : Faint s b) {c : Hy ℝ} (hc : 1 ≲[poly] c)
    {B : Budget} (hb : B ≤ poly) :
    Sob B.Bound s b c :=
  ((h.trans hc).little_mono hb).bound

namespace Fix

variable {D : Hy (Set (V 3))} {T : Hy ((V 3 → E) → V 3 → E)}

omit [Freq] [NormedSpace ℝ E] in
theorem Supp.zero : Supp D (0 : Stage E) :=
  .of_forall fun h => (h rfl).elim

omit [Freq] [NormedSpace ℝ E] in
theorem Supp.sub {c : Stage E} (h : Supp D b) (g : Supp D c) : Supp D (b - c) := by
  filter_upwards [h, g] with _ hb hc
  exact (support_sub _ _).trans (Set.union_subset hb hc)

theorem Near.of_paid (h : Paid s b) (g : Supp D b) : Near s D b :=
  ⟨h.active.coarse _, g, b, h, g, by simp only [sub_self]; exact Sob.zero⟩

theorem Near.zero : Near s D (0 : Stage E) :=
  of_paid .zero Supp.zero

/-- If all orders are coarse, we're back in the paid space. -/
theorem Near.paid [Later] (h : Near s D b) (hc : ∀ k : ℕ, 6 ≤ k → Coarse k b) :
    Paid s b := by
  obtain ⟨b₀, h₀, -, hd⟩ := h.approx
  suffices Paid s (b - b₀) from (this.add h₀).congr (.of_forall (sub_add_cancel _ _))
  refine ⟨fun k => ?_, hd.fine Freq.tame.inv.2 (sharp_le.trans subpow_le_poly)⟩
  have hm := (hc (k + 6) (by omega)).sub (h₀.active.coarse _)
  have dust : Faint k (b - b₀) :=
    hd.raise hm (by exact_mod_cast Nat.lt_add_of_pos_right (by decide))
  simpa only [mul_one] using dust.fine (Freq.tame.pow k).2 subpow_le_poly

/-- The step stays well inside the high-norm ball (order 6), by
interpolating a tiny difference and one extra derivative. -/
theorem Near.map (hT : Step s D T) (h : Near s D b) :
    Sob subpow.Bound 6 (T b) (N ^ 6) := by
  have h7 := hT.smooth 6 b le_rfl h (by norm_num; exact h.coarse)
  obtain ⟨b₀, h₀, g₀, hd⟩ := h.approx
  have ha := hT.active b₀ h₀ g₀
  have low : Faint s (T b - T b₀) := by
    exact ((hT.lip b b₀ h (.of_paid h₀ g₀)).bound.mono subpow_le_poly).trans_rel hd.size
  have high : Faint 6 (T b - T b₀) := low.raise (h7.sub (ha.coarse _)) (by norm_num)
  exact ((high.fine (Freq.tame.pow 6).2 subpow_le_poly).add
    (by simpa using ha 6)).congr (.of_forall (sub_add_cancel _ _))

/-- Use an internal low-norm bound (twice the starting residual),
instead of just sharp control, to have a countably tested domain. -/
def cone (s : ℝ) (D : Hy (Set (V 3))) (T : Hy ((V 3 → E) → V 3 → E)) (b : Stage E) :=
  Active b 1 ∧ Supp D b ∧ Ev (size s b ≤ size s (T 0) + size s (T 0))

omit [Freq] in
theorem size_nonneg : Ev (0 ≤ size s b) :=
  Ev.of_forall ((torGauge_valid _).norm_nonneg _)

theorem cone_paid (hT : Step s D T) (h : cone s D T b) : Paid s b :=
  ⟨h.1, .of_size (h.1.coarse s).mem
    ((Budget.Bound.of_le size_nonneg h.2.2).trans (hT.start.bill.size.add hT.start.bill.size))⟩

theorem cone_tests : Tests (cone s D T) :=
  (Tests.all fun k => Tests.gbound (torGauge_evValid (sob k))
    (fun b : V 3 → E => b) (fun _ => N ^ k * 1)).and
    ((Tests.ev (fun b : V 3 → E => support b ⊆ D)).and
      (Tests.ev (fun b : V 3 → E => size s b ≤ size s (T 0) + size s (T 0))))

theorem cone_maps (hT : Step s D T) (h : cone s D T b) : cone s D T (T b) := by
  have hp := cone_paid hT h
  have hn := Near.of_paid hp h.2.1
  have l := hT.lip b 0 hn .zero
  have e : Ev (size s (T b - T 0) ≤ size s (T 0)) := by
    have lt := l.size
    simp only [sub_zero] at lt
    fgrow [lt, h.2.2, size_nonneg (s := s) (b := b)]
  refine ⟨hT.active _ hp h.2.1, hT.supp _ hn, ?_⟩
  filter_upwards [e, hT.start.bill.mem, l.mem] with _ he ht hd
  rw [← sub_add_cancel (T b) (T 0)]
  exact ((torGauge_valid _).norm_add_le hd ht).trans (add_le_add_left he _)

open Filter

omit [Freq] in
theorem compact [FiniteDimensional ℝ E] (hs : s < 6) (D : Set (V 3)) (r : ℝ) :
    (torGauge (sob s)).Compact
      ({b : V 3 → E | TorBall (sob 6) b r} ∩ {b | support b ⊆ D}) := by
  have gap : ((3 : ℕ) : ℝ) / 2 < 6 := by norm_num
  have cl : IsClosed {b : V 3 → E | support b ⊆ D} := by
    have eq : {b : V 3 → E | support b ⊆ D} = ⋂ x, ⋂ (_ : x ∉ D), {b | b x = 0} := by
      ext b
      simp only [Set.mem_ofPred, Set.mem_iInter]
      exact ⟨fun h x => not_imp_comm.mp (@h x), fun h x => not_imp_comm.mp (h x)⟩
    rw [eq]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const
  have c := (isCompact_torBall_sob gap r).inter_right cl
  refine ⟨fun b h => ⟨r, TorBall.wmono h.1 (sob_mono hs.le)⟩, fun l hl => ?_⟩
  obtain ⟨b, hb, ht⟩ := isCompact_iff_ultrafilter_le_nhds'.mp c l hl
  exact ⟨b, hb, tor_tendsto_sob gap hs (tendsto_id'.mpr ht)
    (Filter.mem_of_superset hl Set.inter_subset_left)⟩

theorem high_ball (h : Sob subpow.Bound 6 b (N ^ 6)) :
    Ev (TorBall (sob 6) b (N ^ 7)) := by
  have hp : Ev (0 < N ^ 7) := Freq.huge.pos.mono fun hn => pow_pos hn 7
  have g : N ^ 6 ≺ₛ N ^ 7 := by simpa using soft_pow_lt (show (6 : ℝ) < 7 by norm_num)
  have hle : Ev (size 6 b ≤ N ^ 7) := by fgrow [h.size, hp, g]
  filter_upwards [h.mem, hle] with _ hm hl
  exact (torGauge_valid _).ball_iff.mpr ⟨hm, hl⟩

/-- Picard argument, giving both exact equality and all standard orders. -/
theorem Step.solve [FiniteDimensional ℝ E] [Later] (h : Step s D T) :
    ∃ b : Stage E, Paid s b ∧ Supp D b ∧ Ev (T b = b) := by
  let K : Hy (Set (V 3 → E)) :=
    {b | TorBall (sob 6) b (N ^ 7)} ∩ {b | support b ⊆ D}
  have le (b : Stage E) (ht : Thick (torGauge (sob s)) K (cone s D T) b) :
      Near s D b := by
    obtain ⟨hk, a, ha, hd⟩ := ht
    obtain ⟨hb, hs⟩ := ev_and.mp hk
    exact ⟨Sob.trans (GBound.of_ball hb) (Freq.tame.pow 7).1, hs,
      a, cone_paid h ha, ha.2.1, hd⟩
  have hz : cone s D T 0 :=
    ⟨.zero, Supp.zero, size_nonneg.mono fun ht =>
      le_trans (torGauge_valid _).norm_zero.le (add_nonneg ht ht)⟩
  obtain ⟨b, ht, e⟩ := Fix.solve (torGauge_valid (sob s)) (torGauge_separated _)
    (K := K) (.of_forall (compact (h.lo.trans_lt (by norm_num)) D _)) cone_tests
    (fun b hb => ev_and.mpr ⟨high_ball (by simpa using hb.1 6), hb.2.1⟩)
    T ⟨0, hz, by simpa only [sub_zero] using h.start.active.coarse s⟩
    (fun _ => cone_maps h)
    (fun b ht => ev_and.mpr ⟨high_ball ((le b ht).map h), h.supp b (le b ht)⟩)
    (fun b a hb ha => h.lip b a (le b hb) (le a ha))
  have hn := le b ht
  refine ⟨b, hn.paid ?_, hn.supp, e⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa using hn.coarse
  | succ k hk ih => simpa using (h.smooth k b hk hn ih).congr e

end Fix

end Picard

/-! ## Estimates for nonlinear terms in the iteration -/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {s : ℝ} {u : Stage E} {v : Stage F} {c : Hy ℝ}

section
variable {R : Hy ℝ → Hy ℝ → Prop} {B : Budget}

theorem sob_iff_ball : Sob R s u c ↔ ∃ r : Hy ℝ, Ev (TorBall (sob s) u r) ∧ R r c := by
  unfold Sob GBound
  rfl

theorem Sob.dom [g : GRel R B] [FiniteDimensional ℝ E]
    (hu : Sob B.Bound 0 u c)
    (hp : Ev (TPer v)) (hc : Ev (Continuous v))
    (h : ∀ x : Hy (V 3), R ‖v x‖ ‖u x‖) :
    Sob R 0 v c := by
  obtain ⟨r, hr, hu⟩ := sob_iff_ball.mp hu
  obtain ⟨a, ha, ha0, h⟩ := GRel.uniform (R := R) (fun _ => True)
    (fun x => ‖v x‖) (fun x => ‖u x‖) (fun x _ => h x)
  refine sob_iff_ball.mpr ⟨frameCost E * (|a| * r), ?_, ?_⟩
  · filter_upwards [hr, hp, hc, ha0, h] with _ hr p k pa l
    rw [sob_zero] at hr ⊢
    exact (hr.smul a).one_dom p k fun x => by
      simpa [norm_smul, abs_of_pos pa] using l x trivial
  · have ht : frameCost E ≲[B] 1 := by ugrow []
    simpa only [one_mul] using GRel.mul_right ht (GRel.mul_left (GRel.abs ha) hu)

end

variable [Freq] [TorBoxAPI]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

namespace Coarse

theorem bilin (hu : Coarse s u) (hv : Coarse s v) (L : E →L[ℝ] F →L[ℝ] G) (hs : 2 ≤ s) :
    Coarse s (fun x => L (u x) (v x)) := by
  simpa only [mul_one] using hu.tor_bilin hv L
    (.self (by push_cast; linarith only [hs]))

theorem cd_one (hu : Coarse s u) (hs : 3 ≤ s) : Ev (ContDiff ℝ 1 u) := by
  simpa using hu.tor_cd (k := 1) (by push_cast; linarith only [hs])

/-- Coarse composition at integer orders. Just chain rule and the
algebra property; not an estimate in an iteration-invariant ball. -/
theorem comp {k : ℕ} (hu : Coarse k u) (hk : 4 ≤ k) {φ : Hy (E → F)}
    (hφ : ∀ x : Hy (V 3), AllJetAt poly 1 φ (u x)) :
    Coarse k (fun x => φ (u x)) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := hu.cd_one (by linarith only [hk'])
  suffices ∀ j : ℕ, 2 ≤ j → j ≤ k → Coarse j (fun x => φ (u x)) from
    this k (le_trans (by decide) hk) le_rfl
  intro j hj hjk
  induction j, hj using Nat.le_induction generalizing F with
  | base =>
    refine GBound.tor_of_jetAt (hu.tor_per.mono ?_) fun x =>
      (hu.tor_jetAt (by push_cast; linarith only [hk']) x).comp_left (hφ x 2) (.const _)
    intro _ hp x a
    exact congrArg φ (hp x a)
  | succ j hj ih =>
    have jk : j ≤ k := Nat.le_of_succ_le hjk
    have h1 := ih hφ jk
    have h2 := ih (φ := fderiv ℝ φ) (fun x => (hφ x).fderiv) jk
    have d : Ev (∀ x, ContDiffAt ℝ 1 φ (u x)) := by
      exact ev_forall.mpr fun x => by simpa using (hφ x 1).cd
    refine GBound.tor_of_pd (by simpa using h1) ?_ ?_
    · filter_upwards [hc, d] with _ cu g
      exact contDiff_iff_contDiffAt.mpr fun x => (g x).comp x cu.contDiffAt
    · intro i
      have hdu : Coarse j (pd i u) :=
        (hu.pd hc i).lower (le_sub_iff_add_le.mpr (by exact_mod_cast hjk))
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      refine (hdu.bilin h2 (ContinuousLinearMap.apply ℝ F) (by exact_mod_cast hj)).congr ?_
      filter_upwards [hc, d] with _ cu g
      exact funext fun x => (pd_comp ((g x).differentiableAt (by decide))
        (cu.differentiable (by decide) x)).symm

end Coarse

open Metric

omit [Freq] [TorBoxAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Two-point variant of `Ultra.taylor_of_halo` (Stat.CNice). -/
theorem taylor_diff {x d e : Hy E} {φ : Hy (E → F)} {B : Budget}
    (h : ∀ z : Hy E, ‖z‖ ≺[B] 1 → JetAt B 2 1 φ (x + z))
    (hd : ‖d‖ ≺[B] 1) (he : ‖e‖ ≺[B] 1) :
    ‖φ (x + d) - φ (x + e) - fderiv ℝ φ x (d - e)‖ ≺₀[B] ‖d - e‖ := by
  let r : Hy ℝ := ‖d‖ + ‖e‖
  have hr : r ≺[B] 1 := by unfold r; ugrow [hd, he]
  obtain ⟨C, hC, hp, g⟩ := jetAt_uniform B (· ∈ closedBall x r)
    (fun _ => 2) (fun _ => 1) (fun _ => φ) (fun y => y) fun y hy => by
      simp only [mem_closedBall, dist_eq_norm] at hy
      simpa only [add_sub_cancel] using h (y - x) (by ugrow [hy, hr])
  simp only [abs_one, mul_one] at g
  have hle : Ev (‖φ (x + d) - φ (x + e) - fderiv ℝ φ x (d - e)‖ ≤ C * r * ‖d - e‖) := by
    filter_upwards [g, hp] with _ hi hc
    have hx : x ∈ closedBall x r := mem_closedBall_self (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [← add_sub_add_left_eq_sub d e x]
    refine (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (hi z hz).1.differentiableAt (by simp)) ?_
      (by simp [r]) (by simp [r])
    intro z hz
    refine ((convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le (C := C) (𝕜 := ℝ)
      ?_ ?_ hx hz).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    · exact fun w hw => ((hi w hw).1.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    · exact fun w hw => (fderiv_le_jnorm le_rfl).trans (jnorm_fderiv_le.trans (hi w hw).2)
    · simpa only [mem_closedBall, dist_eq_norm] using hz
  ugrow [hle, hC, hr]

/-- Gain on multiplying a weak error (negative order) by a field one
order higher. For `s > 1/2`, product estimates keep the gain, but deep in
negative regularity. Interpolate with a plain `L²` estimate. -/
theorem Sob.weak_bilin (lo : 1 / 2 < s) (hi : s < 1)
    (h : Sob subpow.Little (s - 1) u 1)
    (hb : ∀ x : Hy (V 3), ‖u x‖ ≲ₛ 1)
    (g : Sob subpow.Bound s v c)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Sob subpow.Little (s - 1) (fun x => L (u x) (v x)) c := by
  have low : Sob subpow.Little (-2) (fun x => L (u x) (v x)) c := by
    simpa only [one_mul] using h.tor_bilin g L (u := -2) (by
      left
      push_cast
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [lo])
  refine low.raise (t := 0) ((g.lower (by linarith only [lo])).dom low.tor_per
    low.tor_continuous ?_) (sub_neg.mpr hi)
  intro x
  have hle : Ev (‖L (u x) (v x)‖ ≤ ‖L‖ * ‖u x‖ * ‖v x‖) := .of_forall (L.le_opNorm₂ ..)
  fgrow [hb x, hle]

omit [FiniteDimensional ℝ E] in
theorem Active.little_of_eval {d : Hy ℝ} (h : Active u d)
    (hb : ∀ x : Hy (V 3), ‖u x‖ ≺₀[subpow] c) :
    Sob subpow.Little 0 u c := by
  have g : Sob subpow.Bound 0 (fun _ => (c : ℝ)) c := GBound.tor_const 3 0 (by fgrow [])
  exact g.dom h.sob_zero.tor_per h.sob_zero.tor_continuous fun x => by fgrow [hb x]

theorem Faint.small (h : Faint 2 u) (x : Hy (V 3)) : ‖u x‖ ≺ₛ 1 := by
  have hl : size 2 u ≺₀[subpow] 1 :=
    (torGauge_evValid _).norm (h.little_mono subpow_le_poly)
  have hb : Sob subpow.Bound 2 u (size 2 u) := .of_size h.mem (.refl _)
  have := hb.tor_eval (by norm_num) x
  fgrow [this, hl]

end

/-! # Implementing the step -/

section
namespace Repair
open scoped Extensions.Matrix

open Ultra Stat Micro Fix Constraint Constraint.Change Function
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local irreducible] GBound
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

local notation "N" => Freq.N

-- Cache some finite-dimensionality instances.

local instance : FiniteDimensional ℝ (Mat 3 3) := by infer_instance
local instance : FiniteDimensional ℝ Jet := by infer_instance
local instance : FiniteDimensional ℝ S := by infer_instance
local instance : FiniteDimensional ℝ (Jet →L[ℝ] S) := by infer_instance

section

variable {ι : Type} [Fintype ι]

/-! ## Ansatz and iteration -/

/-- Equip the problem with the linear solver from `Column`. -/
structure System (ι : Type) extends Problem ι where
  P : Source →ₗ[ℝ] Pair
  col : Source →ₗ[ℝ] Source
  C : ℝ

namespace System

variable (p : System ι)

/-- Amplitude to generate the column. -/
def amp (b : Source) (i : ι) : V 3 → ℝ :=
  fun x => p.R i x (p.col b x)

def dye (b : Source) : Pair :=
  ∑ i, p.amp b i • p.G i

/-- Correction ansatz. -/
def z (b : Source) : Pair :=
  p.P b + p.dye b

/-- Jet increment. -/
def d (b : Source) := jet (p.z b)

/-- Principal-part error. -/
def w (b : Source) := L (p.z b) - b

/-- Linear residual. -/
def residual (b : Source) := p.w b + (fun x => p.A x (p.d b x))

/-- Nonlinear increment. -/
def diff (b : Source) : Source :=
  (fun x => p.F ((p.u + p.d b) x)) - (fun x => p.F (p.u x))

def step (b : Source) : Source :=
  -p.f - (p.w b + p.diff b)

theorem solves {b : Source} (h : p.step b = b) : p.Target (p.z b) := by
  suffices p.f + L (p.z b) + p.diff b = 0 from fun x => congrFun this x
  have : p.f + L (p.z b) + p.diff b = b - p.step b := by unfold step w; abel
  rw [this, h, sub_self]

theorem z_sub (b b' : Source) : p.z (b - b') = p.z b - p.z b' := by
  have he (i : ι) : p.amp (b - b') i = p.amp b i - p.amp b' i :=
    funext fun x => by simp only [amp, map_sub, Pi.sub_apply]
  simp only [z, dye, map_sub, he, sub_smul, Finset.sum_sub_distrib]
  exact sub_add_sub_comm ..

theorem step_zero : p.step 0 = -p.f := by
  have e : p.z 0 = 0 := by simpa using p.z_sub 0 0
  simp only [step, w, diff, d, e, L_zero, jet_zero, sub_zero, add_zero, sub_self]

theorem d_sub {a b : Source} (ha : Reg (p.z a)) (hb : Reg (p.z b)) :
    p.d (a - b) = p.d a - p.d b := by
  unfold d
  rw [z_sub, ha.jet_sub hb]

theorem step_sub {a b : Source} (ha : Reg (p.z a)) (hb : Reg (p.z b)) (x : V 3) :
    (-(p.step a - p.step b) - p.residual (a - b)) x =
      p.F (p.u x + p.d a x) - p.F (p.u x + p.d b x)
        - p.A x (p.d a x - p.d b x) := by
  rw [step, step, neg_sub, sub_sub_sub_cancel_left, add_sub_add_comm, residual]
  have e : p.w (a - b) = p.w a - p.w b := by
    unfold w
    rw [z_sub, ha.L_sub hb, sub_sub_sub_comm]
  rw [e, p.d_sub ha hb, add_sub_add_left_eq_sub, diff, diff, sub_sub_sub_cancel_right]
  rfl

end System

variable {s : ℝ} {p : Hy (System ι)} {b : Hy Source} {c : Hy ℝ}
variable [Freq]

structure Setup (s : ℝ) (p : Hy (System ι)) : Prop extends Good s p.toProblem where
  closed : Ev (IsClosed p.D)
  solve : Ev (Column.Solves p.T p.D p.U p.P p.col)
  cost : p.C ≲[sharp] 1
  low (m : ℕ) : Ev (Column.Estimate (s - 1) m p.C p.P p.col)
  high (m : ℕ) : Ev (Column.Estimate m m p.C p.P p.col)

structure Dom (p : Hy (System ι)) (b : Hy Source) : Prop where
  high : Coarse 6 b
  supp : Supp p.D b

omit [Fintype ι] in
theorem Dom.sub {a : Hy Source} (ha : Dom p a) (hb : Dom p b) : Dom p (a - b) :=
  ⟨ha.high.sub hb.high, ha.supp.sub hb.supp⟩

omit [Fintype ι] in
theorem dom (h : Near s p.D b) : Dom p b :=
  ⟨h.coarse, h.supp⟩

namespace Setup

variable (h : Setup s p)
include h

/-! ## Column solver bounds -/

/-- Cost of the input, at which all estimates for low norms are made. -/
abbrev bill (s : ℝ) := size (E := S) (s - 1)

theorem coarse_bill (hb : Dom p b) : bill s b ≲[poly] 1 :=
  (hb.high.lower (show s - 1 ≤ 6 by linarith only [h.hi])).size

theorem sharp_bill (hb : Dom p b) : Sob sharp.Bound (s - 1) b (bill s b) :=
  .of_size (hb.high.lower (by linarith only [h.hi])).mem (.refl _)

theorem bounds {i j : ℝ} {B : Budget} (hb : Dom p b)
    (he : Ev (Column.Estimate i j p.C p.P p.col))
    (hB : sharp ≤ B) (g : Sob B.Bound i b c) :
    Sob B.Bound (i + 2) (fst (p.P b)) c ∧ Sob B.Bound (i + 1) (snd (p.P b)) c ∧
    Sob B.Bound j (p.col b) c := by
  obtain ⟨r, hr, hr'⟩ := sob_iff_ball.mp g
  have hC : p.C * r ≲[B] c := by simpa only [one_mul] using (h.cost.mono hB).mul hr'
  rw [sob_iff_ball, sob_iff_ball, sob_iff_ball]
  refine ⟨⟨_, ?_, hC⟩, ⟨_, ?_, hC⟩, ⟨_, ?_, hC⟩⟩ <;>
    filter_upwards [he, hb.high.mem, hr] with _ he hm hr
  · exact (he b r hm hr).1
  · exact (he b r hm hr).2.1
  · exact (he b r hm hr).2.2

theorem macro_col (hb : Dom p b) : Macro (p.col b) (bill s b) :=
  fun m => (h.bounds hb (h.low m) le_rfl (h.sharp_bill hb)).2.2

theorem solved (hb : Dom p b) :
    Ev (L (p.P b) + Column.lower p.T (p.P b) + p.col b = b ∧
      IsSymm (p.P b) ∧ support (p.P b) ⊆ p.D ∧ support (p.col b) ⊆ p.D ∩ p.U) := by
  filter_upwards [h.solve, hb.high.mem, hb.supp] with _ hs hm hd using hs b hm hd

variable [TorBoxAPI] [Later]

theorem jet_P {i j : ℝ} {B : Budget} (hb : Dom p b)
    (he : Ev (Column.Estimate i j p.C p.P p.col))
    (hB : sharp ≤ B) (g : Sob B.Bound i b c) :
    Sob B.Bound (i + 1) (jet (p.P b)) c := by
  have hc : Ev (ContDiff ℝ 1 (fst (p.P b))) := by
    apply Coarse.cd_one (h.bounds hb (h.high 6) (sharp_le.trans subpow_le_poly)
      (by simpa using hb.high)).1
    norm_num
  obtain ⟨hx, hy, -⟩ := h.bounds hb he hB g
  exact ((hx.lower (by linarith only)).prod hy).prod
    (Sob.pi fun k => (hx.pd hc k).lower (by linarith only))

theorem sharp_P (hb : Dom p b) :
    Sob sharp.Bound s (jet (p.P b)) (bill s b) := by
  simpa only [sub_add_cancel] using h.jet_P hb (h.low 0) le_rfl (h.sharp_bill hb)

theorem coarse_P (hb : Dom p b) (k : ℕ) (g : Coarse k b) :
    Coarse (k + 1) (jet (p.P b)) :=
  h.jet_P hb (h.high k) (sharp_le.trans subpow_le_poly) g

theorem reg_P (hb : Dom p b) : Ev (Reg (p.P b)) :=
  ((h.coarse_P hb 6 (by simpa using hb.high)).cd_one (by norm_num)).mono
    fun hc => hc.differentiable one_ne_zero

theorem paid_P (hb : Dom p b) (g : Paid (s - 1) b) : Paid s (jet (p.P b)) :=
  ⟨fun k => (h.jet_P hb (h.high k) sharp_le (g.active k)).lower (by linarith only),
   (h.sharp_P hb).trans g.bill.size⟩

/-! ## Colors

Each macroscopically modulated color gives a weak approximation to its
column. We also need active costs (so the iteration preserves high
bounds) and a pointwise jet estimate (because at nonlinear order we
will need smallness).
-/

section
omit [Later]

omit [TorBoxAPI] in
theorem regular0 (x : Hy (V 3)) : AllJetAt subpow 1 p.F (p.u x) := by
  simpa only [add_zero] using h.regular x 0 (by simp only [norm_zero]; fgrow [])

theorem wide_A : Wide p.A 1 :=
  h.wide.comp (fun x => (h.regular0 x).fderiv)

theorem reg_color (i : ι) : Ev (Reg (p.G i)) :=
  (h.color i).active.smooth.cd_one.mono fun hc => hc.differentiable one_ne_zero

theorem wide_fst (i : ι) : Wide (fst (p.G i)) 1 :=
  (h.color i).map ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

end

/-- Estimates for a correction approximating column `j`. -/
structure Color (s : ℝ) (p : Hy (System ι)) (z : Hy Pair) (j : Hy Source) (c : Hy ℝ) :
    Prop where
  reg : Ev (Reg z)
  wide : Wide (jet z) c
  active : Active (L z) c
  weak : Sob subpow.Little (s - 1) (L z + Column.lower p.A z - j) c

namespace Color

omit h [Fintype ι] [TorBoxAPI] [Later]

variable {y z : Hy Pair} {j k : Hy Source}

theorem congr (hz : Color s p z j c) (e : Ev (j = k)) : Color s p z k c :=
  { hz with weak := hz.weak.congr (e.mono (by intro _ he; rw [he])) }

theorem zero : Color s p 0 0 c := by
  have e : Ev (Column.lower p.A 0 = 0) :=
    .of_forall (by intro; funext; simp only [Column.lower, jet_zero, Pi.zero_apply, map_zero])
  constructor
  · exact .of_forall Reg.zero
  · simp only [jet_zero]; exact .zero
  · simp only [L_zero]; exact .zero
  · simp only [L_zero, zero_add, sub_zero]; exact Sob.zero.congr (e.mono Eq.symm)

theorem add (hy : Color s p y j c) (hz : Color s p z k c) : Color s p (y + z) (j + k) c := by
  have e := hy.reg.and hz.reg
  refine ⟨e.mono (fun g => g.1.add g.2),
    (hy.wide.add hz.wide).congr (e.mono fun g => (g.1.jet_add g.2).symm),
    (hy.active.add hz.active).congr (e.mono fun g => (g.1.L_add g.2).symm),
    (hy.weak.add hz.weak).congr ?_⟩
  filter_upwards [hy.reg, hz.reg] with _ ry rz
  have eq : Column.lower p.A (y + z) = Column.lower p.A y + Column.lower p.A z := by
    unfold Column.lower
    rw [ry.jet_add rz]
    exact funext fun x => map_add (p.A x) _ _
  rw [ry.L_add rz, eq, sub_add_sub_comm, add_add_add_comm]

theorem sum {t : Finset ι} {z : Hy (ι → Pair)} {j : Hy (ι → Source)}
    (g : ∀ i, Color s p (z i) (j i) c) :
    Color s p (∑ i ∈ t, z i) (∑ i ∈ t, j i) c := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (g i).add ih

end Color

open ContinuousLinearMap (lsmul apply)

omit [Later] in
/-- The differentiated-cutoff term from the jet. This error will be
small even in pointwise norm. -/
theorem weak_comm (i : ι) {v : Stage (V 3)} (hv : Wide v c) :
    Sob subpow.Little (s - 1)
      (fun x => p.A x (jcomm (v x) (fst (p.G i) x))) c := by
  let z : Stage Jet := fun x => jcomm (v x) (fst (p.G i) x)
  have wide := (hv.bilin (h.wide_fst i) jcomm).bilin h.wide_A (apply ℝ S)
  refine (wide.active.little_of_eval ?_).lower (sub_nonpos.mpr h.hi.le)
  intro x
  change ‖p.A x (z x)‖ ≺₀[subpow] c
  have h1 : Ev (‖z x‖ ≤ ‖jcomm‖ * ‖v x‖ * ‖fst (p.G i) x‖) :=
    .of_forall (jcomm.le_opNorm₂ ..)
  have h2 : Ev (‖p.A x (z x)‖ ≤ ‖p.A x‖ * ‖z x‖) :=
    .of_forall ((p.A x).le_opNorm _)
  fgrow [h1, h2, hv.bound x, h.small i x, h.wide_A.bound x]

theorem modulate (i : ι) {a : Stage ℝ} (ha : Macro a c) :
    Color s p (a • p.G i) (a • p.J i) c := by
  have hg : Macro (grad a) c := .pi ha.pd
  have hk : Macro (cutJet a) c := hg.prod (.pi hg.pd)
  let jm : Stage Jet := fun x => jcomm (grad a x) (fst (p.G i) x)
  let lm : Stage S := fun x => lcomm (cutJet a x) (jet (p.G i) x)
  have reg : Ev (Reg (p.G i) ∧ ContDiff ℝ 2 a) :=
    (h.reg_color i).and (by simpa using ha.smooth.cd 2)
  have j : Ev (jet (a • p.G i) = a • jet (p.G i) + jm) :=
    reg.mono fun g => g.1.jet_mul g.2
  have l : Ev (L (a • p.G i) = a • L (p.G i) + lm) :=
    reg.mono fun g => g.1.L_mul g.2
  refine ⟨reg.mono (fun g => g.1.mul g.2), Wide.congr ?_ (j.mono Eq.symm),
    Active.congr ?_ (l.mono Eq.symm), ?_⟩
  · simpa only [mul_one] using!
      (ha.wide.bilin (h.color i) (lsmul ℝ ℝ)).add
        (hg.wide.bilin (h.wide_fst i) jcomm)
  · simpa only [one_mul] using!
      ((h.flat i).bilin_macro ha (lsmul ℝ ℝ).flip).add
        ((h.color i).active.bilin_macro hk lcomm.flip)
  · have weak : Sob subpow.Little (s - 1)
        (a • (L (p.G i) + (Column.lower p.A (p.G i) - p.J i)) + lm) c := by
      simpa only [one_mul] using!
        (((h.flatWeak i).add (h.response i)).bilin_macro ha (lsmul ℝ ℝ).flip sharp_le).add
          ((h.oscillates i).bilin_macro hk lcomm.flip sharp_le)
    have weak' : Sob subpow.Little (s - 1) (fun x => p.A x (jm x)) c :=
      h.weak_comm i hg.wide
    refine (weak.add weak').congr ?_
    filter_upwards [j, l] with _ hj hl
    rw [smul_add, smul_sub, hl]
    have e : Column.lower p.A (a • p.G i) =
        a • Column.lower p.A (p.G i) + (fun x => p.A x (jm x)) := by
      unfold Column.lower
      rw [hj]
      funext x
      change p.A x (a x • _ + jm x) = _
      rw [map_add, map_smul]
      rfl
    rw [e]
    abel

omit [Later] in
theorem macro_amp (hb : Dom p b) (i : ι) :
    Macro (p.amp b i) (bill s b) := by
  simpa only [mul_one] using! (h.macro_col hb).bilin (h.macroR i) (apply ℝ ℝ)

omit [TorBoxAPI] [Later] in
theorem support_amp (hb : Dom p b) : Ev (∀ i, support (p.amp b i) ⊆ p.D ∩ p.U) := by
  filter_upwards [h.solved hb] with _ hs i x hx
  exact hs.2.2.2 (fun e => hx (by rw [System.amp, e, map_zero]))

/-- Color modulation makes up the column. -/
theorem dye (hb : Dom p b) :
    Color s p (p.dye b) (p.col b) (bill s b) := by
  refine (Color.sum (t := Finset.univ) (fun i => h.modulate i (h.macro_amp hb i))).congr ?_
  filter_upwards [h.solved hb, h.rank] with _ hs hr
  funext x
  rw [Finset.sum_apply]
  change ∑ i, p.R i x (p.col b x) • p.J i x = p.col b x
  by_cases e : p.col b x = 0
  · simp only [e, map_zero, zero_smul, Finset.sum_const_zero]
  · exact hr x (hs.2.2.2 e) _

/-! ## Linear response -/

theorem reg (hb : Dom p b) : Ev (Reg (p.z b)) :=
  ((h.reg_P hb).and (h.dye hb).reg).mono fun g => g.1.add g.2

theorem d_eq (hb : Dom p b) :
    Ev (jet (p.P b) + jet (p.dye b) = p.d b) :=
  ((h.reg_P hb).and (h.dye hb).reg).mono fun g => (g.1.jet_add g.2).symm

theorem w_eq (hb : Dom p b) :
    Ev (L (p.dye b) - p.col b - Column.lower p.T (p.P b) = p.w b) := by
  filter_upwards [h.solved hb, h.reg_P hb, (h.dye hb).reg] with _ hs hr hd
  rw [System.w, System.z, hr.L_add hd]
  rw [show L (p.P b) = b - p.col b - Column.lower p.T (p.P b) by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]; exact hs.1]
  abel

/-- Linear residual gains a power, compared with the input. -/
theorem low_residual (hb : Dom p b) :
    Sob subpow.Little (s - 1) (p.residual b) (bill s b) := by
  have err : Sob subpow.Little (s - 1) (Column.lower (p.A - p.T) (p.P b)) (bill s b) :=
    h.mean.weak_bilin h.lo h.hi (h.wide_A.sub h.macroT.wide).bound
      ((h.sharp_P hb).mono sharp_le) (apply ℝ S).flip
  refine ((h.dye hb).weak.add err).congr ?_
  filter_upwards [h.d_eq hb, h.w_eq hb] with _ ed ew
  rw [System.residual, ← ed, ← ew]
  funext x
  simp only [Column.lower, Pi.add_apply, Pi.sub_apply, map_add, sub_apply]
  abel

theorem low_d (hb : Dom p b) :
    Sob subpow.Bound 0 (p.d b) (bill s b) := by
  have ht := (h.sharp_P hb).mono sharp_le
  exact ((ht.lower (by linarith only [h.lo])).add (h.dye hb).wide.active.sob_zero).congr
    (h.d_eq hb)

theorem coarse (hb : Dom p b) (k : ℕ) (hb' : Coarse k b) :
    Coarse (k + 1) (p.d b) ∧ Coarse (k + 1) (p.w b) := by
  have cost := h.coarse_bill hb
  have col := h.dye hb
  have r := h.coarse_P hb k hb'
  have t : Coarse (k + 1) (Column.lower p.T (p.P b)) := by
    simpa only [mul_one] using! r.bilin_macro h.macroT (apply ℝ S) (sharp_le.trans subpow_le_poly)
  exact ⟨(r.add (coarse_of col.wide.active cost _)).congr (h.d_eq hb),
    (((coarse_of col.active cost _).sub (coarse_of (h.macro_col hb).active cost _)).sub t).congr
      (h.w_eq hb)⟩

/-- On paid inputs, in particular, we only make a small change in the jet. -/
theorem response_paid (hb : Dom p b) (g : Paid (s - 1) b) :
    Wide (p.d b) 1 ∧ Active (p.w b) 1 ∧ ∀ x : Hy (V 3), ‖p.d b x‖ ≺ₛ 1 := by
  have gain : bill s b ≺ₛ 1 := by
    have : bill s b ≲ₛ N⁻¹ := g.bill.size.mono sharp_le
    fgrow [this, Freq.large]
  have col := h.dye hb
  have r := h.paid_P hb g
  have t : Active (Column.lower p.T (p.P b)) 1 := by
    simpa only [mul_one] using! r.active.bilin_macro h.macroT (apply ℝ S)
  have lay := (col.active.sub (h.macro_col hb).active).trans gain.bound
  refine ⟨((r.wide h.lo).add (col.wide.trans gain.bound)).congr (h.d_eq hb),
    (lay.sub t).congr (h.w_eq hb), fun x => ?_⟩
  have le : Ev (‖p.d b x‖ ≤ ‖jet (p.P b) x‖ + ‖jet (p.dye b) x‖) :=
    (h.d_eq hb).mono (by intro _ e; rw [← e]; exact norm_add_le _ _)
  fgrow [r.small h.lo x, col.wide.bound x, le, gain]

theorem d_sub {a : Hy Source} (ha : Dom p a) (hb : Dom p b) :
    Ev (p.d (a - b) = p.d a - p.d b) :=
  ((h.reg ha).and (h.reg hb)).mono fun g => System.d_sub _ g.1 g.2

theorem d_small (hb : Near (s - 1) p.D b) (x : Hy (V 3)) : ‖p.d b x‖ ≺ₛ 1 := by
  obtain ⟨a, g, sa, faint⟩ := hb.approx
  have ha : Dom p a := ⟨g.active.coarse _, sa⟩
  have small := (h.response_paid ha g).2.2 x
  have hd : Dom p (b - a) := (dom hb).sub ha
  have low : Faint 0 (p.d (b - a)) := ((h.low_d hd).mono subpow_le_poly).trans_rel faint.size
  have high := (h.coarse hd 6 (by simpa using hd.high)).1
  have faint_d : Faint 2 (p.d b - p.d a) :=
    (low.raise high (by norm_num)).congr (h.d_sub (dom hb) ha)
  have le : Ev (‖p.d b x‖ ≤ ‖(p.d b - p.d a) x‖ + ‖p.d a x‖) :=
    .of_forall (by intro; rw [Pi.sub_apply]; exact norm_le_norm_sub_add _ _)
  fgrow [faint_d.small x, small, le]

/-! ## Nonlinear step -/

theorem regular_d (hb : Near (s - 1) p.D b) (x : Hy (V 3)) :
    AllJetAt subpow 1 p.F ((p.u + p.d b) x) :=
  h.regular x _ (h.d_small hb x)

omit [Later] in
theorem wide_F : Wide (fun x => p.F (p.u x)) 1 :=
  h.wide.comp h.regular0

theorem step_smooth (k : ℕ) (hk : 6 ≤ k) (hb : Near (s - 1) p.D b) (g : Coarse k b) :
    Coarse (k + 1) (p.step b) := by
  obtain ⟨hd, hw⟩ := h.coarse (dom hb) k g
  have hF : Coarse (k + 1) (fun x => p.F ((p.u + p.d b) x)) := by
    rw [← Nat.cast_succ] at hd ⊢
    exact Coarse.comp ((h.wide.active.coarse _).add hd) (by omega)
      (fun x => (h.regular_d hb x).mono_budget subpow_le_poly)
  exact (h.error.active.coarse _).neg.sub (hw.add (hF.sub (h.wide_F.active.coarse _)))

theorem step_coarse (hb : Near (s - 1) p.D b) : Coarse (s - 1) (p.step b) :=
  (h.step_smooth 6 le_rfl hb (by simpa using hb.coarse)).lower
    (by push_cast; linarith only [h.hi])

theorem step_active (hb : Paid (s - 1) b) (supp : Supp p.D b) :
    Active (p.step b) 1 := by
  have hn := Near.of_paid hb supp
  obtain ⟨hd, hw, -⟩ := h.response_paid (dom hn) hb
  have hF := (h.wide.add hd).comp (h.regular_d hn)
  exact h.error.active.neg.sub (hw.add (hF.sub h.wide_F).active)

theorem step_lip {a : Hy Source} (ha : Near (s - 1) p.D a) (hb : Near (s - 1) p.D b) :
    Sob subpow.Little (s - 1) (p.step a - p.step b) (bill s (a - b)) := by
  have da : Dom p a := dom ha
  have db : Dom p b := dom hb
  have hd := (h.low_d (da.sub db)).congr (h.d_sub da db)
  have he := h.low_residual (da.sub db)
  -- Gain on nonlinear remainder, by pointwise Lipschitz and L².
  let r : Hy Source := -(p.step a - p.step b) - p.residual (a - b)
  have cr : Coarse (s - 1) r :=
    ((h.step_coarse ha).sub (h.step_coarse hb)).neg.sub
      ((he.bound.mono subpow_le_poly).trans (h.coarse_bill (da.sub db)))
  have rem : Sob subpow.Little 0 r (bill s (a - b)) := by
    refine hd.dom cr.tor_per cr.tor_continuous (fun x => ?_)
    have eq : Ev (r x = p.F (p.u x + p.d a x) - p.F (p.u x + p.d b x)
        - fderiv ℝ p.F (p.u x) (p.d a x - p.d b x)) :=
      ((h.reg da).and (h.reg db)).mono fun g => System.step_sub _ g.1 g.2 _
    exact GRel.pre (.of_abs_le (eq.mono (by intro _ e; rw [e])))
      (taylor_diff (fun z hz => h.regular x z hz 2) (h.d_small ha x) (h.d_small hb x))
  simpa only [r, sub_add_cancel, neg_neg] using
    ((rem.lower (sub_nonpos.mpr h.hi.le)).add he).neg

omit [TorBoxAPI] [Later] in
theorem step_supp (hb : Dom p b) : Supp p.D (p.step b) := by
  filter_upwards [h.closed, h.supp, hb.supp, h.solved hb, h.support_amp hb]
    with _ cl sf sb hs sa
  have dye : support (p.dye b) ⊆ p.D := by
    refine Finset.sum_induction _ (fun u => support u ⊆ p.D)
      (fun x y hx hy => (support_add x y).trans (Set.union_subset hx hy))
      (fun _ hx => (hx rfl).elim) ?_
    exact fun i _ => (support_smul_subset_left ..).trans
      ((sa i).trans Set.inter_subset_left)
  have z : tsupport (p.z b) ⊆ p.D :=
    closure_minimal
      ((support_add ..).trans (Set.union_subset hs.2.2.1 dye)) cl
  have d : support (p.d b) ⊆ p.D := (jet_support _).trans z
  intro x hx
  by_contra hn
  have hd : p.d b x = 0 := of_not_not fun he => hn (d he)
  have hl : L (p.z b) x = 0 := of_not_not fun he => hn (z (L_support _ he))
  have hf : p.f x = 0 := of_not_not fun he => hn (sf he)
  have hb' : b x = 0 := of_not_not fun he => hn (sb he)
  apply hx
  simp [System.step, System.diff, System.w, hd, hl, hf, hb']

theorem step : Step (s - 1) p.D p.step where
  lo := sub_nonpos.mpr h.hi.le
  start := by simp only [System.step_zero]; exact h.error.neg
  active _ := h.step_active
  supp _ g := h.step_supp (dom g)
  lip _ _ := h.step_lip
  smooth k _ := h.step_smooth k

end Setup

end

/-! ## Extension: internal smoothness (Beam)

We yield genuinely smooth solutions (as opposed to regularity through
every standard order), provided the fields in the problem are smooth.
The contraction itself is unchanged. At its exact fixed point we can
bootstrap regularity to *any* order, since we arrange to use the
internally regularizing column solver on smooth coefficients.
-/

variable {ι : Type}
open scoped ContDiff
open Column (Mem)

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Standard high integer Sobolev composition, by applying `Coarse.comp`
to a *constant* family and keeping just membership. -/
theorem compose [Freq] [Later] [TorBoxAPI] {k : ℕ} (hk : 4 ≤ k)
    {u : V 3 → E} (hu : Mem k u)
    {f : E → F} (hf : ∀ x, ContDiffAt ℝ ∞ f (u x)) :
    Mem k (fun x => f (u x)) := by
  have hc : Coarse k u := ((torGauge_valid _).bound_const hu).mono (Budget.base_le _)
  refine ev_const.mp (hc.comp hk (φ := f) ?_).mem
  intro x
  obtain ⟨_, hu⟩ := hu
  change TorBall _ u _ at hu
  have halo : Halo 2 (Set.range u) (u x) := .of_isCompact (hu.per.isCompact_range hu.continuous)
    (.of_forall (Set.mem_range_self _))
  exact (halo.allJetAt (by rintro _ ⟨y, rfl⟩; exact hf y)).mono_budget
    (sharp_le.trans subpow_le_poly)

theorem macro_smooth [Freq] {u : Rh.Stage E} (hu : Macro u 1) (s : ℝ) :
    ∃ v : Rh.Stage E, Macro v 1 ∧ Ev (ContDiff ℝ ∞ v) ∧ Weak s (v - u) := by
  let proj (R : ℝ) (f : V 3 → E) := Physical.lift (projOp (freqBall 3 R)) f
  have : Ev (∃ R, TorBall (sob (s-1)) (proj R u - u) Freq.N⁻¹) := by
    filter_upwards [(hu.sob (s-1)).mem, Freq.huge.pos] with _ hu hn
    exact (tor_tendsto_trunc hu _ (inv_pos.mpr hn)).exists
  obtain ⟨R, h⟩ := ev_exists.mp this
  refine ⟨proj R u, ?_, .of_forall (smooth_trunc_freq _ _), ?_⟩
  · intro k
    obtain ⟨r, hr, hb⟩ := sob_iff_ball.mp (hu k)
    exact sob_iff_ball.mpr ⟨r, hr.mono fun hg => hg.trunc_freq _, hb⟩
  · refine sob_iff_ball.mpr ⟨_, h, ?_⟩
    fgrow [Freq.large]

end

/-! ## Bootstrap at an exact fixed point

This is an ordinary (single index) theorem. No bounds required. In the
fixed point equation, use the solver identity to express the principal-part
error `w` as a lower term (see `Setup.w_eq`). Increasing the order of
regularity of the unknown `b` is now just high integer Sobolev composition:
the jet of solver output gains one by `Improves`, while the column and
hence color modulation are smooth immediately.
-/

variable [Fintype ι] [Freq] [Later] [TorBoxAPI]

theorem bootstrap {p : System ι} {b : Source}
    (hb : Mem 6 b) (fix : p.step b = b)
    (deq : jet (p.P b) + jet (p.dye b) = p.d b)
    (weq : L (p.dye b) - p.col b - Column.lower p.T (p.P b) = p.w b)
    (jper : TPer (jet (p.dye b))) (lper : TPer (L (p.dye b)))
    (uper : TPer p.u) (fper : TPer p.f) (tper : TPer p.T)
    (gain : Column.Improves p.P p.col)
    (cu : ContDiff ℝ ∞ p.u) (cf : ContDiff ℝ ∞ p.f)
    (ct : ContDiff ℝ ∞ p.T)
    (cg : ∀ i, ContDiff ℝ ∞ (p.G i)) (cr : ∀ i, ContDiff ℝ ∞ (p.R i))
    (c₀ : ∀ x, ContDiffAt ℝ ∞ p.F (p.u x))
    (c₁ : ∀ x, ContDiffAt ℝ ∞ p.F ((p.u + p.d b) x)) :
    ContDiff ℝ ∞ (p.P b) ∧ ∀ i, ContDiff ℝ ∞ (p.amp b i) := by
  have col := (gain 6 le_rfl b (by simpa)).2
  have amp (i) : ContDiff ℝ ∞ (p.amp b i) :=
    (cr i).clm_apply (tor_smooth_iff.mpr col).2
  have dye : ContDiff ℝ ∞ (p.dye b) := by
    unfold System.dye
    rw [Finset.sum_fn]
    exact ContDiff.sum fun i _ => (amp i).smul (cg i)
  have all (k : ℕ) (hk : 6 ≤ k) : Mem k b := by
    induction k, hk using Nat.le_induction with
    | base => simpa
    | succ k hk ih =>
      have j : Mem (k+1 : ℕ) (jet (p.P b)) := by simpa using (gain k hk b ih).1
      have low := j.mul_smooth (tor_mem_smooth tper ct) (ContinuousLinearMap.id ..)
      have d : Mem (k+1 : ℕ) (p.d b) := deq ▸ j.add (tor_mem_smooth jper (cd_jet dye) _)
      have sub {x y : Source} := (torGauge_valid (sob (k+1 : ℕ))).sub_mem (x := x) (y := y)
      have w : Mem (k+1 : ℕ) (p.w b) := weq ▸ sub (sub (tor_mem_smooth lper (cd_L dye) _) (col _)) low
      have u := tor_mem_smooth uper cu (k+1 : ℕ)
      rw [← fix]
      exact sub ((torGauge_valid _).neg_mem (tor_mem_smooth fper cf _))
        (w.add (sub (compose (by omega) (Column.Mem.add u d) c₁)
          (compose (by omega) u c₀)))
  have echo : ∀ s, Mem s (jet (p.P b)) := by
    intro s
    obtain ⟨k, hk⟩ := exists_nat_gt (max s 6)
    have hk6 : 6 ≤ k := by exact_mod_cast (le_max_right _ _).trans hk.le
    exact (gain k hk6 b (all k hk6)).1.lower (by linarith only [hk, le_max_left s 6])
  exact ⟨(tor_smooth_iff.mpr echo).2.fst, amp⟩

variable {s : ℝ}

theorem repair_system {p : Hy (System ι)} (h : Setup s p)
    (ct : Ev (ContDiff ℝ ∞ p.T))
    (gain : Ev (Column.Improves p.P p.col)) :
    Repaired s p.toProblem := by
  obtain ⟨b, paid, supp, fix⟩ := h.step.solve
  have hb : Dom p b := ⟨paid.active.coarse _, supp⟩
  refine ⟨p.P b, p.amp b, h.paid_P hb paid,
    (h.solved hb).mono (fun g => ⟨g.2.1, g.2.2.1⟩),
    fun i => (h.macro_amp hb i).trans paid.bill.size,
    h.support_amp hb,
    fix.mono (fun g => System.solves _ g), ?_⟩
  intro soft
  have c₀ : Ev (∀ x, ContDiffAt ℝ ∞ p.F (p.u x)) := ev_forall.mpr fun x => by
    simpa only [add_zero] using soft.F x 0 (by simp only [norm_zero]; fgrow [])
  have c₁ : Ev (∀ x, ContDiffAt ℝ ∞ p.F ((p.u + p.d b) x)) :=
    ev_forall.mpr fun x => soft.F x _ (h.response_paid hb paid |>.2.2 x)
  have dye := h.dye hb
  filter_upwards [hb.high.mem, fix, h.d_eq hb, h.w_eq hb, dye.wide.active.smooth.per,
    dye.active.smooth.per, h.wide.active.smooth.per, h.error.active.smooth.per, h.macroT.smooth.per,
    gain, soft.u, soft.f, ct, soft.G, soft.R, c₀, c₁]
  exact fun _ => bootstrap

theorem repair_of_smooth [Column.SolverAPI] {p : Hy (Problem ι)}
    (h : Good s p) (ct : Ev (ContDiff ℝ ∞ p.T)) :
    Repaired s p := by
  obtain ⟨P, col, C, solve, gain, std, -, est⟩ := Column.SolverAPI.solve
    (s - 1) p.T p.D p.U h.stdD h.stdU h.shell h.patch h.macroT
  exact repair_system (p := ⟨p, P, col, C⟩)
    ⟨h, h.shell.mono (fun g => Column.SolverAPI.closed _ g),
      solve, std.level_bound, fun m => (est m).1, fun m => (est m).2⟩
    ct ((gain.and ct).mono fun h => h.1 h.2)

omit [Freq] [Later] in
/-- Repair with internally smooth correction. We can arrange for
the mean lower-order linearization field used by the column solver
to be smooth, by approximating it in the weak hypothesis (`Good.mean`). -/
public theorem provide [Column.SolverAPI] : SolveAPI where
  solve {ι} _ _ _ {s p} h := by
    obtain ⟨T, macroT, ct, err⟩ := macro_smooth h.macroT s
    let q : Hy (Problem ι) := fun [UIdx] => {(p : Problem ι) with T}
    have mean : Weak s (p.A - T) := by
      simpa only [sub_sub_sub_cancel_right] using Sob.sub h.mean err
    have hq : Good s q := {h with macroT, mean}
    obtain ⟨r, e, a, b, c, d, g, k⟩ := repair_of_smooth hq ct
    exact ⟨r, e, a, b, c, d, g,
      fun soft => k ⟨soft.u, soft.f, soft.G, soft.R, soft.F⟩⟩

end Repair
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Rh.Repair.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
