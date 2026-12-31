module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Short
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.CycleBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed

/-!
# Suppression across joins

The interior short-scale estimates will use high frequency suppression in
two different ways: descent to a type-one pulse, and a rough estimate for
controlling higher derivatives on the tail. This file glues a block of
cycles and applies suppression, abstracting common features of the two
uses.

A small amount of explicit power bookkeeping is developed here as well.
The order of choices matters, and we use pointwise powers rather than big
O constants. See `fee`, `Tiny`, `Bill`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Run

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Short.Cycle PDE Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

@[expose] public section

abbrev X := V 4
abbrev Y := V 3
abbrev Z := V 10
abbrev Mat4 := Mat 4 4

section Fees

def fee (h e : ℝ) : ℝ := h ^ (-e)

structure Tiny (h : ℝ) : Prop where
  pos : 0 < h
  small : h ≤ 1/2
  span : 1 ≤ span h

variable {h e : ℝ}

theorem scale : Tendsto span (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

lemma tiny : ∀ᶠ h in 𝓝[>] 0, Tiny h := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    scale.eventually (eventually_ge_atTop 1)] with h a b c
  exact ⟨a, b, c⟩

lemma fee_neg (h e) : fee h (-e) = h ^ e := by rw [fee, neg_neg]

lemma fee_decay (h) (n : ℕ) : fee h (-(n:ℝ)) = h ^ n := by
  rw [fee_neg, Real.rpow_natCast]

lemma fee_zero (h) : fee h 0 = 1 := by simp only [fee, neg_zero, Real.rpow_zero]

namespace Tiny

variable (t : Tiny h)
include t

lemma lt_one : h < 1 := by rarith [t.small]

lemma fee_pos (e : ℝ) : 0 < fee h e := Real.rpow_pos_of_pos t.pos _

lemma mono {f} (hle : e ≤ f) : fee h e ≤ fee h f :=
  Real.rpow_le_rpow_of_exponent_ge t.pos t.lt_one.le (neg_le_neg hle)

lemma fee_add (e f) : fee h (e + f) = fee h e * fee h f := by
  rw [fee, neg_add, Real.rpow_add t.pos]; rfl

lemma fee_nat (n : ℕ) : fee h n = (h ^ n)⁻¹ := by
  rw [fee, Real.rpow_neg t.pos.le, Real.rpow_natCast]

lemma fee_pow (e) (n : ℕ) : fee h (e * n) = fee h e ^ n := by
  rw [fee, ← neg_mul, Real.rpow_mul_natCast t.pos.le]; rfl

lemma fee_one : fee h 1 = h⁻¹ := by simpa using t.fee_nat 1

lemma fee_two : 2 ≤ fee h 1 := by
  rw [t.fee_one, ← one_div]
  exact (le_div_iff₀ t.pos).mpr (by rarith [t.small])

end Tiny

/-- An explicit power bound. -/
structure Bill (h x e : ℝ) : Prop where
  tiny : Tiny h
  nn : 0 ≤ x
  le : x ≤ fee h e

variable {x y f : ℝ}

lemma Tiny.rate (t : Tiny h) (e : ℝ) : Bill h (fee h e) e :=
  ⟨t, (t.fee_pos _).le, le_rfl⟩

lemma Tiny.one (t : Tiny h) : Bill h 1 0 :=
  fee_zero h ▸ t.rate 0

lemma Tiny.span_fee (t : Tiny h) : Bill h (Short.span h) 1 := by
  refine ⟨t, zero_le_one.trans t.span, ?_⟩
  rw [t.fee_one]
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr t.pos)).trans (sub_le_self _ zero_le_one)

namespace Bill

variable (a : Bill h x e)
include a

lemma pay (hle : e ≤ f) : x ≤ fee h f :=
  a.le.trans (a.tiny.mono hle)

lemma up (hle : e ≤ f) : Bill h x f :=
  ⟨a.tiny, a.nn, a.pay hle⟩

lemma of_le (hy : 0 ≤ y) (hle : y ≤ x) : Bill h y e :=
  ⟨a.tiny, hy, hle.trans a.le⟩

lemma add (b : Bill h y f) : Bill h (x + y) (max e f + 1) := by
  refine ⟨a.tiny, add_nonneg a.nn b.nn, ?_⟩
  rw [a.tiny.fee_add]
  calc
    _ ≤ fee h (max e f) + fee h (max e f) :=
      add_le_add (a.pay (le_max_left ..)) (b.pay (le_max_right ..))
    _ = fee h (max e f) * 2 := (mul_two _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left a.tiny.fee_two (a.tiny.fee_pos _).le

lemma mul (b : Bill h y f) : Bill h (x*y) (e+f) := by
  refine ⟨a.tiny, mul_nonneg a.nn b.nn, ?_⟩
  rw [a.tiny.fee_add]
  exact mul_le_mul a.le b.le b.nn (a.tiny.fee_pos _).le

lemma pow (n : ℕ) : Bill h (x^n) (e*n) := by
  refine ⟨a.tiny, pow_nonneg a.nn n, ?_⟩
  rw [a.tiny.fee_pow]
  exact pow_le_pow_left₀ a.nn a.le n

end Bill

lemma absorb (x : ℝ) (he : 0 < e) : ∀ᶠ h in 𝓝[>] 0, x ≤ fee h e :=
  (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos he)).eventually (eventually_ge_atTop x)

lemma bill (hx : 0 ≤ x) : ∀ᶠ h in 𝓝[>] 0, Bill h x 1 := by
  filter_upwards [tiny, absorb x zero_lt_one] with _ t b
  exact ⟨t, hx, b⟩

/-- `rarith` after distributing additive shifts of maximum on LHS and splitting. -/
scoped syntax "fee_arith" (" [" term,* "]")? : tactic
macro_rules
| `(tactic| fee_arith $[[$hs,*]]?) =>
  `(tactic|
    (focus
     try simp only [← max_add_add_left, ← max_add_add_right]
     repeat' apply max_le
     all_goals rarith $[[$hs,*]]?))

end Fees

/-- Cycle and window parameters. `ref` bounds the reference metric for
the ray tests. `σ` specifies required proximity at scale `h`. -/
structure Grid extends Spec where
  ref : Set Mat4
  κ : ℝ
  C : ℝ
  c : ℝ
  σ : ℝ

namespace Grid

variable (s : Grid)

def bounds : High.Bounds := ⟨s.ref, s.B, s.κ⟩

structure Ok : Prop extends Cycle.Valid s.toSpec where
  idle : ∀ y, rad y < 0.1304 → s.χ y = 1
  ref_ok : s.bounds.Good
  duration : 0 < s.C
  speed : 0 < s.c
  proximity : 0 < s.σ
  slope : 8 * s.δ / s.T ≤ s.c / 2

def jump (i : ℕ) : X := tx (i*s.T) 0

def cylinder : Set X := High.cyl 0.131 0 s.T

def tube (a b : ℕ) : Set X :=
  High.cyl 0.131 (a*s.T) ((b+1 : ℕ)*s.T)

structure Rays (a b : ℕ) (g : X → Mat4) (h η Q : ℝ) : Prop where
  base : ∀ x ∈ s.tube a b, Bichar.Regular g x ∧ g x ∈ s.ref ∧ jnorm 2 g x ≤ s.B
  test : High.Test (s.tube a b) g h s.κ s.C Q η
  out : ∀ r ∈ Icc 0.13039 0.131, High.Out (s.tube a b) g r s.c

def Close (g : X → Mat4) (h : ℝ) (i : ℕ) (a : X → Mat4) : Prop :=
  ∀ x ∈ s.cylinder, jnorm 1 (fun y => a y - (g (y + s.jump i))⁻¹) x ≤ h ^ s.σ

def Join {E : Type} (f g : X → E) : Prop :=
  ∀ y, rad y < 0.1304 → g =ᶠ[𝓝 (tx 0 y)] fun x => f (x + tx s.T 0)

/-- Absolute-time cell, up to radius R. -/
def cell (i : ℕ) (R : ℝ) : Set X :=
  High.cyl R (i*s.T) ((i+1 : ℕ)*s.T)

/-- Agreement as germs, including at both ends (in particular from both sides). -/
def Paste (l n : ℕ) (R : ℝ) {E : Type} (f : ℕ → X → E) (g : X → E) : Prop :=
  ∀ i ∈ Icc l n, ∀ x ∈ s.cell i R, g =ᶠ[𝓝 x] fun y => f i (y + -s.jump i)

variable {s} {E : Type} {l n i : ℕ} {R : ℝ} {x : X}

lemma time_jump (s : Grid) (i) : s.jump i 0 = i * s.T := tx_zero ..

lemma sp_jump (s : Grid) (i) : sp (s.jump i) = 0 := sp_tx ..

lemma jump_succ (s : Grid) (i) : s.jump (i+1) = s.jump i + tx s.T 0 := by
  rw [jump, jump, ← tx_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_zero]

lemma cell_mem (h : x ∈ s.cell i R) :
    x + -s.jump i ∈ High.cyl R 0 s.T := by
  rcases h with ⟨hr, hl, ht⟩
  constructor
  · rw [sp_add, sp_neg, sp_jump, neg_zero, add_zero]
    exact hr
  · rw [Pi.add_apply, Pi.neg_apply, time_jump]
    rw [Nat.cast_add, Nat.cast_one] at ht
    exact ⟨by rarith [hl], by rarith [ht]⟩

lemma cell_add (i) (h : x ∈ High.cyl R 0 s.T) : x + s.jump i ∈ s.cell i R := by
  constructor
  · rw [sp_add, sp_jump, add_zero]
    exact h.1
  · rw [Pi.add_apply, time_jump, Nat.cast_add, Nat.cast_one]
    exact ⟨by rarith [h.2.1], by rarith [h.2.2]⟩

lemma cell_cyl (hr : R ≤ 0.131) :
    MapsTo (· + -s.jump i) (s.cell i R) s.cylinder :=
  fun _ hx => ⟨(cell_mem hx).1.trans hr, (cell_mem hx).2⟩

lemma cyl_closed (R a b) : IsClosed (High.cyl R a b) :=
  (isClosed_le (continuous_rad.comp continuous_sp) continuous_const).inter
    (isClosed_Icc.preimage (continuous_apply _))

lemma cell_ms (s : Grid) (i R) : MeasurableSet (s.cell i R) :=
  (cyl_closed ..).measurableSet

lemma cyl_reps {a b} (hr : R ≤ 0.131) :
    High.cyl R a b ⊆ slabReps (Icc a b) := by
  rintro x ⟨r, t⟩
  have := (norm_le_rad (sp x)).trans ((r.trans hr).trans radii.2.2.2.1.le)
  exact ⟨t, this⟩

lemma cyl_compact {a b} (hr : R ≤ 0.131) : IsCompact (High.cyl R a b) :=
  (isCompact_slabReps isCompact_Icc).of_isClosed_subset (cyl_closed ..) (cyl_reps hr)

namespace Ok
variable (v : s.Ok)
include v

lemma time_mono {a b : ℕ} (h : a ≤ b) : a * s.T ≤ b * s.T :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) v.T_pos.le

lemma cyl_mem (hx : x ∈ s.cylinder) : x ∈ slab s.J :=
  v.Icc_sub hx.2

lemma cylinder_reps : s.cylinder ⊆ slabReps s.J :=
  fun _ hx => ⟨v.Icc_sub hx.2, (cyl_reps le_rfl hx).2⟩

lemma add_mem (hi : i ∈ Icc l n) (hx : x ∈ s.cylinder) : x + s.jump i ∈ s.tube l n :=
  have h := cell_add i hx
  ⟨h.1, (v.time_mono hi.1).trans h.2.1, h.2.2.trans (v.time_mono (Nat.succ_le_succ hi.2))⟩

lemma restrict {a b g h η Q} (g₀ : s.Rays a b g h η Q) (hl : a ≤ l) (hn : n ≤ b) :
    s.Rays l n g h η Q := by
  have hs : s.tube l n ⊆ s.tube a b := fun _ hx => ⟨hx.1, (v.time_mono hl).trans hx.2.1,
    hx.2.2.trans (v.time_mono (Nat.succ_le_succ hn))⟩
  exact ⟨fun _ hx => g₀.base _ (hs hx), g₀.test.mono hs, fun _ hr _ hx => g₀.out _ hr _ (hs hx)⟩

omit v in
lemma address (hle : l ≤ n)
    (hx : x ∈ High.cyl R (l*s.T) ((n+1 : ℕ)*s.T)) :
    ∃ i ∈ Icc l n, x ∈ s.cell i R := by
  induction n, hle using Nat.le_induction with
  | base => exact ⟨_, ⟨le_rfl, le_rfl⟩, hx⟩
  | succ n h ih =>
    rcases le_total (x 0) ((n+1:ℕ)*s.T) with ht | ht
    · obtain ⟨i, ⟨a,b⟩, h⟩ := ih ⟨hx.1, hx.2.1, ht⟩
      exact ⟨i, ⟨a, Nat.le_succ_of_le b⟩, h⟩
    · exact ⟨n+1, ⟨Nat.le_succ_of_le h, le_rfl⟩, hx.1, ht, hx.2.2⟩

omit v in
private lemma cross {f g : X → E} (h : s.Join f g) (ht : x 0 = (i+1 : ℕ)*s.T)
    (hr : rad (sp x) < 0.1304) :
    (fun y => f (y + -s.jump i)) =ᶠ[𝓝 x] fun y => g (y + -s.jump (i+1)) := by
  let z := x + -s.jump (i+1)
  have e : tx 0 (sp x) = z := by
    have h := tx_sp z
    unfold z at h
    rw [Pi.add_apply, ht, Pi.neg_apply, time_jump, add_neg_cancel,
      sp_add, sp_neg, sp_jump, neg_zero, add_zero] at h
    exact h
  have m := h _ hr
  rw [e] at m
  have c : Tendsto (· + -s.jump (i+1)) (𝓝 x) (𝓝 z) :=
    (continuous_id.add continuous_const).tendsto _
  filter_upwards [c.eventually m] with y hy
  rw [hy, jump_succ, neg_add, ← add_assoc, neg_add_cancel_right]

lemma paste {f : ℕ → X → E} (hr : R < 0.1304) (hle : l ≤ n)
    (seam : ∀ i ∈ Ico l n, s.Join (f i) (f (i+1))) :
    ∃ g, s.Paste l n R f g := by
  induction n, hle using Nat.le_induction with
  | base =>
    refine ⟨fun y => f l (y + -s.jump l), ?_⟩
    intro i hi x _
    rw [le_antisymm hi.2 hi.1]
  | succ n hn ih =>
    obtain ⟨g, pg⟩ := ih fun i h => seam i ⟨h.1, h.2.trans (Nat.lt_succ_self _)⟩
    let t := (n+1 : ℕ) * s.T
    let k (x) := f (n+1) (x + -s.jump (n+1))
    have eq {x : X} (r : rad (sp x) ≤ R) (ht : x 0 = t) : g =ᶠ[𝓝 x] k := by
      have mem : x ∈ s.cell n R :=
        ⟨r, (v.time_mono (Nat.le_succ n)).trans ht.ge, ht.le⟩
      exact (pg n ⟨hn, le_rfl⟩ x mem).trans
        (cross (seam n ⟨hn, Nat.lt_succ_self _⟩) ht (r.trans_lt hr))
    use fun x => if x 0 < t then g x else k x
    intro i hi x hx
    have c := (continuous_apply 0).tendsto x
    rcases lt_or_eq_of_le hi.2 with h|rfl
    · have le := Nat.le_of_lt_succ h
      refine EventuallyEq.trans ?_ (pg i ⟨hi.1, le⟩ x hx)
      have ht : x 0 ≤ t := hx.2.2.trans (v.time_mono (Nat.succ_le_succ le))
      rcases lt_or_eq_of_le ht with a | a
      · exact (c.eventually (gt_mem_nhds a)).mono fun _ hy => ite_eq_left hy
      · filter_upwards [eq hx.1 a] with y hy
        split
        · rfl
        · exact hy.symm
    · rcases lt_or_eq_of_le hx.2.1 with a | a
      · exact (c.eventually (le_mem_nhds a)).mono fun _ hy => ite_eq_right (not_lt.mpr hy)
      · filter_upwards [eq hx.1 a.symm] with y hy
        split
        · exact hy
        · rfl

end Ok

/-! ## Scan interface -/

def Duration (start : ℕ) (h : ℝ) (l n : ℕ) : Prop :=
  l ≤ n ∧ ((n - l : ℕ) : ℝ) ∈ Icc (start * span h) ((start + 1 : ℝ) * span h)

def inner (s : Grid) := 0.1304 - 2 * s.δ
def middle (s : Grid) := 0.1304 - s.δ
def outer (s : Grid) := 0.1304 - s.δ / 2

def target (s : Grid) : Set X := High.cyl s.inner (s.o/4) (s.o/2)

structure Chain (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : ℕ → X → Mat4
  b : ℕ → X → High.Lower E
  u : ℕ → X → E
  f : ℕ → X → E

variable (s) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Field (l n : ℕ) (f : ℕ → X → E) : Prop where
  reg : ∀ i ∈ Icc l n, Regular s.I (f i)
  seam : ∀ i ∈ Ico l n, s.Join (f i) (f (i+1))

structure CellOK (m : ℕ) (h P : ℝ) (g : X → Mat4) (c : Chain E) (i : ℕ) : Prop where
  low_a : ∀ x ∈ slab s.J, jnorm 20 (c.a i) x ≤ s.B
  low_b : ∀ x ∈ slab s.J, jnorm 20 (c.b i) x ≤ s.B
  symm : ∀ x ∈ slab s.J, (c.a i x).IsSymm
  close : s.Close g h i (c.a i)
  equation : ∀ x ∈ slab s.J, wavePrincipal (c.a i x) (c.u i) x =
    c.b i x (c.u i x, grad (c.u i) x) + c.f i x
  bound : full s.J m (c.u i) ≤ fee h P

structure Train (m : ℕ) (l n : ℕ) (h P₀ P : ℝ)
    (g : X → Mat4) (c : Chain E) : Prop where
  a : s.Field l n c.a
  b : s.Field l n c.b
  u : s.Field l n c.u
  f : s.Field l n c.f
  cells : ∀ i ∈ Icc l n, s.CellOK m h P g c i
  init : full s.J m (c.u l) ≤ fee h P₀

def Sharp (h P : ℝ) (N : ℕ) (f : X → E) : Prop :=
  ∀ k ≤ N, ∀ x ∈ slab s.J, jnorm k f x ≤ fee h (P + k)

def Budget (l n : ℕ) (h P : ℝ) (k : ℕ) (f : ℕ → X → E) : Prop :=
  ∀ i ∈ Icc l n, full s.J k (f i) ≤ fee h P

structure Typed (m : ℕ) (l n : ℕ) (h P : ℝ) (N : ℕ)
    (c : Chain E) (a₀ : ℕ → X → Mat4) : Prop where
  model : s.Field l n a₀
  err : s.Budget l n h (-N) (m-1) (fun i => c.a i - a₀ i)
  a : ∀ i ∈ Icc l n, s.Sharp h P N (a₀ i)
  b : ∀ i ∈ Icc l n, s.Sharp h P N (c.b i)
  f : ∀ i ∈ Icc l n, s.Sharp h P N (c.f i)

structure Rough (m : ℕ) (l n : ℕ) (h P : ℝ) (N : ℕ) (c : Chain E) : Prop where
  a : s.Budget l n h P (m-1) c.a
  b : s.Budget l n h P (m-1) c.b
  u : s.Budget l n h (-N) (m-1) c.u
  f : s.Budget l n h (-N) (m-1) c.f

variable (E)

/-- Suppression on logarithmic blocks, two variants depending on high norms. -/
def Scan (m : ℕ) (start : ℕ) (A P₀ P η Q : ℝ) (k N : ℕ) (h : ℝ) : Prop :=
  ∀ l n g (c : Chain E), Duration start h l n → s.Rays l n g h η Q →
    s.Train m l n h P₀ P g c →
      (∀ a₀, s.Typed m l n h P N c a₀ → ∃ v : X → E, ContDiff ℝ ∞ v ∧
        (∀ d ≤ k, ∀ x, jnorm d v x ≤ fee h (P + 20 + (1+η)*d)) ∧
        Sob s.target m (c.u n - v) (fee h (-A))) ∧
      (s.Rough m l n h P N c → Sob s.target m (c.u n) (fee h (-A)))

def Scanner (m : ℕ) : Prop :=
  ∀ A > 0, ∀ P₀ > 0, ∃ start ≥ 2,
    ∀ P > 0, ∀ η ∈ Ioc 0 1, ∀ Q > 0, ∀ k,
      ∃ N, ∀ᶠ h in 𝓝[>] 0, s.Scan E m start A P₀ P η Q k N h

variable {E} {s}

namespace Ok
variable (v : s.Ok)
include v

lemma inner_lo : 0.13039 < s.inner := by
  unfold inner
  rarith [radii, v.δ.2, v.δ.1]

lemma inner_pos : 0 < s.inner := radii.1.trans v.inner_lo

lemma inner_middle : s.inner < s.middle := by
  unfold inner middle
  rarith [v.δ.1]

lemma middle_outer : s.middle < s.outer := by
  unfold middle outer
  rarith [v.δ.1]

lemma outer_lt : s.outer < 0.1304 := by
  unfold outer
  rarith [v.δ.1]

lemma outer_hi : s.outer ≤ 0.131 := by
  rarith [v.outer_lt, radii, v.δ.1, v.δ.2]

lemma middle_range : s.middle ∈ Icc 0.13039 0.131 :=
  ⟨(v.inner_lo.trans v.inner_middle).le, v.middle_outer.le.trans v.outer_hi⟩

lemma inner_outer : s.inner ≤ s.outer := (v.inner_middle.trans v.middle_outer).le

lemma target_compact : IsCompact s.target :=
  cyl_compact (v.inner_outer.trans v.outer_hi)

lemma target_sub : s.target ⊆ High.cyl s.outer 0 s.T := by
  rintro x ⟨r,t,u⟩
  exact ⟨r.trans v.inner_outer, by rarith [t, v.o], by rarith [u, v.o, v.period]⟩

lemma target_cyl : s.target ⊆ s.cylinder :=
  fun _ hx => ⟨(v.target_sub hx).1.trans v.outer_hi, (v.target_sub hx).2⟩

lemma target_slab : s.target ⊆ slab s.J := fun _ hx => v.cyl_mem (v.target_cyl hx)

lemma target_foot (hx : x ∈ s.toSpec.foot) (ht : x 0 ∈ Icc (s.o/4) (s.o/2)) :
    x ∈ s.target :=
  ⟨hx.2.trans (v.radius_early (by rarith [ht.2, v.period])), ht⟩

end Ok

end Grid

end

namespace Grid
open MeasureTheory

def beginTime (s : Grid) (l : ℕ) := l*s.T
def stop (s : Grid) (n : ℕ) := n*s.T + 3*(s.o/4)

def band (s : Grid) (l n : ℕ) := High.cyl s.outer (s.beginTime l) (s.stop n)

def last (s : Grid) (n : ℕ) :=
  High.cyl s.inner (s.stop n - 2*(s.o/4)) (s.stop n - s.o/4)

structure Pass (s : Grid) (l n start : ℕ) (h : ℝ) : Prop where
  ok : s.Ok
  tiny : Tiny h
  two : 2 ≤ start
  duration : Duration start h l n
  fee_time : Bill h (start + 1) 1
  fee_vol : Bill h (Real.sqrt (volume.real s.J)) 1

variable {s : Grid} {l n start i : ℕ} {h : ℝ} {x : X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Pass
variable (p : s.Pass l n start h)
include p

lemma first : l ∈ Icc l n := ⟨le_rfl, p.duration.1⟩

lemma final : n ∈ Icc l n := ⟨p.duration.1, le_rfl⟩

lemma length : s.stop n - s.beginTime l ∈
    Icc ((start * s.T) * span h) (2*(start*s.T) * span h) := by
  have a := p.duration.2
  rw [Nat.cast_sub p.duration.1] at a
  have c : (2:ℝ) ≤ start := by exact_mod_cast p.two
  unfold stop beginTime
  constructor
  · rarith [a.1 * p.ok.T_pos, p.ok.o]
  · have hs := p.tiny.span
    have hpos : 0 < span h := zero_lt_one.trans_le hs
    rarith [a.2 * p.ok.T_pos, c * hpos * p.ok.T_pos, hs * p.ok.T_pos,
      p.ok.period, p.ok.o]

lemma card : Bill h ((Finset.Icc l n).card : ℝ) 3 := by
  refine (((p.fee_time.mul p.tiny.span_fee).add p.tiny.one).up (by fee_arith)).of_le
    (Nat.cast_nonneg _) ?_
  have hle := p.duration.1
  rw [Nat.card_Icc, show n+1-l=n-l+1 by omega, Nat.cast_add, Nat.cast_one]
  exact add_le_add_left p.duration.2.2 _

lemma addr (hx : x ∈ s.band l n) : ∃ i ∈ Icc l n, x ∈ s.cell i s.outer := by
  refine Ok.address p.duration.1 ⟨hx.1, hx.2.1, hx.2.2.trans ?_⟩
  rw [Nat.cast_add, Nat.cast_one, stop]
  rarith [p.ok.o, p.ok.period]

lemma tube : s.band l n ⊆ s.tube l n := by
  intro x hx
  refine ⟨hx.1.trans p.ok.outer_hi, hx.2.1, hx.2.2.trans ?_⟩
  rw [Nat.cast_add, Nat.cast_one, stop]
  rarith [p.ok.o, p.ok.period]

lemma last_sub : s.last n ⊆ s.band l n := by
  intro x hx
  refine ⟨hx.1.trans p.ok.inner_outer, ?_, hx.2.2.trans (by rarith [p.ok.o])⟩
  refine (p.ok.time_mono p.duration.1).trans (le_trans ?_ hx.2.1)
  unfold stop
  rarith [p.ok.o]

omit p in
lemma target_map : MapsTo (· + s.jump n) s.target (s.last n) := by
  rintro x ⟨hr, ht, ht'⟩
  constructor
  · rw [sp_add, sp_jump, add_zero]; exact hr
  · beta_reduce
    rw [Pi.add_apply, time_jump, stop]
    exact ⟨by rarith [ht], by rarith [ht']⟩

end Pass

structure Pasted (s : Grid) (l n : ℕ) (f : ℕ → X → E) (g : X → E) : Prop where
  reg : ∀ i ∈ Icc l n, Regular s.I (f i)
  paste : s.Paste l n s.outer f g

variable {f f' : ℕ → X → E} {g g' : X → E}

namespace Pass
variable (p : s.Pass l n start h)
include p

lemma pasted (a : s.Field l n f) : ∃ g, s.Pasted l n f g := by
  obtain ⟨g, pg⟩ := p.ok.paste p.ok.outer_lt p.duration.1 a.seam
  exact ⟨g, a.reg, pg⟩

variable (a : s.Pasted l n f g)
include a

omit p in
lemma sub (b : s.Pasted l n f' g') : s.Pasted l n (fun i => f i - f' i) (g - g') :=
  ⟨fun i hi => (a.reg i hi).sub (b.reg i hi),
    fun i hi x hx => (a.paste i hi x hx).sub (b.paste i hi x hx)⟩

lemma nice : High.Nice (s.band l n) g := by
  intro x hx
  obtain ⟨i, hi, hc⟩ := p.addr hx
  have cd := p.ok.nice (a.reg i hi) _ (p.ok.cyl_mem (cell_cyl p.ok.outer_hi hc))
  exact (cd.comp x (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq (a.paste i hi x hc)

lemma single (hi : i ∈ Icc l n) {m P} (hf : full s.J m (f i) ≤ fee h P) :
    Sob (s.cell i s.outer) m g (fee h (1 + P)) := by
  have r := a.reg i hi
  have b := p.ok.sob r p.ok.cylinder_reps m
  have c := (b.shift _ (cell_cyl p.ok.outer_hi)).congr (s.cell_ms ..) (a.paste i hi)
  refine c.mono ((mul_le_mul_of_nonneg_left hf p.fee_vol.nn).trans ?_)
  exact (p.fee_vol.mul (p.tiny.rate P)).le

lemma bound {m P} (hf : s.Budget l n h P m f) :
    Sob (s.band l n) m g (fee h (P+4)) := by
  refine (Sob.cover (Finset.Icc l n) (fun i => s.cell i s.outer)
    (R := fee h (1 + P)) ?_ ?_).mono ?_
  · intro i hi
    have h := Finset.mem_Icc.mp hi
    exact ⟨s.cell_ms .., p.single a h (hf _ h)⟩
  · intro x hx
    obtain ⟨i, hi, hc⟩ := p.addr hx
    exact ⟨i, Finset.mem_Icc.mpr hi, hc⟩
  · exact (p.card.mul (p.tiny.rate _)).pay (by rarith)

lemma point {k C}
    (hf : ∀ i ∈ Icc l n, ∀ x ∈ slab s.J, jnorm k (f i) x ≤ C) :
    ∀ x ∈ s.band l n, jnorm k g x ≤ C := by
  intro x hx
  obtain ⟨i, hi, hc⟩ := p.addr hx
  rw [jnorm_congr (a.paste i hi x hc), jnorm_comp_add_right]
  exact hf i hi _ (p.ok.cyl_mem (cell_cyl p.ok.outer_hi hc))

variable {m N : ℕ} {P : ℝ}

lemma cheap (hf : s.Budget l n h (-((N+4 : ℕ) : ℝ)) m f) :
    High.sob (s.band l n) m g ≤ h ^ N := by
  rw [← fee_decay]
  exact (p.bound a hf).le.trans (p.tiny.mono (by push_cast; rarith))

lemma sharp (hf : ∀ i ∈ Icc l n, s.Sharp h P (N+4) (f i)) :
    ∀ k ≤ N, ∀ x ∈ s.band l n, jnorm k g x ≤ h ^ (-(P+4)-k) := by
  intro k hk x hx
  rw [show -(P+4)-k=-(P+4+k) by rarith]
  exact (p.point a (fun i hi => hf i hi k (by omega)) x hx).trans
    (show fee h (P+k) ≤ fee h (P+4+k) from p.tiny.mono (by rarith))

lemma sharp_type (hf : ∀ i ∈ Icc l n, s.Sharp h P (N+4) (f i)) :
    High.TypeOne (s.band l n) m N h (P+4) g := by
  refine ⟨_, p.nice a, p.sharp a hf, ?_⟩
  rw [sub_self]
  exact Sob.zero.le.trans (pow_nonneg p.tiny.pos.le _)

lemma back (hx : x ∈ s.target) :
    f n =ᶠ[𝓝 x] fun y => g (y + s.jump n) := by
  have h := a.paste n p.final _ (cell_add n (p.ok.target_sub hx))
  filter_upwards [((continuous_id'.add continuous_const).tendsto x).eventually h] with y hy
  exact (by simpa only [Pi.add_apply, add_neg_cancel_right] using hy.symm)

omit a in
lemma last_compact : IsCompact (s.last n) :=
  cyl_compact (p.ok.inner_outer.trans p.ok.outer_hi)

lemma last_nice : High.Nice (s.last n) g := fun _ hx => p.nice a _ (p.last_sub hx)

end Pass

def params (s : Grid) (m start : ℕ) (A P₀ P η Q : ℝ) : High.Params where
  m := m
  A := A
  P₀ := 1 + P₀
  P := P + 4
  C := s.C
  Q := Q
  D := start * s.T
  ε := η
  ρ := s.σ
  d := s.o/4
  r := s.inner
  r₁ := s.middle
  R := s.outer
  c := s.c

structure Broadcast (s : Grid) (m l n start : ℕ) (h P₀ P η Q : ℝ)
    (G : X → Mat4) (c : Chain E) where
  a : X → Mat4
  b : X → High.Lower E
  u : X → E
  f : X → E
  pa : s.Pasted l n c.a a
  pb : s.Pasted l n c.b b
  pu : s.Pasted l n c.u u
  pf : s.Pasted l n c.f f
  pass : s.Pass l n start h
  rays : s.Rays l n G h η Q
  train : s.Train m l n h P₀ P G c

namespace Broadcast

variable {m : ℕ} {P₀ P η Q : ℝ} {G : X → Mat4} {c : Chain E}
  (b : s.Broadcast m l n start h P₀ P η Q G c)

def window : High.Window E where
  h := h
  s := s.beginTime l
  t := s.stop n
  g := G
  a := b.a
  b := b.b
  u := b.u
  f := b.f

lemma equation (hx : x ∈ s.band l n) :
    (b.a x).IsSymm ∧
    wavePrincipal (b.a x) b.u x = b.b x (b.u x, grad b.u x) + b.f x := by
  obtain ⟨i, hi, hc⟩ := b.pass.addr hx
  have hs := b.pass.ok.cyl_mem (cell_cyl b.pass.ok.outer_hi hc)
  have hu := b.pu.paste i hi x hc
  rw [(b.pa.paste i hi x hc).eq_of_nhds, (b.pb.paste i hi x hc).eq_of_nhds,
    (b.pf.paste i hi x hc).eq_of_nhds,
    grad_congr hu, hu.eq_of_nhds, grad_translate,
    wavePrincipal_congr _ hu, wavePrincipal_translate]
  exact ⟨(b.train.cells i hi).symm _ hs, (b.train.cells i hi).equation _ hs⟩

lemma close (hx : x ∈ s.band l n) :
    jnorm 1 (fun y => b.a y - (G y)⁻¹) x ≤ h ^ s.σ := by
  obtain ⟨i, hi, hc⟩ := b.pass.addr hx
  let err (z) := c.a i z - (G (z + s.jump i))⁻¹
  have e : (fun y => b.a y - (G y)⁻¹) =ᶠ[𝓝 x] fun y => err (y + -s.jump i) := by
    filter_upwards [b.pa.paste i hi x hc] with y hy
    rw [hy]
    simp only [err, neg_add_cancel_right]
  rw [jnorm_congr e, jnorm_comp_add_right]
  exact (b.train.cells i hi).close _ (cell_cyl b.pass.ok.outer_hi hc)

variable {A : ℝ}
local notation "q" => s.params m start A P₀ P η Q

lemma initial_sub : b.window.initial q ⊆ s.cell l s.outer := by
  change High.cyl s.outer (l*s.T) (l*s.T + s.o/4) ⊆ _
  intro x hx
  refine ⟨hx.1, hx.2.1, hx.2.2.trans ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  rarith [b.pass.ok.o, b.pass.ok.period]

lemma good : b.window.Good q s.bounds where
  h := ⟨b.pass.tiny.pos, b.pass.tiny.lt_one⟩
  length := b.pass.length
  regular _ hx := (b.rays.base _ (b.pass.tube hx)).1
  range _ hx := (b.rays.base _ (b.pass.tube hx)).2.1
  low_g _ hx := (b.rays.base _ (b.pass.tube hx)).2.2
  test := b.rays.test.mono b.pass.tube
  out _ hx := b.rays.out _ b.pass.ok.middle_range _ (b.pass.tube hx)
  nice_a := b.pass.nice b.pa
  nice_b := b.pass.nice b.pb
  nice_u := b.pass.nice b.pu
  nice_f := b.pass.nice b.pf
  sym _ hx := (b.equation hx).1
  pde _ hx := (b.equation hx).2
  low_a := b.pass.point b.pa fun i hi => (b.train.cells i hi).low_a
  low_b := b.pass.point b.pb fun i hi => (b.train.cells i hi).low_b
  close _ hx := b.close hx
  bound := (b.pass.bound b.pu fun i hi => (b.train.cells i hi).bound).le
  init := ((b.pass.single b.pu b.pass.first b.train.init).subset b.initial_sub).le

variable {N k : ℕ}

lemma rough (r : s.Rough m l n h P (N+4) c) : b.window.RoughCase q N :=
  ⟨(b.pass.bound b.pa r.a).le, (b.pass.bound b.pb r.b).le,
    b.pass.cheap b.pu r.u, b.pass.cheap b.pf r.f⟩

lemma typed {a₀} (r : s.Typed m l n h P (N+4) c a₀) : b.window.TypeCase q N := by
  obtain ⟨_, z⟩ := b.pass.pasted r.model
  exact ⟨⟨_, b.pass.nice z, b.pass.sharp z r.a, b.pass.cheap (Pass.sub b.pa z) r.err⟩,
    b.pass.sharp_type b.pb r.b, b.pass.sharp_type b.pf r.f⟩

lemma rough_back (r : High.sob (b.window.target q) m b.u ≤ h ^ A) :
    Sob s.target m (c.u n) (fee h (-A)) := by
  rw [fee_neg]
  have a := (Sob.fromNice (b.pass.last_nice b.pu) b.pass.last_compact m).mono r
  exact (a.shift _ Pass.target_map).congr b.pass.ok.target_compact.measurableSet
    (fun _ hx => b.pass.back b.pu hx)

lemma typed_back (r : b.window.Descends q k) :
    ∃ v : X → E, ContDiff ℝ ∞ v ∧
      (∀ d ≤ k, ∀ x, jnorm d v x ≤ fee h (P + 20 + (1+η)*d)) ∧
      Sob s.target m (c.u n - v) (fee h (-A)) := by
  obtain ⟨v, cv, sharp, err⟩ := r
  refine ⟨fun x => v (x + s.jump n), cv.comp (contDiff_id.add contDiff_const), ?_, ?_⟩
  · intro d hd x
    rw [jnorm_comp_add_right]
    refine (sharp d hd _).trans ?_
    exact Real.rpow_le_rpow_of_exponent_ge b.pass.tiny.pos b.pass.tiny.lt_one.le
      (by change -(P+20+(1+η)*d) ≤ -(P+4)-10-(1+η)*d; rarith)
  · rw [fee_neg]
    have nice : High.Nice (s.last n) (b.u - v) :=
      fun _ hx => (b.pass.last_nice b.pu _ hx).sub cv.contDiffAt
    have a := (Sob.fromNice nice b.pass.last_compact m).mono err
    exact (a.shift _ Pass.target_map).congr b.pass.ok.target_compact.measurableSet
      (fun _ hx => (b.pass.back b.pu hx).sub .rfl)

end Broadcast

variable (E)

/-- Eventual applicability: fix the grid and the field space. Then there is
just a lower threshold on the energy level, after which the further
parameters can be chosen in the order specified by `Scanner`. -/
public theorem Ok.scanner [High.Theory] [FiniteDimensional ℝ E] (v : s.Ok) :
    ∀ᶠ m in atTop, s.Scanner E m := by
  obtain ⟨m₀, supp⟩ := High.suppression E s.bounds v.ref_ok
  filter_upwards [eventually_ge_atTop m₀] with m hm
  intro A hA P₀ h₀
  let lower := A + (1 + P₀) + 10 + 100 * s.C + 100 / s.κ
  obtain ⟨start, hs⟩ := exists_nat_gt (max 2 (lower / s.T))
  have hs' : 2 ≤ start := by exact_mod_cast (lt_of_le_of_lt (le_max_left ..) hs).le
  refine ⟨start, hs', ?_⟩
  intro P hP η hη Q hQ k
  have good : (s.params m start A P₀ P η Q).Good s.bounds := {
    A := hA
    P₀ := add_pos zero_lt_one h₀
    P := add_pos hP (by norm_num)
    C := v.duration
    Q := hQ
    D := (div_le_iff₀ v.T_pos).mp ((le_max_right ..).trans hs.le)
    ε := hη
    ρ := v.proximity
    d := div_pos v.o (by norm_num)
    r := v.inner_pos
    r₁ := v.inner_middle
    R := v.middle_outer
    c := v.speed }
  obtain ⟨N, δ, hδ, result⟩ := supp _ good hm k
  refine ⟨N+4, ?_⟩
  filter_upwards [tiny, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    bill (show (0:ℝ) ≤ start+1 by positivity),
    bill (Real.sqrt_nonneg (volume.real s.J))] with h t small hs hv
  intro l n G c dur rays train
  have pass : s.Pass l n start h := ⟨v, t, hs', dur, hs, hv⟩
  obtain ⟨_, pa⟩ := pass.pasted train.a
  obtain ⟨_, pb⟩ := pass.pasted train.b
  obtain ⟨_, pu⟩ := pass.pasted train.u
  obtain ⟨_, pf⟩ := pass.pasted train.f
  let b : s.Broadcast m l n start h P₀ P η Q G c :=
    ⟨_, _, _, _, pa, pb, pu, pf, pass, rays, train⟩
  obtain ⟨typed, rough⟩ := result b.window small b.good
  exact ⟨fun _ r => b.typed_back (typed (b.typed r)),
    fun r => b.rough_back (rough (b.rough r))⟩

end Grid

public lemma decay {e : ℝ} (he : 0 < e) :
    Tendsto (fun h : ℝ => h ^ e) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [Real.zero_rpow he.ne'] using t.rpow_const (.inr he.le)

/-! ## The geometry gives the one-cycle domain of dependence

For a cycle satisfying the geometric hypothesis, at small scale the dot
speed on the boundary of the core disk still has a strictly positive
lower bound. Thus the core is preserved in backward propagation.
-/

namespace Grid

variable {s : Grid} {l n i : ℕ} {h : ℝ} {x : X}

@[expose] public def Outward (s : Grid) (h : ℝ) : Prop :=
  ∀ {l n i g η Q} {a : X → Mat4},
    s.Rays l n g h η Q → i ∈ Icc l n → s.Close g h i a →
    (∀ x ∈ slab s.J, Sliced (a x)⁻¹) →
    ∀ x ∈ s.core, 0 < x 0 → PastStep (fun y => (a y)⁻¹) s.core x

lemma dot_tx (x : Y) (v : X) : tx 0 x ⬝ᵥ v = x ⬝ᵥ sp v := by
  rw [dotProduct, Fin.sum_univ_succ, tx_zero, zero_mul, zero_add]
  simp only [tx_succ]
  rfl

lemma dot_ham {x : Y} {g : Mat4} (hx : x ≠ 0) (hg : Sliced g) :
    x ⬝ᵥ Bichar.vel g x = Bichar.ham g x := by
  rw [Bichar.vel, ← dot_tx]
  exact (hg.speedData_tx 0 hx).minVel_dot

lemma ham_le {v : X} {g : Mat4} (hg : Sliced g) (hv : 0 < v 0)
    (hb : bil g v v < 0) (x : Y) :
    Bichar.ham g x * v 0 ≤ x ⬝ᵥ sp v := by
  rw [← dot_tx]
  exact hg.minSpeed_le _ (hg.causal_iff.mpr ⟨hb.le, hv.le⟩)

namespace Ok
open SmoothBranching.Extensions
variable (v : s.Ok)
include v

omit v in
lemma uniform {E F : Type} [MetricSpace E] [MetricSpace F] {K : Set E}
    (hk : IsCompact K) (f : E → F) (c : ∀ x ∈ K, ContinuousAt f x) {ε} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, dist x y < δ → dist (f x) (f y) < ε := by
  obtain ⟨δ, hd, h⟩ := Metric.mem_uniformity_dist.mp
    (hk.uniformContinuousAt_of_continuousAt f c (Metric.dist_mem_uniformity he))
  exact ⟨δ, hd, fun _ hx _ hy => h hy hx⟩

lemma margin :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ g ∈ s.ref, ∀ y : Y, rad y ≤ 0.131 →
    s.c ≤ Bichar.ham g y → ∀ a, dist a g⁻¹ ≤ h ^ s.σ → s.c/2 < Bichar.ham a⁻¹ y := by
  have inv : ∀ g ∈ s.ref, g⁻¹⁻¹ = g := fun g hg =>
    Matrix.nonsing_inv_nonsing_inv _ (v.ref_ok.sliced g hg).toLorentz.det_ne.isUnit
  let f (z : Mat4 × Y) := Bichar.ham z.1⁻¹ z.2
  have cont (z : Mat4 × Y) (hz : Sliced z.1⁻¹) : ContinuousAt f z := by
    have ia : ContinuousAt (fun z : Mat4 × Y => z.1⁻¹) z :=
      continuousAt_fst.matrix_inv (dual_lorentz hz).det_ne
    have p : Continuous (fun y : Mat4 × Y => tx 0 y.2) :=
      continuous_const.tx continuous_snd
    have e := ia.tendsto.minSpeed tendsto_const_nhds (p.tendsto z) hz.speedMetric
    exact e
  have K : IsCompact ((fun g => g⁻¹) '' s.ref) :=
    v.ref_ok.compact.image_of_continuousOn fun _ hg =>
      (continuousAt_id.matrix_inv (v.ref_ok.sliced _ hg).toLorentz.det_ne).continuousWithinAt
  obtain ⟨δ, hδ, near⟩ := uniform (K.prod (isCompact_rad_le 0.131)) f
      (by rintro ⟨_,y⟩ ⟨⟨g,hg,rfl⟩,-⟩
          exact cont _ (by dsimp; rw [inv g hg]; exact v.ref_ok.sliced _ hg))
      (half_pos v.speed)
  filter_upwards [(decay v.proximity).eventually (gt_mem_nhds hδ)] with h ht
  intro g hg y hy hc a ha
  have hd : dist (g⁻¹, y) (a,y) < δ := by
    rw [Prod.dist_eq]
    exact max_lt ((dist_comm _ _).trans_lt (ha.trans_lt ht)) (by simpa)
  have hm : dist (Bichar.ham g⁻¹⁻¹ y) (Bichar.ham a⁻¹ y) < s.c/2 :=
    near (g⁻¹,y) ⟨⟨g,hg,rfl⟩, hy⟩ (a,y) hd
  rw [inv g hg, Real.dist_eq] at hm
  rarith [hc, (abs_lt.mp hm).2]

omit v in
lemma shrink {y z : Y} {r b : ℝ} (hr : 0 < r) (hy : rad y ≤ r)
    (hd : rad y = r → r*b < y ⬝ᵥ z) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), rad (y - h • z) ≤ r - h*b := by
  have t : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have c : Tendsto (fun h => r - h*b) (𝓝[>] 0) (𝓝 r) := by
    simpa using tendsto_const_nhds (x := r) |>.sub (t.mul_const b)
  rcases lt_or_eq_of_le hy with lt|eq
  · have u : Tendsto (fun h => y - h • z) (𝓝[>] (0:ℝ)) (𝓝 y) := by
      simpa using tendsto_const_nhds (x := y) |>.sub (t.smul_const z)
    exact (((continuous_rad.tendsto y).comp u).eventually_lt c lt).mono fun _ e => e.le
  · have lim : Tendsto (fun h => h*(z ⬝ᵥ z - b^2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using t.mul_const (z ⬝ᵥ z - b^2)
    have k : 0 < 2*(y ⬝ᵥ z - r*b) := by rarith [hd eq]
    filter_upwards [self_mem_nhdsWithin, lim.eventually (gt_mem_nhds k),
      c.eventually (lt_mem_nhds hr)] with h hh e pos
    apply (sq_le_sq₀ (rad_nonneg _) pos.le).mp
    rw [rad_sq, dotProduct_sub, sub_dotProduct, sub_dotProduct]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm z y, ← rad_sq y, eq]
    change 0 < h at hh
    rarith [hh * e]

lemma past {m : X → Mat4} (hx : x ∈ s.core) (ht : 0 < x 0)
    (hs : Sliced (m x))
    (ham : rad (sp x) = s.radius (x 0) → s.c/2 < Bichar.ham (m x) (sp x)) :
    PastStep m s.core x := by
  intro z hz hb
  let r := s.radius (x 0)
  let k := 8*s.δ/s.T
  have rr := v.radius_bounds hx.1
  have pos : 0 < r := radii.1.trans_le rr.1
  have le : r ≤ 1 := rr.2.trans (by rarith [radii])
  have hd (he : rad (sp x) = r) : r * (k * z 0) < sp x ⬝ᵥ sp z := by
    have q : r * k ≤ s.c / 2 := by
      have a : k ≤ s.c / 2 := v.slope
      rarith [le * v.speed, pos * a]
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right (q.trans_lt (ham he)) hz).trans_le (ham_le hs hz hb _)
  have t : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have t' : Tendsto (fun h => h * z 0) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using t.mul_const (z 0)
  filter_upwards [self_mem_nhdsWithin, t'.eventually (gt_mem_nhds ht),
    shrink pos hx.2 hd] with h hh ht hr
  have time : (x - h • z) 0 = x 0 - h*z 0 := rfl
  constructor
  · rw [time]
    exact ⟨sub_nonneg.mpr ht.le, (sub_le_self _ (mul_pos hh hz).le).trans hx.1.2⟩
  · have e : s.radius (x 0 - h*z 0) = r - h*(k*z 0) := by
      unfold r k Spec.radius
      rarith
    rw [sp_sub, sp_smul, time, e]
    exact hr

public lemma outward : ∀ᶠ h in 𝓝[>] (0:ℝ), s.Outward h := by
  filter_upwards [v.margin] with h margin
  intro l n i g η Q a rays hi close sliced x hx ht
  have hc : x ∈ s.cylinder := v.foot_cyl (v.core_sub hx)
  apply v.past hx ht (sliced x (v.cyl_mem hc))
  intro eq
  have ne : sp x ≠ 0 := rad_pos_iff.mp
    (eq.symm ▸ radii.1.trans (v.radius_lo ht.le))
  have mem := v.add_mem hi hc
  have out := rays.out _ (v.radius_bounds hx.1) _ mem
  rw [sp_add, sp_jump, add_zero] at out
  have gmem := (rays.base _ mem).2.1
  refine margin _ gmem _ hc.1 ?_ (a x) ?_
  · rw [← dot_ham ne (v.ref_ok.sliced _ gmem)]
    exact out eq _ ne
  · rw [dist_eq_norm]
    exact (norm_le_jnorm 1 (fun y => a y - (g (y + s.jump i))⁻¹) x).trans (close x hc)

end Ok

public lemma Outward.out {g : X → Mat4} {η Q} (o : s.Outward h)
    (v : s.Ok) (rays : s.Rays l n g h η Q) (hi : i ∈ Icc l n)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Op E} {m P} (gL : Good s.toSpec L m P) (close : s.Close g h i L.a) :
    Out s.toSpec L :=
  o rays hi close fun _ hx => gL.sliced v.toValid hx

end Grid

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Run
