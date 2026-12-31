module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode.DimeMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorRGeometryOrthogonal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Label
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Scale regime, launch frame, and metric estimates

First file of the implementation (after the arithmetic utilities).

Here we choose our regime (with the threshold bookkeeping needed
for `Lode.small`) and set up arithmetic for all of its comparisons.
Roughly: in addition to the regime of `Lode.Ready`, the round
service is available and the grain is tiny compared to its constants.
We then set up a reference frame at the launch point, describe its relation
to launch coordinates, and estimate the background against a diagonal model
in this frame.

Compare ADS rgeo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix
open DSL Geod Filter Set ZoomCalc.BigZ
set_option linter.unusedSectionVars false -- uniform contract hypotheses internally

variable [Zoom]

/-- Lipschitz constant to cover the fixed real cutoff as well.
Used only to choose the payer constant. -/
def Covers (C : ℝ) : Prop :=
  ∀ x y, |Real.smoothTransition x - Real.smoothTransition y| ≤ C * |x - y|

/-- Reserves constant `C`. All losses depending just on absolute
or service constants are charged to its powers. -/
structure Fee where
  m : K
  E : K
  β : ℝ
  C : K
  U : K
  floor : 1 ≤ U
  cover : U ≤ C
  ten : 10 ≤ C
  coin : ExactPrice 0 C
  lip (x y : K) :
    |K.smoothTransition x - K.smoothTransition y| ≤ C * |x - y|

/-- Padding in the grain threshold to suppress irrelevant constants. -/
def reserve : ℕ := 1000000000000

structure Purse (f : Fee) (B : Bay K) : Prop extends Temper B f.β where
  small_e : B.e ≤ (f.C ^ reserve)⁻¹

/-- Full regime for one cap, including access to service
with bound `U`. -/
structure Gate (f : Fee) (B : Bay K) (g : Background K) (c : Conduit K) (w : ℝ) :
    Prop extends Purse f B where
  setup : Ready ⟨B, g, c⟩ f.m f.E f.β w
  service : Round.Service f.U f.m B.s f.E g

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ}
  (h : Gate f B g c w)
include h

lemma profile : Round.Profile f.m B.s f.E g := h.setup.profile
lemma wall : c.Good B := h.setup.wall
lemma base : f.β ≤ w := h.setup.base
lemma metric : UniformZ w g := h.setup.metric

end Gate

omit [Zoom] in
lemma choose_covers (z : ℝ) : ∃ C, 10 ≤ C ∧ z ≤ C ∧ Covers C := by
  have smooth : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (smooth.continuous_deriv le_rfl).continuousOn
  obtain ⟨C, ten, hz, bC⟩ : ∃ C : ℝ, 10 ≤ C ∧ z ≤ C ∧ b ≤ C :=
    ⟨max 10 (max z b), by simp⟩
  refine ⟨C, ten, hz, fun x y => convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => smooth.differentiable (by simp) _) ?_ (mem_univ y) (mem_univ x)⟩
  intro t _
  by_cases ht : t ∈ Icc 0 1
  · exact (hb _ ht).trans bC
  obtain ⟨k, eq⟩ : ∃ k, Real.smoothTransition =ᶠ[nhds t] fun _ => k := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with l | r
    · exact ⟨0, (eventually_lt_nhds l).mono fun _ h => Real.smoothTransition.zero_of_nonpos h.le⟩
    · exact ⟨1, (eventually_gt_nhds r).mono fun _ h => Real.smoothTransition.one_of_one_le h.le⟩
  rw [eq.deriv_eq, deriv_const, norm_zero]
  linarith only [ten]

def Admit (f : Fee) (p : K) : Prop :=
  ∀ {S : Shell K} {w}, Ready S f.m f.E f.β w → S.bay.p = p → Gate f S.bay S.g S.wall w

/-- It suffices to work with one fee schedule throughout,
and gates on each cap used. -/
@[instance_reducible] def reduce [RoundTheory] (L : Firebox)
    (fire : ∀ [Zoom] (f : Fee) (p : K), Admit f p → Firing L p f.m f.E f.β) : Lode := by
  refine ⟨L, ?_⟩
  obtain ⟨U, d, h⟩ := RoundTheory.offer
  obtain ⟨C, ten, hU, lip⟩ := choose_covers U
  have pos : 0 < C := lt_of_lt_of_le (by norm_num) ten
  refine ⟨((C ^ reserve)⁻¹) ^ 2, by positivity, fun p _ hp => ⟨d, h.pos, ?_⟩⟩
  intro _ m hm E β
  have mono : Monotone K.real :=
    fun _ _ e => (Reads.real _).le (Reads.real _) (.of_forall e)
  let f : Fee :=
    { m, E, β, C := K.real C, U := K.real U
      floor := by simpa using mono h.one_le
      cover := mono hU
      ten := by simpa only [map_ofNat] using mono ten
      coin := .real pos.ne'
      lip := fun x y =>
        ((Reads.rep x).smoothTransition.sub (Reads.rep y).smoothTransition).abs.le
          ((Reads.real C).mul ((Reads.rep x).sub (Reads.rep y)).abs) (.of_forall (lip _ _)) }
  apply fire f
  intro S w ready eq
  refine ⟨⟨ready.temper, ?_⟩, ready, h.service hm ready.profile⟩
  have cf : 0 < f.C := lt_of_lt_of_le (by norm_num) f.ten
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [ready.temper.ee, eq]
  simpa using mono hp

/-! ## Currency

Think in terms of powers of the following independent units:
`10`, `C/10`, `1/(C^reserve e)`, `p^100/s`, each ≥1.
The regime is extremely roomy: e beats any modest power of C
and s beats modest powers of p. So for example in our bounds we
can think of `C ^ 1000` as a mere constant, `C ^ 1000 * e` as small,
`C ^ 1000 * s / p ^ 10` as a spin-order error, etc.
Costs are charged via `pay`, using the tariff here; see `Dime`.
-/
open Dime

lemma Fee.pos (f : Fee) : 0 < f.C := lt_of_lt_of_le (by norm_num) f.ten

namespace Purse
variable {f : Fee} {B : Bay K} (h : Purse f B)

def ic : Grade := ⟨1, 0, 0, 0, 1⟩
def iy : Grade := ⟨0, 1, 0, 0, 0⟩
def iz : Grade := ⟨0, 0, 1, 0, 0⟩
def iw : Grade := ⟨0, 0, 0, 1, 0⟩

def ie := -(ic.times reserve + iy)
def ip := ie.times 2
def ih := ie + ip
def spin := ip.times 100 + -iz

def board (r : K) (hr : 1 ≤ r) : Board where
  x := f.C / 10
  y := (f.C ^ reserve)⁻¹ / B.e
  z := B.p ^ 100 / B.s
  w := r
  x1 := (one_le_div (by norm_num)).mpr f.ten
  y1 := (one_le_div h.e).mpr h.small_e
  z1 := (one_le_div h.s).mpr h.small
  w1 := hr

structure Tariff (b : Board) (f : Fee) (B : Bay K) : Prop where
  c : b.tick ic = f.C
  e : b.tick ie = B.e
  p : b.tick ip = B.p
  h : b.tick ih = B.h
  s : b.tick spin = B.s
  U : |f.U| ≤ f.C
  lo : 1 ≤ f.U

lemma tick_i (b : Board) : b.tick ic = b.x * 10 ∧ b.tick iy = b.y ∧
    b.tick iz = b.z ∧ b.tick iw = b.w := by
  have one : (1 : Zed).val = 1 := rfl
  simp [Board.tick, ic, iy, iz, iw, one, Zed.val_zero]

lemma tariff (r : K) (hr : 1 ≤ r) : Tariff (h.board r hr) f B := by
  let b := h.board r hr
  change Tariff b f B
  obtain ⟨cx, cy, cz, _⟩ := tick_i b
  have c : b.tick ic = f.C := cx.trans (div_mul_cancel₀ _ (by norm_num))
  have e : b.tick ie = B.e := by
    rw [ie, b.neg, b.add, b.times, c, cy]
    change (_ * ((f.C ^ reserve)⁻¹ / B.e))⁻¹ = _
    rw [← mul_div_assoc, mul_inv_cancel₀ (pow_pos f.pos _).ne', one_div, inv_inv]
  have p : b.tick ip = B.p := by rw [ip, b.times, e, h.ee]
  refine ⟨c, e, p, ?_, ?_, ?_, f.floor⟩
  · rw [ih, b.add, e, p, Bay.h]
  · rw [spin, b.add, b.times, b.neg, p, cz]
    change _ * (B.p ^ 100 / B.s)⁻¹ = _
    rw [inv_div, mul_comm, div_mul_cancel₀ _ (pow_pos h.p _).ne']
  · rw [abs_of_nonneg (zero_le_one.trans f.floor)]
    exact f.cover

def cash := h.board 1 le_rfl
lemma coins : Tariff h.cash f B := h.tariff 1 le_rfl

end Purse

/-- Use the currency attached to a purse (or gate). -/
scoped syntax &"pay " term:arg (" [" term,* "]")? : tactic
macro_rules
| `(tactic| pay $h $[[$hs,*]]?) =>
  let args := hs.map (·.getElems) |>.getD #[]
  `(tactic| dime ($h).cash [($h).coins, $args,*])

/-! ## A few cost helpers -/

attribute [dime_expand] Geod.bil put y J rp wind Bay.r Bay.R Round.spin
attribute [dime_expand] KerrK.square

attribute [local instance low] Pouch.group Pouch.moduleK Pouch.price Pouch.arc Pouch.cart

variable {X Y : Type} [Pouch X] [Pouch Y]
  {x : X} {p q : K}

namespace Cost

lemma as_germ {f : X → Y} (g : X → Y) (h : Cost x g p) (e : g =ᶠ[nhdsZ x] f) : Cost x f p :=
  h.congr e

lemma as_eq {f : X → Y} (g : X → Y) (h : Cost x g p) (e : ∀ y, f y = g y) : Cost x f p :=
  (funext e).symm ▸ h

lemma model {f f₀ : X → Y} (g : X → Y) (h : Cost x (fun y => f y - g y) p)
    (e : ∀ y, g y = f₀ y) :
    Cost x (fun y => f y - f₀ y) p :=
  funext e ▸ h

variable [GenericTheory]

lemma abs {f : X → K} (h : Cost x f p) : |f x| ≤ p := by
  rw [← Cart.size_k]
  exact h.val

end Cost

lemma abs_model {a c : K} (b : K) (h : |a - b| ≤ p) (e : b = c) : |a - c| ≤ p := e ▸ h
lemma size_model {a c : X} (b : X) (h : size (a - b) ≤ p) (e : b = c) : size (a - c) ≤ p := e ▸ h

variable [GenericTheory] [ArcTheory]

namespace Dime.Paid

variable {b : Board} {i j k l : Grade} {m n : ℕ}

@[dime_rule] lemma sign (c : Bool) :
    Paid b x (fun _ => (bitSign c : K)) 0 := by
  cases c
  · exact one ..
  · exact (one ..).neg

@[dime_rule] lemma eye : Paid b x (fun _ => (1 : Matrix (Fin m) (Fin m) K)) 0 := by
  apply Cost.const
  rw [b.zero]
  refine size_matrix_le zero_le_one fun a d => ?_
  rw [Cart.size_k, Matrix.one_apply]
  split <;> norm_num

@[dime_rule] lemma outer {f : X → Fin m → K} {g : X → Fin n → K}
    (h : Paid b x f i) (h' : Paid b x g j) :
    Paid b x (fun y => Matrix.vecMulVec (f y) (g y)) (i + j + 3) := by
  refine (Cost.matrix (b.pos (i + j)).le fun a d => ((h.apply a).mul (h'.apply d)).cost).mono ?_
  rw [b.add (i + j), show b.tick 3 = 1000 from (b.decade 3).trans (by norm_num)]
  karith [b.pos (i + j)]

@[dime_rule diff] lemma outerDiff {f f' : X → Fin m → K} {g g' : X → Fin n → K}
    (h : Paid b x (fun y => f y - f' y) i)
    (h' : Paid b x (fun y => g y - g' y) j)
    (f₀ : Paid b x f' k) (g₀ : Paid b x g' l) :
    Paid b x (fun y => Matrix.vecMulVec (f y) (g y) -
      Matrix.vecMulVec (f' y) (g' y)) (spread i j k l) := by
  refine ((h.outer g₀).add ((h.first f₀).outer h')).congr ?_
  exact Eventually.of_forall fun y => Matrix.ext fun a d => by
    change (f y a - f' y a) * g' y d + f y a * (g y d - g' y d) =
      f y a * g y d - f' y a * g' y d
    ring

variable (B : Bay K)

@[dime_rule] lemma orient {f : X → V4 K} (h : Paid b x f i) :
    Paid b x (fun y => B.orient (f y)) (i + 1) := by
  refine (Cost.pi (b.pos i).le ?_).mono ?_
  · intro a
    unfold Bay.orient
    split
    · fin_cases a
      exact (h.apply 0).neg
      exact h.apply 1
      exact (h.apply 2).neg
      exact (h.apply 3).neg
    exact h.apply a
  rw [b.add, b.one]
  karith [b.pos i]

@[dime_rule diff] lemma orientDiff {f g : X → V4 K}
    (h : Paid b x (fun y => f y - g y) i) :
    Paid b x (fun y => B.orient (f y) - B.orient (g y)) (i + 1) := by
  refine (h.orient B).congr (.of_forall fun y => ?_)
  rw [eq_sub_iff_add_eq, ← B.orient_add, sub_add_cancel]

end Dime.Paid

/-! ### Determinants -/
namespace Cost

lemma finset_sum {ι : Type} (s : Finset ι) (f : ι → X → Y) (h : ∀ i, Cost x (f i) p) :
    Cost x (fun y => ∑ i ∈ s, f i y) (s.card * p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
             exact const (Cart.size_zero.le)
  | @insert i s ni ih =>
    simp only [Finset.sum_insert ni, Finset.card_insert_of_notMem ni, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    rw [add_comm (_ * p)]
    exact (h i).add ih

lemma prod {ι : Type} (s : Finset ι) (f : ι → X → K) (h : ∀ i, Cost x (f i) p) :
    Cost x (fun y => ∏ i ∈ s, f i y) (p ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    exact const (by rw [Cart.size_k, abs_one])
  | @insert i s ni ih =>
    simp only [Finset.prod_insert ni, Finset.card_insert_of_notMem ni, pow_succ']
    exact (h i).mul ih

lemma prod_diff {ι : Type} (s : Finset ι) (f g : ι → X → K)
    (hf : ∀ i, Cost x (f i) p)
    (hg : ∀ i, Cost x (g i) p)
    (hd : ∀ i, Cost x (fun y => f i y - g i y) q) :
    Cost x (fun y => (∏ i ∈ s, f i y) - ∏ i ∈ s, g i y) (s.card * p ^ (s.card - 1) * q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul, sub_self]
    exact const Cart.size_zero.le
  | @insert i s ni ih =>
    simp only [Finset.prod_insert ni, Finset.card_insert_of_notMem ni,
      Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have h := ((hf i).mul ih).add ((hd i).mul (prod s g hg))
    refine (h.mono ?_).congr (.of_forall fun y => by beta_reduce; ring)
    apply le_of_eq
    cases s.card with
    | zero => simp
    | succ => rw [Nat.succ_sub_one, pow_succ]; ring

lemma sign {f : X → K} (σ : ℤˣ) (h : Cost x f p) :
    Cost x (fun y => σ • f y) p := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa only [one_smul]
  · simpa [Units.smul_def] using h.neg

variable {n : ℕ} {f g : X → Matrix (Fin n) (Fin n) K}

lemma det (h : Cost x f p) : Cost x (fun y => (f y).det) (n.factorial * p ^ n) := by
  simp only [Matrix.det_apply]
  simpa [Fintype.card_perm] using finset_sum Finset.univ _ (fun σ : Equiv.Perm (Fin n) =>
    sign (Equiv.Perm.sign σ)
      (prod Finset.univ _ fun i => (h.row (σ i)).apply i))

lemma det_diff (hf : Cost x f p) (hg : Cost x g p) (hd : Cost x (fun y => f y - g y) q) :
    Cost x (fun y => (f y).det - (g y).det) (n.factorial * (n * p ^ (n - 1) * q)) := by
  simp only [Matrix.det_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  simpa [Fintype.card_perm] using finset_sum Finset.univ _ (fun σ : Equiv.Perm (Fin n) =>
    sign (Equiv.Perm.sign σ) (prod_diff Finset.univ _ _
      (fun i => (hf.row (σ i)).apply i)
      (fun i => (hg.row (σ i)).apply i)
      (fun i => (hd.row (σ i)).apply i)))

end Cost
namespace Dime.Paid
variable {b : Board} {i j : Grade} {n : ℕ} {f g : X → Matrix (Fin n) (Fin n) K}

@[dime_rule] lemma det (h : Paid b x f i) (d : (decide (n ≤ 5) && decide (n.factorial ≤ 1000)) = true) :
    Paid b x (fun y => (f y).det) (3 + i.times n) := by
  refine h.cost.det.mono ?_
  rw [b.add, b.times, show b.tick 3 = 1000 from (b.decade 3).trans (by norm_num)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (b.pos _).le _)
  exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp d).2

@[dime_rule diff] lemma detDiff (h : Paid b x (fun y => f y - g y) i) (hg : Paid b x g j)
    (d : (decide (n ≤ 5) && decide (n.factorial * n ≤ 1000)) = true) :
    Paid b x (fun y => (f y).det - (g y).det) (3 + (i.both j).times (n - 1) + i) := by
  have bg : b.tick j ≤ b.tick (i.both j) := by karith [b.both i j, b.pos i]
  refine ((h.first hg).cost.det_diff (hg.cost.mono bg) h.cost).mono ?_
  rw [b.add, b.add, b.times, show b.tick 3 = 1000 from (b.decade 3).trans (by norm_num),
    ← mul_assoc, ← mul_assoc (n.factorial : K)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg (b.pos _).le _)) (b.pos _).le
  exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.mp d).2

end Dime.Paid

/-! ## The launch axes

We use an orthonormal reference frame at the launch point: Euclidean
orthonormal, not with respect to the background metric.
In the cap orientation these are

* time E;
* radial D;
* aiming A along the prescribed unit heading;
* meridian H (along the impact variation).
-/

end

open Ultra ZoomCalc DSL Geod AxK Filter Set ZoomCalc.BigZ
open ZoomCalc.Cart (size)
open scoped Matrix

section
open scoped Dime
variable {T : Type} [Field T] (B : Bay T) (o : Tools T) (l : Launch T)

@[dime_expand] def seat (t : T) (z : V2 T) (u : T) :=
  B.orient ![t, z 0, z 1, u]

@[dime_expand] def sign : T := bitSign B.south

@[dime_expand] def impact := B.p * l 2
def secant := o.rt (1 + impact B l ^ 2)

@[dime_expand] def E₀ := seat B 1 0 0
@[dime_expand] def D₀ :=
  seat B 0 ((impact B l / secant B o l) • J (omega o (l 1))) (1 / secant B o l)
@[dime_expand] def A₀ := seat B 0 (omega o (l 1)) 0
@[dime_expand] def H₀ :=
  seat B 0 ((1 / secant B o l) • J (omega o (l 1))) (-(impact B l / secant B o l))

/-- Sweeping factor in the radial launch variation (shifting the
actual radial label by one unit turns the front enormously). -/
def curl := impact B l * wind * B.r (l 1) / (secant B o l * (B.s * B.h))

/-- Meridian length per actual unit of impact. -/
@[dime_expand] def span := B.r (l 1) / secant B o l ^ 2

/-- Actual launch tangents along radial and impact labels. -/
@[dime_expand] def row := D₀ B o l - curl B o l • A₀ B o l

@[dime_expand] def meridian := span B o l • H₀ B o l

end

variable [Zoom]
section
variable (B : Bay K) (l : Launch K)

lemma sign_sq : sign B ^ 2 = 1 := by unfold sign bitSign; split <;> norm_num
lemma sign_abs : |sign B| = 1 := by unfold sign bitSign; split <;> norm_num

lemma seat_add (t s : K) (z w : V2 K) (u v : K) :
    seat B t z u + seat B s w v = seat B (t + s) (z + w) (u + v) := by
  unfold seat
  rw [← B.orient_add]
  exact congrArg _ (ext4 rfl rfl rfl rfl)

lemma seat_smul (a t : K) (z : V2 K) (u : K) :
    a • seat B t z u = seat B (a * t) (a • z) (a * u) := by
  unfold seat
  rw [← B.orient_smul]
  exact congrArg _ (ext4 rfl rfl rfl rfl)

lemma seat_eq (t : K) (z : V2 K) (u : K) :
    seat B t z u = ![sign B * t, z 0, sign B * z 1, sign B * u] := by
  simp only [seat, Bay.orient, sign, bitSign]
  split <;> simp

lemma seat_dot (t s : K) (z w : V2 K) (u v : K) :
    seat B t z u ⬝ᵥ seat B s w v = t * s + (z ⬝ᵥ w) + u * v := by
  rw [seat_eq, seat_eq, dot4, dot2]
  simp
  simp_rw [mul_mul_mul_comm (sign B) _ (sign B), ← sq, sign_sq, one_mul]
  abel

lemma sec_sq : secant B gloss l ^ 2 = 1 + impact B l ^ 2 := K.sq_sqrt (by positivity)
lemma sec_ge : 1 ≤ secant B gloss l :=
  le_of_sq_le_sq (by rw [sec_sq]; karith [sq_nonneg (impact B l)]) (K.sqrt_nonneg _)
lemma sec_pos : 0 < secant B gloss l := one_pos.trans_le (sec_ge ..)

lemma E_dt : E₀ B = sign B • dt := by
  simp only [E₀, seat_eq, Pi.zero_apply, mul_zero, mul_one]
  exact ext4 (mul_one _).symm (mul_zero _).symm (mul_zero _).symm (mul_zero _).symm

lemma E_dot (v : V4 K) : E₀ B ⬝ᵥ v = sign B * v 0 := by
  rw [E₀, seat_eq, dot4]; simp

lemma E_time : E₀ B 0 = sign B := by simp [E₀, seat_eq]
lemma D_time : D₀ B gloss l 0 = 0 := by simp [D₀, seat_eq]
lemma A_time : A₀ B gloss l 0 = 0 := by simp [A₀, seat_eq]
lemma H_time : H₀ B gloss l 0 = 0 := by simp [H₀, seat_eq]

lemma E_unit : E₀ B ⬝ᵥ E₀ B = 1 := by rw [E_dot, E_time, ← sq, sign_sq]

lemma A_unit : A₀ B gloss l ⬝ᵥ A₀ B gloss l = 1 := by rw [A₀, seat_dot, omega_dot]; simp

lemma D_unit : D₀ B gloss l ⬝ᵥ D₀ B gloss l = 1 := by
  rw [D₀, seat_dot, smul_dotProduct, dotProduct_smul, J_dot_J, omega_dot, smul_eq_mul, smul_eq_mul]
  have := sec_pos B l
  field_simp
  karith [sec_sq B l]

lemma H_unit : H₀ B gloss l ⬝ᵥ H₀ B gloss l = 1 := by
  rw [H₀, seat_dot, smul_dotProduct, dotProduct_smul, J_dot_J, omega_dot, smul_eq_mul, smul_eq_mul]
  have := sec_pos B l
  field_simp
  karith [sec_sq B l]

lemma DA : D₀ B gloss l ⬝ᵥ A₀ B gloss l = 0 := by
  rw [D₀, A₀, seat_dot, smul_dotProduct, J_dot_self]; simp

lemma AH : A₀ B gloss l ⬝ᵥ H₀ B gloss l = 0 := by
  rw [A₀, H₀, seat_dot, dotProduct_smul, dot_self_J]; simp

lemma DH : D₀ B gloss l ⬝ᵥ H₀ B gloss l = 0 := by
  rw [D₀, H₀, seat_dot, smul_dotProduct, dotProduct_smul, J_dot_J, omega_dot,
    smul_eq_mul, smul_eq_mul]
  ring

/-! ### Launch position -/
lemma foot_y :
    B.p • y (foot gloss l) = impact B l • J (omega gloss (l 1)) := by
  rw [impact, foot, y_put, smul_smul]

lemma foot_sec :
    gloss.secant (B.p • y (foot gloss l)) = secant B gloss l := by
  rw [foot_y, Tools.secant, smul_dotProduct, dotProduct_smul, J_dot_J, omega_dot,
    smul_eq_mul, smul_eq_mul, mul_one, ← sq, secant]

lemma start_seat :
    B.start gloss l = seat B (l 0)
      ((B.r (l 1) / secant B gloss l) • impact B l • J (omega gloss (l 1)))
      (B.r (l 1) / secant B gloss l) := by
  simp only [Bay.start, Bay.cart, Bay.cartesian, foot_sec]
  rw [foot_y]; rfl

lemma start_axes :
    B.start gloss l = l 0 • E₀ B + B.r (l 1) • D₀ B gloss l := by
  rw [start_seat, E₀, D₀, seat_smul, seat_smul, seat_add, mul_one, mul_zero, mul_zero,
    add_zero, smul_zero, zero_add, zero_add, smul_smul, smul_smul,
    div_mul_eq_mul_div, mul_div_assoc, mul_one_div]

lemma radius_eq (v : V4 K) : srad v = gloss.radius v := by
  rw [srad, dotProduct, Fin.sum_univ_three, Tools.radius, sq, sq, sq]
  rfl

lemma start_radius (hr : 0 ≤ B.r (l 1)) : srad (B.start gloss l) = B.r (l 1) :=
  (radius_eq _).trans (B.radius_cart _ hr)

lemma start_dr (hr : 0 < B.r (l 1)) : dr (B.start gloss l) = D₀ B gloss l := by
  rw [dr, start_radius B l hr.le, start_axes]
  have k (i : Fin 4) (hi : E₀ B i = 0) :
      (B.r (l 1))⁻¹ * (l 0 * E₀ B i + B.r (l 1) * D₀ B gloss l i) = D₀ B gloss l i := by
    rw [hi, mul_zero, zero_add, inv_mul_cancel_left₀ hr.ne']
  exact ext4 (D_time ..).symm (k 1 (by simp [E₀, seat_eq]))
    (k 2 (by simp [E₀, seat_eq])) (k 3 (by simp [E₀, seat_eq]))

lemma axis_seat (t : K) (z : V2 K) (u : K) :
    axis (seat B t z u) = seat B 0 (sign B • J z) 0 := by
  rw [seat_eq, seat_eq, mul_zero]
  refine ext4 rfl (mul_neg ..).symm ?_ rfl
  exact (show z 0 = sign B * (sign B * z 0) by rw [← mul_assoc, ← sq, sign_sq, one_mul])

lemma axis_start :
    axis (B.start gloss l) =
      (-(sign B * (B.r (l 1) / secant B gloss l * impact B l))) • A₀ B gloss l := by
  rw [start_seat, axis_seat, A₀, seat_smul, mul_zero, smul_smul]
  rw [J_smul, J_J, smul_neg, smul_neg, neg_smul, smul_smul]

/-! ### Basis components

Pushing from the unscaled cap basis converts angular vectors to
multiples of the aiming and meridian vectors respectively. -/

lemma velocity_put (t a : K) (z : V2 K) :
    B.velocity gloss (foot gloss l) (put t a z) =
      let q := impact B l • J (omega gloss (l 1))
      let k := secant B gloss l
      let u := B.r (l 1) / k
      let d := a / k - (u / k ^ 2) * (q ⬝ᵥ z)
      seat B t (d • q + u • z) d := by
  simp only [Bay.velocity, foot_sec, put_time, put_one, y_put]
  rw [foot_y]; rfl

lemma velocity_E : B.velocity gloss (foot gloss l) (put 1 0 0) = E₀ B := by
  rw [velocity_put, E₀]; simp

lemma velocity_D : B.velocity gloss (foot gloss l) (put 0 1 0) = D₀ B gloss l := by
  simp only [velocity_put, dotProduct_zero, mul_zero, sub_zero, smul_zero,
    add_zero, smul_smul, one_div_mul_eq_div, D₀]

lemma velocity_A : B.velocity gloss (foot gloss l) (put 0 0 (omega gloss (l 1))) =
    (B.r (l 1) / secant B gloss l) • A₀ B gloss l := by
  simp only [velocity_put, smul_dotProduct, J_dot_self, smul_zero, mul_zero, zero_div,
    sub_zero, zero_smul, zero_add, A₀, seat_smul]

lemma velocity_H : B.velocity gloss (foot gloss l) (put 0 0 (J (omega gloss (l 1)))) =
    span B gloss l • H₀ B gloss l := by
  simp only [velocity_put, smul_dotProduct, J_dot_J, omega_dot, smul_eq_mul, mul_one, zero_div,
    zero_sub, H₀, seat_smul, mul_zero, smul_smul, ← add_smul, span]
  have := sec_pos B l
  congr 1
  · congr 1
    field_simp
    rw [sec_sq]; ring
  · ring

lemma put_add (t a s b : K) (z w : V2 K) :
    put t a z + put s b w = put (t + s) (a + b) (z + w) := ext4 rfl rfl rfl rfl

lemma put_smul (r t a : K) (z : V2 K) :
    r • put t a z = put (r * t) (r * a) (r • z) := ext4 rfl rfl rfl rfl

lemma launch_tip [ArcTheory] [ElemTheory] (hb : B.Positive) (v : Launch K) :
    Tip l (B.dnorm v) (B.start gloss)
      (v 0 • E₀ B + v 1 • row B gloss l + v 2 • meridian B gloss l) := by
  refine ((Tip.id l _).start B).set ?_
  have decomp :
      B.unscale (dfoot l (B.dnorm v)) = v 0 • put 1 0 0 + v 1 • put 0 1 0 +
        (-(v 1 * (impact B l * wind / (B.s * B.h)))) • put 0 0 (omega gloss (l 1)) +
        v 2 • put 0 0 (J (omega gloss (l 1))) := by
    simp only [Bay.unscale, dfoot, put_smul, put_add, mul_one, mul_zero, smul_zero, zero_add, add_zero,
      put_time, put_one, y_put]
    change put (v 0) (_ * (v 1 / _)) (_ • ((v 2 / _) • _ -
      (l 2 * (wind * (v 1 / _))) • _)) = _
    rw [mul_div_cancel₀ _ hb.sh_pos.ne', smul_sub, smul_smul, mul_div_cancel₀ _ hb.p.ne',
      smul_smul, neg_smul, add_comm (-_), ← sub_eq_add_neg, impact]
    congr 3; ring
  rw [decomp]
  simp only [hb.velocity_add, hb.velocity_smul, velocity_E, velocity_D, velocity_A, velocity_H,
    row, meridian]
  rw [smul_sub, neg_smul, smul_smul, smul_smul, ← add_sub_assoc, ← sub_eq_add_neg]
  have e :
      v 1 * (impact B l * wind / (B.s * B.h)) * (B.r (l 1) / secant B gloss l) =
        v 1 * curl B gloss l := by
    rw [curl, mul_div_mul_comm]; ring
  rw [e, smul_smul]

end

/-! ## Cushioning the labels -/

/-- Launch region with some margin around the cabin. -/
structure Wide (l : Launch K) : Prop where
  slab : |l 1| < 1
  transverse : |l 2| < 3

namespace Wide
variable {l : Launch K} (h : Wide l)

lemma near_lt {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [ArcTheory] {x : X} {f : X → K} {r : K} (hf : HolAt f x) (a : |f x| < r) :
    ∀ᶠ y in nhdsZ x, |f y| < r := by
  rw [abs_lt] at a
  filter_upwards [near_pos ((HolAt.const r).sub hf) (sub_pos.mpr a.2),
    near_pos (hf.sub (.const (-r))) (sub_pos.mpr a.1)] with y e e'
  exact abs_lt.mpr ⟨sub_pos.mp e', sub_pos.mp e⟩

include h

lemma germ [ArcTheory] : ∀ᶠ x in nhdsZ l, Wide x := by
  filter_upwards [near_lt (HolAt.id.apply 1) h.slab,
    near_lt (HolAt.id.apply 2) h.transverse] with x e e'
  exact ⟨e, e'⟩

end Wide

variable [GenericTheory] [ArcTheory] [ElemTheory]

-- Uniform contract hypotheses internally.

set_option linter.unusedSectionVars false

lemma Cost.coord {n : ℕ} {x : Fin n → K} {i : Fin n} {a : K} (h : |x i| ≤ a) :
    Cost x (fun y => y i) (a + 1) :=
  ⟨HolAt.id.apply _, fun v hv => by
    rw [((Tip.id x v).atIdx i).val, Cart.size_k]
    exact add_le_add h ((size_apply_le ..).trans hv)⟩

lemma Cost.offset {n : ℕ} (x : Fin n → K) (i : Fin n) :
    Cost x (fun y => y i - x i) 1 :=
  ⟨(HolAt.id.apply _).sub (.const _), fun v hv => by
    rw [(((Tip.id x v).atIdx i).subConst _).val, sub_self, Cart.size_zero, zero_add]
    exact (size_apply_le ..).trans hv⟩

lemma Wide.coords {l} (h : Wide l) :
    Cost l (fun y => y 0 - l 0) 1 ∧ Cost l (fun y => y 1) 2 ∧ Cost l (fun y => y 2) 4 :=
  ⟨Cost.offset _ _, (Cost.coord h.slab.le).mono (by norm_num),
    (Cost.coord h.transverse.le).mono (by norm_num)⟩

/-- Basic reference estimates in the launch region.
We group bounds for repeated use in arithmetic. -/
structure Axes (f : Fee) (B : Bay K) (l : Launch K) : Prop where
  z : Cost l (fun x => x 1) 2
  j : Cost l (fun x => x 2) 4
  turn : Cost l (fun x => omega gloss (x 1)) (f.C ^ 30)
  sec : Cost l (fun x => secant B gloss x - 1) (f.C ^ 30 * B.p ^ 2)
  lo_sec : 1 ≤ secant B gloss l
  radius : Cost l (fun x => B.r (x 1) - 3) (f.C ^ 30 * B.s)
  lo_radius : 2 ≤ B.r (l 1)
  E : size (E₀ B) ≤ f.C ^ 100
  D : Cost l (D₀ B gloss) (f.C ^ 100)
  A : Cost l (A₀ B gloss) (f.C ^ 100)
  H : Cost l (H₀ B gloss) (f.C ^ 100)
  span_err : Cost l (fun x => span B gloss x - 3) (f.C ^ 100 * B.p ^ 2)
  sweep : Cost l (curl B gloss) (f.C ^ 150 / (B.e * B.s))

namespace Purse
variable {f : Fee} {B : Bay K} {l : Launch K} (h : Purse f B) (hl : Wide l)
include h hl

lemma axes : Axes f B l := by
  have turn : Cost l (fun x => omega gloss (x 1)) (f.C ^ 30) := by
    simp only [omega, gloss]
    pay h [hl.coords]
  have rad : Cost l (fun x => B.r (x 1) - 3) (f.C ^ 30 * B.s) := by
    simp only [Bay.r, add_sub_cancel_left]
    pay h [hl.coords]
  have sec : Cost l (fun x => secant B gloss x - 1) (f.C ^ 30 * B.p ^ 2) := by
    refine Cost.model (fun _ => K.sqrt 1) ?_ (fun _ => K.sqrt_one)
    have d : Cost l (fun x => 1 + impact B x ^ 2 - 1) (f.C ^ 5 * B.p ^ 2) := by
      simp only [add_sub_cancel_left]
      pay h [hl.coords]
    have s : 1 ≤ 1 + impact B l ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    simp only [secant, gloss]
    pay h [d, s]
  have lo : 2 ≤ B.r (l 1) := by
    have d : |B.r (l 1) - 3| ≤ 1 := by pay h [rad]
    karith [(abs_le.mp d).1]
  have span_err : Cost l (fun x => span B gloss x - 3) (f.C ^ 100 * B.p ^ 2) := by
    unfold span
    refine Cost.model (fun _ => 3 / 1 ^ 2) ?_ (by intro; norm_num)
    pay h [sec, rad, sec_ge B l]
  have sweep : Cost l (curl B gloss) (f.C ^ 150 / (B.e * B.s)) := by
    unfold curl
    pay h [sec, rad, sec_ge B l, hl.coords]
  have frame : size (E₀ B) ≤ f.C ^ 100 ∧ Cost l (D₀ B gloss) (f.C ^ 100) ∧
      Cost l (A₀ B gloss) (f.C ^ 100) ∧ Cost l (H₀ B gloss) (f.C ^ 100) := by
    pay h [turn, sec, sec_ge B l, hl.coords]
  exact ⟨hl.coords.2.1, hl.coords.2.2, turn, sec, sec_ge B l, rad, lo,
    frame.1, frame.2.1, frame.2.2.1, frame.2.2.2, span_err, sweep⟩

lemma radius_pos : 0 < B.r (l 1) := lt_of_lt_of_le (by norm_num) (h.axes hl).lo_radius

lemma band : B.start gloss l ∈ Round.band := by
  change |srad _ - 3| ≤ 0.01
  rw [start_radius B l (h.radius_pos hl).le]
  pay h [h.axes hl]

lemma north : 2 ≤ B.orient (B.start gloss l) 3 := by
  have t : |B.r (l 1) / secant B gloss l - 3| ≤ 1 := by
    refine abs_model (3 / 1) ?_ (by norm_num)
    pay h [h.axes hl]
  rw [start_seat, seat, B.orient_orient]
  change 2 ≤ B.r (l 1) / secant B gloss l
  karith [(abs_le.mp t).1]

lemma vertical : 2 ≤ |B.start gloss l 3| := by
  refine (h.north hl).trans ?_
  unfold Bay.orient
  split
  · exact neg_le_abs _
  · exact le_abs_self _

lemma base_offset : Cost l (fun x => B.start gloss x - l 0 • E₀ B) (f.C ^ 200) := by
  simp only [start_axes, add_sub_right_comm (_ • E₀ B), ← sub_smul]
  pay h [h.axes hl, Cost.offset l 0]

lemma foot_offset :
    Cost l (fun x => foot gloss x - put (l 0) 0 0) (f.C ^ 100) := by
  simp only [foot]
  refine Cost.as_eq (fun x => put (x 0 - l 0) (x 1) (x 2 • J (omega gloss (x 1)))) ?_ ?_
  · pay h [h.axes hl, Cost.offset l 0]
  intro x
  rw [sub_eq_iff_eq_add, put_add, sub_add_cancel, add_zero, add_zero]

end Purse

attribute [local instance low] Pouch.group Pouch.moduleK Pouch.price Pouch.arc Pouch.cart

lemma Cost.unoffset {X Y : Type} [Pouch X] [Pouch Y] {x : X} {p : K} {c : Y} {f : X → Y}
    (h : Cost x (fun y => f y - c) p) :
    HolAt f x ∧ ∀ v, size v ≤ 1 → size (difZ f x v) ≤ p := by
  have k := h.hol.add (.const c)
  simp only [sub_add_cancel] at k
  refine ⟨k, fun v hv => ?_⟩
  have d := h.dif v hv
  rwa [((k.hasDifZ v).sub (HasDifZ.const c)).difZ, sub_zero] at d

/-! ## Metric estimates for polar fans

We need the near-pole estimates to include a derivative also for
the mixed components (see the null launch construction).
Here exact Kerr orthogonality and the stronger polar part
of the profile give a useful extra order.
-/

export Geod (bil)
section
variable {n : ℕ} (g k : Matrix (Fin n) (Fin n) K) (x y z : Fin n → K) (a : K)

lemma bil_symm (h : g.IsSymm) : bil g x y = bil g y x := by
  rw [bil, bil, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq, dotProduct_comm]

lemma bil_add_left : bil g (x + y) z = bil g x z + bil g y z := add_dotProduct ..
lemma bil_add_right : bil g x (y + z) = bil g x y + bil g x z := by
  rw [bil, Matrix.mulVec_add, dotProduct_add]; rfl
lemma bil_sub_right : bil g x (y - z) = bil g x y - bil g x z := by
  rw [bil, Matrix.mulVec_sub, dotProduct_sub]; rfl
lemma bil_smul_left : bil g (a • x) y = a * bil g x y := smul_dotProduct ..
lemma bil_smul_right : bil g x (a • y) = a * bil g x y := by
  rw [bil, Matrix.mulVec_smul, dotProduct_smul]; rfl
lemma bil_add : bil (g + k) x y = bil g x y + bil k x y := by
  rw [bil, Matrix.add_mulVec, dotProduct_add]; rfl
lemma bil_sub : bil (g - k) x y = bil g x y - bil k x y := by
  rw [bil, Matrix.sub_mulVec, dotProduct_sub]; rfl
lemma bil_scale : bil (a • g) x y = a * bil g x y := by
  rw [bil, Matrix.smul_mulVec, dotProduct_smul]; rfl
end

variable [KerrK.Theory]
section
variable {z : V4 K}

lemma eta_square : keta 4 = 1 - (2 : K) • KerrK.square dt := by
  ext i j
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, keta, Matrix.diagonal_apply,
    KerrK.square, Matrix.vecMulVec_apply]
  have val (k : Fin 4) : dt k = if k.val = 0 then 1 else 0 := by fin_cases k <;> rfl
  by_cases hi : i = j
  · subst i
    rw [val]; simp only [↓reduceIte]
    split <;> norm_num
  simp [hi, val]
  exact fun hj hi' => hi (hi'.trans hj.symm)

lemma schwarz_zero (hz : 2 < srad z) : Round.schwarz z = KerrK.bl 0 z := by
  rw [KerrK.bl_zero hz, eta_square, Round.schwarz, sub_smul]
  abel

lemma radial_range (hz : z ∈ Round.band) : 2.1 ≤ srad z ∧ 2 < srad z ∧ 0 < srad z := by
  have lo := (abs_le.mp hz).1
  exact ⟨by karith [lo], by karith [lo], by karith [lo]⟩

lemma schwarz_det (hz : z ∈ Round.band) : (Round.schwarz z).det = -1 := by
  obtain ⟨_, gt, pos⟩ := radial_range hz
  rw [schwarz_zero gt, KerrK.det_bl]
  · simp [KerrK.sigma, pos.ne']
  · exact ⟨by norm_num, KerrK.rplus_zero.trans_lt gt⟩

lemma hol_rad (hz : 0 < srad z) : HolAt srad z := by
  simp_rw [funext radius_eq] at hz ⊢
  exact ((Tip.id z 0).radius hz).hol

lemma hol_bl (hz : z ∈ Round.band) {a : K} (ha : |a| ≤ 1 / 2) : HolAt (KerrK.bl a) z := by
  have h : HolAt (Function.uncurry KerrK.bl) (a, z) :=
    ⟨0, KerrK.hol_bl ha (radial_range hz).1⟩
  exact h.comp ((HolAt.const a).pair HolAt.id)

lemma hol_schwarz (hz : z ∈ Round.band) : HolAt Round.schwarz z := by
  obtain ⟨_, gt, pos⟩ := radial_range hz
  refine (hol_bl hz (a := 0) (by norm_num)).congr ?_
  filter_upwards [near_pos ((hol_rad pos).sub (.const 2)) (sub_pos.mpr gt)] with _ h
  exact (schwarz_zero (sub_pos.mp h)).symm

end

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ}
  (h : Gate f B g c w)
include h

lemma hol (z) : HolAt g z := ⟨_, h.metric.hol z⟩

lemma det {z} (hz : z ∈ Round.band) : |(g z).det + 1| ≤ f.C ^ 20 * B.s := by
  have t := h.service.slate z hz
  rw [← sub_neg_eq_add, ← schwarz_det hz, abs_sub_comm]
  have d : size (Round.schwarz z - g z) ≤ 100 * B.s := by
    rw [← neg_sub, Cart.size_neg]; exact t.close
  pay h [t.norm, d]

lemma cost_metric {z} (hz : z ∈ Round.band) : Cost z g (f.C ^ 3) := by
  have t := h.service.slate z hz
  refine .make (h.hol z) ?_ (fun v hv => ?_)
  · pay h [t.norm]
  · pay h [t.diff v hv]

variable {l : Launch K} (hl : Wide l)
include hl

lemma metric_here : Cost l (fun x => g (B.start gloss x)) (f.C ^ 210) := by
  obtain ⟨q, r⟩ := (h.base_offset hl).unoffset
  have t := (h.cost_metric (h.band hl)).comp' q r
  pay h [t]

lemma symm : (g (B.start gloss l)).IsSymm := h.profile.symm _ (h.band hl)

lemma polar : 0.09 ≤ |B.start gloss l 3| := (by norm_num : (0.09 : K) ≤ 2).trans (h.vertical hl)

lemma bl_err : Cost l (fun x =>
    g (B.start gloss x) - KerrK.bl (Round.spin B.s) (B.start gloss x)) (f.C ^ 210 * B.s ^ 2) := by
  have hb := h.band hl
  have p := h.profile.polar _ hb
  have e : Cost (B.start gloss l) (fun z => g z - KerrK.bl (Round.spin B.s) z) (2 * B.s ^ 2) := by
    refine ⟨(h.hol _).sub (hol_bl hb (by pay h)), fun v hv => ?_⟩
    rw [two_mul]
    refine add_le_add ?_ ?_
    · have d := p 0 (h.polar hl) (by decide) 0 (by rw [Cart.size_zero]; exact zero_le_one)
      rw [iterZ_zero] at d
      exact d
    · have d := p 1 (h.polar hl) (by decide) (fun _ => v)
        (size_pi_le zero_le_one fun _ => hv)
      rw [iterZ_one] at d
      exact d
  obtain ⟨hol, d⟩ := (h.base_offset hl).unoffset
  pay h [e.comp' hol d]

lemma schwarz_err :
    Cost l (fun x => g (B.start gloss x) - Round.schwarz (B.start gloss x)) (f.C ^ 220 * B.s) := by
  have hb := h.band hl
  have t := h.service.slate _ hb
  have e : Cost (B.start gloss l) (fun z => g z - Round.schwarz z) (f.C ^ 5 * B.s) := by
    refine .make ((h.hol _).sub (hol_schwarz hb)) ?_ ?_
    · pay h [t.close]
    · intro v hv
      rw [(h.hol _).difZ_sub (hol_schwarz hb)]
      pay h [t.polar (h.polar hl) v hv]
  obtain ⟨hol, d⟩ := (h.base_offset hl).unoffset
  pay h [e.comp' hol d]

end Gate

/-- Reference launch metric. -/
def refForm (B : Bay K) (l : Launch K) : Mat4 K :=
  1 + (2 : K) • KerrK.square (D₀ B gloss l) -
    (4 / 3 : K) • KerrK.square dt

lemma size_dt : size dt ≤ 1 :=
  size_pi_le zero_le_one fun i => by
    rw [Cart.size_k]; fin_cases i <;> simp [dt, vec4]

lemma bil_square (x y z : V4 K) :
    bil (KerrK.square z) x y = (z ⬝ᵥ y) * (z ⬝ᵥ x) := by
  have e : KerrK.square z *ᵥ y = (z ⬝ᵥ y) • z := by
    rw [KerrK.square, Matrix.vecMulVec_mulVec]
    exact funext fun _ => mul_comm ..
  rw [bil, e, dotProduct_smul, dotProduct_comm x z, smul_eq_mul]

lemma dt_dot (x : V4 K) : dt ⬝ᵥ x = x 0 := by rw [dot4]; simp [dt, vec4]

section
variable (B : Bay K) (l : Launch K)

lemma ref_bil (x y : V4 K) : bil (refForm B l) x y =
    x ⬝ᵥ y + 2 * ((D₀ B gloss l ⬝ᵥ x) * (D₀ B gloss l ⬝ᵥ y)) - 4 / 3 * (x 0 * y 0) := by
  rw [refForm, bil_sub, bil_add, bil_scale, bil_scale, bil_square, bil_square, dt_dot, dt_dot,
    bil, Matrix.one_mulVec]
  ring

lemma ref_E (x : V4 K) : bil (refForm B l) (E₀ B) x = -(E₀ B ⬝ᵥ x) / 3 := by
  rw [ref_bil, E_time, E_dot, dotProduct_comm _ (E₀ B), E_dot, D_time]
  ring

lemma ref_D (x : V4 K) : bil (refForm B l) (D₀ B gloss l) x = 3 * (D₀ B gloss l ⬝ᵥ x) := by
  rw [ref_bil, D_unit, D_time]; ring
lemma ref_A (x : V4 K) : bil (refForm B l) (A₀ B gloss l) x = A₀ B gloss l ⬝ᵥ x := by
  rw [ref_bil, DA, A_time]; ring
lemma ref_H (x : V4 K) : bil (refForm B l) (H₀ B gloss l) x = H₀ B gloss l ⬝ᵥ x := by
  rw [ref_bil, DH, H_time]; ring

end

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

lemma ref_cost : Cost l (refForm B) (f.C ^ 220) := by
  unfold refForm
  pay h [h.axes hl, size_dt]

lemma ref_err :
    Cost l (fun x => g (B.start gloss x) - refForm B x) (f.C ^ 310 * B.s) := by
  have mix : Cost l (fun x => Round.schwarz (B.start gloss x) - refForm B x)
      (f.C ^ 300 * B.s) := by
    refine Cost.as_germ (fun x =>
      (1 + (2 / (B.r (x 1) - 2)) • KerrK.square (D₀ B gloss x) -
        (2 - 2 / B.r (x 1)) • KerrK.square dt) -
      (1 + (2 / (3 - 2) : K) • KerrK.square (D₀ B gloss x) -
        (2 - 2 / 3 : K) • KerrK.square dt)) ?_ ?_
    · have t : |B.r (l 1) - 3| ≤ 0.1 := by pay h [h.axes hl]
      have d : 0.5 ≤ B.r (l 1) - 2 := by karith [(abs_le.mp t).1]
      pay h [h.axes hl, d, size_dt, show (1 : K) ≤ 3 - 2 by norm_num]
    · filter_upwards [hl.germ] with x hx
      rw [Round.schwarz, start_radius B x (h.radius_pos hx).le,
        start_dr B x (h.radius_pos hx), refForm,
        show (2 / (3 - 2) : K) = 2 by norm_num, show (2 - 2 / 3 : K) = 4 / 3 by norm_num]
  have sum := (h.schwarz_err hl).add mix
  simp only [sub_add_sub_cancel] at sum
  pay h [sum]

private lemma mixed_dr {v : Launch K → V4 K} (hv : Cost l v (f.C ^ 100))
    (d : ∀ x, D₀ B gloss x ⬝ᵥ v x = 0) :
    Cost l (fun x => bil (g (B.start gloss x)) (v x) (D₀ B gloss x)) (f.C ^ 450 * B.s ^ 2) := by
  refine Cost.as_germ (fun x => bil
    (g (B.start gloss x) - KerrK.bl (Round.spin B.s) (B.start gloss x))
    (v x) (D₀ B gloss x)) ?_ ?_
  · pay h [hv, h.axes hl, h.bl_err hl]
  filter_upwards [hl.germ] with x hx
  have e := start_dr B x (h.radius_pos hx)
  rw [bil_sub, ← e, KerrK.bl_rad _ (by rw [e, d]), sub_zero]

private lemma mixed_meridian {v : Launch K → V4 K} (hv : Cost l v (f.C ^ 100))
    (d : ∀ x, D₀ B gloss x ⬝ᵥ v x = 0)
    (n : ∀ x, v x ⬝ᵥ H₀ B gloss x = 0) :
    Cost l (fun x => bil (g (B.start gloss x)) (v x) (H₀ B gloss x)) (f.C ^ 450 * B.s ^ 2) := by
  refine Cost.as_germ (fun x => bil
    (g (B.start gloss x) - KerrK.bl (Round.spin B.s) (B.start gloss x))
    (v x) (H₀ B gloss x)) ?_ ?_
  · pay h [hv, h.axes hl, h.bl_err hl]
  filter_upwards [hl.germ] with x hx
  rw [bil_sub, KerrK.bl_split _ ?_ (H_time ..) ?_ (n x), sub_zero]
  · rw [start_dr B x (h.radius_pos hx), d]
  · rw [axis_start, smul_dotProduct, AH, smul_zero]

end Gate

/-- Background and reference estimates at launch as a package. -/
structure MetricCosts (f : Fee) (B : Bay K) (g : Background K) (l : Launch K) : Prop
    extends Axes f B l where
  metric : Cost l (fun x => g (B.start gloss x)) (f.C ^ 210)
  ref_cost : Cost l (refForm B) (f.C ^ 220)
  ref_err : Cost l (fun x => g (B.start gloss x) - refForm B x) (f.C ^ 310 * B.s)
  ED : Cost l (fun x => bil (g (B.start gloss x)) (E₀ B) (D₀ B gloss x))
    (f.C ^ 450 * B.s ^ 2)
  AD : Cost l (fun x => bil (g (B.start gloss x)) (A₀ B gloss x) (D₀ B gloss x))
    (f.C ^ 450 * B.s ^ 2)
  EH : Cost l (fun x => bil (g (B.start gloss x)) (E₀ B) (H₀ B gloss x))
    (f.C ^ 450 * B.s ^ 2)
  AH : Cost l (fun x => bil (g (B.start gloss x)) (A₀ B gloss x) (H₀ B gloss x))
    (f.C ^ 450 * B.s ^ 2)

lemma Gate.costs {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
    (h : Gate f B g c w) (hl : Wide l) :
    MetricCosts f B g l := by
  have t := h.axes hl
  have d (x) : D₀ B gloss x ⬝ᵥ E₀ B = 0 := by
    rw [dotProduct_comm, E_dot, D_time, mul_zero]
  exact ⟨t, h.metric_here hl, h.ref_cost hl, h.ref_err hl,
    h.mixed_dr hl (.const t.E) d, h.mixed_dr hl t.A (DA B),
    h.mixed_meridian hl (.const t.E) d (fun _ => by rw [E_dot, H_time, mul_zero]),
    h.mixed_meridian hl t.A (DA B) (AH B)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode
