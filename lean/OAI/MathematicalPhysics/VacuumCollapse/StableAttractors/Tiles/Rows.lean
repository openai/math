module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Short
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Station

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Tile mass and the row estimate

We will track masses of tile data through a tile step (synthesis,
true propagation, analysis).

* `Desk.mass` measures squared amplitude in one of the three blocks.
* We estimate how mass can travel in one step: `Desk.Move`.
  The output mass on an arbitrary set of tiles must come from inputs
  that reach the set by a hop. Diagonal price on a hop: exact
  geometric price computed on the ray (before jump). Allow also
  tiny cross-block payments (same sign). Finally a very small
  additive error of adjustable power.
* `Desk.Deals` asks for all such one-step estimates. `Broadcast`
  proves them; `Concert` uses them to prove the transmission estimates.
* We also handle the geometry around kept tiles, and the elementary
  mass estimates, given the pointwise facts `Board` (available by Tube).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Price

open scoped Matrix Matrix.Norms.Elementwise
open Fourth.Ultra

variable {ι : Type}

/-! ## Real and imaginary squared charges -/

/-- Evaluate on real and imaginary parts and add. -/
def onBoth (z : ι → ℂ) (f : (ι → ℝ) → ℝ) :=
  f (fun i => (z i).re) + f (fun i => (z i).im)

namespace onBoth
variable (z : ι → ℂ) (f g : (ι → ℝ) → ℝ)
lemma le (h : ∀ x, f x ≤ g x) : onBoth z f ≤ onBoth z g := add_le_add (h _) (h _)
lemma nn (h : ∀ x, 0 ≤ f x) : 0 ≤ onBoth z f := add_nonneg (h _) (h _)
lemma add : onBoth z (fun x => f x + g x) = onBoth z f + onBoth z g :=
  add_add_add_comm ..
lemma mul (c : ℝ) : onBoth z (fun x => c * f x) = c * onBoth z f := (mul_add ..).symm
lemma sum {J : Type} [Fintype J] (u : J → (ι → ℝ) → ℝ) :
    onBoth z (fun x => ∑ j, u j x) = ∑ j, onBoth z (u j) := Finset.sum_add_distrib.symm
end onBoth

variable [Fintype ι]

lemma amp2_nn (z : ι → ℂ) : 0 ≤ amp2 z := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma amp2_len (z : ι → ℂ) : onBoth z (fun x => len x ^ 2) = amp2 z := by
  unfold onBoth amp2
  simp only [len_sq_dot, dotProduct, ← Finset.sum_add_distrib, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]

def qval (M : MatR ι) (u : ι → ℝ) := u ⬝ᵥ (M *ᵥ u)

lemma qval_smul (r : ℝ) (M : MatR ι) (u) : qval (r • M) u = r * qval M u := by
  rw [qval, Matrix.smul_mulVec, dotProduct_smul]
  rfl

/-- Quadratic value on complex vector, using the real and imaginary parts. -/
def qCast (M : MatR ι) (z) := onBoth z (qval M)

lemma qCast_zero (M : MatR ι) : qCast M 0 = 0 := by simp [qCast, onBoth, qval]
lemma zero_qCast (z : ι → ℂ) : qCast 0 z = 0 := by simp [qCast, onBoth, qval]

lemma qCast_smul (M : MatR ι) (c : ℝ) (z : ι → ℂ) :
    qCast M (c • z) = c^2 * qCast M z := by
  have h (x : ι → ℝ) : qval M (c • x) = c ^ 2 * qval M x := by
    rw [qval, qval, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, pow_two, mul_assoc]
  unfold qCast onBoth
  rw [mul_add, ← h, ← h]
  simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  rfl

lemma cast_lower (z : ι → ℂ) {M : MatR ι} {c : ℝ}
    (h : ∀ x, c * len x ^ 2 ≤ qval M x) :
    c * amp2 z ≤ qCast M z := by
  rw [← amp2_len, ← onBoth.mul]
  exact onBoth.le _ _ _ h

lemma cast_upper (z : ι → ℂ) {M : MatR ι} {c : ℝ}
    (h : ∀ x, qval M x ≤ c * len x ^ 2) :
    qCast M z ≤ c * amp2 z := by
  rw [← amp2_len, ← onBoth.mul]
  exact onBoth.le _ _ _ h

variable {v : ℝ}

abbrev pixel (y : Tape ι v) (i : Index v) := fiber i y

/-- Local energy on an index set. -/
def area (A : Set (Index v)) (y : Tape ι v) := ‖select A y‖ ^ 2

lemma area_nn (A) (y : Tape ι v) : 0 ≤ area A y := sq_nonneg _

lemma area_le (A) (y : Tape ι v) : area A y ≤ ‖y‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_select ..) _

lemma area_sum (A) (y : Tape ι v) :
    HasSum (Set.indicator A (fun i => amp2 (pixel y i))) (area A y) := sum_select ..

local notation "P[" x "]" => (v ^ (x : ℝ))

/-! ## Background geometry -/

section
variable [DecidableEq ι]
open scoped Real
open Ray (freq)

/-! ### Geometry of kept tiles -/

abbrev spot {v : ℝ} : Index v → Phase := (mesh v).phase

lemma spot_norm (i : Index v) : ‖(spot i).1‖ ≤ π :=
  Torus.norm_le_of_mem_cube ((mesh v).center_mem_cube _)

/-- Pointwise facts for all short steps. -/
structure Weather (v : ℝ) (s : Setup ι) : Prop extends Stride v s where
  large : Large v
  fits : Fourth.Ultra.Fits v s
  outlet : Slow v s.outlet
  inlet : Slow v s.inlet
  high {t i} : i ∈ keep v s t → v ^ (19000000:ℝ) ≤ freq (spot i)

namespace Weather

variable {s : Setup ι} (w : Weather v s)
include w

variable {t T : ℝ} {i : Index v} {e : Bool}

lemma zone (hi : i ∈ keep v s t) {q : X 4}
    (hq : ‖q - Ray.event t (spot i)‖ ≤ P[-0.9]) :
    q ∈ Zone v s := by
  let p := Ray.event t (spot i)
  have a : P[5] * s.outlet p ≤ 3 := hi.1.1
  have b : 3 < P[5] * s.inlet p := lt_of_not_ge hi.1.2
  have a' : s.outlet p ≤ P[-0.5] := by
    price +logs only [a, w.large.1, w.large.num 3]
  have b' : 0 ≤ s.inlet p := by price +logs only [b, w.large.1]
  have tiny : P[0.01] * ‖q-p‖ ≤ P[-0.5] := by
    change ‖q-p‖ ≤ _ at hq
    price +logs only [w.large.1, hq]
  have double : 2 * P[-0.5] ≤ margin v := by
    unfold margin
    price +logs only [w.large.1, w.large.num 2]
  exact ⟨by price only [a', double, (w.outlet q p).trans tiny],
    by price only [b', double, (w.inlet q p).trans tiny]⟩

lemma good (hi : i ∈ keep v s t) : GoodAt v s t (spot i) :=
  ⟨(Real.rpow_pos_of_pos w.large.pos _).trans_le (w.high hi), spot_norm _,
    w.zone hi (by simpa only [sub_self, norm_zero] using Real.rpow_nonneg w.large.pos.le _)⟩

lemma central (hi : i ∈ keep v s t) : ‖(spot i).1‖ ≤ π - margin v :=
  w.fits _ _ (w.good hi).2.2 (spot_norm _)

lemma flight (hi : i ∈ keep v s t) (ht : T-t ∈ Set.Icc (1/v) (2/v)) :
    Flight v s e t T (spot i) := by
  refine ⟨ht, w.good hi, fun r hr => ?_⟩
  have hn := (w.good hi).1
  have h : |r-t| ≤ 4/v := by price only [ht, hr, w.large.pos]
  have ht' : |r-t| ≤ P[-0.9] :=
    h.trans (by price +logs only [w.large.1, w.large.num 4])
  have m := (w.step e _ _ _ hn h).1
  have sm : P[-0.9] ≤ margin v := Real.rpow_le_rpow_of_exponent_le w.large.1.le (by norm_num)
  refine ⟨Ray.freq_pos.mpr (w.calm.track hn e t r).toRayPath.end_ne, ?_, w.zone hi ?_⟩
  · price! only [w.central hi, m.trans sm,
      norm_sub_norm_le (flow s e t r (spot i)).1 (spot i).1]
  unfold Ray.event
  rwa [← X.cons_sub, X.norm_cons, max_le_iff, Real.norm_eq_abs, and_iff_right ht']

end Weather

/-! ### Tone

Under principal transport at high frequency, sign amplitude is scaled
relative to displacement amplitude by `anchor` (up to constant). To
measure it against the displacement form with frequency pricing at order
n we use a "tone": frequency to the nth power divided by anchor. Also
use two-point tones: anchor here but frequency at the destination of
a short ray. See Tube for properties.
-/

def endpoint (s : Setup ι) (e : Bool) (T : ℝ) (x : Node) := flow s e x.1 T x.2

/-- Time set with room inside Stride (see file `Short`). -/
def Short (v T t : ℝ) := |T-t| < 4/v

lemma Large.short (hv : Large v) (t) : Short v t t := by unfold Short; price only [hv.pos]

/-- Working band, well below the mask. -/
def High (v : ℝ) (z : Phase) := 3 * base v ≤ freq z

def lam (v : ℝ) (z : Phase) := Torus.brR (base v) z.2
def semigap (v : ℝ) (s : Setup ι) :=
  Function.uncurry (Wave.Ric.gap (base v) (eqn s))
def anchor (v : ℝ) (n : ℕ) (s : Setup ι) (x : Node) :=
  semigap v s x * lam v x.2 ^ shiftLevel n

def tone (v : ℝ) (n : ℕ) (s : Setup ι) (x : Node) (z : Phase) :=
  freq z ^ (n:ℝ) / anchor v n s x

/-- Paired frame and short-step geometry. Available by `board` in Tube. -/
structure Board (v : ℝ) (n : ℕ) (s : Setup ι) (F : Frame ι) : Prop extends Weather v s where
  frame : F.Good v s
  mv (M : MatR ι) (u) : len (M *ᵥ u) ≤ v ^ (0.01:ℝ) * ‖M‖ * len u
  bounds : ∀ e T x, Short v T x.1 → High v x.2 →
    tone v n s x (endpoint s e T x) ∈ Set.Icc (v ^ (-0.01:ℝ)) (v ^ (0.01:ℝ))

variable {n : ℕ}

lemma Board.qval_bound {s : Setup ι} {F} (h : Board v n s F) (M : MatR ι) (u) :
    |qval M u| ≤ P[0.01] * ‖M‖ * len u^2 := by
  calc
    _ ≤ _ := abs_dot_le u (M *ᵥ u)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.mv M u) (len_nonneg _)
    _ = _ := by ring

end

/-- Later blocks cost more (to suppress triangular interactions). -/
def blockWeight (v : ℝ) (b : Block) := v ^ (100 * (b.val : ℝ))

lemma Large.block (hv : Large v) (b : Block) :
    1 ≤ blockWeight v b ∧ blockWeight v b ≤ P[200] := by
  refine ⟨Real.one_le_rpow hv.1.le (by positivity),
    Real.rpow_le_rpow_of_exponent_le hv.1.le ?_⟩
  have : b.val ≤ 2 := by omega
  price only [this]

/-! ## The estimate we seek -/

/-- The row inequality. For each finite output target set, bound total
mass by charges on inputs reaching it, plus error. This formulation
doesn't need summability hypotheses on the offered prices. -/
def Rows {I J : Type} (mass : J → ℝ) (R : I → J → Prop)
    (offer : I → ℝ) (ε : ℝ) : Prop :=
  ∀ targets : Finset J, ∃ (f : I → ℝ) (total : ℝ),
    HasSum f total ∧
    ∑ j ∈ targets, mass j ≤ total + ε ∧
    ∀ i, f i ≤ offer i ∧ (0 < f i → ∃ j ∈ targets, R i j)

/-- One tile step. -/
def Radio.step (r : Radio ι v) (n : ℕ) (s : Setup ι) (G : Medium ι)
    (t u : ℝ) : Score ι v →ₗ[ℝ] Score ι v :=
  (r.send n s u).comp ((U G t u).comp (r.tune n s t))

/-- The geometric and pricing background. -/
structure Desk (ι : Type) [Fintype ι] (v : ℝ) where
  n : ℕ
  s : Setup ι
  F : Frame ι

variable [DecidableEq ι]

namespace Desk
variable (d : Desk ι v)

abbrev kept := keep v d.s

abbrev Masked (t : ℝ) := Only (ι := ι) (d.kept t)

def toneHere (t : ℝ) (i : Index v) := tone v d.n d.s (t, spot i) (spot i)

/-- Mass matrix: the displacement form, scaled by block weight and
the frequency normalization (for compatibility with sign variables). -/
def coin (t : ℝ) (e : Bool) (i : Index v) (b : Block) :=
  (d.toneHere t i ^ 2 * blockWeight v b) • d.F.form e b t (spot i)

/-- Per-tile mass. We'll use it on masked data. -/
def mass (t : ℝ) (x : Score ι v) (e : Bool) (b : Block) (i : Index v) :=
  qCast (d.coin t e i b) (pixel (Rapid.part e x) i)

/-- Reaching by a hop (we need only masked inputs). -/
def edge (t u : ℝ) (e : Bool) (i j : Index v) :=
  i ∈ d.kept t ∧ Hop v d.s e (t, spot i) (u, spot j)

abbrev dest (t u : ℝ) (e : Bool) (i : Index v) :=
  flow d.s e t u (spot i)

def rise (t u : ℝ) (e : Bool) (i : Index v) :=
  2 * d.n * (lf (d.dest t u e i) - lf (spot i))

def gain (t u : ℝ) (e : Bool) (b : Block) (i : Index v) :=
  2 * (d.F.pot e b u (d.dest t u e i) - d.F.pot e b t (spot i))

/-- Squared diagonal price: frequency ratio to twice the level,
times block potential factor, on the unbroken ray. -/
def fare (t u : ℝ) (e : Bool) (b : Block) (i : Index v) :=
  Real.exp (d.rise t u e i + d.gain t u e b i)

/-- Input mass times fare, plus small cross-price offer. -/
def offer (t u : ℝ) (x : Score ι v) (e : Bool) (b : Block) (i : Index v) :=
  d.fare t u e b i * d.mass t x e b i + P[-40] * ∑ c, d.mass t x e c i

/-- Row bound required for unit inputs. -/
def Move (t u : ℝ) (x y : Score ι v) (A : ℝ) : Prop :=
  ∀ e b, Rows (d.mass u y e b) (d.edge t u e) (d.offer t u x e b) P[-A-5000]

/-- Row bounds for steps in allowed times, with accuracy exponent A. -/
def Deals (r : Radio ι v) (times : Set ℝ) (G : Medium ι) (A : ℝ) :=
  ∀ t u, u-t ∈ Set.Icc (1/v) (2/v) → Set.Icc t u ⊆ times →
    ∀ x, d.Masked t x → ‖x‖ = 1 → d.Move t u x (r.step d.n d.s G t u x) A

/-! ## Mass and normalization estimates

* In sum over blocks, mass and squared tile amplitude are comparable (`val_lower`,
  `val_upper`).
* `toneHere` is the normalization used for mass; `toneThere` (for a short step)
  its analogue with frequency taken at the destination. Controlled both ways,
  with exact relation for recovering the frequency price (`tone_sq`).
-/

abbrev Ready := Board v d.n d.s d.F

namespace Ready
variable {d} (w : d.Ready) {t : ℝ}
include w

section
variable {i : Index v} (hi : i ∈ d.kept t)
include hi

lemma band : High v (spot i) := by
  unfold High base
  price +logs only [w.high hi, w.large.1, w.large.num 3]

lemma here_bound :
    P[-0.01] ≤ d.toneHere t i ∧ d.toneHere t i ≤ P[0.01] := by
  have t0 : Short v t t := w.large.short t
  simpa only [Set.mem_Icc, toneHere, endpoint, flow, Wave.traj_self] using
    w.bounds true t (t, spot i) t0 (w.band hi)

variable (e : Bool)

lemma pos (b u) : 0 ≤ qval (d.F.form e b t (spot i)) u :=
  (w.frame.forms e t _ (w.good hi) b).2.2 u

lemma coin_nn (b u) : 0 ≤ qval (d.coin t e i b) u := by
  rw [coin, qval_smul]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (zero_le_one.trans (w.large.block b).1))
    (w.pos hi e b u)

lemma coin_upper (b u) : qval (d.coin t e i b) u ≤ P[203] * len u ^ 2 := by
  rw [coin, qval_smul]
  have a := (le_abs_self _).trans (w.qval_bound (d.F.form e b t (spot i)) u)
  price +logs only [a, w.pos hi e b u, (w.frame.forms e t _ (w.good hi) b).1,
    w.here_bound hi, w.large.block b, w.large.1, len_nonneg u]

lemma cover (u) : len u ^ 2 ≤ P[3] * ∑ b, qval (d.coin t e i b) u := by
  rw [len_sq_dot]
  refine (w.frame.cover e t _ (w.good hi) u).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [coin, qval_smul]
  change v * qval (d.F.form e b t (spot i)) u ≤ _
  price +logs only [w.pos hi e b u, w.here_bound hi, w.large.block b, w.large.1]
end

section
variable {x : Score ι v} (hx : d.Masked t x)
include hx

variable (e : Bool)

lemma value (b i) :
    0 ≤ d.mass t x e b i ∧ d.mass t x e b i ≤ P[203] * amp2 (pixel (Rapid.part e x) i) := by
  by_cases hi : i ∈ d.kept t
  · exact ⟨onBoth.nn _ _ (w.coin_nn hi e b), cast_upper _ (w.coin_upper hi e b)⟩
  have : pixel (Rapid.part e x) i = 0 := hx e i hi
  rw [mass, this, qCast_zero, amp2_zero, mul_zero]
  exact ⟨le_rfl, le_rfl⟩

lemma nn (b i) : 0 ≤ d.mass t x e b i := (w.value hx e b i).1

lemma val_upper (i) : ∑ b, d.mass t x e b i ≤ P[300] * amp2 (pixel (Rapid.part e x) i) := by
  refine (Finset.sum_le_sum (fun b _ => (w.value hx e b i).2)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  price +logs only [amp2_nn (pixel (Rapid.part e x) i), w.large.num 3, w.large.1]

lemma val_lower (i) : amp2 (pixel (Rapid.part e x) i) ≤ P[300] * ∑ b, d.mass t x e b i := by
  have p : 0 ≤ ∑ b, d.mass t x e b i := Finset.sum_nonneg fun _ _ => w.nn hx ..
  have l : P[3] ≤ P[300] := by price +logs only [w.large.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l p)
  by_cases hi : i ∈ d.kept t
  · unfold mass qCast
    rw [← amp2_len, ← onBoth.sum, ← onBoth.mul]
    exact onBoth.le _ _ _ (w.cover hi e)
  rw [show pixel (Rapid.part e x) i = 0 from hx e i hi, amp2_zero]
  exact mul_nonneg (Real.rpow_nonneg w.large.pos.le _) p

end

end Ready

/-- At a kept input tile, on a short step. -/
structure ShortAt (t u : ℝ) (i : Index v) : Prop where
  ready : d.Ready
  kept : i ∈ d.kept t
  dur : u-t ∈ Set.Icc (1/v) (2/v)

abbrev toneThere (t u : ℝ) (e : Bool) (i : Index v) :=
  tone v d.n d.s (t, spot i) (d.dest t u e i)

namespace ShortAt
variable {d} {t u : ℝ} {i : Index v}
  (h : d.ShortAt t u i) (e : Bool)
include h

lemma flight : Flight v d.s e t u (spot i) := h.ready.flight h.kept h.dur

lemma before : t ≤ u := by price only [h.dur.1, h.ready.large.pos]

lemma short : Short v u t := by
  unfold Short; price only [h.dur.2, h.before, h.ready.large.pos]

lemma legal : GoodAt v d.s u (d.dest t u e i) :=
  (h.flight e).through u ⟨h.before, le_rfl⟩

lemma tone_sq :
    d.toneThere t u e i ^ 2 = Real.exp (d.rise t u e i) * d.toneHere t i ^ 2 := by
  rw [toneHere, toneThere, tone, tone, div_pow, div_pow, mul_div_assoc']
  congr 1
  unfold rise lf
  rw [Real.rpow_def_of_pos (h.legal e).1, Real.rpow_def_of_pos (h.flight e).start.1, sq, sq]
  simp only [← Real.exp_add]
  congr 1
  ring

lemma bound : P[-0.01] ≤ d.toneThere t u e i ∧ d.toneThere t u e i ≤ P[0.01] :=
  h.ready.bounds e u (t, spot i)
    h.short (h.ready.band h.kept)

lemma growth : |d.rise t u e i| ≤ 0.1 * Real.log v := by
  price +logs only [h.tone_sq e, h.bound e, h.ready.here_bound h.kept, h.ready.large.1]

end ShortAt
end Desk

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
