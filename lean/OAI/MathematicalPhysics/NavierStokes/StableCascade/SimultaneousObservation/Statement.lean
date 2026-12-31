module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseInvarianceStatement
public import OAI.Analysis.AsymptoticField.HyperfiniteArray
public import OAI.Analysis.AsymptoticField.Entropy.Definition
import OAI.Analysis.AsymptoticField.Magnitude


open OAI.Analysis.AsymptoticField.Entropy
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.SimultaneousObservation

open Analysis.AsymptoticField
open scoped FastCol

variable [Scale]

/-- Observation experiment shape. Powers are relative to `Scale.n`:
`p` for V, `q` for Q, `-t` for τ, `d` the bit budget exponent.
`gain` corresponds to τΛ (§CA.3c). -/
structure Params where
  rows : RepresentativeSequence ℕ
  cols : RepresentativeSequence ℕ
  bits : RepresentativeSequence ℕ
  rows_pos : ∀ i, NeZero (rows i)
  cols_pos : ∀ i, NeZero (cols i)
  bits_pos : ∀ i, NeZero (bits i)
  rows_pg : PolyGrowth (fun i => (rows i : ℝ))
  cols_pg : PolyGrowth (fun i => (cols i : ℝ))
  p : ℝ
  q : ℝ
  t : ℝ
  p_pos : 0 < p
  q_pos : 0 < q
  gain : 𝓡
  gain_lower : Real.exp (-t - 3 * p) ≤ ‖gain‖

def Sampler.applySign {R J : Type} [Fintype J] (M : R → J → ℝ) (s : J → Bool) : R → ℝ :=
  fun r => ∑ j, ResponseSwitch.sign (s j) * M r j

namespace Params

export ResponseSwitch (sign)
attribute [instance] rows_pos cols_pos bits_pos

variable (C : Params)

/-- Bit budget exponent. -/
abbrev d : ℝ := 0.001 * C.q

theorem d_nonneg : 0 ≤ C.d := mul_nonneg (by norm_num) C.q_pos.le

abbrev Row (i : ℕ) := Fin (C.rows i)
abbrev ColIx (i : ℕ) := Fin (C.cols i)
/-- Index of a setting in an adjustment table (not a single bit).
Its size need not be polynomial. -/
abbrev Bit (i : ℕ) := Fin (C.bits i)

abbrev Y := ColArray C.Row (fun _ => ℝ)
abbrev Mat := ColArray C.Row (fun i => C.ColIx i → ℝ)
abbrev Table := ColArray C.Row (fun i => C.Bit i → ℝ)

abbrev Sign := Ultra (fun i => C.ColIx i → Bool)
/-- Receiver settings. The triple indexes the three independent tuners. -/
abbrev Picks := Ultra (fun i => C.Row i → Fin 3 → C.Bit i)

open Sampler

/-- Apply a matrix to a vector of signs. -/
def matSign (M : C.Mat) (s : C.Sign) : C.Y :=
  DCol.lift fun i => applySign (reprSeq M i) (reprSeq s i)

def rowMul (α : C.Y) (K : C.Mat) : C.Mat := chad α K

def entry (K : C.Mat) (r : Ultra C.Row) (j : Ultra C.ColIx) : 𝓡 :=
  cget (cget K r) j

/-- Matrix represented by an internal low-rank matrix. Only the *product*
must be moderate; the unspecified factors are plain reals. -/
def LowRank (M : C.Mat) : Prop :=
  ∃ (k : RepresentativeSequence ℕ)
    (A : ∀ i, C.Row i → Fin (k i) → ℝ) (B : ∀ i, C.ColIx i → Fin (k i) → ℝ),
    (Ev i, (k i : ℝ) ≤ scalePower (0.009 * C.q) i) ∧
    Represents (fun i r j => ∑ l, A i r l * B i j l) M

/-- §CA.4, eq:CA7 for the indicated matrix formed from the kernel `K` and
its variation `V`. -/
def RawRank (K V : C.Mat) : Prop :=
  ∃ (α : C.Y) (M : C.Mat),
    ‖α‖ ≤ Real.exp (1.01 * C.p) ∧ C.LowRank M ∧
    ‖V - C.rowMul α K - M‖ ≤ Real.exp (-10 * C.p)

/-! ## Observation experiment

`Z` indexes local tests (e.g., slot tangent traces, including inputs).
`z` on reference, `w` on challenged plant; their dependence on settings
can be global, e.g., through auxiliary stationary and feedback solves.
The local comparison hypothesis is `Trial.Compared`: direct sensor
contribution given to accuracy by the reference `K` kernel at that
reference test, modulo a deleted reading in a common low-entropy set.
No claim about replay of installed sensors is used.
-/

/-- Nominal kernel and its variation; likewise for the offset vector
from half-sums instead of half-differences (K₀ of CA.3). -/
structure Ref (Z : Type) where
  K : C.Mat
  dotK : Z → C.Mat
  mean : C.Y
  dotMean : Z → C.Y

/-- Experiment in response to a sign challenge. Base readings include
the three reset tuner terms. Anchor is used on tuner one; it sets the slope. -/
structure Trial (Z : Type) where
  base : C.Y
  dotBase : Z → C.Y
  table : Fin 3 → C.Table
  dotTable : Z → Fin 3 → C.Table
  reset : C.Picks
  anchor : C.Picks
  slope : Z → C.Y

def select (v : C.Table) (c : C.Picks) (k : Fin 3) : C.Y :=
  ResponseSwitch.selector (Ultra.map (fun _ p r => p r k) c) v

/-- Tuner increment from reset to new setting. -/
def adjust (v : C.Table) (reset c : C.Picks) (k : Fin 3) : C.Y :=
  C.select v c k - C.select v reset k

def threshold : ℝ := Real.exp (-C.t - 20 * C.p)

variable {C} {Z : Type} {Z₀ : ℕ → Type}

/-- Required uniformity on reference data. -/
structure Ref.Regular [Model Z Z₀] (r : C.Ref Z) (S : Set Z) : Prop where
  niK : NearlyInternalOn r.dotK S
  niMean : NearlyInternalOn r.dotMean S

namespace Trial
variable (t : C.Trial Z)

/-- Read-out after choosing tuner settings. -/
def read (c : C.Picks) : C.Y :=
  t.base + ∑ k, C.adjust (t.table k) t.reset c k

def dotRead (c : C.Picks) (w : Z) : C.Y :=
  t.dotBase w + ∑ k, C.adjust (t.dotTable w k) t.reset c k

/-- Anchor increment `b` of the first tuner. -/
def width : C.Y := C.adjust (t.table 0) t.reset t.anchor 0

/-- Regularity and range. In our application the width at a receiver
is about 0.25. The reset contribution, already incorporated in `base`,
is about -0.125. -/
structure Regular [Model Z Z₀] (W : Set Z) : Prop where
  niBase : NearlyInternalOn t.dotBase W
  niTable : NearlyInternalOn t.dotTable W
  margin : ∀ j, -cget t.base j ∈ Set.Ioo 0 (cget t.width j)
  dotAnchor : ∀ w ∈ W,
    C.adjust (t.dotTable w 0) t.reset t.anchor 0 = chad (t.slope w) t.width
  span : ∀ j k x, |x| ≤ 2 * cget t.width j →
    ∃ b, cget (cget (t.table k) j) b - cget (C.select (t.table k) t.reset k) j = x

/-- Local decomposition, where `D` contains deleted data (including the
base tuner contributions) and slopes. The slope bound corresponds to eq:CA2. -/
structure Compared (D : Set C.Y) (r : C.Ref Z) (s : C.Sign) (z w : Z) : Prop where
  slope_mem : t.slope w ∈ D
  slope_le : ‖t.slope w‖ ≤ Real.exp (1.01 * C.p)
  base : ∃ g ∈ D, ‖t.base - (g + C.gain • (C.matSign r.K s + r.mean))‖
    ≤ Real.exp (-C.t - 80 * C.p)
  dotBase : ∃ g ∈ D,
    ‖t.dotBase w - (g + C.gain • (C.matSign (r.dotK z) s + r.dotMean z))‖
      ≤ Real.exp (-C.t - 80 * C.p)

end Trial

/-- Smallness after response to a challenge implies rank loss. In
`observe` the winning sign vector is chosen *before* the trial, and the
response may depend on the trial but *not* on which local test will be
used. -/
def Ref.Wins [Model Z Z₀] (r : C.Ref Z) (S : Set Z) (D : Set C.Y) (s : C.Sign) : Prop :=
  ∀ (t : C.Trial Z) (W : Set Z), t.Regular W → LowBits C.d W →
    ∃ c, t.read c = 0 ∧
      ∀ z ∈ S, ∀ w ∈ W, t.Compared D r s z w → ‖t.dotRead c w‖ ≤ C.threshold →
        C.RawRank r.K (r.dotK z)

/-! ## Array operations -/

variable (C)

lemma represents_select {v : C.Table} {c : C.Picks} {v₀ c₀} (hv : Represents v₀ v)
    (hc : Represents c₀ c) (k : Fin 3) :
    Represents (fun i r => v₀ i r (c₀ i r k)) (C.select v c k) := by
  exact ResponseSwitch.selector_represents (Ultra.represents_map _ hc) hv

abbrev Vec (i : ℕ) := C.Row i → ℝ
abbrev Rect (i : ℕ) := C.Row i → C.ColIx i → ℝ

theorem entry_sub_rowMul (K dK : C.Mat) (α : C.Y) (i j) :
    C.entry (dK - C.rowMul α K) i j = C.entry dK i j - cget α i * C.entry K i j := by
  simp only [entry, rowMul, cget_sub, cget_chad, cget_smul, smul_eq_mul]

private theorem applySign_sub {i : ℕ} (x y : C.Rect i) (a : C.ColIx i → Bool) :
    applySign (x - y) a = applySign x a - applySign y a := by
  funext r
  simp only [applySign, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem applySign_le {i : ℕ} (x : C.Rect i) (a : C.ColIx i → Bool) :
    ‖applySign x a‖ ≤ ‖(C.cols i : ℝ)‖ * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r => ?_
  calc
    _ ≤ ∑ _j : C.ColIx i, ‖x‖ := norm_sum_le_of_le _ fun j _ => by
      have h : ‖sign (a j)‖ = 1 := by cases a j <;> simp [sign]
      rw [norm_mul, h, one_mul]
      exact (norm_le_pi_norm (x r) j).trans (norm_le_pi_norm x r)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem represents_matSign {x : ∀ i, C.Rect i} {M : C.Mat} (hx : Represents x M)
    {a : ∀ i, C.ColIx i → Bool} {s : C.Sign} (ha : Represents a s) :
    Represents (fun i => applySign (x i) (a i)) (C.matSign M s) := by
  have hM := represents_reprSeq M
  have hrep : Represents (fun i => applySign (reprSeq M i) (reprSeq s i)) (C.matSign M s) :=
    DCol.represents_lift (C.cols_pg.mul_bound hM.poly (holds_of_all fun _ => C.applySign_le ..))
  refine hrep.congr_rapid (C.cols_pg.mul_bound_rapid ((hx.eq_iff hM).mp rfl) ?_)
  have he := Ultra.ev_eq ha (represents_reprSeq s)
  internal i
  rw [Pi.sub_apply, he, ← C.applySign_sub]
  exact C.applySign_le ..

theorem matSign_sub (M K : C.Mat) (s : C.Sign) :
    C.matSign (M - K) s = C.matSign M s - C.matSign K s := by
  have hM := represents_reprSeq M
  have hK := represents_reprSeq K
  have hs := represents_reprSeq s
  exact (C.represents_matSign (hM.sub hK) hs).eq_of_eq
    ((C.represents_matSign hM hs).sub (C.represents_matSign hK hs))
    (holds_of_all fun _ => C.applySign_sub ..)

theorem matSign_chad (a : C.Y) (M : C.Mat) (s : C.Sign) :
    C.matSign (chad a M) s = chad a (C.matSign M s) := by
  have ha := represents_reprSeq a
  have hM := represents_reprSeq M
  have hs := represents_reprSeq s
  apply (C.represents_matSign (ha.chad hM) hs).eq_of_eq (ha.chad (C.represents_matSign hM hs))
  internal i
  funext r
  simp only [applySign, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end Params

end StableCascade.SimultaneousObservation

end

end OAI.MathematicalPhysics.NavierStokes
