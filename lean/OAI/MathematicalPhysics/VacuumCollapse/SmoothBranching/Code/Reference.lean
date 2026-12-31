module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeDecoderScalar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodePress

/-!
# Scalar state references

The aligned leading state update and handover. Vj–Vk.
We can choose a reference orbit indexed by year and tick
with small residual *and* contractive linear part.

* `Reference.run`, `Reference.diff`: reference and linear part
  for each sequence of frames from the digital construction.
  Inputs also include a function giving the kernels for each year.
* `Reference.Good`: properties, assured on live years (see
  `ReferenceOK` for hypotheses).
* `Reference.H`: finite Neumann sum starting at the first power.
  Bounds from contraction in `Contractive.sum`, `.error`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Cal CPU CPU.Spec
open scoped ComplexConjugate

abbrev States := Track → Spec1

class Reference where
  run : Hy ((ℕ → Kernels) → Frames → ℕ → ℤ → States)
  diff : Hy ((ℕ → Kernels) → Frames → ℕ → ℤ → (States →ₗ[ℝ] States))

namespace Reference

/-! ## Operator bounds -/

structure Ball (x : States) (B : ℝ) : Prop where
  meas (k) : Measurable (x k)
  bound (k q) : ‖x k q‖ ≤ B

structure Output (a : Aut) (r : ℝ) (x : States) (B : ℝ) : Prop extends Ball x B where
  out {k} : k ∉ a.tracks → x k = 0
  supp (k q) : x k q ≠ 0 → |q - 1| ≤ r

/-- Exponential decay per tick; localization. -/
structure Contractive (a : Aut) (r : ℝ) (R : ℤ → (States →ₗ[ℝ] States)) : Prop where
  out {k} : k ∉ a.tracks → ∀ t x, R t x k = 0
  bound (t) {x B} : Ball x B → Output a r (R t x) (B / 2)

section

variable {a : Aut} {r : ℝ} {x y : States} {B C : ℝ}

lemma Ball.mb (h : Ball x B) (k) : MB (x k) := ⟨h.meas k, B, h.bound k⟩

lemma Output.rapid (h : Output a r x B) (k) : Rapid (x k) :=
  (h.mb k).rapid (r+1) fun q hq => by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (h.supp k q hq)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma Ball.nonneg (h : Ball x B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound .print 0)

lemma Ball.mono (h : Ball x B) (e : B ≤ C) : Ball x C :=
  ⟨h.meas, fun k q => (h.bound k q).trans e⟩

lemma Ball.zero (h : 0 ≤ B) : Ball 0 B :=
  ⟨fun _ => measurable_const, fun _ _ => (norm_zero.trans_le h)⟩

lemma Ball.add (h : Ball x B) (g : Ball y C) : Ball (x+y) (B+C) :=
  ⟨fun k => (h.meas k).add (g.meas k), fun k q =>
    (norm_add_le ..).trans (add_le_add (h.bound k q) (g.bound k q))⟩

lemma Ball.neg (h : Ball x B) : Ball (-x) B :=
  ⟨fun k => (h.meas k).neg, fun k q => (norm_neg _).trans_le (h.bound k q)⟩

lemma Output.mono (h : Output a r x B) (e : B ≤ C) : Output a r x C :=
  { h with toBall := h.toBall.mono e }

lemma Output.zero (h : 0 ≤ B) : Output a r 0 B :=
  ⟨.zero h, fun _ => rfl, fun _ _ e => (e rfl).elim⟩

end

/-! ## Finite Neumann sum in one year -/

abbrev YearRun := ℤ → States

section
variable (c : Calendar) (R : ℤ → (States →ₗ[ℝ] States))

/-- Shift along ticks; zero on lands. -/
def shift : YearRun →ₗ[ℝ] YearRun :=
  LinearMap.pi fun t => if c.Awake (t-1)
    then (R (t-1)).comp (LinearMap.proj (t-1)) else 0

lemma shift_zero {t} (ht : ¬ c.Awake (t-1)) (x) : shift c R x t = 0 := by
  simp [shift, ht]

lemma shift_awake {t} (ht : c.Awake (t-1)) (x) :
    shift c R x t = R (t-1) (x (t-1)) := by
  simp [shift, ht]

lemma shift_succ {t} (ht : c.Awake t) (x) :
    shift c R x (t+1) = R t (x t) := by
  rw [shift_awake c R (by simpa), add_sub_cancel_right]

/-- Sum of powers 1 through n. -/
def H : ℕ → (YearRun →ₗ[ℝ] YearRun)
  | 0 => 0
  | n+1 => (shift c R).comp (LinearMap.id + H n)

lemma H_zero (x) : H c R 0 x = 0 := rfl

lemma H_succ (n x) : H c R (n+1) x = shift c R (x + H c R n x) := rfl

lemma H_zero_at {t} (ht : ¬ c.Awake (t-1)) (n x) : H c R n x t = 0 := by
  cases n
  · rfl
  · apply shift_zero c R ht

lemma H_land (run : c.stop = none) (n x) : H c R n x 0 = 0 :=
  H_zero_at c R (fun h => (c.awake_pred.mp h).2 ⟨run, rfl⟩) n x

end

namespace Contractive

variable {a : Aut} {r : ℝ} {R : ℤ → (States →ₗ[ℝ] States)} (h : Contractive a r R)
variable {c : Calendar} {x : YearRun} {n : ℕ} {t : ℤ} {B : ℝ}
include h

lemma shift_out {k} (hk : k ∉ a.tracks) (x t) : shift c R x t k = 0 := by
  by_cases ht : c.Awake (t-1)
  · rw [shift_awake c R ht]; exact h.out hk _ _
  · rw [shift_zero c R ht]; rfl

lemma H_out {k} (hk : k ∉ a.tracks) (n x t) : H c R n x t k = 0 := by
  cases n
  · rfl
  · exact h.shift_out hk _ _

lemma sum (hB : 0 ≤ B) (hx : ∀ s, c.Awake s → t-n ≤ s → s < t → Ball (x s) B) :
    Output a r (H c R n x t) B := by
  induction n generalizing t with
  | zero => exact .zero hB
  | succ n ih =>
    by_cases ht : c.Awake (t-1)
    · rw [H_succ, shift_awake c R ht, Pi.add_apply]
      have j := ih (t := t-1) (fun s hs h₁ h₂ => hx s hs (by omega) (by omega))
      exact (h.bound _ ((hx _ ht (by omega) (by omega)).add j.toBall)).mono (by linarith)
    · rw [H_zero_at c R ht]
      exact .zero hB

lemma error (hB : 0 ≤ B) (hx : ∀ s, c.Awake s → t-n-1 ≤ s → s < t → Ball (x s) B) :
    Output a r (H c R n x t - shift c R (x + H c R n x) t) (B / 2 ^ (n+1)) := by
  induction n generalizing t
  all_goals
    by_cases ht : ¬ c.Awake (t-1)
    · rw [H_zero_at c R ht, shift_zero c R ht, sub_zero]
      exact .zero (by positivity)
    replace ht := not_not.mp ht
    rw [shift_awake c R ht]
  · rw [H_zero, add_zero, Pi.zero_apply, zero_sub, ← map_neg, pow_one]
    exact h.bound _ (hx _ ht (by omega) (by omega)).neg
  · rename_i n ih
    rw [H_succ, shift_awake c R ht, ← map_sub, Pi.add_apply, Pi.add_apply,
      add_sub_add_left_eq_sub, pow_succ, ← div_div]
    exact h.bound _ (ih (fun s hs h₁ h₂ => hx s hs (by omega) (by omega))).toBall

end Contractive

/-! ## Leading rules -/

section

variable [UIdx] (y : ℕ)

def factor (r : Bool) (i : Fin 3) : ℝ :=
  1 + nbr i * grid.width y + probeOffset r * grid.spacing y

def weight (r : Bool) (q : ℝ) : ℝ :=
  probeWeight probeOrder r ((q - 1) / grid.spacing y)

def probe (K : Kernels) (f : States) (r : Bool) (q : ℝ) : Aut.Vec :=
  fun i k => spread K.lift (f k) (factor y r i * q)

/-- Leading handover, on the transmit signal for one boot symbol;
uses also guard target. -/
def sendBase (K K' : Kernels) (f : Spec1) : Spec1 :=
  spread K'.r fun q =>
    let g := spread K.lift (guardTarget y K) q
    abs4 (spread K.lift f q) * g * conj g * conj g

variable [Press]

def bits (F : Frames) (t : ℤ) (k : Track) : ℤ → Bool :=
  fun i => Press.aut.bit (F.state y t i) k

def selfRaw (K : Kernels) (f : States) (k : Track) : Spec1 :=
  fun q => ∑ r, weight y r q * Press.aut.aligned k (probe y K f r q)

/-- Leading self step; ignores invalid tracks. -/
def selfRule (K : Kernels) (f : States) : States :=
  fun k => if k ∈ Press.aut.tracks then spread K.r (selfRaw y K f k) else 0

/-- Which tracks may fire on land. -/
def boot : Track → Option ℕ
  | .state n => if n ∈ Press.aut.boots then some n else none
  | _ => none

def sendRule (K K' : Kernels) (f : States) : States :=
  fun k => (boot k).elim 0 (fun n => sendBase y K K' (f (.tx n)))

end

/-! ## Reference guarantee -/

section

variable [Device] [Press] [UIdx]

/-- Existence of a printing guarantee; payload details immaterial here. -/
def Valid (F : Frames) (y : ℕ) : Prop :=
  ∃ s ε g gd, F.Valid cal grid Press.aut s y ε g gd

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Frames.Valid.reference {F : Frames} {s y ε g gd}
    (h : F.Valid cal grid Press.aut s y ε g gd) : Valid F y :=
  ⟨_, _, _, _, h⟩

lemma Valid.fit {F y} (h : Valid F y) (t) {k} (hk : k ∈ Press.aut.tracks) :
    BitsFit y (bits y F t k) := by
  obtain ⟨_, _, _, _, hv⟩ := h
  exact fun i hi => hv.band (t := t) fun e => by simp [bits, e, Press.aut.bit_zero hk] at hi

structure Good [Reference] (K : ℕ → Kernels) (F : Frames) (y : ℕ) : Prop where
  output (t) :
    Output Press.aut (2 * grid.radius y) (run K F y t) (giant 1303)
  land {k} : cal.stop = none → boot k = none → run K F y 0 k = 0
  halt {t} : cal.stop = none → cal.offTick y (grid.count y) + grid.count y ≤ t →
    ∀ k q, ‖run K F y t k q‖ ≤ cal.h y ^ ι
  stamp (t) {k} : k ∈ Press.aut.tracks → ∀ q,
    stampAt y 1 q * ‖run K F y t k q - tileValue y (bits y F t k) q‖ ≤ cal.h y ^ ι
  send : cal.stop = none →
    run K F (y+1) 0 = sendRule y (K y) (K (y+1)) (run K F y (cal.sendTick y))
  step {t} : cal.Awake t → ∀ k q,
    ‖run K F y (t+1) k q - selfRule y (K y) (run K F y t) k q‖ ≤ cal.h y ^ ι
  contracts : Contractive Press.aut (3 * grid.radius y) (diff K F y)
  taylor (t) {x B} : Ball x B → B ≤ 1 → ∀ k q,
    ‖selfRule y (K y) (run K F y t + x) k q - selfRule y (K y) (run K F y t) k q -
      diff K F y t x k q‖ ≤ giant 1304 * B ^ 2

end

end Reference

class ReferenceOK [Device] [Press] [Reference] : Prop where
  good [Scale] {K : Hy (ℕ → Kernels)} {F : Hy Frames} {y : Hy ℕ} :
    AliveYear y →
    KernelOK (K y) → KernelOK (K (y+1)) →
    Ev (Reference.Valid F y) → Ev (Reference.Valid F (y+1)) →
    Ev (Reference.Good K F y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
