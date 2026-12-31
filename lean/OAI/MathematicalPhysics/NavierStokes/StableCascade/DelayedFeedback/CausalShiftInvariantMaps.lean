module

public import OAI.Analysis.AsymptoticField.Point
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Paper IV, GL: causal shift-invariant linear maps

We work with histories in sup norm, ending "now" and indexed by lag. With this convention
one can do all the delayed feedback algebra without formal power series. A `CausalAutonomousOperators E F` is
simply a continuous linear map from histories with values in `E` to a value in `F`.
Applying it at *each* step gives a map on histories commuting with the delay; compose
lags using this action.

We use an exponential bound (see `CausalAutonomousOperators.Cost` in a companion module) which gives control
of lag truncations like in GL.i1. (Not every lag needs to satisfy such a bound:
the type by itself allows dependence on infinitely old history not captured by
individual coefficients.)
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.DelayedFeedback

open Analysis.AsymptoticField
open scoped FastNormed FastCol BoundedContinuousFunction

/-- Bounded histories, indexed by lag from the present. -/
def Hist (E : Type*) [NormedAddCommGroup E] := ℕ →ᵇ E

namespace Hist

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

instance : NormedAddCommGroup (Hist E) := inferInstanceAs (NormedAddCommGroup (ℕ →ᵇ E))

instance [Scale] [NormedSpace 𝓡 E] : NormedSpace 𝓡 (Hist E) :=
  inferInstanceAs (NormedSpace 𝓡 (ℕ →ᵇ E))

instance [CompleteSpace E] : CompleteSpace (Hist E) := inferInstanceAs (CompleteSpace (ℕ →ᵇ E))

instance : FunLike (Hist E) ℕ E := inferInstanceAs (FunLike (ℕ →ᵇ E) ℕ E)

@[ext]
lemma ext {w v : Hist E} : (∀ i, w i = v i) → w = v := DFunLike.ext _ _

@[simp] lemma zero_apply (i : ℕ) : (0 : Hist E) i = 0 := rfl
@[simp] lemma add_apply (w v : Hist E) (i : ℕ) : (w + v) i = w i + v i := rfl
@[simp] lemma sub_apply (w v : Hist E) (i : ℕ) : (w - v) i = w i - v i := rfl
@[simp] lemma smul_apply [Scale] [NormedSpace 𝓡 E] (a : 𝓡) (w : Hist E) (i : ℕ) :
    (a • w) i = a • w i := rfl
lemma norm_apply_le (w : Hist E) (i : ℕ) : ‖w i‖ ≤ ‖w‖ :=
  BoundedContinuousFunction.norm_coe_le_norm w i

lemma norm_le_iff {w : Hist E} {C : ℝ} : ‖w‖ ≤ C ↔ ∀ i, ‖w i‖ ≤ C :=
  BoundedContinuousFunction.norm_le_of_nonempty

def mk (f : ℕ → E) (C : ℝ) (h : ∀ i, ‖f i‖ ≤ C) : Hist E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete f C h

variable [Scale] [NormedSpace 𝓡 E] [NormedSpace 𝓡 F]

/-- Build a map into histories from a family of linear maps with a common bound. -/
def assemble (f : E → ℕ → F)
    (ha : ∀ x y i, f (x + y) i = f x i + f y i)
    (hs : ∀ (a : 𝓡) x i, f (a • x) i = a • f x i)
    (C : ℝ) (h : ∀ x i, ‖f x i‖ ≤ C * ‖x‖) : E →L[𝓡] Hist F :=
  let g : E →ₗ[𝓡] Hist F := {
    toFun x := mk (f x) _ (h x)
    map_add' x y := ext (ha x y)
    map_smul' a x := ext (hs a x)
  }
  g.mkContinuous C fun x => norm_le_iff.mpr (h x)

def eval (i : ℕ) : Hist E →L[𝓡] E := BoundedContinuousFunction.evalCLM 𝓡 i

@[simp] lemma eval_apply (i : ℕ) (w : Hist E) : eval i w = w i := rfl

/-- Shift to history ending `i` steps ago. -/
def drop (i : ℕ) : Hist E →L[𝓡] Hist E :=
  assemble (fun w j => w (j + i)) (fun _ _ _ => rfl) (fun _ _ _ => rfl) 1
    (fun w _ => (w.norm_apply_le _).trans_eq (one_mul _).symm)

@[simp] lemma drop_apply (i : ℕ) (w : Hist E) (j : ℕ) : drop i w j = w (j + i) := rfl

@[simp] lemma drop_drop (i j : ℕ) (w : Hist E) : drop i (drop j w) = drop (i + j) w :=
  ext fun k => congrArg w (Nat.add_assoc k i j)

lemma norm_drop_le (i : ℕ) (w : Hist E) : ‖drop i w‖ ≤ ‖w‖ :=
  norm_le_iff.mpr fun _ => w.norm_apply_le _

def constant : E →L[𝓡] Hist E :=
  assemble (fun x _ => x) (fun _ _ _ => rfl) (fun _ _ _ => rfl) 1
    (fun x _ => le_of_eq (one_mul ‖x‖).symm)

def spike (i : ℕ) : E →L[𝓡] Hist E :=
  assemble (fun x j => if j = i then x else 0)
    (fun x y j => by split <;> simp)
    (fun a x j => by split <;> simp)
    1 (fun x j => by split <;> simp)

@[simp] lemma spike_apply (i : ℕ) (x : E) (j : ℕ) :
    spike i x j = if j = i then x else 0 := rfl

/-- Prepend 0 to a history. -/
def pad : Hist E →L[𝓡] Hist E :=
  assemble (fun w i => if i = 0 then 0 else w (i - 1))
    (fun w v i => by split <;> simp)
    (fun a w i => by split <;> simp)
    1 (fun w i => by split <;> simp [norm_apply_le])

@[simp] lemma pad_zero (w : Hist E) : pad w 0 = 0 := rfl

@[simp] lemma pad_succ (w : Hist E) (i : ℕ) : pad w (i + 1) = w i := rfl

@[simp] lemma drop_one_pad (w : Hist E) : drop 1 (pad w) = w :=
  ext (pad_succ w)

lemma spike_add_pad (w : Hist E) : spike 0 (w 0) + pad (drop 1 w) = w := by
  apply ext
  rintro (_ | n)
  · exact add_zero (w 0)
  · exact zero_add (w (n + 1))

end Hist

variable [Scale]

/-- Autonomous, causal, bounded linear operators. -/
def CausalAutonomousOperators (E F : Type*) [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [NormedAddCommGroup F] [NormedSpace 𝓡 F] := Hist E →L[𝓡] F

namespace CausalAutonomousOperators

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  [NormedAddCommGroup G] [NormedSpace 𝓡 G]
  [NormedAddCommGroup H] [NormedSpace 𝓡 H]

/-- Value at the current step. -/
def cur (f : CausalAutonomousOperators E F) : Hist E →L[𝓡] F := f

def ofCur (f : Hist E →L[𝓡] F) : CausalAutonomousOperators E F := f

instance : AddCommGroup (CausalAutonomousOperators E F) := inferInstanceAs (AddCommGroup (Hist E →L[𝓡] F))

@[ext] lemma ext {f g : CausalAutonomousOperators E F} (h : ∀ w, f.cur w = g.cur w) : f = g :=
  DFunLike.ext f.cur g.cur h

/-- Apply a lag operator at every time; this action preserves composition
and commutes with every shift `Hist.drop i`. -/
def run (f : CausalAutonomousOperators E F) : Hist E →L[𝓡] Hist F :=
  Hist.assemble (fun w i => f.cur (Hist.drop i w))
    (fun w v i => by simp only [map_add])
    (fun a w i => by simp only [map_smul])
    ‖f.cur‖ (fun w i => (f.cur.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (w.norm_drop_le i) (norm_nonneg _)))

lemma run_apply (f : CausalAutonomousOperators E F) (w : Hist E) (i : ℕ) :
    f.run w i = f.cur (Hist.drop i w) := rfl

@[simp] lemma run_head (f : CausalAutonomousOperators E F) (w : Hist E) : f.run w 0 = f.cur w := rfl

lemma run_drop (f : CausalAutonomousOperators E F) (i : ℕ) (w : Hist E) :
    f.run (Hist.drop i w) = Hist.drop i (f.run w) := by
  ext j; simp only [Hist.drop_apply, run_apply, Hist.drop_drop]

lemma ext_run {f g : CausalAutonomousOperators E F} (h : ∀ w, f.run w = g.run w) : f = g :=
  ext fun w => by rw [← run_head, ← run_head, h]

@[simp] lemma cur_zero : (0 : CausalAutonomousOperators E F).cur = 0 := rfl
@[simp] lemma cur_add (f g : CausalAutonomousOperators E F) : (f + g).cur = f.cur + g.cur := rfl
@[simp] lemma cur_sub (f g : CausalAutonomousOperators E F) : (f - g).cur = f.cur - g.cur := rfl
@[simp] lemma cur_neg (f : CausalAutonomousOperators E F) : (-f).cur = -f.cur := rfl

@[simp] lemma run_sub (f g : CausalAutonomousOperators E F) : (f - g).run = f.run - g.run := rfl

/-! ## Composition -/

def comp (g : CausalAutonomousOperators F G) (f : CausalAutonomousOperators E F) : CausalAutonomousOperators E G := ofCur (g.cur.comp f.run)

scoped infixr:80 " ∘ᴴ " => comp

@[simp] lemma cur_comp (g : CausalAutonomousOperators F G) (f : CausalAutonomousOperators E F) (w : Hist E) :
    (g ∘ᴴ f).cur w = g.cur (f.run w) := rfl

@[simp] lemma run_comp (g : CausalAutonomousOperators F G) (f : CausalAutonomousOperators E F) (w : Hist E) :
    (g ∘ᴴ f).run w = g.run (f.run w) := by
  ext i; rw [run_apply, cur_comp, run_drop, run_apply]

lemma assoc (h : CausalAutonomousOperators G H) (g : CausalAutonomousOperators F G) (f : CausalAutonomousOperators E F) :
    (h ∘ᴴ g) ∘ᴴ f = h ∘ᴴ g ∘ᴴ f := by
  ext; simp only [cur_comp, run_comp]

@[simp] lemma zero_comp (f : CausalAutonomousOperators E F) : (0 : CausalAutonomousOperators F G) ∘ᴴ f = 0 := rfl
@[simp] lemma comp_zero (g : CausalAutonomousOperators F G) : g ∘ᴴ (0 : CausalAutonomousOperators E F) = 0 := ext fun _ => map_zero g.cur

lemma add_comp (k g : CausalAutonomousOperators F G) (f : CausalAutonomousOperators E F) :
    (k + g) ∘ᴴ f = k ∘ᴴ f + g ∘ᴴ f := rfl
lemma sub_comp (k g : CausalAutonomousOperators F G) (f : CausalAutonomousOperators E F) :
    (k - g) ∘ᴴ f = k ∘ᴴ f - g ∘ᴴ f := rfl
lemma comp_add (k : CausalAutonomousOperators F G) (f g : CausalAutonomousOperators E F) :
    k ∘ᴴ (f + g) = k ∘ᴴ f + k ∘ᴴ g := ext fun w => map_add k.cur (f.run w) (g.run w)
lemma comp_sub (k : CausalAutonomousOperators F G) (f g : CausalAutonomousOperators E F) :
    k ∘ᴴ (f - g) = k ∘ᴴ f - k ∘ᴴ g := ext fun w => map_sub k.cur (f.run w) (g.run w)

/-! ## Memoryless operators -/

def lift (A : E →L[𝓡] F) : CausalAutonomousOperators E F := ofCur (A.comp (Hist.eval 0))

@[simp] lemma cur_lift (A : E →L[𝓡] F) (w : Hist E) : (lift A).cur w = A (w 0) := rfl

lemma run_lift (A : E →L[𝓡] F) (w : Hist E) (i : ℕ) : (lift A).run w i = A (w i) := by
  rw [run_apply, cur_lift, Hist.drop_apply, Nat.zero_add]

@[simp] lemma lift_zero : lift (0 : E →L[𝓡] F) = 0 := rfl

lemma lift_comp (B : F →L[𝓡] G) (A : E →L[𝓡] F) :
    lift (B.comp A) = lift B ∘ᴴ lift A := rfl

instance : One (CausalAutonomousOperators E E) := ⟨lift (ContinuousLinearMap.id 𝓡 E)⟩

@[simp] lemma cur_one (w : Hist E) : (1 : CausalAutonomousOperators E E).cur w = w 0 := rfl
@[simp] lemma run_one (w : Hist E) : (1 : CausalAutonomousOperators E E).run w = w :=
  Hist.ext (run_lift (ContinuousLinearMap.id ..) w)

@[simp] lemma one_comp (f : CausalAutonomousOperators E F) : 1 ∘ᴴ f = f := rfl
@[simp] lemma comp_one (f : CausalAutonomousOperators E F) : f ∘ᴴ 1 = f := by ext; simp

/-! ## Block operations -/

def fst : CausalAutonomousOperators (E × F) E := lift (ContinuousLinearMap.fst 𝓡 E F)
def snd : CausalAutonomousOperators (E × F) F := lift (ContinuousLinearMap.snd 𝓡 E F)
def pair (f : CausalAutonomousOperators E F) (g : CausalAutonomousOperators E G) : CausalAutonomousOperators E (F × G) := ofCur (f.cur.prod g.cur)

@[simp] lemma cur_fst (w : Hist (E × F)) : fst.cur w = (w 0).1 := rfl
@[simp] lemma cur_snd (w : Hist (E × F)) : snd.cur w = (w 0).2 := rfl
@[simp] lemma cur_pair (f : CausalAutonomousOperators E F) (g : CausalAutonomousOperators E G) (w : Hist E) :
    (f.pair g).cur w = (f.cur w, g.cur w) := rfl

@[simp] lemma fst_pair (f : CausalAutonomousOperators E F) (g : CausalAutonomousOperators E G) : fst ∘ᴴ f.pair g = f := rfl
@[simp] lemma snd_pair (f : CausalAutonomousOperators E F) (g : CausalAutonomousOperators E G) : snd ∘ᴴ f.pair g = g := rfl
@[simp] lemma pair_self : (pair fst snd : CausalAutonomousOperators (E × F) _) = 1 :=
  rfl

@[simp] lemma pair_comp (g : CausalAutonomousOperators F G) (h : CausalAutonomousOperators F H) (f : CausalAutonomousOperators E F) :
    g.pair h ∘ᴴ f = (g ∘ᴴ f).pair (h ∘ᴴ f) := rfl

lemma pair_add_pair (f g : CausalAutonomousOperators E F) (h k : CausalAutonomousOperators E G) :
    f.pair h + g.pair k = (f + g).pair (h + k) := rfl

lemma pair_sub_pair (f g : CausalAutonomousOperators E F) (h k : CausalAutonomousOperators E G) :
    f.pair h - g.pair k = (f - g).pair (h - k) := rfl

def inl : CausalAutonomousOperators E (E × F) := pair 1 0
def inr : CausalAutonomousOperators F (E × F) := pair 0 1

@[simp] lemma fst_inr : (fst : CausalAutonomousOperators (E × F) _) ∘ᴴ inr = 0 := fst_pair ..

/-! ## Instantaneous coefficient and DC gain -/

inductive Mode
  | now
  | dc

def Mode.input : Mode → (E →L[𝓡] Hist E)
  | .now => Hist.spike 0
  | .dc => Hist.constant

lemma Mode.input_head (m : Mode) (x : E) : m.input x 0 = x := by cases m <;> rfl

/-- Evaluate at delay 0 (instantaneous coefficient), or 1 (DC gain). -/
def gain (m : Mode) (f : CausalAutonomousOperators E F) : E →L[𝓡] F := f.cur.comp m.input

section

variable (m : Mode)

lemma gain_apply (f : CausalAutonomousOperators E F) (x : E) : f.gain m x = f.cur (m.input x) := rfl

@[simp] lemma gain_sub (f g : CausalAutonomousOperators E F) : (f - g).gain m = f.gain m - g.gain m := rfl

lemma run_input (f : CausalAutonomousOperators E F) (x : E) : f.run (m.input x) = m.input (f.gain m x) := by
  ext i
  cases m with
  | now =>
    cases i with
    | zero => rfl
    | succ i => exact map_zero f.cur
  | dc => rfl

@[simp] lemma gain_comp (g : CausalAutonomousOperators F G) (f : CausalAutonomousOperators E F) :
    (g ∘ᴴ f).gain m = (g.gain m).comp (f.gain m) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [gain_apply, cur_comp, run_input]
  rfl

@[simp] lemma gain_lift (A : E →L[𝓡] F) : (lift A).gain m = A := by
  apply ContinuousLinearMap.ext
  intro x
  rw [gain_apply, cur_lift, Mode.input_head]

@[simp] lemma gain_one : (1 : CausalAutonomousOperators E E).gain m = ContinuousLinearMap.id 𝓡 E :=
  gain_lift m _

end

/-! ## The delay and removing the instantaneous coefficient -/

/-- Monomial of degree one. -/
def delay : CausalAutonomousOperators E E := ofCur (Hist.eval 1)

@[simp] lemma cur_delay (w : Hist E) : delay.cur w = w 1 := rfl

@[simp] lemma run_delay (w : Hist E) : delay.run w = Hist.drop 1 w := by
  ext i; simp only [run_apply, cur_delay, Hist.drop_apply, Nat.add_comm 1]

@[simp] lemma gain_now_delay : (delay : CausalAutonomousOperators E E).gain .now = 0 := rfl

@[simp] lemma gain_dc_delay : delay.gain .dc = ContinuousLinearMap.id 𝓡 E := rfl

lemma delay_comm (f : CausalAutonomousOperators E F) : delay ∘ᴴ f = f ∘ᴴ delay := by
  ext w; simp only [cur_comp, cur_delay, run_delay, run_apply]

/-- See GL.i1: `past` removes the instantaneous coefficient and divides by delay. -/
def past (f : CausalAutonomousOperators E F) : CausalAutonomousOperators E F := ofCur (f.cur.comp Hist.pad)

lemma cur_past (f : CausalAutonomousOperators E F) (w : Hist E) : f.past.cur w = f.cur (Hist.pad w) := rfl

lemma split (f : CausalAutonomousOperators E F) : lift (f.gain .now) + f.past ∘ᴴ delay = f := by
  ext w
  simp only [cur_add, add_apply, cur_comp, cur_lift, cur_past, run_delay,
    gain_apply, Mode.input, ← map_add, Hist.spike_add_pad]

lemma past_delay_of_gain_now {f : CausalAutonomousOperators E F} (h : f.gain .now = 0) :
    f.past ∘ᴴ delay = f := by simpa only [h, lift_zero, zero_add] using split f

@[simp] lemma past_sub (f g : CausalAutonomousOperators E F) : (f - g).past = f.past - g.past := rfl

@[simp] lemma past_comp_delay (f : CausalAutonomousOperators E F) : (f ∘ᴴ delay).past = f := by
  ext w
  rw [cur_past, cur_comp, run_delay, Hist.drop_one_pad]

end CausalAutonomousOperators

end StableCascade.DelayedFeedback

end

end OAI.MathematicalPhysics.NavierStokes
