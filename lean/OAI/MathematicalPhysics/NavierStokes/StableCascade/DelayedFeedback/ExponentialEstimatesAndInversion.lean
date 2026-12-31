module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedback.CausalShiftInvariantMaps
public import OAI.Analysis.AsymptoticField.Ultrametric
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# GL: exponential estimates and inversion

`CausalAutonomousOperators.Cost` and `CausalAutonomousOperators.Stable` are an operator bound and an inverse bound, in a weighted sup
norm with more weight given to more recent entries. They also imply the same bounds
without weights. We develop the basic Neumann argument of GL.i (including perturbations)
at any such weight.

For weights of base `> 1`, one gets exponential decay of distant-past effects, as will be
used to truncate feedback laws. There's no need for an infinite series calculus; `Cost`
directly adds (logarithmic costs) under composition.

We also develop finite-window representation and truncation.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.DelayedFeedback

open Analysis.AsymptoticField Filter IsUltrametricDist
open scoped FastNormed FastCol
open Real (exp)

/-- Operator norm via images of balls. -/
lemma op_le [Scale] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    {f : E →L[𝓡] F} {a : ℝ}
    (h : ∀ {x t}, ‖x‖ ≤ exp t → ‖f x‖ ≤ exp (a + t)) :
    ‖f‖ ≤ exp a := by
  refine f.opNorm_le_bound (Real.exp_pos _).le fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  rw [← Real.exp_log (norm_pos_iff.mpr hx), ← Real.exp_add]
  exact h (Real.exp_log (norm_pos_iff.mpr hx)).ge

lemma image_le [Scale] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [NormedAddCommGroup F] [NormedSpace 𝓡 F]
    {f : E →L[𝓡] F} {a t : ℝ} {x : E}
    (h : ‖f‖ ≤ exp a) (hx : ‖x‖ ≤ exp t) :
    ‖f x‖ ≤ exp (a + t) := by
  rw [Real.exp_add]
  exact (f.le_of_opNorm_le h x).trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)

/-- Logarithmic rate. -/
structure Rate where
  s : ℝ
  nn : 0 ≤ s

instance : Zero Rate := ⟨⟨0, le_rfl⟩⟩

@[simp] lemma Rate.zero_s : (0 : Rate).s = 0 := rfl

variable {r s : Rate} {a b c : ℝ}

namespace Hist

variable {E : Type*} [NormedAddCommGroup E] {w : Hist E}

/-- Exponential envelope (recent entries controlled better). -/
def Bound (w : Hist E) (r : Rate) (b : ℝ) : Prop :=
  ∀ i, ‖w i‖ ≤ exp (b + r.s * i)

lemma Bound.head (h : w.Bound r b) : ‖w 0‖ ≤ exp b := by simpa using h 0

lemma Bound.mono (h : w.Bound r a) (hab : a ≤ b) : w.Bound r b :=
  fun i => (h i).trans (Real.exp_le_exp.mpr (by gcongr))

lemma Bound.rate (h : w.Bound r b) (hrs : r.s ≤ s.s) : w.Bound s b :=
  fun i => (h i).trans (Real.exp_le_exp.mpr (by gcongr))

lemma bound_zero_iff : w.Bound 0 b ↔ ‖w‖ ≤ exp b := by simp [Bound, norm_le_iff]

lemma bound_of_norm (h : ‖w‖ ≤ exp b) : w.Bound r b := (bound_zero_iff.mpr h).rate r.nn

variable [Scale] [NormedSpace 𝓡 E]

lemma Bound.drop (h : w.Bound r b) (i : ℕ) :
    (drop i w).Bound r (b + r.s * i) := by
  intro j
  rw [drop_apply]
  refine (h _).trans (Real.exp_le_exp.mpr ?_)
  rw [Nat.cast_add, mul_add, add_assoc, add_comm (r.s * (i : ℝ))]

lemma Bound.pad (h : w.Bound r b) : (pad w).Bound r b := by
  intro i
  cases i with
  | zero =>
    rw [pad_zero, norm_zero]
    exact (Real.exp_pos _).le
  | succ i =>
    rw [pad_succ]
    refine (h i).trans (Real.exp_le_exp.mpr ?_)
    have := r.nn
    gcongr
    omega

end Hist

namespace CausalAutonomousOperators

variable [Scale] {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  [NormedAddCommGroup G] [NormedSpace 𝓡 G]

/-- Weighted operator bound (logarithmic). -/
structure Cost (f : CausalAutonomousOperators E F) (r : Rate) (a : ℝ) : Prop where
  bound {w : Hist E} {b : ℝ} : w.Bound r b → ‖f.cur w‖ ≤ exp (a + b)

variable {f : CausalAutonomousOperators E F}

lemma Cost.mono (h : f.Cost r a) (hab : a ≤ b) : f.Cost r b :=
  ⟨fun hw => (h.bound hw).trans (Real.exp_le_exp.mpr (by gcongr))⟩

lemma Cost.rate (h : f.Cost r a) (hsr : s.s ≤ r.s) : f.Cost s a :=
  ⟨fun hw => h.bound (hw.rate hsr)⟩

lemma Cost.bound_run (h : f.Cost r a) {w : Hist E} (hw : w.Bound r b) :
    (f.run w).Bound r (a + b) := by
  intro i
  rw [run_apply, add_assoc]
  exact h.bound (hw.drop _)

lemma Cost.norm_cur (h : f.Cost r a) : ‖f.cur‖ ≤ exp a :=
  op_le fun hw => h.bound (Hist.bound_of_norm hw)

lemma Cost.norm_run (h : f.Cost r a) : ‖f.run‖ ≤ exp a :=
  op_le fun hw => Hist.bound_zero_iff.mp
    ((h.rate (s := 0) r.nn).bound_run (Hist.bound_of_norm hw))

lemma Cost.norm_gain (h : f.Cost r a) (m : Mode) : ‖f.gain m‖ ≤ exp a := by
  refine op_le fun {_ _} hx => ?_
  rw [gain_apply]
  refine h.bound (Hist.bound_of_norm (Hist.norm_le_iff.mpr fun i => ?_))
  cases m with
  | dc => exact hx
  | now =>
    rw [Mode.input, Hist.spike_apply]
    split
    · exact hx
    · rw [norm_zero]
      exact (Real.exp_pos _).le

lemma cost_zero : (0 : CausalAutonomousOperators E F).Cost r a :=
  ⟨fun _ => by simpa using (Real.exp_pos _).le⟩

lemma Cost.add [IsUltrametricDist F] {g : CausalAutonomousOperators E F} (h : f.Cost r a) (k : g.Cost r a) :
    (f + g).Cost r a :=
  ⟨fun hw => um_add (h.bound hw) (k.bound hw)⟩

lemma Cost.add_max [IsUltrametricDist F] {g : CausalAutonomousOperators E F} (h : f.Cost r a) (k : g.Cost r b) :
    (f + g).Cost r (max a b) :=
  (h.mono (le_max_left ..)).add (k.mono (le_max_right ..))

lemma Cost.neg (h : f.Cost r a) : (-f).Cost r a := ⟨fun hw => by simpa using h.bound hw⟩

lemma Cost.sub [IsUltrametricDist F] {g : CausalAutonomousOperators E F} (h : f.Cost r a) (k : g.Cost r a) :
    (f - g).Cost r a := by rw [sub_eq_add_neg]; exact h.add k.neg

lemma Cost.sub_max [IsUltrametricDist F] {g : CausalAutonomousOperators E F} (h : f.Cost r a) (k : g.Cost r b) :
    (f - g).Cost r (max a b) := by rw [sub_eq_add_neg]; exact h.add_max k.neg

lemma Cost.flip {g : CausalAutonomousOperators E F} (h : (f - g).Cost r a) : (g - f).Cost r a :=
  neg_sub f g ▸ h.neg

lemma Cost.comp {g : CausalAutonomousOperators F G} (h : g.Cost r a) (k : f.Cost r b) :
    (g ∘ᴴ f).Cost r (a + b) := by
  refine ⟨fun hw => ?_⟩
  rw [cur_comp, add_assoc]
  exact h.bound (k.bound_run hw)

lemma cost_lift {A : E →L[𝓡] F} (h : ‖A‖ ≤ exp a) : (lift A).Cost r a :=
  ⟨fun hw => image_le (f := A) h hw.head⟩

lemma cost_one : (1 : CausalAutonomousOperators E E).Cost r 0 :=
  ⟨fun hw => by rw [zero_add, cur_one]; exact hw.head⟩

lemma cost_delay : (delay : CausalAutonomousOperators E E).Cost r r.s :=
  ⟨fun hw => by rw [add_comm]; simpa using hw 1⟩

lemma Cost.past (h : f.Cost r a) : f.past.Cost r a :=
  ⟨fun hw => h.bound hw.pad⟩

lemma cost_fst : (fst : CausalAutonomousOperators (E × F) _).Cost r 0 :=
  cost_lift (by rw [Real.exp_zero]; exact ContinuousLinearMap.norm_fst_le ..)

lemma cost_snd : (snd : CausalAutonomousOperators (E × F) _).Cost r 0 :=
  cost_lift (by rw [Real.exp_zero]; exact ContinuousLinearMap.norm_snd_le ..)

lemma Cost.pair {g : CausalAutonomousOperators E G} (h : f.Cost r a) (k : g.Cost r a) :
    (f.pair g).Cost r a := by
  refine ⟨fun hw => ?_⟩
  rw [cur_pair, Prod.norm_def]
  exact max_le (h.bound hw) (k.bound hw)

lemma cost_inl : (inl : CausalAutonomousOperators E (E × F)).Cost r 0 :=
  cost_one.pair cost_zero

lemma cost_inr : (inr : CausalAutonomousOperators F (E × F)).Cost r 0 :=
  cost_zero.pair cost_one

lemma Cost.pre {k : CausalAutonomousOperators G E} (h : f.Cost r a) (hk : k.Cost r 0) :
    (f ∘ᴴ k).Cost r a := (h.comp hk).mono (add_zero _).le

lemma Cost.post {g : CausalAutonomousOperators F G} (h : f.Cost r a) (hg : g.Cost r 0) :
    (g ∘ᴴ f).Cost r a := (hg.comp h).mono (zero_add _).le

/-! ## Inversion -/

/-- Only for use with a stability hypothesis. -/
def inv (f : CausalAutonomousOperators E F) : CausalAutonomousOperators F E := Classical.epsilon (fun g => f ∘ᴴ g = 1)

/-- The system with this residual map has an inverse, also causal and shift invariant,
with a weighted bound. -/
structure Stable (f : CausalAutonomousOperators E F) (r : Rate) (a : ℝ) : Prop where
  left : f.inv ∘ᴴ f = 1
  right : f ∘ᴴ f.inv = 1
  cost : f.inv.Cost r a

lemma stable_of {g : CausalAutonomousOperators F E} (hl : g ∘ᴴ f = 1) (hr : f ∘ᴴ g = 1)
    (hc : g.Cost r a) : f.Stable r a := by
  have h : f ∘ᴴ f.inv = 1 := Classical.epsilon_spec (p := fun k => f ∘ᴴ k = 1) ⟨_, hr⟩
  have e : g = f.inv := by
    calc
      _ = g ∘ᴴ f ∘ᴴ f.inv := by rw [h, comp_one]
      _ = _ := by rw [← assoc, hl, one_comp]
  subst g
  exact ⟨hl, hr, hc⟩

lemma Stable.mono (h : f.Stable r a) (hab : a ≤ b) : f.Stable r b :=
  ⟨h.left, h.right, h.cost.mono hab⟩

lemma Stable.rate (h : f.Stable r a) (hsr : s.s ≤ r.s) : f.Stable s a :=
  ⟨h.left, h.right, h.cost.rate hsr⟩

lemma Stable.comp {g : CausalAutonomousOperators F G} (h : g.Stable r a) (k : f.Stable r b) :
    (g ∘ᴴ f).Stable r (a + b) := by
  rw [add_comm]
  refine stable_of ?_ ?_ (k.cost.comp h.cost)
  · rw [assoc, ← assoc g.inv, h.left, one_comp, k.left]
  · rw [assoc, ← assoc f, k.right, one_comp, h.right]

lemma Stable.run_left (h : f.Stable r a) (w : Hist E) : f.inv.run (f.run w) = w := by
  rw [← run_comp, h.left, run_one]

lemma Stable.run_right (h : f.Stable r a) (w : Hist F) : f.run (f.inv.run w) = w := by
  rw [← run_comp, h.right, run_one]

lemma Stable.gain_left (h : f.Stable r a) (m : Mode) (x : E) :
    f.inv.gain m (f.gain m x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← gain_comp, h.left, gain_one]
  rfl

lemma Stable.gain_right (h : f.Stable r a) (m : Mode) (x : F) :
    f.gain m (f.inv.gain m x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← gain_comp, h.right, gain_one]
  rfl

/-- Descend history-space inverse to a lag. -/
lemma stable_of_run (g : Hist F →L[𝓡] Hist E)
    (hl : ∀ w, g (f.run w) = w) (hr : ∀ w, f.run (g w) = w)
    (hc : ∀ {w : Hist F} {b : ℝ}, w.Bound r b → ‖g w 0‖ ≤ exp (a + b)) :
    f.Stable r a := by
  let k := ofCur ((Hist.eval 0).comp g)
  have hdrop (i : ℕ) (w : Hist F) : g (Hist.drop i w) = Hist.drop i (g w) := by
    calc
      _ = g (f.run (Hist.drop i (g w))) := by rw [run_drop, hr]
      _ = _ := hl _
  have hk (w : Hist F) : k.run w = g w := by
    ext i
    change g (Hist.drop i w) 0 = _
    rw [hdrop, Hist.drop_apply, Nat.zero_add]
  exact stable_of (g := k)
    (ext_run fun w => by rw [run_comp, hk, hl, run_one])
    (ext_run fun w => by rw [run_comp, hk, hr, run_one])
    ⟨fun hw => hc hw⟩

def iter (p : CausalAutonomousOperators E E) : ℕ → CausalAutonomousOperators E E
  | 0 => 1
  | n + 1 => p ∘ᴴ p.iter n

lemma run_iter (p : CausalAutonomousOperators E E) (n : ℕ) : (p.iter n).run = p.run ^ n := by
  induction n with
  | zero => ext; simp [iter]
  | succ n ih =>
    rw [iter, pow_succ']
    apply ContinuousLinearMap.ext
    intro w
    rw [run_comp, ih]
    rfl

variable {p : CausalAutonomousOperators E E}

/-- Neumann series in the ordinary operator norm; retain the weighted bound.
Any geometric decay of iterates suffices. -/
lemma neumann_iter [CompleteSpace E] [IsUltrametricDist E] (hb : b < 0)
    (h : ∀ n : ℕ, (p.iter n).Cost r (a + n * b)) :
    (1 - p).Stable r a := by
  have hs : Summable (fun n : ℕ => p.run ^ n) := by
    have hg := summable_geometric_of_lt_one (Real.exp_pos b).le
      (Real.exp_lt_one_iff.mpr hb)
    refine (hg.mul_left (exp a)).of_norm_bounded (fun n => ?_)
    rw [← run_iter, ← Real.exp_nat_mul, ← Real.exp_add]
    exact (h n).norm_run
  have eq : (1 - p).run = 1 - p.run := by
    apply ContinuousLinearMap.ext
    intro w
    simp
  refine stable_of_run (∑' n : ℕ, p.run ^ n) ?_ ?_ ?_
  · rw [eq]
    exact DFunLike.congr_fun hs.tsum_pow_mul_one_sub
  · rw [eq]
    exact DFunLike.congr_fun hs.one_sub_mul_tsum_pow
  · intro w c hw
    let eval := (Hist.eval 0).comp (ContinuousLinearMap.apply 𝓡 (Hist E) w)
    change ‖eval (∑' n : ℕ, p.run ^ n)‖ ≤ _
    rw [eval.map_tsum hs]
    refine norm_tsum_le_of_forall_le fun n => ?_
    rw [← run_iter]
    have hn := (h n).mono (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg n) hb.le))
    exact (hn.bound_run hw).head

lemma neumann [CompleteSpace E] [IsUltrametricDist E]
    (h : p.Cost r a) (ha : a < 0) :
    (1 - p).Stable r 0 := by
  apply neumann_iter ha
  simp only [zero_add]
  intro n
  induction n with
  | zero =>
    rw [iter, Nat.cast_zero, zero_mul]
    exact cost_one
  | succ n ih =>
    rw [iter, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact h.comp ih

lemma stable_near_one [CompleteSpace E] [IsUltrametricDist E]
    (h : (p - 1).Cost r a) (ha : a < 0) : p.Stable r 0 := by
  simpa only [sub_sub_cancel] using neumann h.flip ha

lemma Stable.perturb [CompleteSpace E] [IsUltrametricDist E] {g : CausalAutonomousOperators E F}
    (h : f.Stable r a) (he : (g - f).Cost r b) (hs : a + b < 0) : g.Stable r a := by
  have eq : f ∘ᴴ (1 - f.inv ∘ᴴ (f - g)) = g := by
    rw [comp_sub, comp_one, ← assoc, h.right, one_comp, sub_sub_cancel]
  rw [← eq]
  exact (h.comp (neumann (h.cost.comp he.flip) hs)).mono (add_zero _).le

lemma stable_of_sq_zero [IsUltrametricDist E] (hz : p ∘ᴴ p = 0) (h : p.Cost r a) :
    (1 - p).Stable r (max 0 a) ∧ (1 + p).Stable r (max 0 a) := by
  have hl : (1 - p) ∘ᴴ (1 + p) = 1 := by simp [sub_comp, comp_add, hz]
  have hr : (1 + p) ∘ᴴ (1 - p) = 1 := by simp [add_comp, comp_sub, hz]
  exact ⟨stable_of hr hl (cost_one.add_max h), stable_of hl hr (cost_one.sub_max h)⟩

/-! ## Low rank update -/

lemma stable_swap [IsUltrametricDist E] {g : CausalAutonomousOperators F E} (hf : f.Cost r a) (hg : g.Cost r b)
    (h : (1 - f ∘ᴴ g).Stable r c) :
    (1 - g ∘ᴴ f).Stable r (max 0 (b + (c + a))) := by
  let p := 1 - g ∘ᴴ f
  let q := 1 - f ∘ᴴ g
  have hf' : f ∘ᴴ p = q ∘ᴴ f := by
    simp [p, q, sub_comp, comp_sub, assoc]
  have hg' : p ∘ᴴ g = g ∘ᴴ q := by simp [p, q, sub_comp, comp_sub, assoc]
  have hp : p + g ∘ᴴ f = 1 := sub_add_cancel _ _
  change q.Stable _ _ at h
  change p.Stable _ _
  refine stable_of ?_ ?_ (cost_one.add_max (hg.comp (h.cost.comp hf)))
  · rw [add_comp, one_comp, assoc, assoc, hf', ← assoc q.inv, h.left, one_comp, hp]
  · rw [comp_add, comp_one, ← assoc, hg', assoc, ← assoc q, h.right, one_comp, hp]

/-- Restoring the full system from stability of the reduced system.
Indeed, `A z - B v = w`, `v = C z` reduces to `v - C (A⁻¹ (B v)) = C (A⁻¹ w)`. -/
lemma feedback [IsUltrametricDist E] {A : CausalAutonomousOperators E F} {B : CausalAutonomousOperators G F} {C : CausalAutonomousOperators E G} {d : ℝ}
    (hA : A.Stable r a) (hB : B.Cost r b) (hC : C.Cost r c)
    (h : (1 - C ∘ᴴ A.inv ∘ᴴ B).Stable r d) :
    (A - B ∘ᴴ C).Stable r (a + max 0 ((a + b) + (d + c))) := by
  have h' := stable_swap hC (hA.cost.comp hB) h
  have eq : A ∘ᴴ (1 - (A.inv ∘ᴴ B) ∘ᴴ C) = A - B ∘ᴴ C := by
    rw [comp_sub, comp_one, assoc, ← assoc A, hA.right, one_comp]
  rw [← eq]
  exact hA.comp h'

end CausalAutonomousOperators

end StableCascade.DelayedFeedback

/-!
## Finite windows

* `window d`: restrict the input to lags `0,...,d` (zero before the window).
* `block d`: output a whole window under this convention.
* `cut d`: truncate to finite lag.

`block` preserves composition; so e.g. any window of an inverse obtained by our
stability lemmas can be characterized by just a finite number of steps.
There's also quantitative approximation by truncations, allowing a little loss
in exponential rate.
-/

namespace StableCascade.DelayedFeedback

/-- Indexed from present to past; a window includes the present. -/
abbrev Win (E : Type*) (d : ℕ) := Fin (d + 1) → E

open Analysis.AsymptoticField
open scoped FastNormed FastCol
open Real (exp)

variable [Scale] {r s : Rate} {d e : ℕ} {a b : ℝ}

namespace Hist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

def window (d : ℕ) : Hist E →L[𝓡] Win E d := ContinuousLinearMap.pi (fun i => eval i)

def extend : Win E d →L[𝓡] Hist E :=
  assemble (fun v i => if h : i < d + 1 then v ⟨i, h⟩ else 0)
    (fun v w i => by split <;> simp)
    (fun a v i => by split <;> simp)
    1 (fun v i => by split <;> simp [norm_le_pi_norm])

@[simp] lemma window_apply (d : ℕ) (w : Hist E) (i : Fin (d + 1)) :
    window d w i = w i := rfl

lemma extend_apply (v : Win E d) (i : ℕ) :
    extend v i = if h : i < d + 1 then v ⟨i, h⟩ else 0 := rfl

@[simp] lemma extend_fin (v : Win E d) (i : Fin (d + 1)) :
    extend v i = v i := by rw [extend_apply, dite_eq_left i.isLt]

lemma norm_extend_le (v : Win E d) : ‖extend v‖ ≤ ‖v‖ := by
  refine norm_le_iff.mpr fun i => ?_
  rw [extend_apply]
  split
  · exact norm_le_pi_norm v _
  · simp

lemma extend_window_apply (w : Hist E) (d i : ℕ) :
    extend (window d w) i = if i ≤ d then w i else 0 := by
  rw [extend_apply]
  simp only [Nat.lt_succ_iff, window_apply]
  rfl

lemma extend_window_eq (w : Hist E) (h : ∀ i, d < i → w i = 0) :
    extend (window d w) = w := by
  ext i
  rw [extend_window_apply]
  split
  · rfl
  · exact (h i (by omega)).symm

lemma Bound.window_norm {w : Hist E} (hw : w.Bound r b) (d : ℕ) :
    ‖window d w‖ ≤ exp (r.s * d + b) := by
  rw [add_comm _ b]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i =>
    (hw i).trans (Real.exp_le_exp.mpr ?_)
  have := r.nn
  gcongr
  exact Nat.le_of_lt_succ i.isLt

lemma Bound.window {w : Hist E} (hw : w.Bound r b) (d : ℕ) :
    (extend (window d w)).Bound r b := by
  intro i
  rw [extend_window_apply]
  split
  · exact hw i
  · rw [norm_zero]
    exact (Real.exp_pos _).le

lemma Bound.tail {w : Hist E} (hw : w.Bound s b) (hsr : s.s ≤ r.s) (d : ℕ) :
    (w - extend (Hist.window d w)).Bound r ((s.s - r.s) * (d + 1) + b) := by
  intro i
  rw [sub_apply, extend_window_apply]
  split
  · rw [sub_self, norm_zero]
    exact (Real.exp_pos _).le
  rw [sub_zero]
  refine (hw i).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [show (d : ℝ) + 1 ≤ i by exact_mod_cast (by omega : d + 1 ≤ i)]

end Hist

namespace CausalAutonomousOperators

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  [NormedAddCommGroup G] [NormedSpace 𝓡 G]

/-- Make a lag of degree at most d from a CLM on a window. -/
def ofWindow (A : Win E d →L[𝓡] F) : CausalAutonomousOperators E F :=
  ofCur (A.comp (Hist.window d))

@[simp] lemma cur_ofWindow (A : Win E d →L[𝓡] F) (w : Hist E) :
    (ofWindow A).cur w = A (Hist.window d w) := rfl

/-- Response at current step with input zero before window. -/
def window (d : ℕ) (f : CausalAutonomousOperators E F) : Win E d →L[𝓡] F :=
  f.cur.comp Hist.extend

lemma window_apply (f : CausalAutonomousOperators E F) (v : Win E d) :
    f.window d v = f.cur (Hist.extend v) := rfl

@[simp] lemma window_sub (d : ℕ) (f g : CausalAutonomousOperators E F) :
    (f - g).window d = f.window d - g.window d := rfl
@[simp] lemma window_lift_comp (d : ℕ) (A : F →L[𝓡] G) (f : CausalAutonomousOperators E F) :
    (lift A ∘ᴴ f).window d = A.comp (f.window d) := by
  ext; simp [window_apply]

/-- Response on a window with input zero before window. -/
def block (d : ℕ) (f : CausalAutonomousOperators E F) : Win E d →L[𝓡] Win F d :=
  (Hist.window d).comp (f.run.comp Hist.extend)

lemma block_apply (f : CausalAutonomousOperators E F) (v : Win E d) (i : Fin (d + 1)) :
    f.block d v i = f.run (Hist.extend v) i := rfl

lemma extend_block (f : CausalAutonomousOperators E F) (v : Win E d) :
    Hist.extend (f.block d v) = f.run (Hist.extend v) := by
  refine Hist.extend_window_eq (d := d) (f.run (Hist.extend v)) (fun i hi => ?_)
  have h : Hist.drop i (Hist.extend v) = 0 := by
    ext j
    rw [Hist.drop_apply, Hist.extend_apply, dite_eq_right (by omega), Hist.zero_apply]
  rw [run_apply, h, map_zero]

lemma block_window (f : CausalAutonomousOperators E F) (v : Win E d) :
    f.block d v 0 = f.window d v := f.run_head _

@[simp] lemma block_one (d : ℕ) (v : Win E d) : (1 : CausalAutonomousOperators E E).block d v = v := by
  ext i
  rw [block_apply, run_one, Hist.extend_fin]

@[simp] lemma block_comp (d : ℕ) (g : CausalAutonomousOperators F G) (f : CausalAutonomousOperators E F) (v : Win E d) :
    (g ∘ᴴ f).block d v = g.block d (f.block d v) := by
  ext i
  rw [block_apply, block_apply, run_comp, extend_block]

variable {f : CausalAutonomousOperators E F}

lemma Stable.block_left (h : f.Stable r a) (v : Win E d) :
    f.inv.block d (f.block d v) = v := by rw [← block_comp, h.left, block_one]

lemma Stable.block_right (h : f.Stable r a) (v : Win F d) :
    f.block d (f.inv.block d v) = v := by rw [← block_comp, h.right, block_one]

lemma Cost.norm_window (h : f.Cost r a) (d : ℕ) : ‖f.window d‖ ≤ exp a :=
  op_le fun hw => h.bound (Hist.bound_of_norm ((Hist.norm_extend_le _).trans hw))

lemma cost_ofWindow {A : Win E d →L[𝓡] F} (r : Rate) (h : ‖A‖ ≤ exp a) :
    (ofWindow A).Cost r (a + r.s * d) := by
  refine ⟨fun hw => ?_⟩
  rw [cur_ofWindow, add_assoc]
  exact image_le h (hw.window_norm d)

/-- Truncate to finite lag d. -/
def cut (d : ℕ) (f : CausalAutonomousOperators E F) : CausalAutonomousOperators E F := ofWindow (f.window d)

lemma cur_cut (d : ℕ) (f : CausalAutonomousOperators E F) (w : Hist E) :
    (f.cut d).cur w = f.cur (Hist.extend (Hist.window d w)) := rfl

lemma Cost.cut (h : f.Cost r a) (d : ℕ) : (f.cut d).Cost r a :=
  ⟨fun hw => h.bound (hw.window d)⟩

/-- Truncation error with loss of rate. -/
lemma Cost.tail (h : f.Cost r a) (hsr : s.s ≤ r.s) (d : ℕ) :
    (f - f.cut d).Cost s (a + (s.s - r.s) * (d + 1)) := by
  refine ⟨fun hw => ?_⟩
  rw [cur_sub, sub_apply, cur_cut, ← map_sub, add_assoc]
  exact h.bound (hw.tail hsr d)

lemma Cost.of_window [IsUltrametricDist F] (h : f.Cost r a) (hsr : s.s ≤ r.s)
    (hw : ‖f.window d‖ ≤ exp b) :
    f.Cost s (max (a + (s.s - r.s) * (d + 1)) (b + s.s * d)) := by
  have hc : (f.cut d).Cost s _ := cost_ofWindow s hw
  simpa only [sub_add_cancel] using (h.tail hsr d).add_max hc

/-! ### Finite windows of stable systems -/

lemma Cost.norm_block (h : f.Cost r a) (d : ℕ) : ‖f.block d‖ ≤ exp a := by
  refine (f.block d).opNorm_le_bound (Real.exp_pos a).le fun v => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos a).le (norm_nonneg _))]
  intro i
  rw [block_apply]
  refine (Hist.norm_apply_le ..).trans ((f.run.le_of_opNorm_le h.norm_run _).trans ?_)
  exact mul_le_mul_of_nonneg_left (Hist.norm_extend_le v) (Real.exp_pos a).le

/-- Zero-past system on any finite interval. Uniform bound. -/
lemma Stable.solve_block (h : f.Stable r a) (b : Win F d) :
    ∃ x : Win E d, ‖x‖ ≤ exp a * ‖b‖ ∧ ∀ y, f.block d y = b ↔ y = x := by
  refine ⟨_, (f.inv.block d).le_of_opNorm_le (h.cost.norm_block _) b, ?_⟩
  intro y
  constructor
  · rintro rfl
    exact (h.block_left y).symm
  · rintro rfl
    exact h.block_right _

end CausalAutonomousOperators

end StableCascade.DelayedFeedback

end

end OAI.MathematicalPhysics.NavierStokes
