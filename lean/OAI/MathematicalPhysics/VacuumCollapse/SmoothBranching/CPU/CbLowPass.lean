module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbFocus

/-!
# Low pass in the chamber

The low pass of Cb3.1, for formal fields. Its output is smooth; all
its other properties can be stated locally, with microscopic
continuity of the input. We choose a one-sided kernel with many vanishing
moments. It respects frequency detection, preserving detections strictly
below the cutoff and eliminating those strictly above. On a field with
controlled low derivatives, the residual of low pass comes with a gain,
locally even with a finite jet assumption.

Contract `[CbLow]`. Obtain `LowAt` by `low_at` at a positive standard
(year level) cutoff exponent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param
open scoped ContDiff Topology

structure LowAt [Clock] [Scale] (p : Hy ℝ) (x : Hy (V 4))
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  ok : Scale.Ok
  typed {f : Hy (V 4 → E)} {a : Hy ℝ} :
    MicCont p f x → (∀ y : Hy (V 4), Mic p x y → ‖f y‖ ≲[sub] hh ^ a) →
    Typed p a (low p f) x
  regular {z : Hy (ℝ → V 4 → E)} {a : Hy ℝ} :
    (∀ t : Hy ℝ, Lim t → MicCont p (z t) x) →
    (∀ y : Hy (V 4), Mic p x y → RegularAt a (fun t ↦ z t y)) →
    RegularAt a (fun t ↦ low p (z t) x)
  congr {f g : Hy (V 4 → E)} :
    MicCont p f x → (∀ y : Hy (V 4), Mic p x y → Ev (f y = g y)) →
    Ev (low p f =ᶠ[𝓝 x] low p g)
  sub {f g : Hy (V 4 → E)} :
    MicCont p f x → MicCont p g x → Ev (low p (f - g) =ᶠ[𝓝 x] low p f - low p g)
  smul {f : Hy (V 4 → E)} (r : Hy ℝ) :
    MicCont p f x → Ev (low p (r • f) =ᶠ[𝓝 x] r • low p f)
  jet_error {k : Hy ℕ} {q a : Hy ℝ} {f : Hy (V 4 → E)} :
    Std YY k → Std YY q → Ev (q ≤ p) →
    (∀ y : Hy (V 4), Mic p x y → Jet k q a f y) →
    Jet k p (a + k * (p - q)) (low p f - f) x
  found {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 E]
      {f : Hy (V 4 → E)} {k : Hy (V 4)} {a r : Hy ℝ} :
    FoundK 𝕜 r (low p f) x k a →
    Std YY r → Ev (0 ≤ r) → Ev (r ≤ p) → Std YY a → MicMod r f x →
    FoundK 𝕜 r f x k a
  not_found_error {𝕜 : Type} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 E]
      {f : Hy (V 4 → E)} {k : Hy (V 4)} {a r : Hy ℝ} :
    Std YY r → Ev (0 ≤ r) → Ev (r < p) → Std YY a → MicMod r f x →
    ‖k‖ ≺[CPU.sub] hh ^ (-p) →
    ¬ FoundK 𝕜 r (low p f - f) x k a

class CbLow : Prop where
  low_at [Clock] [ClockOK] [Scale] {E : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {p : Hy ℝ} {x : Hy (V 4)} :
    Std YY p → Ev (0 < p) → Alive (x 0) → LowAt p x E
  /-- A classical bound at **all** orders as well, with constants
  independent of the alive time. -/
  low_all_orders (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [Clock] [ClockOK] {p : Hy ℝ} :
    Std YY p → Ev (0 < p) →
    ∃ C : Hy (ℕ → ℝ), ∀ [Scale] (f : Hy (V 4 → E)) (x : Hy (V 4)) (B : Hy ℝ),
      Alive (x 0) → MicCont p f x → (∀ y : Hy (V 4), Mic p x y → Ev (‖f y‖ ≤ B)) →
      Ev (∀ j, jnorm j (low p f) x ≤ C j * B * (hc (x 0) ^ (p * j))⁻¹)

export CbLow (low_at low_all_orders)

variable [Clock] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma low_cd [ClockOK] (p : Hy ℝ) (f : Hy (V 4 → E)) :
    Ev (ContDiff ℝ ∞ (low p f)) := by
  unfold low
  exact full_cd _

variable {k j : Hy ℕ} {p a q : Hy ℝ} {f g : Hy (V 4 → E)} {x : Hy (V 4)}

section
variable [Scale]

lemma LowAt.add (h : LowAt p x E) (hf : MicCont p f x) (hg : MicCont p g x) :
    Ev (low p (f + g) =ᶠ[𝓝 x] low p f + low p g) := by
  have e : MicCont p (f + g) x := by
    intro y hy
    filter_upwards [hf y hy, hg y hy] with i cf cg
    exact cf.add cg
  filter_upwards [h.sub e hg] with i eqn
  rw [add_sub_cancel_right] at eqn
  filter_upwards [eqn] with y hy
  exact (eq_sub_iff_add_eq.mp hy).symm

lemma LowAt.jet_error' (h : LowAt p x E) (sk : Std YY k) (sq : Std YY q) (le : Ev (q ≤ p))
    (hf : ∀ y : Hy (V 4), Mic p x y → Jet k q a f y) (lj : Ev (j ≤ k)) :
    Jet j q (a + ((k : ℝ) - j) * (p - q)) (low p f - f) x := by
  let := h.ok.fact
  refine ((h.jet_error sk sq le hf).of_le lj).mono_each ?_
  filter_upwards [le] with i qp
  intro m lm
  have lm' : (m : ℝ) ≤ j := by exact_mod_cast lm
  linarith only [mul_nonneg (sub_nonneg.mpr lm') (sub_nonneg.mpr qp)]

lemma LowAt.jet (h : LowAt p x E) (sk : Std YY k) (sq : Std YY q) (le : Ev (q ≤ p))
    (hf : ∀ y : Hy (V 4), Mic p x y → Jet k q a f y) :
    Jet k q a (low p f) x := by
  let := h.ok.fact
  have e : Jet k q a (low p f - f) x := by
    simpa only [sub_self, zero_mul, add_zero] using
      h.jet_error' sk sq le hf (j := k) (.of_forall le_rfl)
  simpa only [Pi.sub_apply, sub_add_cancel] using e.add (hf x (.refl _))

end

variable [ClockOK] [CbLow] [CompleteSpace E]

lemma ch_low (sp : Std YY p) (pp : Ev (0 < p))
    (c : ∀ [Scale] (x : Hy (V 4)), InCh x → Ev (ContinuousAt f x))
    (v : ∀ [Scale] (x : Hy (V 4)), InCh x → ‖f x‖ ≲[sub] hh ^ a) :
    Ch p a (low p f) :=
  Ch.mk (low_cd p f) fun _ hx => (low_at sp pp hx.alive).typed
    (fun _ m => c _ (hx.mic m)) (fun _ m => v _ (hx.mic m))

protected lemma Ch.low (hf : Ch q a f) (sp : Std YY p) (pp : Ev (0 < p)) :
    Ch p a (low p f) :=
  ch_low sp pp (fun _ _ => hf.1.mono fun c => c.continuous.continuousAt)
    (fun _ hx => (hf.typed hx).val)

variable [Scale] {z : Hy (ℝ → V 4 → E)} {c : Hy ℝ}

lemma ChPath.low_of (hz : ChPath c z) (sp : Std YY p) (pp : Ev (0 < p)) (sa : Std YY a)
    (cont : ∀ t : Hy ℝ, Lim t → ∀ x : Hy (V 4), InCh x → Zone c (x 0) →
      Ev (ContinuousAt (z t) x))
    (v : ∀ t : Hy ℝ, Lim t → ∀ x : Hy (V 4), InCh x → Zone c (x 0) →
      ‖z t x‖ ≲[sub] hh ^ a) :
    ChPath c (fun t ↦ low p (z t)) := by
  intro x hx e
  let := hx.ok.fact
  refine ((low_at sp pp hx.alive).regular ?_ ?_).regular sa
  · exact fun t ht y m ↦ cont t ht y (hx.mic m) (e.mic hx.ok m.time)
  · intro y m
    have g := e.mic hx.ok m.time
    exact (hz y (hx.mic m) g).sharpen sa fun t ht ↦ v t ht y (hx.mic m) g

protected lemma ChPath.low (hz : ChPath c z) (sp : Std YY p) (pp : Ev (0 < p)) (sa : Std YY a)
    (h : ∀ t : Hy ℝ, Lim t → Ch q a (z t)) :
    ChPath c (fun t ↦ low p (z t)) :=
  hz.low_of sp pp sa (fun t ht _ _ _ => (h t ht).1.mono fun c => c.continuous.continuousAt)
    (fun t ht _ hx _ => ((h t ht).typed hx).val)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
