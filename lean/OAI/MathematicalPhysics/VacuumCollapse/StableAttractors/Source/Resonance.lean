module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Bracket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Rows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Twist

-- internal

/-!
# Steering criterion for the linearized frame, [V] H4

Main theorem: `steer`. For linearized frame matrices, all twisted
forcings for twists of modulus ≥ 1 are controllable given drives as in
`Controls`. Outline below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Resonance

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Cyl
open Steer (SmoothTw)
open scoped ContDiff

variable {c : Config}

@[expose] section

abbrev CVec (c : Config) := (Key c → ℂ) × ℂ

def re (x : CVec c) : Frame c := (fun i => (x.1 i).re, x.2.re)
def im (x : CVec c) : Frame c := (fun i => (x.1 i).im, x.2.im)

def join (x y : Frame c) : CVec c := (fun i => ⟨x.1 i, y.1 i⟩, ⟨x.2, y.2⟩)

def act (A : Frame c → Frame c) (x : CVec c) : CVec c :=
  join (A (re x)) (A (im x))

/-- Force correctable by D. -/
def Controlled (L : ℝ) (z : ℂ) (A : ℝ → Frame c →L[ℝ] Frame c)
    (D : Set (ℝ → CVec c)) (f : ℝ → CVec c) :=
  ∃ d ∈ D, ∃ x : ℝ → CVec c,
    SmoothTw L z x ∧ ∀ t, deriv x t = act (A t) (x t) + f t + d t

/-- Criterion for enough drives (only one required at once).

* At unit twist z=1, can correct all constant rate changes.
* Otherwise can provide pulses at pure keys through degree N.
* At degrees one and two, can provide pulses on consecutive pairs of
  pure keys without lower pure or corresponding angular drive.
-/
structure Controls (L : ℝ) (z : ℂ) (A : ℝ → Frame c →L[ℝ] Frame c)
    (D : Set (ℝ → CVec c)) : Prop where
  zero : 0 ∈ D
  neutral : z = 1 → ∀ w₁ w₂ : Rates,
    Controlled L z A D (fun _ => join (target c w₁) (target c w₂))
  pure : z ≠ 1 → ∀ a : AM (c.N+1), a.deg ≤ c.N →
    ∀ f : ℝ → ℂ, SmoothTw L z f →
    ∃ d ∈ D, SmoothTw L z d ∧
      (∀ t (b : AM (c.N+1)), b.deg < a.deg → (d t).1 (.pure b) = 0) ∧
      (∀ t, (d t).1 (.pure a) = f t)
  pair : z ≠ 1 → ∀ (a : AM c.N) (i : Fin 2), a.deg ≤ 1 →
    ∀ f : ℝ → ℂ, SmoothTw L z f →
    ∃ d ∈ D, SmoothTw L z d ∧
      (∀ t (b : AM (c.N+1)), b.deg ≤ a.deg → (d t).1 (.pure b) = 0) ∧
      (∀ t j, (d t).1 (.pure (a.inc j)) = if j = i then f t else 0) ∧
      (∀ t, (d t).1 (.angular i a) = 0)

end

variable {v : Rates} {L : ℝ} {z : ℂ}

-- begin internal

section

/-
Outline:
* Complexify. Channelwise application `act` has the same triangular rules.
* `sweep`: forward substitution. On each row the strict-lower force `F`
  is already determined. Solve the twisted scalar equation exactly
  on non-resonances; for neutral resonance, leave constant residual
  (later controlled directly by `Controls.neutral`); on positive
  resonance, set response coordinate to zero, leaving residual `F`.
* `reduce`: it suffices to control the residual forcing `rest` after
  this sweep. At z=1 it is constant forcing supported on rate-zero
  rows; at other twists we control it by sweeping again on a control
  input d. Indeed there is at most one resonant row here, and by
  `capture` this d can be chosen so the new residual `F` cancels
  the old one on that row (all other rows already zero).
* Capture at pure resonance: drive the row directly. The lower pure responses are
  exactly zero by pure selection (`pure_low`), so `F` is as desired.
* Capture at angular resonance: exploit coupling to next-degree pure rows. The
  explicit `angular_rule`, under zero lower pure responses, reads off
  this coupling as -P. Use pair-control to drive just one of the pure
  rows to a desired response. This works because the pure rules below
  the truncation close independently of all angular variables.
-/

open Real (exp)

section Tw
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E] {x y : ℝ → E}

private lemma tw_zero : SmoothTw L z (0 : ℝ → E) := ⟨contDiff_const, by simp⟩

private lemma tw_add (hx : SmoothTw L z x) (hy : SmoothTw L z y) :
    SmoothTw L z (x+y) :=
  ⟨hx.cd.add hy.cd, by simp [hx.shift, hy.shift, smul_add]⟩

private lemma tw_sub {x y : ℝ → ℂ} (hx : SmoothTw L z x) (hy : SmoothTw L z y) :
    SmoothTw L z (fun t => x t - y t) :=
  ⟨hx.cd.sub hy.cd, fun t => by rw [hx.shift, hy.shift, smul_sub]⟩

private lemma tw_real {x : ℝ → ℂ} (hx : SmoothTw L z x) (a : ℝ) : SmoothTw L z (fun t => a • x t) :=
  ⟨(contDiff_const (c := a)).smul hx.cd, fun t => by rw [hx.shift, smul_comm]⟩

variable {x : ℝ → CVec c}

private lemma tw_get (hx : SmoothTw L z x) (r : Row c) : SmoothTw L z (fun t => r.get (x t)) := by
  have h := (r.getL (E := ℂ)).contDiff.comp hx.cd
  exact ⟨h, by simp [hx.shift]⟩

private lemma tw_rows (h : ∀ r : Row c, SmoothTw L z (fun t => r.get (x t))) : SmoothTw L z x :=
  ⟨(contDiff_pi.mpr fun i => (h (some i)).cd).prodMk (h none).cd,
    fun t => Row.ext (fun r => by rw [Row.smul]; exact (h r).shift t)⟩

private lemma row_der (hx : SmoothTw L z x) (r : Row c) (t : ℝ) :
    HasDerivAt (fun u => r.get (x u)) (r.get (deriv x t)) t :=
  Row.get_deriv r (hx.cd.differentiable (by simp) t).hasDerivAt

end Tw

private lemma act_add (A : Frame c →L[ℝ] Frame c) (x y : CVec c) :
    act A (x+y) = act A x + act A y := by
  exact congrArg₂ join (map_add A (re x) (re y)) (map_add A (im x) (im y))

private lemma act_sub (A : Frame c →L[ℝ] Frame c) (x y : CVec c) :
    act A (x-y) = act A x - act A y :=
  eq_sub_of_add_eq (by rw [← act_add, sub_add_cancel])

private lemma act_smul (A : Frame c →L[ℝ] Frame c) (b : ℂ) (x : CVec c) :
    act A (b • x) = b • act A x := by
  have hr (x : CVec c) : re (b • x) = b.re • re x - b.im • im x := by
    ext <;> exact Complex.mul_re ..
  have hi (x : CVec c) : im (b • x) = b.re • im x + b.im • re x := by
    ext <;> exact Complex.mul_im ..
  unfold act; rw [hr, hi, map_add, map_sub, map_smul, map_smul, map_smul, map_smul]
  exact congrArg₂ join (hr (act A x)).symm (hi (act A x)).symm

private lemma get_re (x : CVec c) (r : Row c) : (r.get x).re = r.get (re x) := by cases r <;> rfl

private lemma get_im (x : CVec c) (r : Row c) : (r.get x).im = r.get (im x) := by cases r <;> rfl

variable {A : ℝ → Frame c →L[ℝ] Frame c} {P : ℝ → Mat 2}
  {x f : ℝ → CVec c}

private lemma tw_act (hA : ContDiff ℝ ∞ A) (hp : Function.Periodic A L)
    (hx : SmoothTw L z x) : SmoothTw L z (fun t => act (A t) (x t)) := by
  refine ⟨?_, fun t => by rw [hp, hx.shift, act_smul]⟩
  have channel (B : ℂ →L[ℝ] ℝ) :
      ContDiff ℝ ∞ (fun t => A t ((fun i => B ((x t).1 i)), B (x t).2)) :=
    hA.clm_apply ((contDiff_pi.mpr fun i => B.contDiff.comp (contDiff_pi.mp hx.cd.fst i)).prodMk
      (B.contDiff.comp hx.cd.snd))
  have hr := channel Complex.reCLM
  have hi := channel Complex.imCLM
  have pair := Complex.equivRealProdCLM.symm.contDiff (n := ∞)
  exact (contDiff_pi.mpr fun i => pair.comp
    ((contDiff_pi.mp hr.fst i).prodMk (contDiff_pi.mp hi.fst i))).prodMk
      (pair.comp (hr.snd.prodMk hi.snd))

section
variable {A : Frame c →L[ℝ] Frame c} {P : Mat 2} (m : FrameMatrix v P A)
include m

private lemma tri (r : Row c) (x : CVec c)
    (hx : ∀ s : Row c, s.height < r.height → s.get x = 0) :
    r.get (act A x) = r.rate v • r.get x := by
  apply Complex.ext
  · rw [Complex.smul_re, get_re, get_re]
    exact m.triangular r _ (fun s hs => by rw [← get_re, hx s hs]; rfl)
  · rw [Complex.smul_im, get_im, get_im]
    exact m.triangular r _ (fun s hs => by rw [← get_im, hx s hs]; rfl)

private lemma pure_rule (x : CVec c) (a : AM (c.N+1)) (ha : a.deg ≤ c.N)
    (hp : ∀ b : AM (c.N+1), b.deg < a.deg → x.1 (.pure b) = 0) :
    (act A x).1 (.pure a) = Key.rate v (c := c) (.pure a) • x.1 (.pure a) := by
  apply Complex.ext
  · rw [Complex.smul_re]
    exact m.pure a ha (re x) (fun b hb => by simp [re, hp b hb])
  · rw [Complex.smul_im]
    exact m.pure a ha (im x) (fun b hb => by simp [im, hp b hb])

private lemma angular_rule (x : CVec c) (i : Fin 2) (a : AM c.N) (ha : a.deg < c.N)
    (hp : ∀ b : AM (c.N+1), b.deg ≤ a.deg → x.1 (.pure b) = 0) :
    (act A x).1 (.angular i a) = Key.rate v (c := c) (.angular i a) • x.1 (.angular i a) -
      ∑ j, P i j • x.1 (.pure (a.inc j)) := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.re_sum, Complex.smul_re]
    exact m.angular i a ha (re x) (fun b hb => by simp [re, hp b hb])
  · simp only [Complex.sub_im, Complex.im_sum, Complex.smul_im]
    exact m.angular i a ha (im x) (fun b hb => by simp [im, hp b hb])

end

/-! ### Sweep, residual, twist 1 -/

private def res (L : ℝ) (z : ℂ) (a : ℝ) := (exp (a*L) : ℂ) = z

private structure Pick (L : ℝ) (z : ℂ) (a : ℝ) (f x : ℝ → ℂ) : Prop where
  exact : ¬res L z a → Twist.solves a f x
  mean : res L z a → z = 1 → ∃ b, Twist.solves a (fun t => f t + b) x
  zero : res L z a → z ≠ 1 → x = 0

private lemma res_zero (hl : 0 < L) {a} (h : res L 1 a) : a = 0 := by
  unfold res at h
  have e : exp (a*L) = 1 := by exact_mod_cast h
  rw [← Real.exp_zero] at e
  exact (mul_eq_zero.mp (Real.exp_injective e)).resolve_right hl.ne'

private lemma pick (hl : 0 < L) {f : ℝ → ℂ} (hf : SmoothTw L z f) (a : ℝ) :
    ∃ x, SmoothTw L z x ∧ Pick L z a f x := by
  by_cases h : res L z a
  · by_cases hz : z = 1
    · rw [hz] at hf h ⊢
      have hz := res_zero hl h
      subst a
      obtain ⟨b, x, hx, hd⟩ := Twist.resonant hf hl.ne'
      exact ⟨x, hx, fun e => (e h).elim, fun _ _ => ⟨b, fun t => by simpa using hd t⟩,
        fun _ h => (h rfl).elim⟩
    · exact ⟨0, tw_zero, fun e => (e h).elim, fun _ e => (hz e).elim,
        fun _ _ => rfl⟩
  · obtain ⟨x, hx, hd⟩ := Twist.nonres hf h
    exact ⟨x, hx, fun _ => hd, fun e => (h e).elim, fun e => (h e).elim⟩

private def F (v : Rates) (A : ℝ → Frame c →L[ℝ] Frame c) (f x : ℝ → CVec c)
    (r : Row c) (t : ℝ) : ℂ :=
  r.get (act (A t) (x t)) + r.get (f t) - r.rate v • r.get (x t)

private lemma tw_F (hA : ContDiff ℝ ∞ A) (hp : Function.Periodic A L)
    (hx : SmoothTw L z x) (hf : SmoothTw L z f) (r : Row c) :
    SmoothTw L z (F v A f x r) :=
  tw_sub (tw_add (tw_get (tw_act hA hp hx) r) (tw_get hf r)) (tw_real (tw_get hx r) _)

private lemma F_congr (mat : ∀ t, FrameMatrix v (P t) (A t))
    (r : Row c) {y : ℝ → CVec c}
    (e : ∀ s : Row c, s.height < r.height → ∀ t, s.get (x t) = s.get (y t)) :
    F v A f x r = F v A f y r := by
  funext t
  have ht := tri (mat t) r (x t - y t) (fun s hs => by rw [Row.sub, e s hs, sub_self])
  rw [act_sub, Row.sub, Row.sub, smul_sub] at ht
  unfold F
  rw [sub_eq_iff_eq_add.mp ht]
  abel

private def Handles (L : ℝ) (z : ℂ) (v : Rates)
    (A : ℝ → Frame c →L[ℝ] Frame c) (f x : ℝ → CVec c) (r : Row c) :=
  Pick L z (r.rate v) (F v A f x r) (fun t => r.get (x t))

private structure Stage (L : ℝ) (v : Rates) (A : ℝ → Frame c →L[ℝ] Frame c)
    (P : ℝ → Mat 2) : Prop where
  good : Good c v
  pos : 0 < L
  cd : ContDiff ℝ ∞ A
  per : Function.Periodic A L
  cdP : ContDiff ℝ ∞ P
  perP : Function.Periodic P L
  mat : ∀ t, FrameMatrix v (P t) (A t)
  neg : ∀ t i, P t i i < 0

private lemma sweep (h : Stage L v A P) (hf : SmoothTw L z f) :
    ∃ x, SmoothTw L z x ∧ ∀ r, Handles L z v A f x r := by
  suffices aux : ∀ n, ∃ x, SmoothTw L z x ∧
      ∀ r : Row c, r.height < n → Handles L z v A f x r by
    obtain ⟨x, hx, he⟩ := aux (2*c.N+5)
    exact ⟨x, hx, fun r => he r (Nat.lt_succ_of_le r.height_le)⟩
  intro n
  induction n with
  | zero => exact ⟨0, tw_zero, fun _ _ => by omega⟩
  | succ n ih =>
    obtain ⟨x, hx, he⟩ := ih
    have sol (r : Row c) : ∃ y, SmoothTw L z y ∧ Pick L z (r.rate v) (F v A f x r) y ∧
        (r.height < n → y = fun t => r.get (x t)) := by
      by_cases hr : r.height < n
      · exact ⟨_, tw_get hx r, he r hr, fun _ => rfl⟩
      obtain ⟨y, hy, hp⟩ := pick h.pos (tw_F (v := v) h.cd h.per hx hf r) (r.rate v)
      exact ⟨y, hy, hp, fun h => (hr h).elim⟩
    choose y hy hp heq using sol
    refine ⟨fun t => Row.pack (fun r => y r t), tw_rows (by simpa using hy), fun r hr => ?_⟩
    unfold Handles
    simp only [Row.get_pack]
    rw [F_congr h.mat _ (y := x)]
    · exact hp r
    · intro s hs t; rw [Row.get_pack, heq s (by omega)]

private def rest (A : ℝ → Frame c →L[ℝ] Frame c) (f x : ℝ → CVec c) (t : ℝ) :=
  act (A t) (x t) + f t - deriv x t

variable {D : Set (ℝ → CVec c)}

private lemma reduce (hx : SmoothTw L z x)
    (hr : Controlled L z A D (rest A f x)) : Controlled L z A D f := by
  obtain ⟨d, hd, y, hy, he⟩ := hr
  refine ⟨d, hd, x+y, tw_add hx hy, fun t => ?_⟩
  rw [deriv_add (hx.cd.differentiable (by simp) t) (hy.cd.differentiable (by simp) t),
      Pi.add_apply, act_add, he]
  unfold rest; abel

private lemma rest_zero (hx : SmoothTw L z x) (he : ∀ r, Handles L z v A f x r)
    (r : Row c) (hn : ¬res L z (r.rate v)) (t : ℝ) :
    r.get (rest A f x t) = 0 := by
  unfold rest; rw [Row.sub, Row.add,
    (row_der hx r t).unique ((he r).exact hn t)]
  unfold F; abel

private lemma rest_res (hx : SmoothTw L z x) (he : ∀ r, Handles L z v A f x r)
    (hz : z ≠ 1) (r : Row c) (hn : res L z (r.rate v)) (t : ℝ) :
    r.get (rest A f x t) = F v A f x r t := by
  have eq (t) := congrFun ((he r).zero hn hz) t
  have hd := row_der hx r t
  rw [(he r).zero hn hz] at hd
  simp [rest, F, eq, hd.unique (hasDerivAt_const ..)]

private lemma unit_case (h : Stage L v A P) (hD : Controls L 1 A D)
    (hf : SmoothTw L 1 f) : Controlled L 1 A D f := by
  obtain ⟨x, hx, he⟩ := sweep h hf
  apply reduce hx
  let b := rest A f x 0
  have eq : rest A f x = fun _ => b := by
    funext t; apply Row.ext; intro r
    by_cases hn : res L 1 (r.rate v)
    · obtain ⟨μ, hμ⟩ := (he r).mean hn rfl
      have e (t) : r.get (rest A f x t) = -μ := by
        unfold rest; rw [Row.sub, Row.add, (row_der hx r t).unique (hμ t)]
        dsimp only [F]; abel
      exact (e t).trans (e 0).symm
    · exact (rest_zero hx he r hn t).trans (rest_zero hx he r hn 0).symm
  have bz (r : Row c) (hne : r.rate v ≠ 0) : r.get b = 0 :=
    rest_zero hx he r (fun hn => hne (res_zero h.pos hn)) 0
  have er := h.good.target_of_support (re b) (fun r hr => by rw [← get_re, bz r hr]; rfl)
  have ei := h.good.target_of_support (im b) (fun r hr => by rw [← get_im, bz r hr]; rfl)
  rw [eq]
  have hc := hD.neutral rfl (h.good.select (re b)) (h.good.select (im b))
  rw [er, ei] at hc; exact hc

/-! ### Capturing positive resonances through pure drives -/

private def rp (a : AM (c.N+1)) : Row c := some (.pure a)

private lemma F_pure (h : Stage L v A P) (t : ℝ) (a : AM (c.N+1)) (ha : a.deg ≤ c.N)
    (hx : ∀ b : AM (c.N+1), b.deg < a.deg → (x t).1 (.pure b) = 0) :
    F v A f x (rp a) t = (f t).1 (.pure a) := by
  simp only [F, rp, Row.get, Row.rate]
  rw [pure_rule (h.mat t) _ a ha hx]
  abel

private lemma tw_error {x : ℝ → ℂ} (hx : SmoothTw L z x) (a : ℝ) :
    SmoothTw L z (fun t => deriv x t - a • x t) := by
  refine tw_sub ⟨(contDiff_infty_iff_deriv.mp hx.cd).2, fun t => ?_⟩ (tw_real hx a)
  simpa [deriv_comp_add_const] using congrArg (fun g => deriv g t) (funext hx.shift)

private lemma pure_response (h : Stage L v A P)
    (hx : SmoothTw L z x) (he : ∀ s, Handles L z v A f x s)
    (a : AM (c.N+1)) (ha : a.deg ≤ c.N)
    (hn : ¬res L z ((rp a).rate v))
    (hp : ∀ t (b : AM (c.N+1)), b.deg < a.deg → (x t).1 (.pure b) = 0)
    (g : ℝ → ℂ) (hg : SmoothTw L z g)
    (hd : ∀ t, (f t).1 (.pure a) = deriv g t - (rp a).rate v • g t) (t : ℝ) :
    (x t).1 (.pure a) = g t := by
  have hs : Twist.solves ((rp a).rate v) (F v A f x (rp a)) g := by
    intro t
    rw [F_pure h _ a ha (hp t), hd, add_sub_cancel]
    exact (hg.cd.differentiable (by simp) t).hasDerivAt
  have hz := Twist.sub ((he _).exact hn) hs
  exact sub_eq_zero.mp (hz.zero (tw_sub (tw_get hx _) hg) hn t)

private lemma pure_low (h : Stage L v A P) (hz : z ≠ 1)
    (hx : SmoothTw L z x) (he : ∀ s, Handles L z v A f x s)
    {n : ℕ} (hn : n ≤ c.N+1)
    (hf : ∀ t (a : AM (c.N+1)), a.deg < n → (f t).1 (.pure a) = 0) :
    ∀ t (a : AM (c.N+1)), a.deg < n → (x t).1 (.pure a) = 0 := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    have hh := ih (by omega) (fun t a ha => hf _ _ (by omega))
    intro t a ha
    by_cases hr : res L z ((rp a).rate v)
    · exact congrFun ((he _).zero hr hz) t
    exact pure_response h hx he a (by omega) hr (fun _ _ _ => hh _ _ (by omega))
      (fun _ => 0) tw_zero (fun t => by simp [hf t a ha]) t

private lemma capture (h : Stage L v A P) (hD : Controls L z A D) (hne : z ≠ 1)
    (r : Row c) (hp : 0 < r.rate v) (hu : ∀ s : Row c, res L z (s.rate v) → s = r)
    {b : ℝ → ℂ} (ht : SmoothTw L z b) :
    ∃ d ∈ D, SmoothTw L z d ∧ ∀ x : ℝ → CVec c,
      SmoothTw L z x → (∀ s, Handles L z v A d x s) → ∀ t, F v A d x r t = -b t := by
  have ha := h.good.low_of_nonneg hp.le
  have hn := h.good.large
  match r with
  | none | some .vert => exact ((lt_irrefl (0 : ℝ)) hp).elim
  | some (.pure a) =>
    simp only [Row.low, Key.low, decide_eq_true_eq] at ha
    obtain ⟨d, hd, ht', hl, eq⟩ := hD.pure hne a ha (fun t => -b t)
      ⟨ht.cd.neg, fun t => by rw [ht.shift, smul_neg]⟩
    refine ⟨d, hd, ht', fun x hx he t => ?_⟩
    exact (F_pure h t a ha (pure_low h hne hx he (by omega) hl t)).trans (eq t)
  | some (.angular i a) =>
    simp only [Row.low, Key.low, decide_eq_true_eq] at ha
    -- Desired pure response at a.inc i, so that -P coupling gives -b.
    -- Drive by the error of this response for its scalar ODE.
    let g t := (P t i i)⁻¹ • b t
    have hg : SmoothTw L z g := by
      have hh := contDiff_pi.mp (contDiff_pi.mp h.cdP i) i
      refine ⟨(hh.inv (fun t => (h.neg t i).ne)).smul ht.cd, fun t => ?_⟩
      unfold g
      rw [h.perP, ht.shift, smul_comm]
    obtain ⟨d, hd, ht', hl, hp, h0⟩ := hD.pair hne a i ha _
      (tw_error hg ((rp (a.inc i)).rate v))
    refine ⟨d, hd, ht', fun x hx he t => ?_⟩
    have low := pure_low h hne hx he (n := a.deg+1) (by omega)
      (fun t b hb => hl t b (by omega))
    -- Now the two pure rows adjacent to this angular row have
    -- exactly the desired responses.
    have diag (j : Fin 2) : (x t).1 (.pure (a.inc j)) = if j = i then g t else 0 := by
      have hj : (a.inc j).deg = a.deg+1 := by
        simp only [AM.inc, AM.deg]; split <;> omega
      have nr := mt (hu (rp (a.inc j))) (by simp [rp])
      have sol := pure_response h hx he _ (by omega) nr
        (fun t b hb => low _ _ (by omega))
      split
      · rename_i e; subst j
        exact sol _ hg (fun t => by rw [hp, ite_eq_left rfl]) t
      · rename_i ne
        exact sol (fun _ => 0) tw_zero (fun t => by simp [hp, ne]) t
    have es : ∑ j, P t i j • (x t).1 (.pure (a.inc j)) = b t := by
      simp [-Complex.real_smul, diag, g, smul_inv_smul₀ (h.neg t i).ne]
    simp only [F, Row.get, Row.rate]
    rw [angular_rule (h.mat t) _ _ _ (by omega) (fun b hb => low _ _ (by omega)), es, h0]
    simp

private lemma cancel (h : Stage L v A P) (hD : Controls L z A D)
    (hne : z ≠ 1) (hz : 1 ≤ ‖z‖)
    {b : Row c → ℝ → ℂ} (ht : ∀ r, SmoothTw L z (b r)) :
    ∃ d ∈ D, SmoothTw L z d ∧ ∀ x : ℝ → CVec c,
      SmoothTw L z x → (∀ s, Handles L z v A d x s) →
      ∀ r : Row c, res L z (r.rate v) → ∀ t, F v A d x r t = -b r t := by
  by_cases hn : ∀ r : Row c, ¬res L z (r.rate v)
  · exact ⟨0, hD.zero, tw_zero, fun _ _ _ r hr => (hn r hr).elim⟩
  push Not at hn
  obtain ⟨r, hr⟩ := hn
  unfold res at hr
  subst z
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_zero, Real.exp_le_exp] at hz
  have hp : 0 < r.rate v := by
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left hz h.pos) ?_
    intro e; exact hne (by simp [← e])
  have hu (s : Row c) (hs : res L _ (s.rate v)) : s = r :=
    (h.good.simple hp (mul_right_cancel₀ h.pos.ne'
      (Real.exp_injective (Complex.ofReal_injective hs)).symm)).symm
  obtain ⟨d, hd, ht', he⟩ := capture h hD hne r hp hu (ht r)
  exact ⟨d, hd, ht', fun x hx hs s hres => by rw [hu s hres]; exact he x hx hs⟩

end

-- end internal

/-- Steering a twisted frame equation. -/
theorem steer (hv : Good c v) (hL : 0 < L) (hz : 1 ≤ ‖z‖)
    {A : ℝ → Frame c →L[ℝ] Frame c} {P : ℝ → Mat 2}
    (hA : ContDiff ℝ ∞ A) (hAL : Function.Periodic A L)
    (hP : ContDiff ℝ ∞ P) (hPL : Function.Periodic P L)
    (mat : ∀ t, FrameMatrix v (P t) (A t))
    (neg : ∀ t i, P t i i < 0)
    {D : Set (ℝ → CVec c)} (hD : Controls L z A D)
    {f : ℝ → CVec c} (hf : SmoothTw L z f) :
    Controlled L z A D f := /-impl-/ by
  have h : Stage L v A P := ⟨hv, hL, hA, hAL, hP, hPL, mat, neg⟩
  by_cases hne : z = 1
  · subst z
    exact unit_case h hD hf
  obtain ⟨x, hx, he⟩ := sweep h hf
  obtain ⟨d, hd, ht, hc⟩ := cancel h hD hne hz (tw_F hA hAL hx hf (v := v))
  obtain ⟨y, hy, hg⟩ := sweep h ht
  apply reduce hx
  refine ⟨d, hd, y, hy, fun t => ?_⟩
  have e : rest A d y t + rest A f x t = 0 := by
    apply Row.ext; intro r
    rw [Row.add, Row.zero]
    by_cases hr : res L z (r.rate v)
    · rw [rest_res hy hg hne r hr, rest_res hx he hne r hr, hc y hy hg r hr, neg_add_cancel]
    · rw [rest_zero hy hg r hr, rest_zero hx he r hr, add_zero]
  rw [rest] at e
  rw [sub_add_eq_add_sub, sub_eq_zero] at e
  rw [← e, add_right_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Resonance
