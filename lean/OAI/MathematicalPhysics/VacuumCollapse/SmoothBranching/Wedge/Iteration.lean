module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.LocalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Removing wedge sources

One peeling iteration (Hh, [V] H2): improve the source weight at each
step by solving a leading transport problem. This also works for the
nonlinear model equation, whose slope is the LC operator to leading
order. Convergence isn't needed: a Borel sum solves modulo smooth.

For linear sources we arrange the construction to preserve complex
echoes (Hh3).

Includes the proof of the zoom rules used throughout the iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped Extensions.Matrix Ultra.Grow
open WJ Ultra Set
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Peel

abbrev Bulk (ι : Type) := V 4 → ι → ℝ
abbrev Coeff (ι : Type) := V 4 → LC ι ℝ

def lift (S : Sector) (l : Coeff ι) (f : Bulk ι) : Bulk ι :=
  S.lift0 (indC l) (indR S.r l) (-f)

/-- The partial sums. -/
def seq (S : Sector) (l : Coeff ι) (N : Bulk ι → Bulk ι) : ℕ → Bulk ι
  | 0 => 0
  | n + 1 => seq S l N n + lift S l (N (seq S l N n))

/-- We ask just for a first-order expansion at each of the weights used in
the induction. The remainder improves that weight by the gap step. -/
structure Ready (B : Budget) (S : Hy Sector) (δ : Hy ℝ) (l : Hy (Coeff ι))
    (A : Hy (ℝ → ℝ)) (b : Hy ℝ) (N : Hy (Bulk ι → Bulk ι)) : Prop where
  gap : InverseGap B S δ l A b
  init : WPure B S A (b - 1) (N 0)
  remainder (n : ℕ) {u v : Hy (Bulk ι)}
      (hu : WPure B S A b u) (hv : WPure B S A (b + n * δ) v) :
      WPure B S A (b + n * δ - 1 + δ) (N (u + v) - N u - applyLC l v)

variable {B : Budget} {S : Hy Sector} {δ : Hy ℝ} {l : Hy (Coeff ι)}
  {A : Hy (ℝ → ℝ)} {b : Hy ℝ} {N : Hy (Bulk ι → Bulk ι)}
  {u : Hy (Bulk ι)}

namespace Ready
variable (h : Ready B S δ l A b N)
include h

lemma valid : WValid S := h.gap.ind.valid

lemma le (n : ℕ) : Ev (b ≤ b + n * δ) :=
  h.gap.zoom.pos.mono (fun hd => le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le))

lemma shifted (n : ℕ) : InverseGap B S δ l A (b + n * δ) :=
  h.gap.mono_b (h.le n)
    (h.gap.ind.wt.add (by simpa using (Bound.const (n : ℝ)).mul h.gap.zoom.delta.1))

variable [IndicialAPI]

lemma lift_ok (n : ℕ) {f : Hy (Bulk ι)} (hf : WPure B S A (b + n * δ - 1) f) :
    WPure B S A (b + n * δ) (lift S l f) ∧
    Ev (EqOn (lzero S.r (indC l) (indR S.r l) (lift S l f)) (-f) S.domain) :=
  (h.shifted n).ind.solve hf.neg

variable [ZoomAPI]

lemma partial_sum (n : ℕ) :
    WPure B S A b (seq S l N n) ∧ WPure B S A (b + n * δ - 1) (N (seq S l N n)) := by
  induction n with
  | zero =>
    refine ⟨.zero, ?_⟩
    simpa [seq] using h.init
  | succ n ih =>
    obtain ⟨hinc, he⟩ := h.lift_ok n ih.2
    refine ⟨ih.1.add (hinc.mono_b h.valid (h.le _)), ?_⟩
    have e := h.gap.zoom.rules.diff h.gap.ind.ne hinc
    simp only [one_mul] at e
    have d := (h.remainder n ih.1 hinc).add e
    refine (d.mono_b h.valid (.of_forall ?_)).congr h.valid ?_
    · intro; rw [Nat.cast_succ, add_mul, one_mul]; exact le_of_eq (by abel)
    · filter_upwards [he] with _ he x hx
      simp only [seq, Pi.add_apply, Pi.sub_apply, he hx, Pi.neg_apply]
      abel

lemma increment (n : ℕ) : WPure B S A (b + n * δ) (seq S l N (n + 1) - seq S l N n) := by
  simpa [seq] using (h.lift_ok n (h.partial_sum n).2).1

omit h [IndicialAPI] [ZoomAPI] in
private lemma reach {x : Hy ℝ} (hx : x ≲ 1) (hd : Ev (0 < δ)) (hunit : 1 ≲ δ) :
    ∃ n : ℕ, Ev (x ≤ n * δ) := by
  obtain ⟨C, _, h⟩ := hx.trans hunit
  obtain ⟨n, hn⟩ := exists_nat_ge C
  use n
  filter_upwards [h, hd] with _ h hd
  rw [abs_of_pos hd] at h
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right hn hd.le))

lemma solution
    (hu : ∀ n : ℕ, WPure B S A (b + n * δ) (u - seq S l N n)) :
    WPure B S A b u ∧ WSmooth B S.domain A (N u) := by
  refine ⟨by simpa [seq] using hu 0, WSmooth.of_all h.valid (fun k => ?_)⟩
  obtain ⟨n, hn⟩ := reach ((Bound.const ((k : ℝ) + 1)).sub h.gap.ind.wt) h.gap.zoom.pos h.gap.zoom.delta.2
  have op := h.gap.zoom.rules.op (hu n)
  simp only [one_mul] at op
  obtain ⟨hs, hr⟩ := h.partial_sum n
  have e := h.remainder n hs (hu n)
  have d := ((e.mono_b h.valid (h.gap.zoom.pos.mono (fun hd => le_add_of_nonneg_right hd.le))).add op).add hr
  simp only [sub_add_cancel, add_sub_cancel] at d
  exact (d.mono_b h.valid (hn.mono (fun hn => le_sub_iff_add_le.mpr (sub_le_iff_le_add'.mp hn)))).field

lemma solve [BorelAPI] : ∃ u : Hy (Bulk ι), WPure B S A b u ∧ WSmooth B S.domain A (N u) :=
  ⟨_, h.solution (h.valid.borel h.gap.ind.wt h.gap.zoom.delta h.gap.zoom.pos h.increment)⟩

end Ready
end Peel

/-! ## Linear specialization -/

open Filter
open scoped Topology

section

variable (l : V 4 → LC ι ℝ) {u v : V 4 → ι → ℝ} {x : V 4}

omit [DecidableEq ι]

lemma applyLC_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    applyLC l (u + v) x = applyLC l u x + applyLC l v x :=
  Stab.Laser.wc_add l hu hv

lemma applyLC_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    applyLC l (u - v) x = applyLC l u x - applyLC l v x :=
  Stab.Laser.wc_sub l hu hv

lemma applyLC_smul (a : ℝ) : applyLC l (a • u) = a • applyLC l u :=
  funext fun _ => Stab.Laser.wc_const_smul l a

lemma applyLC_zero : applyLC l 0 = 0 :=
  funext fun _ => Stab.Laser.wc_zero l

lemma applyLC_congr (h : u =ᶠ[𝓝 x] v) :
    applyLC l u x = applyLC l v x :=
  Stab.Laser.wc_congr (P := l) rfl h

end

namespace Correct
open Peel

/-- Peeled source; uses the canonical lower extension. -/
def peeled (S : Sector) (f : Bulk ι) : Bulk ι :=
  f - S.extend f

/-- Residual in the linear peel. -/
def residual (S : Sector) (l : Coeff ι) (f u : Bulk ι) :=
  applyLC l u - peeled S f

variable {B : Budget} {S : Hy Sector} {δ : Hy ℝ} {l : Hy (Coeff ι)}
  {A : Hy (ℝ → ℝ)} {b : Hy ℝ} {f : Hy (Bulk ι)}

lemma ready [LowerAPI]
    (h : InverseGap B S δ l A b)
    (hf : WField B S A (b - 1) f) :
    Peel.Ready B S δ l A b (residual S l f) where
  gap := h
  init := by
    simpa [residual, peeled, applyLC_zero] using
      (hf.pure_sub_extend h.ind.valid (h.ind.wt.sub (.const 1)) h.cont).neg
  remainder n u v hu hv := by
    have hs := h.ind.valid
    refine WPure.zero.congr hs ?_
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [hu.cd hs 2 x hx, hv.cd hs 2 x hx] with _ hu hv
    simp only [residual, Pi.sub_apply, applyLC_add l hu hv, Pi.zero_apply]
    abel

abbrev partials (S : Sector) (l : Coeff ι) (f : Bulk ι) : ℕ → Bulk ι :=
  Peel.seq S l (residual S l f)

section Pair

variable (S : Sector) (l : Coeff ι) (δ : ℝ) (A : ℝ → ℝ) (b : ℝ)
    (f : Cx (Bulk ι))

/-- The paired sequence (one Borel summation for both components). -/
def both (n : ℕ) (x : V 4) : (ι → ℝ) × (ι → ℝ) :=
  (partials S l f.re n x, partials S l f.im n x)

def joint : V 4 → (ι → ℝ) × (ι → ℝ) :=
  S.borel A b δ (both S l f)

def raw : Cx (Bulk ι) :=
  Cx.pair (fun x => (joint S l δ A b f x).1)
    (fun x => (joint S l δ A b f x).2)

end Pair

/-- Inverse property modulo smooth. -/
structure Solves (B : Budget) (S : Hy Sector) (l : Hy (Coeff ι)) (A : Hy (ℝ → ℝ)) (b : Hy ℝ)
    (f u : Hy (Bulk ι)) : Prop where
  pure : WPure B S A b u
  correct : WSmooth B S.domain A (applyLC l u - f)

omit [DecidableEq ι] in
private lemma smul_pure (h : WPure B S A b f) (r : ℝ) : WPure B S A b (r • f) := by
  let L := r • ContinuousLinearMap.id ℝ (ι → ℝ)
  simpa only [one_mul] using! h.clm_comp (L := L) (.const _)

namespace Solves

variable {g u v : Hy (Bulk ι)}

omit [DecidableEq ι]

lemma smul (hu : Solves B S l A b f u) (r : ℝ) :
    Solves B S l A b (r • f) (r • u) := by
  refine ⟨smul_pure hu.pure r, ?_⟩
  simp only [applyLC_smul, ← smul_sub]
  let L := r • ContinuousLinearMap.id ℝ (ι → ℝ)
  simpa only [one_mul] using! hu.correct.clm_comp (L := L) (.const _)

lemma sub (hu : Solves B S l A b f u) (hv : Solves B S l A b g v) (hs : WValid S) :
    Solves B S l A b (f - g) (u - v) := by
  refine ⟨hu.pure.sub hv.pure, (hu.correct.sub hv.correct).congr hs.isOpen_domain ?_⟩
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  filter_upwards [hu.pure.cd hs 2 x hx, hv.pure.cd hs 2 x hx] with _ hu hv
  simp only [Pi.sub_apply, applyLC_sub l hu hv]
  abel

end Solves

section
variable [LowerAPI] [IndicialAPI] [ZoomAPI]

lemma of_asymptotic (h : InverseGap B S δ l A b)
    (hf : WField B S A (b - 1) f) {u : Hy (Bulk ι)}
    (hu : ∀ n : ℕ, WPure B S A (b + n * δ) (u - partials S l f n)) :
    Solves B S l A b f u := by
  obtain ⟨h₁, h₂⟩ := (ready h hf).solution hu
  refine ⟨h₁, ?_⟩
  simpa only [residual, peeled, sub_sub, sub_add_cancel] using
    h₂.sub ((hf.lower h.ind.valid).extend_domain h.ind.valid h.cont)

lemma raw_solves [BorelAPI] (h : InverseGap B S δ l A b) {q : Hy (Cx (Bulk ι))}
    (hq : ∀ w : ℂ, WField B S A (b - 1) (q w)) (w : ℂ) :
    Solves B S l A b (q w) (raw S l δ A b q w) := by
  have j (n : ℕ) :
      WPure B S A (b + n * δ) (joint S l δ A b q - both S l q n) := by
    apply h.ind.valid.borel h.ind.wt h.zoom.delta h.zoom.pos
    exact fun k => ((ready h (hq 1)).increment k).prodMk
      ((ready h (hq (-Complex.I))).increment k)
  have u := of_asymptotic h (hq 1) (u := fun x => (joint S l δ A b q x).1) (fun n => (j n).fst)
  have v := of_asymptotic h (hq (-Complex.I)) (u := fun x => (joint S l δ A b q x).2) (fun n => (j n).snd)
  have m : Solves B S l A b (Cx.pair q.re q.im w) (raw S l δ A b q w) :=
    (u.smul w.re).sub (v.smul w.im) h.ind.valid
  simpa only [Cx.pair_self] using m

end

/-! ## Echoes

First characterize the partial sums, so we can reason about translation
without unfolding the inverse.
-/

section Echo

variable {S : Sector} {δ : ℝ} {l : Coeff ι} {A : ℝ → ℝ} {b : ℝ}
variable {u v : ℕ → Bulk ι} {f g : Bulk ι}

structure Rehearsal (S : Sector) (l : Coeff ι) (A : ℝ → ℝ) (b : ℝ)
    (f : Bulk ι) (u : ℕ → Bulk ι) : Prop where
  start : u 0 = 0
  pure (n : ℕ) : WPure.Std S A b (u n)
  step (n : ℕ) {x} (hx : x ∈ S.domain) :
    lzero S.r (indC l) (indR S.r l) (u (n + 1)) x =
      f x - applyLC l (u n) x + lzero S.r (indC l) (indR S.r l) (u n) x

lemma rehearse [LowerAPI] [IndicialAPI] [ZoomAPI]
    (h : InverseGap .base S δ l A b)
    (hf : WField.Std S A (b - 1) f) :
    Rehearsal S l A b (peeled S f) (partials S l f) := by
  have e := ready h hf
  refine ⟨rfl, fun n => (e.partial_sum n).1, ?_⟩
  have hs := e.valid
  intro n x hx
  have cd k : ContDiffAt ℝ 2 (partials S l f k) x :=
    ev_const.mp ((e.partial_sum k).1.cd hs 2 x (.of_forall hx))
  rw [← sub_eq_iff_eq_add, ← lzero_sub _ _ _ (cd _) (cd _)]
  simpa [partials, Peel.seq, residual] using
    (ev_const.mp (e.lift_ok n (e.partial_sum n).2).2) hx

namespace Rehearsal

lemma unique [IndicialAPI] (hu : Rehearsal S l A b f u) (hv : Rehearsal S l A b g v)
    (h : InverseGap .base S δ l A b) (e : EqOn f g S.domain) (n : ℕ) :
    EqOn (u n) (v n) S.domain := by
  induction n with
  | zero => intro x hx; rw [hu.start, hv.start]
  | succ n ih =>
    refine ev_const.mp (h.ind.unique (hu.pure _) (hv.pure _) (.of_forall ?_))
    intro _ x hx
    have g := ih.eventuallyEq_of_mem ((ev_const.mp h.ind.valid.isOpen_domain).mem_nhds hx)
    rw [hu.step n hx, hv.step n hx, e hx, applyLC_congr l g, lzero_congr _ _ _ g]

lemma cd (hu : Rehearsal S l A b f u) (hs : S.Valid) (n : ℕ) {x} (hx : x ∈ S.domain) :
    ContDiffAt ℝ 2 (u n) x :=
  ev_const.mp ((hu.pure n).cd hs.wvalid 2 x (.of_forall hx))

lemma sub (hu : Rehearsal S l A b f u) (hv : Rehearsal S l A b g v) (hs : S.Valid) :
    Rehearsal S l A b (f - g) (u - v) where
  start := by simp [hu.start, hv.start]
  pure n := (hu.pure n).sub (hv.pure n)
  step n x hx := by
    have e k := lzero_sub S.r (indC l) (indR S.r l) (hu.cd hs k hx) (hv.cd hs k hx)
    simp only [Pi.sub_apply, e, applyLC_sub l (hu.cd hs n hx) (hv.cd hs n hx)]
    rw [hu.step n hx, hv.step n hx]
    abel

omit [DecidableEq ι] in
private lemma lzero_smul (r : Frame.Rates) (c : ℝ → ℝ) (R : ℝ → Matrix ι ι ℝ)
    (a : ℝ) (f : Bulk ι) :
    lzero r c R (a • f) = a • lzero r c R f := by
  funext x
  have pd2 i : pd 1 (pd i (a • f)) x = a • pd 1 (pd i f) x :=
    pds_const_smul (l := [1, i]) a
  simp only [lzero, pd2, pd_const_smul, Matrix.mulVec_smul, Pi.smul_apply,
    smul_comm _ a, ← Finset.smul_sum, ← smul_add, ← smul_sub]

lemma smul (hu : Rehearsal S l A b f u) (a : ℝ) :
    Rehearsal S l A b (a • f) (a • u) where
  start := by simp [hu.start]
  pure n := smul_pure (hu.pure n) a
  step n x hx := by
    simp only [Pi.smul_apply, lzero_smul, applyLC_smul, hu.step n hx, smul_add, smul_sub]

private lemma shift_bound (h : InverseGap .base S δ l A b) (ht : S.time = univ)
    (P : ℝ) (t : Hy ℝ) :
    A (P + t) ≲[.base] A t := by
  have hall (x : Hy ℝ) : Ev (x ∈ S.time) := .of_forall (by simp [ht])
  obtain ⟨n, hn⟩ := exists_nat_gt |P|
  let d := P / n
  have np : (0 : ℝ) < n := lt_of_le_of_lt (abs_nonneg P) hn
  have hd : |d| ≤ 1 := by
    rw [abs_div, abs_of_pos np]
    exact (div_le_one np).mpr hn.le
  have step (k : ℕ) : A (k * d + t) ≲[.base] A t := by
    induction k with
    | zero => simp; exact .refl _
    | succ k ih =>
      refine (h.ind.local_bound _ _ (hall _) (hall _) ?_).trans ih
      simpa [add_mul] using Ev.of_forall hd
  simpa only [d, mul_div_cancel₀ _ np.ne'] using step n

omit [DecidableEq ι] in
private lemma pd_translate (p : V 4) (f : Bulk ι) (i : Fin 4) :
    pd i (fun x => f (p + x)) = (fun x => pd i f (p + x)) := by
  funext x
  unfold pd
  rw [fderiv_comp_add_left]

omit [DecidableEq ι] in
private lemma j2_translate (p : V 4) (f : Bulk ι) (x : V 4) :
    j2 (fun y => f (p + y)) x = j2 f (p + x) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => congrFun (pd_translate p f i) x)) ?_
  funext i j
  change pd i (pd j _) x = pd i (pd j _) _
  rw [pd_translate, pd_translate]

private lemma translate_eq (P : ℝ) (x : V 4) :
    tx P 0 + x = tx (x 0 + P) (sp x) := by
  simpa [add_comm P] using (tx_add (t := P) (x := 0) (s := x 0) (y := sp x)).symm

lemma translate (hu : Rehearsal S l A b f u) (h : InverseGap .base S δ l A b)
    (ht : S.time = univ) (P : ℝ)
    (hl : ∀ t y, y ∈ S.space ∨ y = 0 → l (tx (t + P) y) = l (tx t y)) :
    Rehearsal S l A b (fun x => f (tx P 0 + x)) (fun n x => u n (tx P 0 + x)) := by
  have e : S.shift P = S := by
    cases S
    simp only at ht
    simp [Sector.shift, ht]
  refine ⟨by simp [hu.start]; rfl, ?_, ?_⟩
  · intro n
    have s := (hu.pure n).shift P
    rw [e] at s
    exact s.mono (fun t _ => shift_bound h ht P t)
  · intro n x hx
    have hm := (Sector.shift_domain P x).mp (by rw [e]; exact hx)
    have el : l (tx P 0 + x) = l x := by
      rw [translate_eq, hl _ _ (.inl hx.2)]
      simp
    have er : redLC l ((tx P 0 + x : V 4) 0) = redLC l (x 0) := by
      rw [translate_eq]
      exact hl _ _ (.inr rfl)
    have es : sp (tx P 0 + x) = sp x := zero_add (sp x)
    have d (k : ℕ) (i : Fin 4) :
        pd 1 (pd i (fun x => u k (tx P 0 + x))) x =
        pd 1 (pd i (u k)) (tx P 0 + x) := by rw [pd_translate, pd_translate]
    have p (k : ℕ) : pd 1 (fun x => u k (tx P 0 + x)) x = pd 1 (u k) (tx P 0 + x) := by
      rw [pd_translate]
    simpa only [applyLC, lzero, indC, indR, el, er, es, j2_translate, d, p]
      using hu.step n hm

end Rehearsal

def peeledLinear (S : Sector) : Bulk ι →ₗ[ℝ] Bulk ι where
  toFun := peeled S
  map_add' u v := by simp only [peeled, Sector.extend_add, add_sub_add_comm]
  map_smul' a u := by
    have e : S.extend (a • u) = a • S.extend u := by
      funext x
      simp only [Pi.smul_apply, Sector.extend_def, LowerOp.act]
      rw [show (a • u) ∘ tx (x 0) = a • (u ∘ tx (x 0)) from rfl, map_smul]
      rfl
    simp only [peeled, e, smul_sub, RingHom.id_apply]

variable [LowerAPI] [IndicialAPI] [ZoomAPI]

private def mix (w : ℂ) : (ι → ℝ) × (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  w.re • LinearMap.fst _ _ _ - w.im • LinearMap.snd _ _ _

private lemma play (h : InverseGap .base S δ l A b) {q : Cx (Bulk ι)}
    (hq : ∀ w, WField.Std S A (b - 1) (q w)) (w : ℂ) :
    Rehearsal S l A b (peeled S (q w)) (fun n x => mix w (both S l q n x)) := by
  change Rehearsal _ _ _ _ (Cx.map (peeledLinear S) q w) _
  rw [Cx.formula]
  exact ((rehearse h (hq 1)).smul w.re).sub ((rehearse h (hq (-Complex.I))).smul w.im)
    (ev_const.mp h.ind.valid.valid)

lemma raw_echo [BorelAPI] (h : InverseGap .base S δ l A b) {q : Cx (Bulk ι)}
    (hq : ∀ w, WField.Std S A (b - 1) (q w)) {P : ℝ} {z : ℂ}
    (ht : S.time = univ)
    (hl : ∀ t y, y ∈ S.space ∨ y = 0 → l (tx (t + P) y) = l (tx t y))
    (he : ∀ w t y, y ∈ S.space → q w (tx (t + P) y) = q (w * z) (tx t y))
    (w t) {y} (hy : y ∈ S.space) :
    raw S l δ A b q w (tx (t + P) y) = raw S l δ A b q (w * z) (tx t y) := by
  have hs := ev_const.mp h.ind.valid.valid
  have es : EqOn (fun x => peeled S (q w) (tx P 0 + x)) (peeled S (q (w * z))) S.domain := by
    intro x hx
    simp only [Rehearsal.translate_eq]
    have ex : S.extend (q w) (tx (x 0 + P) (sp x)) =
        S.extend (q (w * z)) (tx (x 0) (sp x)) :=
      S.extend_slice (ContinuousLinearMap.id ℝ _)
        (fun y hy => he _ _ y (hs.lowerSpace_subset hy)) (sp x)
    simp [peeled, ex, he _ _ _ hx.2]
  have e (n : ℕ) : mix w (both S l q n (tx (t + P) y)) =
      mix (w * z) (both S l q n (tx t y)) := by
    have hm : tx t y ∈ S.domain := by simp [Sector.domain, ht, hy]
    simpa [Rehearsal.translate_eq] using
      ((play h hq w).translate h ht P hl).unique (play h hq (w * z)) h es n hm
  obtain ⟨n, c, hb⟩ := S.borel_slice A b δ (both S l q) y
  change mix w (joint S l δ A b q (tx (t + P) y)) = mix (w * z) (joint S l δ A b q (tx t y))
  simp only [joint, hb, map_add, map_sum, map_smul, map_sub, e]

end Echo

end Correct

/-! ## Spatial localization -/

section
open SmoothBranching.Extensions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Budget} {S : Hy Sector}
  {χ : V 3 → E}

lemma WValid.sp_bound (hs : WValid S) {x : Hy (V 4)} (hx : Ev (x ∈ S.domain)) :
    ‖sp x‖ ≲ 1 := by
  refine ⟨0.25, by norm_num, ?_⟩
  filter_upwards [hs.valid, hx] with _ hs hx
  simpa using (hs.norm_lt hx.2).le

lemma WSmooth.of_sp (hs : WValid S) (hχ : ContDiff ℝ ∞ χ) :
    WSmooth B S.domain 1 (χ ∘ sp) := by
  intro x hx
  apply (jet_sp (B.of_bound (hs.sp_bound hx))).comp_left
  refine .of_compact (isCompact_closedBall (0 : V 3) 0.25) (fun _ _ => hχ.contDiffAt) ?_
  filter_upwards [hs.valid, hx] with _ hs hx
  simpa using (hs.norm_lt hx.2).le

lemma WBand.of_sp_flat {b : Hy ℝ} (hs : WValid S) (hb : b ≲ 1)
    (hχ : ContDiff ℝ ∞ χ) (he : χ =ᶠ[𝓝 0] 0) :
    WBand B S 1 b (χ ∘ sp) := by
  refine (WSmooth.of_sp hs hχ).band_flat hs hb (fun k => .of_forall fun t _ => ?_)
  refine tendsto_const_nhds.congr' ?_
  have h : Tendsto (fun v => tx v 0) (𝓝[<] 0) (𝓝 (0 : V 3)) := by
    simpa only [tx_zero_zero] using
      ((continuous_id'.tx (continuous_const (y := (0 : V 2)))).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h.eventually he.eventually_nhds] with v hv
  have ht : Tendsto sp (𝓝 (tx t (tx v (0 : V 2)))) (𝓝 (tx v 0)) := by
    simpa only [sp_tx] using continuous_sp.tendsto (tx t (tx v (0 : V 2)))
  have e : χ ∘ sp =ᶠ[𝓝 (tx t (tx v 0))] 0 := ht.eventually hv
  rw [jnorm_congr e, jnorm_zero_fun]

end

namespace Correct
open Peel

lemma exists_cutoff (ε : ℝ) :
    ∃ χ : V 3 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, ε ≤ ‖x‖ → χ x = 0) ∧
      (0 < ε → χ =ᶠ[𝓝 0] 1) := by
  by_cases h : 0 < ε
  · let χ : ContDiffBump (0 : V 3) := ⟨ε/2, ε, half_pos h, half_lt_self h⟩
    exact ⟨χ, χ.contDiff, fun x hx => χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx),
      fun _ => χ.eventuallyEq_one⟩
  · exact ⟨fun _ => 0, contDiff_const, fun _ _ => rfl, fun hp => (h hp).elim⟩

open Classical in
def cut (S : Sector) (χ : V 3 → ℝ) : Bulk ι →ₗ[ℝ] Bulk ι where
  toFun u x := if sp x ∈ S.space then χ (sp x) • u x else 0
  map_add' u v := by funext x; by_cases h : sp x ∈ S.space <;> simp [h, smul_add]
  map_smul' c u := by funext x; by_cases h : sp x ∈ S.space <;> simp [h, smul_comm c]

variable {B : Budget} {S : Hy Sector} {δ : Hy ℝ} {l : Hy (Coeff ι)}
  {A : Hy (ℝ → ℝ)} {b : Hy ℝ} {f u : Hy (Bulk ι)}

lemma Solves.cut_ok [ZoomAPI] (hu : Solves B S l A b f u)
    (h : InverseGap B S δ l A b)
    {χ : V 3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (he : χ =ᶠ[𝓝 0] 1) :
    Solves B S l A b f (cut S χ u) := by
  have hs := h.ind.valid
  have hb := h.ind.wt
  have d (c : Hy ℝ) (hc : c ≲ 1) : WPure B S A c (cut S χ u - u) := by
    have band : WBand B S 1 (c - b) ((χ - 1) ∘ sp) :=
      .of_sp_flat hs (hc.sub hb) (hχ.sub contDiff_const) (he.mono fun _ e => sub_eq_zero.mpr e)
    have p := band.smul_pure hu.pure hs
    simp only [one_mul, sub_add_cancel] at p
    refine p.congr hs (.of_forall fun hx => ?_)
    simp [cut, hx.2, sub_smul]
  have p : WPure B S A b (cut S χ u) := by simpa using (d b hb).add hu.pure
  have s : WSmooth B S.domain A (applyLC l (cut S χ u - u)) := by
    refine .of_all hs (fun k => ?_)
    simpa using (h.zoom.rules.op (d (k + 1) (.const _))).field
  refine ⟨p, (s.add hu.correct).congr hs.isOpen_domain ?_⟩
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  filter_upwards [p.cd hs 2 x hx, hu.pure.cd hs 2 x hx] with _ hp hu
  simp only [Pi.add_apply, Pi.sub_apply, applyLC_sub l hp hu]
  abel

end Correct

open Correct in
lemma makeCorrectAPI [LowerAPI] [IndicialAPI] [ZoomAPI] [BorelAPI] : CorrectAPI := by
  choose χ hχ hz he using exists_cutoff
  constructor
  intro ι _ _
  refine ⟨fun S l δ A b ε f => Cx.map (cut S (χ ε)) (raw S l δ A b f), ?_⟩
  constructor
  · intro S l δ A b ε f w x hx
    simp [cut, hz ε _ hx]
  · intro B S A b δ l ε f h hε hf w
    have p := (raw_solves h hf w).cut_ok h (hχ ε) (he ε hε)
    exact ⟨p.pure, p.correct⟩
  · intro S A b δ l P ε z f h _ hf ht hl hq w t y
    by_cases hy : y ∈ S.space
    · simp [cut, hy, raw_echo h hf ht hl hq w t hy]
    · simp [cut, hy]

/-! ## Change of scale for LC

Here is the justification of the zoom rules used in peeling. We estimate
the action and its improvement over the indicial model by conjugating
to comoving scale (the roll). The factor `d` in front of the operator
carries precisely one weight.
-/

open scoped Matrix

namespace Roll

variable (r : Frame.Rates) (p : ℝ) (l : V 4 → LC ι ℝ)

section

lemma undo (x : V 4) :
    (j2 (r.roll p) x).comp (j2 (r.unroll p) (r.roll p x)) =
    Jet2.ident (r.roll p x) := by
  have h := j2_comp (x := r.roll p x)
    (r.contDiff_roll p).contDiffAt (r.contDiff_unroll p).contDiffAt
  rw [show r.roll p ∘ r.unroll p = id from funext (r.roll_unroll p), r.unroll_roll] at h
  rw [Jet2.ident_eq, h]

lemma zLC_back (x : V 4) :
    (r.zLC p l x).push (j2 (r.roll p) x) = r.d p (x 0) • l (r.roll p x) := by
  simp only [Frame.Rates.zLC, LC.smul_push, ← LC.push_comp, undo, LC.push_ident]

lemma zLC_apply {u : V 4 → ι → ℝ} {x : V 4}
    (hu : ContDiffAt ℝ 2 u (r.roll p x)) :
    applyLC (r.zLC p l) (u ∘ r.roll p) x = r.d p (x 0) • applyLC l u (r.roll p x) := by
  rw [applyLC, j2_comp hu (r.contDiff_roll p).contDiffAt, ← LC.resid_push, zLC_back,
    LC.smul_resid, applyLC]

lemma leading_resid (m : LC ι ℝ) (hn : -2 * m.w ≠ 0)
    (j : Jet2 (ι → ℝ)) (hj : j.2 0 1 = j.2 1 0) :
    (m.leading r).resid j = (-2 * m.w) • (j.2 1 0 - m.redR r *ᵥ j.1.2 1) := by
  have a : boxJet (m.leading r).a j.2 = (2 * m.w) • j.2 1 0 := by
    simp [boxJet, LC.a, LC.leading, Matrix.single, add_smul, Finset.sum_add_distrib, hj,
      two_mul, ite_and, Finset.sum_ite_irrel]
  have e : m.b 1 - (2 * r.κ * m.w) • (1 : Matrix ι ι ℝ) = (-2 * m.w) • m.redR r := by
    rw [neg_mul, neg_ne_zero] at hn
    rw [LC.redR, smul_sub, smul_smul, smul_smul, neg_mul, neg_mul, neg_mul, mul_inv_cancel₀ hn]
    rw [mul_right_comm 2]
    simp; abel
  have b : (m.leading r).lower j.1 = (-2 * m.w) • (m.redR r *ᵥ j.1.2 1) := by
    simp only [LC.lower, LC.b, LC.c, LC.leading, Matrix.zero_mulVec, add_zero]
    rw [Finset.sum_eq_single 1, Pi.single_eq_same, e, Matrix.smul_mulVec]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, Matrix.zero_mulVec]
    · simp
  simp only [LC.resid, a, b, smul_sub, neg_mul, neg_smul]
  abel

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (x : V 4)

private lemma d1 (i : Fin 4) :
    pd 1 (r.roll p) x i = if i = 1 then r.d p (x 0) else 0 := by
  simp [r.pd_roll]
  split; · subst i; rfl
  · rfl

private lemma d10 (i : Fin 4) :
    pd 1 (pd 0 (r.roll p)) x i = if i = 1 then r.d p (x 0) * r.κ else 0 := by
  simp [r.pd_pd_roll, d1, mul_comm]
  split; · subst i; rfl
  · rfl

private lemma pull_v (j : Jet2 E) :
    (j.comp (j2 (r.roll p) x)).1.2 1 = r.d p (x 0) • j.1.2 1 := by
  simp [Jet2.comp, Jet1.comp, j2, j1, grad, d1]

private lemma pull_vt (j : Jet2 E) :
    (j.comp (j2 (r.roll p) x)).2 1 0 =
      r.d p (x 0) • (j.2 1 0 + r.κ • j.1.2 1 +
        ∑ i : Fin 3, (r.speed i * sp (r.roll p x) i) • j.2 1 i.succ) := by
  simp [Jet2.comp, j2, j1, grad, hess, d1, d10, Finset.sum_ite_irrel]
  rw [Fin.sum_univ_succ]
  simp [r.pd_roll, sp, mul_smul, Finset.smul_sum]
  abel

end

lemma topLC_apply {u : V 4 → ι → ℝ} {x : V 4}
    (hn : indC l (x 0) ≠ 0) (hu : ContDiffAt ℝ 2 u (r.roll p x)) :
    applyLC (topLC r l) (u ∘ r.roll p) x =
      r.d p (x 0) • lzero r (indC l) (indR r l) u (r.roll p x) := by
  rw [applyLC, topLC, leading_resid r _ hn]
  · rw [j2_comp hu (r.contDiff_roll p).contDiffAt, pull_v, pull_vt, Matrix.mulVec_smul,
      ← smul_sub, smul_comm]
    rfl
  · exact pd_comm (hu.comp x (r.contDiff_roll p).contDiffAt) 0 1

end Roll

namespace Roll

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : Hy X}
  {B : Budget} {a : Hy ℝ} {m : Hy (X → LC ι ℝ)}

omit [DecidableEq ι] in
lemma jet_a (h : AllJetAt B a m x) (i j : Fin 4) :
    AllJetAt B a (fun x => (m x).a i j) x := by
  have p : AllJetAt B a (fun x i j => (m x).a i j) x := h.fst
  exact (p.apply i).apply j

lemma jet_leading (h : AllJetAt B a m x) {r : Hy Frame.Rates}
    (hk : r.κ ≲[B] 1) :
    AllJetAt B a (fun x => (m x).leading r) x := by
  have w : AllJetAt B a (fun x => (m x).w) x := jet_a h 0 1
  apply AllJetAt.prodMk
  · change AllJetAt B a (fun x i j => ((m x).leading r).a i j) x
    refine .pi (fun i => .pi (fun j => ?_))
    simp only [LC.leading, LC.a, Matrix.add_apply, Matrix.single, Matrix.of_apply]
    apply AllJetAt.add <;> split <;> first | exact w | exact .zero
  · refine .prodMk (.pi (fun i => ?_)) .zero
    simp only [Pi.single_apply]
    split
    · have k : 2 * r.κ ≲[B] 1 := by simpa using (Budget.Bound.const (2 : ℝ)).mul hk
      refine (h.snd.fst.apply 1).sub ?_
      simpa using (w.const_smul k).smul (AllJetAt.const (.const ‖(1 : Matrix ι ι ℝ)‖))
    · exact .zero

end
end Roll

variable {B : Budget} {S : Hy Sector} {A A' : Hy (ℝ → ℝ)} {b δ : Hy ℝ}
variable {l : Hy (V 4 → LC ι ℝ)} {u : Hy (V 4 → ι → ℝ)}
variable {p : Hy ℝ} {x : Hy (V 4)}

omit [DecidableEq ι] in
lemma jet_applyLC {a a' : Hy ℝ}
    (hl : AllJetAt B a l x) (hu : AllJetAt B a' u x) :
    AllJetAt B (a * a') (applyLC l u) x := by
  have j : AllJetAt B a' (j2 u) x :=
    .prodMk (.prodMk hu (.pi (fun i => hu.pd i)))
      (.pi (fun i => .pi (fun j => (hu.pd j).pd i)))
  exact hl.bilinear (LC.residL ι ℝ) j

lemma jet_center_time : AllJetAt B 1 (fun y => y 0 - x 0) x :=
  (jet_sub_id (z := x)).apply 0

lemma Zoom.total (h : Zoom B S A δ l) (hx : ZoomAt S p x) :
    AllJetAt B (A (x 0)) (S.r.zLC p l) x := by
  have top : AllJetAt B (A (x 0)) (topLC S.r l) x :=
    Roll.jet_leading ((h.red _ hx.time).comp_centered (x := x) (f := fun x : V 4 => x 0) jet_center_time)
      (B.of_bound h.valid.κ.1)
  have hd := rpow_bound hx.d_bound (.of_forall zero_le_one) h.delta.1
    (h.pos.mono fun h => h.le)
  simp only [Real.one_rpow] at hd
  have ha := (Budget.Bound.refl (A (x 0))).mul (B.of_bound hd)
  simp only [mul_one] at ha
  simpa only [Pi.sub_apply, sub_add_cancel] using ((h.error hx).mono ha).add top

lemma WValid.roll_criterion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} (hs : WValid S)
    (h : ∀ (p : Hy ℝ) (y : Hy (V 4)), Ev (y ∈ S.band) →
      Ev (S.r.d p (y 0) = S.ρ (sp y)) →
      ZoomAt S p (S.r.unroll p y) →
      AllJetAt B (A (y 0) * S.ρ (sp y) ^ (b + 1))
        (fun z => S.r.d p (z 0) • f (S.r.roll p z)) (S.r.unroll p y)) :
    WBand B S A b f := by
  intro y hy
  obtain ⟨p, hd⟩ := hs.exists_roll hy
  have hs' : S.r.d p (y 0) ≐ S.ρ (sp y) := .of_ev_eq hd
  rw [← hs.roll_iff hy hs']
  have k : AllJetAt B (S.r.d p (y 0))⁻¹ (fun z => (S.r.d p (z 0))⁻¹) (S.r.unroll p y) :=
    jet_aff_exp_inv (z := S.r.unroll p y) (t := fun z : V 4 => z 0) jet_center_time p (B.of_bound hs.κ.1)
  have a := k.smul (h p y hy hd (hs.zoomAt_unroll hy hs'))
  simp only [inv_smul_smul₀ (Frame.Rates.d_pos _ _ _).ne'] at a
  apply a.mono
  refine .of_ev_eq ?_
  filter_upwards [hd, hs.rho_pos hy] with _ hd hp
  rw [hd, Real.rpow_add_one hp.ne', ← mul_assoc (A _), mul_comm _ (S.ρ (sp y)), inv_mul_cancel_left₀ hp.ne']

private lemma jet_pd_roll (hs : WValid S)
    (hx : ‖sp x‖ ≲[B] 1) (p : Hy ℝ) (i k : Fin 4) :
    AllJetAt B (S.r.dil4 (x 0 - p) i) (fun z => pd k (S.r.roll p) z i) x := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Frame.Rates.pd_roll]
    exact .const (.const _)
  · simp only [Frame.Rates.pd_roll, Frame.Rates.dil4_succ, Frame.Rates.drift4_succ]
    have hs' := B.of_bound (hs.speed_bound i)
    apply AllJetAt.add
    · have hr := hs.jet_roll_sp (X := id) (z := x) (jet_sp hx) jet_center_time p i
      have c : ((if (0 : Fin 4) = k then (1 : ℝ) else 0) * S.r.speed i) ≲[B] 1 :=
        by simpa using (Budget.Bound.const (if (0 : Fin 4) = k then (1 : ℝ) else 0)).mul hs'
      simpa only [one_mul] using! hr.const_smul c
    · have ha : AllJetAt B (S.r.dil (x 0 - p) i) (fun z => S.r.dil (z 0 - p) i) x :=
        jet_aff_exp (z := x) (t := fun z : V 4 => z 0) jet_center_time p hs'
      simpa only [one_mul] using! ha.const_smul
        (.const (if i.succ = k then (1 : ℝ) else 0))

lemma dil4_weight {r : Frame.Rates} (hr : r.Weights) (p t : ℝ) (i : Fin 4) :
    r.dil4 (t - p) i = r.d p t ^ r.weight4 i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · rw [Frame.Rates.dil4_succ, ← scale_d hr]
    rfl

lemma Zoom.principal (h : Zoom B S A δ l) (i j : Fin 4) :
    WBand B S A (S.r.weight4 i + S.r.weight4 j - 1) (fun x => (l x).a i j) := by
  refine h.valid.roll_criterion fun p y hy hd hx => ?_
  have op : AllJetAt B (S.r.dil4 (y 0 - p) i * A (y 0) * S.r.dil4 (y 0 - p) j)
      (fun z => ((S.r.zLC p l z).push (j2 (S.r.roll p) z)).a i j) (S.r.unroll p y) := by
    have g := jet_pd_roll h.valid (B.of_bound hx.sp_bound) p
    simp only [LC.a_push, Matrix.mul_apply, Matrix.transpose_apply]
    refine AllJetAt.sum (fun k _ => AllJetAt.mul (AllJetAt.sum (fun n _ => ?_)) (g j k))
    exact (g i n).mul (Roll.jet_a (h.total hx) n k)
  simp only [Roll.zLC_back] at op
  refine op.mono (.of_ev_eq ?_)
  filter_upwards [hd, h.valid.valid, h.valid.rho_pos hy] with _ hd hv hp
  rw [dil4_weight hv.weights, dil4_weight hv.weights, hd, sub_add_cancel,
    Real.rpow_add hp]
  ac_rfl

omit [DecidableEq ι] in
private lemma germRoll (hs : WValid S) (hu : WPure B S A b u) (hx : ZoomAt S p x) :
    Ev (∀ᶠ z in 𝓝 x, z 0 ∈ S.time ∧ ContDiffAt ℝ 2 u (S.r.roll p z)) := by
  filter_upwards [hu.cd hs 2 _ hx.domain, hs.valid, hx.time] with _ cd hs hx
  exact ((continuous_apply (0 : Fin 4)).continuousAt.eventually
    (hs.time.eventually_mem hx)).and
    ((S.r.contDiff_roll p (k := 2)).continuous.continuousAt.eventually (cd.eventually (by decide)))

lemma Zoom.action (h : Zoom B S A δ l) (hu : WPure B S A' b u) :
    WPure B S (A * A') (b - 1) (applyLC l u) where
  lower := by
    filter_upwards [h.valid.valid, hu.lower] with _ hs hu x hx
    rw [applyLC_congr l (hu.eventuallyEq_of_mem (hs.isOpen_lower.mem_nhds hx)), applyLC_zero]
  band := by
    refine h.valid.roll_criterion fun p y hy hd hx => ?_
    have j := (h.valid.roll_iff hy (.of_ev_eq hd)).mpr (hu.band y hy)
    simp only [sub_add_cancel, Pi.mul_apply, mul_assoc]
    refine (jet_applyLC (h.total hx) j).congr ?_
    filter_upwards [germRoll h.valid hu hx] with _ he
    exact he.mono fun _ hx => (Roll.zLC_apply _ _ _ hx.2).symm

omit [DecidableEq ι] in
lemma applyLC_sub_coeff (l m : V 4 → LC ι ℝ) (u : V 4 → ι → ℝ) (x : V 4) :
    applyLC (l - m) u x = applyLC l u x - applyLC m u x :=
  show LC.residL ι ℝ (l x - m x) (j2 u x) = _ by rw [map_sub]; rfl

omit [DecidableEq ι] in
lemma lzero_zero_field (r : Frame.Rates) (c : ℝ → ℝ) (R : ℝ → Matrix ι ι ℝ) :
    lzero r c R 0 = 0 := by
  funext x
  simpa using lzero_sub r c R (x := x) (u := 0) (v := 0) contDiffAt_const contDiffAt_const

lemma Zoom.leading (h : Zoom B S A δ l) (hn : Ev (∀ t ∈ S.time, indC l t ≠ 0))
    (hu : WPure B S A' b u) :
    WPure B S (A * A') (b - 1 + δ)
      (applyLC l u - lzero S.r (indC l) (indR S.r l) u) where
  lower := by
    filter_upwards [(h.action hu).lower, hu.lower, h.valid.valid] with _ ha hu hs x hx
    have e := hu.eventuallyEq_of_mem (hs.isOpen_lower.mem_nhds hx)
    rw [Pi.sub_apply, ha hx, lzero_congr _ _ _ e, lzero_zero_field, sub_self, Pi.zero_apply]
  band := by
    refine h.valid.roll_criterion fun p y hy hd hx => ?_
    have j := (h.valid.roll_iff hy (.of_ev_eq hd)).mpr (hu.band y hy)
    refine ((jet_applyLC (h.error hx) j).mono (.of_ev_eq ?_)).congr ?_
    · filter_upwards [hd, h.valid.rho_pos hy] with _ hd hp
      rw [Frame.Rates.unroll_time, hd, Pi.mul_apply, show b - 1 + δ + 1 = b + δ by abel,
        Real.rpow_add hp]
      ac_rfl
    · filter_upwards [germRoll h.valid hu hx, hn] with _ he hn
      filter_upwards [he] with z hz
      simp only [applyLC_sub_coeff, Roll.zLC_apply _ _ _ hz.2,
        Roll.topLC_apply _ _ _ (hn _ hz.1) hz.2, Pi.sub_apply, smul_sub]

/-! ## Gap and gain -/

lemma jet_inv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Hy (X → ℝ)} {x : Hy X}
    (h : AllJetAt B 1 f x) (hc : 1 ≲[B] f x) :
    AllJetAt B 1 (fun y => (f y)⁻¹) x := by
  have hn : Ev (f x ≠ 0) := by ugrow [hc]
  intro k
  simpa using (h k).inv_real hc hn (.const k)

lemma jet_indicial {t : Hy ℝ} (hs : WValid S)
    (h : AllJetAt B 1 (redLC l) t) (hc : 1 ≲[B] indC l t) :
    AllJetAt B 1 (indC l) t ∧ AllJetAt B 1 (fun t => (indC l t)⁻¹) t ∧
      AllJetAt B 1 (indR S.r l) t := by
  have c : AllJetAt B 1 (indC l) t := by
    simpa only [one_mul] using! (Roll.jet_a h 0 1).const_smul (.const (-2))
  have ci := jet_inv c hc
  refine ⟨c, ci, ?_⟩
  have k : AllJetAt B 1 (fun _ => S.r.κ • (1 : Matrix ι ι ℝ)) t := by
    have o : AllJetAt B 1 (fun _ => (1 : Matrix ι ι ℝ)) t := .const (.const _)
    simpa using o.const_smul (B.of_bound hs.κ.1)
  unfold indR LC.redR
  apply k.sub
  simpa only [indC, neg_mul, inv_neg, neg_smul, neg_neg, one_mul] using!
    (ci.smul (h.snd.fst.apply 1)).neg

private lemma min_bound {x y : Hy ℝ} (hx : x ≲ 1) (hy : y ≲ 1) : min x y ≲ 1 := by
  have h : Ev (min x y = x) ∨ Ev (min x y = y) := ev_or.mp (.of_forall (min_choice _ _))
  exact h.elim (fun h => (Bound.of_ev_eq h).trans hx) (fun h => (Bound.of_ev_eq h).trans hy)

/-- Gain of weight propagated from the source. A pure solution improves in
`δ`-steps via the exact indicial inverse up to the weight allowed by the
source. The latter is only specified modulo smooth, but vanishing below
forces away that ambiguity by flatness. -/
lemma InverseGap.gain_aux [IndicialAPI] {b' : Hy ℝ}
    (h : InverseGap B S δ l A b)
    (hu : WPure B S A b u) (hb' : b' ≲ 1)
    (hf : WField B S A (b' - 1) (applyLC l u)) :
    WPure B S A b' u := by
  have hs := h.ind.valid
  have hb : Ev (b ≤ b') ∨ Ev (b' ≤ b) :=
    ev_or.mp (.of_forall (le_total _ _))
  rcases hb with hb | hb
  swap; · exact hu.mono_b hs hb
  have p := hf.pure hs (hb'.sub (.const 1)) (h.zoom.action hu).lower
  have m (n : ℕ) : WPure B S A (min b' (b + n * δ)) u := by
    induction n with
    | zero => exact hu.mono_b hs (.of_forall (by simp))
    | succ n ih =>
      apply h.ind.gain hu
      · filter_upwards [hb, h.zoom.pos] with _ hb hd
        exact le_min hb (le_add_of_nonneg_right (by positivity))
      · have hw : b + ↑(n + 1) * δ ≲ 1 := by
          simpa using h.ind.wt.add (by simpa using (Bound.const ((n + 1) : ℝ)).mul h.zoom.delta.1)
        exact min_bound hb' hw
      · have e := h.zoom.leading h.ind.ne ih
        simp only [one_mul] at e
        have d := (p.mono_b hs (b' := min b' (b + (n + 1 : ℕ) * δ) - 1)
          (.of_forall (sub_le_sub_right (min_le_left _ _) _))).sub
          (e.mono_b hs (by
            filter_upwards [h.zoom.pos] with _ hd
            rw [sub_add_eq_add_sub, ← min_add_add_right, Nat.cast_succ, add_mul, one_mul]
            rw [add_assoc b _ δ]
            exact sub_le_sub_right (min_le_min (le_add_of_nonneg_right hd.le) le_rfl) _))
        simpa using d
  obtain ⟨n, hn⟩ := Peel.Ready.reach (hb'.sub h.ind.wt) h.zoom.pos h.zoom.delta.2
  exact (m n).mono_b hs (hn.mono fun hn => le_min le_rfl (sub_le_iff_le_add'.mp hn))

lemma makeZoomAPI [IndicialAPI] : ZoomAPI where
  rules h := ⟨h.total, h.principal, h.action, h.leading⟩
  gap h ht hb hc hcont hp hl hg := by
    have j := fun (t : Hy ℝ) ht => jet_indicial (t := t) h.valid (h.red t ht) (hc t ht)
    refine ⟨h, ?_, hcont⟩
    refine ⟨h.valid, ht, hb, hp, hl, ?_, fun t h => (j t h).1,
      fun t h => (j t h).2.1, fun t h => (j t h).2.2, hg⟩
    refine ev_forall.mpr fun t => ev_imp.mpr fun h => ?_
    ugrow [hc t h]
  gain := InverseGap.gain_aux

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Wedge.makeZoomAPI SmoothBranching.Wedge.makeCorrectAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge
