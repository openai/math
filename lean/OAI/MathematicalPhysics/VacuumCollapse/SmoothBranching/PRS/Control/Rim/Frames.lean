module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Fiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Level
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Blade

/-!
# Algebra of frames

Identities at the *ordinary* level for the exact log-polynomial coefficients
of the constraint in the exterior laser expansion.

* `coeff_change`: on changing a history starting at some order, how
  does `coeff` change at that order (and lower)? This is weak expansion
  calculus in a finite dimensional fiber. Also the formulas for a change
  constructed by sweeping sampled rows, and at a pure kick history.
* `coeff_mix`: the one-better-order mixing phenomenon, interpolating
  both histories and coefficients on a grid.
* The `meanFrame` (mean of a coefficient). We use algebraic extensions
  of linear maps so identities descend freely from coefficients to means
  and then seam jets; it's OK to have equality only on the exterior.
* `preview` and `meanPreview`, partial sums. `predict`, the actuator
  error predicted by the preview.

To connect this to evaluations (infinitesimal parameter) we will
also need *uniform* expansion calculus, not in this file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg Filter Optic Stab.Laser Stab.Laser.GlobalK Ultra WJ
open Render (rj1)
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Fiber.Quick

sb_fix_matrix

local notation "X4" => V 4

open Fiber Function
open scoped Real

variable {s : Site} {c : Cue} {x : X4} {z : X4 × ℝ}
  {bg u v : ℝ → Film} {n d k : ℕ} {ℓ : ℝ}

structure Clear (s : Site) : Prop where
  open_ext : IsOpen s.exterior
  nz {x : X4} : x ∈ s.exterior → x ≠ 0
  det {x : X4} : x ∈ s.exterior → (mat (s.mint.g x)).det ≠ 0
  cell {x : X4} : x ∈ s.exterior → DifferentiableAt ℝ s.mint.cell x

/-! ## Changes -/

/-- No coefficients in the fiber below a given order. -/
def Offset (n : ℕ) (u : ℝ → Film) : Prop :=
  ∀ z, Weak n (fun b => feed z (u b))

/-- Fiber data for one channel: smooth enough for the constraint, starting
at order one. -/
structure Loaded (s : Site) (u : ℝ → Film) : Prop where
  sharp {z : X4 × ℝ} : z.1 ∈ s.exterior → ∀ b, Sharp (u b) z
  offset : Offset 1 u

private lemma weak_load (l : Bool) : Weak 1 (fun b => load (if l then 0 else b^4)) := by
  cases l
  · exact (((Weak.mon 4).smul (Weak.const (load 1))).mono (by decide)).congr'
      fun _ => (load_one _).symm
  · exact Weak.zero

private lemma weak_mount (s : Site) (l : Bool) (z : X4 × ℝ)
    (hb : Offset 1 bg) (hu : Offset 1 u) :
    Weak 1 (fun b => mount s l (b^4) (bg b) (u b) z - (base s z.1, 0)) := by
  exact (Weak.zero.prodMk (((weak_load false).add (hb z)).prodMk ((weak_load l).add (hu z)))).congr'
    fun b => Prod.ext (sub_self _).symm (sub_zero _).symm

lemma Offset.zero : Offset n 0 := by
  intro z
  simp only [Pi.zero_apply, map_zero]
  exact Weak.zero

lemma Offset.mono (h : Offset n u) (hk : k ≤ n) : Offset k u :=
  fun z => (h z).mono hk

lemma Loaded.zero : Loaded s 0 where
  sharp _ _ := Sharp.zero _
  offset := Offset.zero

def impulse (s : Site) (c : Cue) (x : X4) : Front →ₗ[ℝ] X4 :=
  (fderiv ℝ (effect c.linear) (base s x, 0)).toLinearMap.comp
    ((LinearMap.inr ℝ _ _).comp (LinearMap.inr ℝ _ _))

private lemma mount_sub (s : Site) (l : Bool) (b : ℝ) (bg u v : ℝ → Film) (z : X4 × ℝ) :
    mount s l (b^4) (bg b) (u b) z - mount s l (b^4) (bg b) (v b) z =
      (0, 0, feed z ((u-v) b)) :=
  Prod.ext (sub_self _) (Prod.ext (sub_self _)
    ((add_sub_add_left_eq_sub ..).trans (map_sub (feed z) _ _).symm))

lemma coeff_zero (s : Site) (c : Cue) (k : ℕ) (bg : ℝ → Film) (ℓ : ℝ) :
    coeff s c k bg 0 ℓ = 0 := by
  funext z
  simp only [coeff, Pi.zero_apply, play_zero, cf_zero]

section

variable [Bank.API]

lemma coeff_change (hs : Clear s) (c : Cue)
    (hb : Loaded s bg) (hu : Loaded s u) (hv : Loaded s v)
    (h : Offset n (u-v)) (hz : z.1 ∈ s.exterior) (ℓ : ℝ) :
    coeff s c n bg u ℓ z = coeff s c n bg v ℓ z +
      impulse s c z.1 (cf n (fun b => feed z ((u-v) b)) ℓ) := by
  have hd : (mat (base s z.1).1.1.1).det ≠ 0 := hs.det hz
  have e := Weak.comp_sub_remainder (n := n) ?_ (effect_cd c.linear hd)
    (weak_mount s c.linear z hb.offset hu.offset) (weak_mount s c.linear z hb.offset hv.offset)
  · have e' : Weak (n+1) (fun b =>
        play s c (b^4) (bg b) (u b) z - play s c (b^4) (bg b) (v b) z -
          impulse s c z.1 (feed z ((u-v) b))) := by
      refine e.congr' fun b => ?_
      rw [mount_sub, play_mount _ _ _ (hb.sharp hz b) (hu.sharp hz b),
        play_mount _ _ _ (hb.sharp hz b) (hv.sharp hz b)]
      rfl
    have f := cf_eq_of_weak_sub e'
    rw [cf_sub, cf_map] at f
    exact sub_eq_iff_eq_add'.mp (congrFun f ℓ)
  · simp only [mount_sub]
    exact Weak.zero.prodMk (Weak.zero.prodMk (h z))

end

/-- Agreement of frames. -/
def Same (s : Site) (f g : RollCmd) : Prop :=
  ∀ z, z.1 ∈ s.exterior → f z = g z

lemma coeff_same [Bank.API] (hs : Clear s) (c : Cue)
    (hb : Loaded s bg) (hu : Loaded s u) (hv : Loaded s v)
    (h : Offset n (u-v)) (hk : k < n) (ℓ : ℝ) :
    Same s (coeff s c k bg u ℓ) (coeff s c k bg v ℓ) := by
  intro z hz
  rw [coeff_change hs c hb hu hv (h.mono hk.le) hz, cf_weak ((h z).mono hk)]
  simp only [Pi.zero_apply, map_zero, add_zero]

def Samples (u v : ℝ → Film) (n : ℕ) (p : Fin (d+1) → Film) : Prop :=
  ∀ b, (u-v) b = b^n • pmix p (Real.log b)

lemma pmix_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℝ) (p : Fin (d+1) → E) (ℓ : ℝ) :
    pmix (fun j => t • p j) ℓ = t • pmix p ℓ := by
  rw [pmix, pmix, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

lemma samples_sweep (v : ℝ → Duo Film) (n : ℕ) (p : Fin (d+1) → Duo Film) (i : Bool) :
    Samples (fun b => (v + sweep n p) b i) (fun b => v b i) n (fun j => p j i) := by
  intro b
  simp only [Pi.sub_apply, Pi.add_apply, add_sub_cancel_left, sweep, logmix, pmix_apply]
  exact pmix_smul ..

variable {p : Fin (d+1) → Film}

lemma Samples.trace (h : Samples u v n p) (z : X4 × ℝ) :
    Trace n (fun b => feed z ((u-v) b)) (pmix (fun j => feed z (p j))) := by
  unfold Samples at h
  simp_rw [h, map_smul, map_pmix]
  exact .monomial _ (pmix_poly _)

lemma Samples.offset (h : Samples u v n p) : Offset n (u-v) :=
  fun z => (h.trace z).weak

/-- Regularity needed of a single sample. -/
structure Sample (s : Site) (f : Film) : Prop where
  sharp {z : X4 × ℝ} : z.1 ∈ s.exterior → Sharp f z
  v {x : X4} : x ∈ s.exterior → ContDiff ℝ ∞ (fun θ => f.v (x, θ))
  periodic {x : X4} : x ∈ s.exterior → Periodic (fun θ => f.v (x, θ)) (2*π)

/-- Constraint response to a row. -/
def answer (s : Site) (f : Film) : RollCmd :=
  fun z => entry s f.g f.β z.1 + accent s f.v z.1 z.2

lemma Samples.coeff_step [Bank.API] (h : Samples u v n p)
    (hs : Clear s) (c : Cue) (hb : Loaded s bg) (hu : Loaded s u) (hv : Loaded s v)
    (hp : ∀ j, Sample s (p j)) (ℓ : ℝ) :
    Same s (coeff s c n bg u ℓ)
      (coeff s c n bg v ℓ + pmix (fun j => answer s (p j)) ℓ) := by
  intro z hz
  rw [coeff_change hs c hb hu hv h.offset hz, cf_trace (h.trace z),
    map_pmix, Pi.add_apply, pmix_apply]
  congr 2
  exact funext fun j =>
    response c.linear (hs.nz hz) (hs.det hz) (hs.cell hz) ((hp j).sharp hz)

/-! ## Nonlinear kick -/

def flash (Γ : WaveFn) : ℝ → Film :=
  fun b => b • Film.wave Γ

variable {Γ : WaveFn}

lemma Sample.flash_loaded (h : Sample s (Film.wave Γ)) :
    Loaded s (flash Γ) where
  sharp hz b :=
    { g := by rw [flash, map_smul]; exact (h.sharp hz).g.const_smul b
      p := by rw [flash, map_smul]; exact (h.sharp hz).p.const_smul b
      v := by rw [flash, map_smul]; exact (h.sharp hz).v.const_smul b }
  offset := by
    intro z
    simp only [flash, map_smul]
    exact Weak.id.smul (Weak.const _)

section

variable [Bank.API]

lemma coeff_flash (hs : Clear s) (hc : ¬c.linear)
    (h : Sample s (Film.wave Γ)) (hk : k < 4) (hz : z.1 ∈ s.exterior)
    (bg : ℝ → Film) (ℓ : ℝ) :
    coeff s c k bg (flash Γ) ℓ z = if k = 1 then accent s Γ z.1 z.2 else 0 := by
  let a := base s z.1
  have hd : (mat a.1.1.1).det ≠ 0 := hs.det hz
  have line (b : ℝ) : constraint a (feed z (flash Γ b)) = b^1 • accent s Γ z.1 z.2 := by
    have hg : DifferentiableAt ℝ Γ z := (h.sharp hz).v
    rw [flash, map_smul, feed_wave, scale_wave, constraint_wave hd,
      Matrix.mulVec_smul, pow_one, accent, (dTheta_slice hg).deriv, xD_eq hg]
    rfl
  have ca : ContDiffAt ℝ ∞ (constraint a) 0 :=
    ((good_zero hd).cd).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have d : Weak (k+1) (fun b =>
      play s c (b^4) (bg b) (flash Γ b) z - b^1 • accent s Γ z.1 z.2) := by
    have e (b : ℝ) :
        play s c (b^4) (bg b) (flash Γ b) z =
          constraint a (load (b^4) + feed z (flash Γ b)) := by
      rw [play, ite_eq_right hc, (h.flash_loaded.sharp hz b).feed_eq, load_front]
      rfl
    simp_rw [e, ← line]
    apply Weak.comp_sub _ ca
    · simp only [sub_zero]
      exact (weak_load false).add (h.flash_loaded.offset z)
    · simp only [sub_zero]
      exact h.flash_loaded.offset z
    · simp only [add_sub_cancel_right]
      exact (((Weak.mon 4).smul (Weak.const (load 1))).mono hk).congr'
        fun _ => (load_one _).symm
  refine (congrFun (cf_eq_of_weak_sub d) ℓ).trans ?_
  split
  · subst k
    exact congrFun (cf_monomial 1 (P1.const (d := 0) _)) ℓ
  · next hn => exact congrFun (cf_monomial_zero (Ne.symm hn) (P1.const (d := 0) _)) ℓ

end

/-- Absence of order-two wave data. -/
def Blank (u : ℝ → Film) : Prop :=
  ∀ (x : X4) (θ t : ℝ), cf 2 (fun b => feed (x, θ) (u b)) =
    cf 2 (fun b => feed (x, t) (u b))

lemma coeff_two [Bank.API] (hs : Clear s) (hc : ¬c.linear)
    (h : Sample s (Film.wave Γ)) (hb : Loaded s bg) (hu : Loaded s u)
    (ho : Offset 2 (u - flash Γ)) (hn : Blank (u - flash Γ))
    (hx : x ∈ s.exterior) (ℓ θ t : ℝ) :
    coeff s c 2 bg u ℓ (x, θ) = coeff s c 2 bg u ℓ (x, t) := by
  have f (r : ℝ) := coeff_change hs c hb hu h.flash_loaded ho (z := (x, r)) hx ℓ
  have g (r : ℝ) := coeff_flash hs hc h (k := 2) (by decide) (z := (x, r)) hx bg ℓ
  rw [f, f, g, g, hn x θ t]
  rfl

lemma accent_zero {f : WaveFn} (hd : Differentiable ℝ (fun t => f (x, t)))
    (hk : ∀ θ, lorenz (s.mint.g x) (rj1 s.carrier x).2 *ᵥ f (x, θ) = 0)
    (θ : ℝ) : accent s f x θ = 0 := by
  let L := (lorenz (s.mint.g x) (rj1 s.carrier x).2).mulVecLin.toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt θ (hd θ).hasDerivAt
  exact h.unique (by
    rw [show L ∘ (fun t => f (x, t)) = fun _ => 0 from funext hk]
    exact hasDerivAt_const _ _)

/-! ## Mixing -/

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {g G : Grid P}

private lemma mount_reps {f : P → ℝ → Film}
    (s : Site) (l : Bool) (bg : ℝ → Film) (z : X4 × ℝ) (h : g.Reps f) :
    g.Reps (fun q b => mount s l (b^4) (bg b) (f q b) z) :=
  .pi fun b => .prodMk (.const _) (.prodMk (.const _) (.add (.const _) ((h.apply b).map _)))

lemma coeff_mix [Bank.API] (hs : Clear s) (c : Cue)
    {f u : P → ℝ → Film} (hg : g.Next n G) (hn : 1 ≤ n)
    (hf : g.Reps f) (hu : G.Reps u)
    (wf : ∀ j, Offset 1 (f (g.node j)))
    (wu : ∀ j, Offset n (u (G.node j) - f (G.node j)))
    (hb : Loaded s bg) (lj : ∀ j, Loaded s (u (G.node j)))
    {q : P} (hq : Loaded s (u q))
    (hk : k ≤ n) (ℓ : ℝ) :
    Same s (coeff s c k bg (u q) ℓ)
      (G.mix (fun j => coeff s c k bg (u (G.node j)) ℓ) q) := by
  intro z hz
  let F (t : P) (b : ℝ) := effect c.linear (mount s c.linear (b^4) (bg b) (u t b) z)
  have h (t : P) (ht : Loaded s (u t)) :
      coeff s c k bg (u t) ℓ z = cf k (F t) ℓ := by
    simp only [coeff, F, play_mount _ _ _ (hb.sharp hz _) (ht.sharp hz _)]
  have hd : (mat (base s z.1).1.1.1).det ≠ 0 := hs.det hz
  have w : Weak (n+1) (fun b => F q b - G.mix (fun j => F (G.node j)) q b) := by
    simp only [Grid.mix_apply]
    refine hg.smooth_reps hn (effect_cd c.linear hd)
      (mount_reps s c.linear bg z hf) (mount_reps s c.linear bg z hu)
      (fun j => weak_mount _ _ _ hb.offset (wf j)) ?_ q
    intro j
    simp only [mount_sub]
    exact Weak.zero.prodMk (Weak.zero.prodMk (wu j z))
  rw [h _ hq, cf_eq_of_weak_sub (w.mono (Nat.succ_le_succ hk)),
    Grid.map_mix, Grid.mix_apply, Grid.mix_apply]
  simp only [h _ (lj _)]

end

/-! ## Offsets from shifts -/

section

variable {w : Theater} {r : Ask} {f : Hist (Duo Film)}

lemma offset (h : Shift w r n (@f)) (i : Bool) :
    Ev (Offset n (fun b => f b i)) := by
  induction h with
  | zero => exact .of_forall Offset.zero
  | @mono m d p u hm hp _ =>
    filter_upwards with _ z
    simp only [Pi.smul_apply, map_smul]
    exact ((Trace.monomial m (hp.smul_const _)).weak).mono hm
  | add _ _ h g =>
    filter_upwards [h, g] with _ h g z
    simp only [Pi.add_apply, map_add]
    exact (h z).add (g z)
  | congr _ e h =>
    filter_upwards [h, e] with _ h e
    rwa [← e]

lemma blank (h : Shift w r n (@f)) (i : Bool) :
    Ev (Blank (fun b => f b i)) := by
  induction h with
  | zero =>
    filter_upwards with _ x θ t
    simp only [Pi.zero_apply, map_zero]
  | @mono m d p u _ hp hu =>
    by_cases hm : m = 2
    · filter_upwards [hu.two hm] with _ h x θ t
      simp only [Pi.smul_apply, map_smul,
        feed_slow (u := u i) (Filter.Eventually.of_forall (congrFun (h i)))]
    · filter_upwards with _ x θ t
      simp only [Pi.smul_apply, map_smul]
      exact (cf_monomial_zero hm (hp.smul_const _)).trans
        (cf_monomial_zero hm (hp.smul_const _)).symm
  | add _ _ h g =>
    filter_upwards [h, g] with _ h g x θ t
    simp only [Pi.add_apply, map_add, cf_add, h x θ t, g x θ t]
  | congr _ e h =>
    filter_upwards [h, e] with _ h e
    rwa [← e]

end

/-! ## Mean frames -/

/-- Algebraic extension of the angular mean. -/
@[no_expose] def xMean : RollCmd →ₗ[ℝ] Cmd where
  toFun f x := Optic.average (fun θ => f (x, θ))
  map_add' f g := funext fun x =>
    map_add Optic.average (fun θ => f (x, θ)) (fun θ => g (x, θ))
  map_smul' r f := funext fun x =>
    map_smul Optic.average r (fun θ => f (x, θ))

lemma xMean_eq {f : RollCmd} (hf : Continuous (fun θ => f (x, θ))) :
    xMean f x = still f x :=
  average_eq hf

lemma xMean_congr {f g : RollCmd} {y : X4} (e : ∀ θ, f (x, θ) = g (y, θ)) :
    xMean f x = xMean g y :=
  congrArg Optic.average (funext e)

lemma xMean_const {f : RollCmd} {v : X4} (e : ∀ θ, f (x, θ) = v) : xMean f x = v := by
  rw [xMean_eq (by simp only [e]; exact continuous_const), still, funext e, circleMean_const]

lemma Same.mean {f g : RollCmd} (e : Same s f g) :
    Set.EqOn (xMean f) (xMean g) s.exterior :=
  fun x hx => xMean_congr fun θ => e (x, θ) hx

lemma Sample.accent_mean {f : Film} (h : Sample s f) (hx : x ∈ s.exterior) :
    Continuous (accent s f.v x) ∧ circleMean (accent s f.v x) = 0 := by
  let L := (lorenz (s.mint.g x) (rj1 s.carrier x).2).mulVecLin.toContinuousLinearMap
  have hc := (h.v hx).continuous_deriv (by simp)
  refine ⟨L.continuous.comp hc, (circleMean_clm L hc).trans ?_⟩
  rw [circleMean_zero_of_hasDerivAt (h.periodic hx) hc, map_zero]
  exact fun θ => ((h.v hx).differentiable (by simp) θ).hasDerivAt

lemma Sample.answer_mean {f : Film} (h : Sample s f) :
    Set.EqOn (xMean (answer s f)) (entry s f.g f.β) s.exterior := by
  intro x hx
  obtain ⟨hc, hz⟩ := h.accent_mean hx
  rw [xMean_eq (hc.const_add (entry s f.g f.β x)), still]
  simp only [answer, circleMean_add continuous_const hc, hz, circleMean_const, add_zero]

def meanFrame (s : Site) (c : Cue) (k : ℕ) (bg u : ℝ → Film) (ℓ : ℝ) : Cmd :=
  xMean (coeff s c k bg u ℓ)

/-- Truncation with `n` terms (so powers strictly below `n`). -/
def preview (s : Site) (c : Cue) (n : ℕ) (bg u : ℝ → Film) (a : ℝ) : RollCmd :=
  ∑ k ∈ Finset.range n, a^k • coeff s c k bg u (Real.log a)

def meanPreview (s : Site) (c : Cue) (n : ℕ) (bg u : ℝ → Film) (a : ℝ) : Cmd :=
  xMean (preview s c n bg u a)

lemma preview_apply (s : Site) (c : Cue) (n : ℕ) (bg u : ℝ → Film) (a : ℝ)
    (z : X4 × ℝ) :
    preview s c n bg u a z =
      ∑ k ∈ Finset.range n, a^k • coeff s c k bg u (Real.log a) z := by
  simp only [preview, Finset.sum_apply, Pi.smul_apply]

lemma meanPreview_eq (s : Site) (c : Cue) (n : ℕ) (bg u : ℝ → Film) (a : ℝ) :
    meanPreview s c n bg u a =
      ∑ k ∈ Finset.range n, a^k • meanFrame s c k bg u (Real.log a) := by
  simp only [meanPreview, preview, meanFrame, map_sum, map_smul]

lemma meanPreview_apply (s : Site) (c : Cue) (n : ℕ) (bg u : ℝ → Film) (a : ℝ) (x : X4) :
    meanPreview s c n bg u a x =
      ∑ k ∈ Finset.range n, a^k • meanFrame s c k bg u (Real.log a) x := by
  simp only [meanPreview_eq, Finset.sum_apply, Pi.smul_apply]

lemma meanPreview_succ (s : Site) (c : Cue) (n : ℕ) (bg u : ℝ → Film) (a : ℝ) :
    meanPreview s c (n+1) bg u a = meanPreview s c n bg u a +
      a^n • meanFrame s c n bg u (Real.log a) := by
  simp only [meanPreview_eq, Finset.sum_range_succ]

lemma meanPreview_congr
    (e : ∀ k, k < n → ∀ ℓ, Same s (coeff s c k bg u ℓ) (coeff s c k bg v ℓ)) (a : ℝ) :
    Set.EqOn (meanPreview s c n bg u a) (meanPreview s c n bg v a) s.exterior := by
  intro x hx
  rw [meanPreview_apply, meanPreview_apply]
  exact Finset.sum_congr rfl fun k hk =>
    congrArg _ ((e k (Finset.mem_range.mp hk) _).mean hx)

/-- The mean moves with the row's entry. -/
lemma Samples.mean_step [Bank.API] (h : Samples u v n p)
    (hs : Clear s) (c : Cue) (hb : Loaded s bg) (hu : Loaded s u) (hv : Loaded s v)
    (hp : ∀ j, Sample s (p j)) (ℓ : ℝ) :
    Set.EqOn (meanFrame s c n bg u ℓ)
      (meanFrame s c n bg v ℓ + pmix (fun j => entry s (p j).g (p j).β) ℓ) s.exterior := by
  have e := (h.coeff_step hs c hb hu hv hp ℓ).mean
  rw [map_add, map_pmix] at e
  intro x hx
  refine (e hx).trans ?_
  rw [Pi.add_apply, Pi.add_apply, pmix_apply, pmix_apply]
  simp only [(hp _).answer_mean hx, meanFrame]

/-! ## Seam and sensor algebra -/

/-- Ordinary versions of the two seam conditions at power `n`. Here
for the mean jet we use the everywhere-linear extension. -/
def MeanSeam (s : Site) (c : Cue) (n : ℕ) (bg u : ℝ → Film) : Prop :=
  ∀ ℓ, ∀ x ∈ c.brim, xJet x (meanFrame s c n bg u ℓ) = 0

def FullSeam (s : Site) (c : Cue) (n : ℕ) (bg u : ℝ → Film) : Prop :=
  ∀ ℓ, ∀ x ∈ c.brim, ∀ θ, coeff s c n bg u ℓ (x, θ) = 0

lemma MeanSeam.val (h : MeanSeam s c n bg u) (hx : x ∈ c.brim) (ℓ : ℝ) :
    meanFrame s c n bg u ℓ x = 0 :=
  congrArg Prod.fst (h ℓ x hx)

/-- Prediction of the tape discrepancy. The actuator value within this
formula depends only on the exterior-visible part, assuming `Access`. -/
def predict (d : Settle) (c : Cue) (n : ℕ) (bg u : ℝ → Film) (a : ℝ) : Fabric :=
  (u a).j - d.box.act (meanPreview d.site c n bg u a)

structure Access (d : Settle) : Prop extends Clear d.site where
  brim (c : Cue) : c.brim ⊆ d.site.exterior
  footprint (b : Bool) : d.box.footprint b ⊆ d.site.exterior
  playing : d.box.Playing d.site.ticks

variable {D : Settle}

namespace Access

variable (h : Access D)
include h

lemma jet_eq {f g : Cmd} (hx : x ∈ c.brim)
    (e : Set.EqOn f g D.site.exterior) :
    xJet x f = xJet x g :=
  xJet_congr ((h.open_ext.eventually_mem (h.brim _ hx)).mono fun _ hx => e hx)

lemma full_same (hu : FullSeam D.site c n bg u)
    (e : ∀ ℓ, Same D.site (coeff D.site c n bg v ℓ) (coeff D.site c n bg u ℓ)) :
    FullSeam D.site c n bg v :=
  fun ℓ x hx θ => (e ℓ _ (h.brim _ hx)).trans (hu ℓ x hx θ)

lemma mean_same (hu : MeanSeam D.site c n bg u)
    (e : ∀ ℓ, Same D.site (coeff D.site c n bg v ℓ) (coeff D.site c n bg u ℓ)) :
    MeanSeam D.site c n bg v :=
  fun ℓ x hx => (h.jet_eq hx (e ℓ).mean).trans (hu ℓ x hx)

lemma act_eq {f g : Cmd} (e : Set.EqOn f g D.site.exterior) :
    D.box.act f = D.box.act g := by
  rw [← sub_eq_zero, ← map_sub]
  funext x
  by_contra hx
  obtain ⟨b, y, hy, rfl⟩ := Set.mem_iUnion.mp (h.playing.supp (f-g) hx)
  have q : Set.EqOn (f-g) 0 (D.box.footprint b) :=
    fun _ h' => sub_eq_zero.mpr (e (h.footprint b h'))
  exact hx (h.playing.mute q ⟨y, hy.2.trans (by norm_num), rfl⟩)

end Access

/-- A change of history at order `n`, by sampled data. -/
structure Advance (D : Settle) (c : Cue) (n : ℕ) (bg u v : ℝ → Film)
    (p : Fin (d+1) → Film) : Prop where
  access : Access D
  samples : Samples u v n p
  lower (k : ℕ) : k < n → ∀ ℓ,
    Same D.site (coeff D.site c k bg u ℓ) (coeff D.site c k bg v ℓ)
  frame (ℓ : ℝ) :
    Same D.site (coeff D.site c n bg u ℓ)
      (coeff D.site c n bg v ℓ + pmix (fun j => answer D.site (p j)) ℓ)
  mean (ℓ : ℝ) :
    Set.EqOn (meanFrame D.site c n bg u ℓ)
      (meanFrame D.site c n bg v ℓ + pmix (fun j => entry D.site (p j).g (p j).β) ℓ)
      D.site.exterior

lemma Samples.advance [Bank.API] (h : Samples u v n p) (ha : Access D) (c : Cue)
    (hb : Loaded D.site bg) (hu : Loaded D.site u) (hv : Loaded D.site v)
    (hp : ∀ j, Sample D.site (p j)) :
    Advance D c n bg u v p where
  access := ha
  samples := h
  lower _ hk := coeff_same ha.toClear c hb hu hv h.offset hk
  frame := h.coeff_step ha.toClear c hb hu hv hp
  mean := h.mean_step ha.toClear c hb hu hv hp

/-- We can interpolate the constraint values from samples. -/
def Screen (s : Site) (c : Cue) (n : ℕ) (bg u : ℝ → Film) (d : ℕ) : Prop :=
  ∀ ℓ, Same s (coeff s c n bg u ℓ)
    (pmix (fun j : Fin (d+1) => coeff s c n bg u j.val) ℓ)

lemma Fits.screen {u : ℝ → Duo Film} (h : Fits s c n bg u d) (i : Bool) :
    Screen s c n bg (fun b => u b i) d := by
  intro ℓ z hz
  rw [pmix_apply]
  exact (pmix_eq (h i _ hz z.2) ℓ).symm

namespace Advance

variable (h : Advance D c n bg u v p)
include h

lemma lower_mean (hk : k < n) (g : MeanSeam D.site c k bg v) :
    MeanSeam D.site c k bg u :=
  h.access.mean_same g (h.lower k hk)

lemma lower_full (hk : k < n) (g : FullSeam D.site c k bg v) :
    FullSeam D.site c k bg u :=
  h.access.full_same g (h.lower k hk)

lemma step_mean (hd : Screen D.site c n bg v d)
    (g : ∀ j : Fin (d+1), ∀ x ∈ c.brim,
      xJet x (meanFrame D.site c n bg v j.val) + xJet x (entry D.site (p j).g (p j).β) = 0) :
    MeanSeam D.site c n bg u := by
  intro ℓ x hx
  have e := (hd ℓ).mean
  rw [map_pmix] at e
  rw [h.access.jet_eq hx (h.mean ℓ), map_add, meanFrame, h.access.jet_eq hx e,
    map_pmix, map_pmix, ← pmix_add]
  unfold meanFrame at g
  simp only [g _ x hx, pmix_const]

lemma step_full (hd : Screen D.site c n bg v d)
    (g : ∀ j : Fin (d+1), ∀ x ∈ c.brim, ∀ θ,
      coeff D.site c n bg v j.val (x, θ) + answer D.site (p j) (x, θ) = 0) :
    FullSeam D.site c n bg u := by
  intro ℓ x hx θ
  have he := h.access.brim _ hx
  rw [h.frame ℓ _ he, Pi.add_apply, hd ℓ _ he, pmix_apply, pmix_apply, ← pmix_add]
  simp only [g _ x hx, pmix_const]

lemma keep_full (hv : FullSeam D.site c n bg v)
    (g : ∀ j, ∀ x ∈ c.brim, ∀ θ, answer D.site (p j) (x, θ) = 0) :
    FullSeam D.site c n bg u := by
  intro ℓ x hx θ
  rw [h.frame ℓ _ (h.access.brim _ hx), Pi.add_apply, hv _ _ hx θ, zero_add, pmix_apply]
  simp only [g _ x hx, pmix_const]

lemma keep_mean (hv : MeanSeam D.site c n bg v)
    (g : ∀ j, entry D.site (p j).g (p j).β = 0) :
    MeanSeam D.site c n bg u := by
  intro ℓ x hx
  rw [h.access.jet_eq hx (h.mean ℓ)]
  simp only [g, pmix_const, add_zero, hv _ x hx]

lemma step_predict (a : ℝ) :
    predict D c (n+1) bg u a =
      pmix (fun j => predict D c (n+1) bg v a +
        a^n • ((p j).j - D.box.act (entry D.site (p j).g (p j).β))) (Real.log a) := by
  have je := congrArg Film.j (h.samples a)
  rw [Pi.sub_apply, map_sub, map_smul, map_pmix] at je
  have e :
      D.box.act (meanPreview D.site c (n+1) bg u a) =
        D.box.act (meanPreview D.site c (n+1) bg v a +
          a^n • pmix (fun j => entry D.site (p j).g (p j).β) (Real.log a)) := by
    rw [meanPreview_succ, meanPreview_succ, add_assoc, ← smul_add,
      map_add, map_add, map_smul, map_smul,
      h.access.act_eq (meanPreview_congr h.lower a), h.access.act_eq (h.mean _)]
  rw [pmix_add, pmix_const, pmix_smul, pmix_sub]
  unfold predict
  rw [sub_eq_iff_eq_add'.mp je, e, map_add, map_smul, map_pmix, smul_sub]
  abel

end Advance

lemma entry_zero (s : Site) : entry s 0 0 = 0 := by
  rw [entry, add_zero]
  simp only [House.lin, rj1_zero, map_zero]
  exact Set.indicator_zero _ _

lemma answer_wave (s : Site) (w : WaveFn) (x : X4) (θ : ℝ) :
    answer s (Film.wave w) (x, θ) = accent s w x θ := by
  change entry s 0 0 x + _ = _
  rw [entry_zero, Pi.zero_apply, zero_add]
  rfl

lemma Advance.keep_predict {w : Fin (d+1) → WaveFn}
    (h : Advance D c n bg u v (fun j => Film.wave (w j))) (a : ℝ) :
    predict D c (n+1) bg u a = predict D c (n+1) bg v a := by
  rw [h.step_predict]
  simp only [Film.wave, Film.g_mk, Film.β_mk, Film.j_mk,
    entry_zero, map_zero, sub_zero, smul_zero, add_zero, pmix_const]

/-! ### Mixing on the grid -/

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {G : Grid P}

def Blended (s : Site) (c : Cue) (n : ℕ) (bg : ℝ → Film) (G : Grid P)
    (u : P → ℝ → Film) (q : P) : Prop :=
  ∀ ℓ, Same s (coeff s c n bg (u q) ℓ)
    (G.mix (fun j => coeff s c n bg (u (G.node j)) ℓ) q)

namespace Blended

variable {u : P → ℝ → Film} {q : P}

lemma mean (h : Blended s c n bg G u q) (ℓ : ℝ) :
    Set.EqOn (meanFrame s c n bg (u q) ℓ)
      (G.mix (fun j => meanFrame s c n bg (u (G.node j)) ℓ) q) s.exterior := by
  have e := (h ℓ).mean
  rw [Grid.map_mix] at e
  exact e

lemma mean_seam (h : Blended D.site c n bg G u q) (ha : Access D)
    (hj : ∀ j, MeanSeam D.site c n bg (u (G.node j))) :
    MeanSeam D.site c n bg (u q) := by
  intro ℓ x hx
  rw [ha.jet_eq hx (h.mean _), Grid.map_mix]
  simp only [hj _ _ x hx, Grid.mix_const]

lemma full_seam (h : Blended D.site c n bg G u q) (ha : Access D)
    (hj : ∀ j, FullSeam D.site c n bg (u (G.node j))) :
    FullSeam D.site c n bg (u q) := by
  intro ℓ x hx θ
  rw [h ℓ _ (ha.brim _ hx), Grid.mix_apply]
  simp only [hj _ _ x hx, Grid.mix_const]

lemma mix_predict (ha : Access D) (hr : G.Reps u)
    (h : ∀ k, k < n → Blended D.site c k bg G u q) (a : ℝ) :
    predict D c n bg (u q) a =
      G.mix (fun j => predict D c n bg (u (G.node j)) a) q := by
  unfold predict
  rw [Grid.mix_sub, ((hr.apply _).map Film.j) q, ← Grid.map_mix]
  congr 1
  -- Mix after applying `act`, using the exterior agreement of each frame.
  induction n with
  | zero =>
    simp only [meanPreview_eq, Finset.range_zero, Finset.sum_empty, Grid.mix_const]
  | succ n ih =>
    simp only [meanPreview_succ, Grid.mix_add, map_add]
    have e (f : G.Idx → Cmd) :
        G.mix (fun i => a^n • f i) q = a^n • G.mix f q :=
      (G.map_mix (a^n • (LinearMap.id : Cmd →ₗ[ℝ] Cmd)) f q).symm
    rw [ih (fun k hk => h _ (Nat.lt_succ_of_lt hk)), e,
      map_smul, map_smul, ha.act_eq ((h n (Nat.lt_succ_self _)).mean _)]

end Blended
end

/-! ## Regular frames: comparison to genuine jets and means -/

def Smooth (s : Site) (f : RollCmd) : Prop :=
  ∀ x ∈ s.exterior, ∀ θ, ContDiffAt ℝ ∞ f (x, θ)

namespace Smooth

variable {f g : RollCmd}

lemma sub (hf : Smooth s f) (hg : Smooth s g) : Smooth s (f-g) :=
  fun x hx θ => (hf x hx θ).sub (hg x hx θ)

lemma slice (h : Smooth s f) (hx : x ∈ s.exterior) :
    ContDiff ℝ ∞ (fun θ => f (x, θ)) :=
  contDiff_iff_contDiffAt.mpr fun θ =>
    (h x hx θ).comp θ (contDiffAt_const.prodMk contDiffAt_id)

lemma mean (h : Smooth s f) : Set.EqOn (xMean f) (still f) s.exterior :=
  fun _ hx => xMean_eq (h.slice hx).continuous

lemma still_cd (h : Smooth s f) (hx : x ∈ s.exterior) :
    ContDiffAt ℝ ∞ (still f) x :=
  contDiffAt_circleMean (by simp) (h x hx)

lemma trace (h : Smooth s f) (hs : Clear s) (hx : x ∈ s.exterior) :
    xJet x (xMean f) = rj1 (still f) x :=
  (xJet_congr ((hs.open_ext.eventually_mem hx).mono fun _ hx => h.mean hx)).trans
    (xJet_eq ((h.still_cd hx).differentiableAt (by simp)))

end Smooth

structure Steady (s : Site) (c : Cue) (n : ℕ) (bg u : ℝ → Film) : Prop where
  smooth (ℓ : ℝ) : Smooth s (coeff s c n bg u ℓ)
  parity (ℓ : ℝ) {x : X4} : x ∈ s.exterior →
    ∀ θ, coeff s c n bg u ℓ (x, θ+π) = (-1 : ℝ)^n • coeff s c n bg u ℓ (x, θ)

namespace Steady

lemma periodic (h : Steady s c n bg u) (ℓ : ℝ) (hx : x ∈ s.exterior) :
    Periodic (fun θ => coeff s c n bg u ℓ (x, θ)) (2*π) := by
  intro θ
  dsimp only
  rw [two_mul, ← add_assoc, h.parity ℓ hx, h.parity ℓ hx, smul_smul, ← mul_pow]
  simp

lemma mean (h : Steady s c n bg u) (ℓ : ℝ) (hx : x ∈ s.exterior) :
    meanFrame s c n bg u ℓ x = circleMean (fun θ => coeff s c n bg u ℓ (x, θ)) :=
  (h.smooth ℓ).mean hx

lemma odd (h : Steady s c n bg u) (hn : Odd n) (ℓ : ℝ) :
    Set.EqOn (meanFrame s c n bg u ℓ) 0 s.exterior := by
  intro x hx
  have e := circleMean_add_right (h.periodic ℓ hx) π
  simp only [h.parity ℓ hx, circleMean_neg, hn.neg_one_pow, neg_one_smul] at e
  rw [h.mean ℓ hx]
  exact neg_eq_self.mp e

lemma trace (h : Steady s c n bg u) (hs : Clear s) (ℓ : ℝ) (hx : x ∈ s.exterior) :
    xJet x (meanFrame s c n bg u ℓ) = rj1 (still (coeff s c n bg u ℓ)) x :=
  (h.smooth ℓ).trace hs hx

lemma meanSeam_odd (h : Steady D.site c n bg u) (ha : Access D) (hn : Odd n) :
    MeanSeam D.site c n bg u := by
  intro ℓ x hx
  rw [ha.jet_eq hx (h.odd hn ℓ), map_zero]

end Steady

lemma meanPreview_even (h : Steady s c n bg u) (a : ℝ) :
    Set.EqOn (meanPreview s c (evenUp n) bg u a) (meanPreview s c n bg u a) s.exterior := by
  rcases Nat.even_or_odd n with hn|hn
  · rw [evenUp, Nat.even_iff.mp hn, Nat.add_zero]
    exact fun _ _ => rfl
  · intro x hx
    rw [evenUp, Nat.odd_iff.mp hn, meanPreview_succ,
      Pi.add_apply, Pi.smul_apply, h.odd hn _ hx, Pi.zero_apply, smul_zero, add_zero]

lemma preview_zero (h : ∀ k, k < n → FullSeam s c k bg u)
    (hx : x ∈ c.brim) (a θ : ℝ) :
    preview s c n bg u a (x, θ) = 0 := by
  rw [preview_apply]
  apply Finset.sum_eq_zero
  intro k hk
  rw [h k (Finset.mem_range.mp hk) _ _ hx, smul_zero]

lemma preview_trace (h : ∀ k, k < n → MeanSeam s c k bg u)
    (hx : x ∈ c.brim) (a : ℝ) :
    xJet x (meanPreview s c n bg u a) = 0 := by
  rw [meanPreview_eq, map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [map_smul, h k (Finset.mem_range.mp hk) _ _ hx, smul_zero]

lemma flash_start [Bank.API] (ha : Access D) (hc : ¬c.linear)
    (h : Sample D.site (Film.wave Γ))
    (hl : ∀ x ∈ c.brim, ∀ θ,
      lorenz (D.site.mint.g x) (rj1 D.site.carrier x).2 *ᵥ Γ (x, θ) = 0)
    (hs : Steady D.site c 1 bg (flash Γ)) (a : ℝ) :
    (∀ k, k < 2 → MeanSeam D.site c k bg (flash Γ)) ∧
    (∀ k, k < 2 → FullSeam D.site c k bg (flash Γ)) ∧
    predict D c 2 bg (flash Γ) a = 0 := by
  have m (k : ℕ) (hk : k < 2) (ℓ : ℝ) :
      Set.EqOn (meanFrame D.site c k bg (flash Γ) ℓ) 0 D.site.exterior := by
    by_cases e : k = 1
    · subst k; exact hs.odd odd_one _
    intro x hx
    apply xMean_const
    intro θ
    rw [coeff_flash ha.toClear hc h (by omega) (z := (x, θ)) hx, ite_eq_right e]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk ℓ x hx
    rw [ha.jet_eq hx (m k hk ℓ), map_zero]
  · intro k hk ℓ x hx θ
    have e := ha.brim _ hx
    rw [coeff_flash ha.toClear hc h (by omega) (z := (x, θ)) e]
    split
    · exact accent_zero ((h.v e).differentiable (by simp)) (hl _ hx) _
    · rfl
  · have e : Set.EqOn (meanPreview D.site c 2 bg (flash Γ) a) 0 D.site.exterior := by
      intro x hx
      rw [meanPreview_apply]
      apply Finset.sum_eq_zero
      intro k hk
      rw [m k (Finset.mem_range.mp hk) _ hx, Pi.zero_apply, smul_zero]
    rw [predict, ha.act_eq e, map_zero, sub_zero, flash, map_smul, Film.wave, Film.j_mk, smul_zero]

lemma full_two [Bank.API] (ha : Access D) (hc : ¬c.linear)
    (h : Sample D.site (Film.wave Γ)) (hb : Loaded D.site bg) (hu : Loaded D.site u)
    (ho : Offset 2 (u - flash Γ)) (hn : Blank (u - flash Γ))
    (hm : MeanSeam D.site c 2 bg u) :
    FullSeam D.site c 2 bg u := by
  intro ℓ x hx θ
  refine Eq.trans ?_ (hm.val hx ℓ)
  exact (xMean_const (fun t => coeff_two ha.toClear hc h hb hu ho hn (ha.brim _ hx) ℓ t θ)).symm

lemma full_zero [Bank.API] (ha : Access D) (c : Cue)
    (hb : Loaded D.site bg) (hu : Loaded D.site u) (ho : Offset n u)
    (hk : k < n) : FullSeam D.site c k bg u := by
  intro ℓ x hx θ
  have h : Offset n (u - 0) := (sub_zero u).symm ▸ ho
  rw [coeff_same ha.toClear c hb hu .zero h hk ℓ _ (ha.brim _ hx), coeff_zero]
  rfl

/-! ## Jets of circle operators -/

section

variable {B : Budget} {A : Hy ℝ} {x : Hy X4}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (X4 × ℝ → E)}

lemma cj_mean (hf : ∀ θ : Hy ℝ, CJfast B A f x θ) :
    CJ B A (fun y => circleMean (fun θ => f (y, θ))) x := by
  let g : Hy (X4 → ℝ → E) := fun y θ => f (rad x • y, θ)
  exact ⟨allJetAt_circleMean (f := g) (fun θ => (hf θ).jet), fun _ =>
    (ev_forall.mpr fun θ => (hf θ).sm).mono fun h =>
      contDiffAt_circleMean (f := g) (by simp) h⟩

lemma cj_prim (hf : ∀ θ : Hy ℝ, CJfast B A f x θ) (θ : Hy ℝ) :
    CJfast B A (fun z => circlePrim (fun t => f (z.1, t)) z.2) x θ := by
  let g : Hy (X4 → ℝ → E) := fun y θ => f (rad x • y, θ)
  exact ⟨allJetAt_circlePrim (f := g) (fun θ => (hf θ).jet) θ, fun _ =>
    (ev_forall.mpr fun θ => (hf θ).sm).mono fun h =>
      contDiffAt_circlePrim (f := g) θ (by simp) h⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim
