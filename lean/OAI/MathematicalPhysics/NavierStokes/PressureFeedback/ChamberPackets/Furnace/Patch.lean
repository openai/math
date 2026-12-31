module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Furnace.ThermalInversion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RoughThermalInverse
public import OAI.Analysis.VectorCalculus.Identities
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.PacketAlgebra

/-!
# Fixed box norms and finite thermal corrections

First we solve on the whole space, then treat localization on a single box.

## Whole-space problem

The principal operator is in non-divergence form. Here its tensor is
a spatially constant elliptic tensor (`Bath`) plus a perturbation
(`Draft`), small in Sharp relative to ellipticity. Single mode on the
whole space, with fixed generators for QC.

* `Gauge` for a mode means Good + exact angular restrictions +
  Sharp and QC estimates. We allow separate price functions in time.
* Iterate the frozen Duhamel operator, using the two-derivative gain
  of `Schauder`. `Fuel` tracks the correction source (perturbation
  applied to last solution) with norms relative to ellipticity.
* The Sharp price contracts by one half. The QC price can balloon
  (inflation [894.3] per turn), but not too much. After `⌈p.S⌉` turns
  we have an accurate approximation with acceptable QC, see `burn`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Furnace

open Filter Set _root_.MeasureTheory
open scoped ContDiff Topology FastNormed FastVector FastPacket

section Burn

variable {p : CostBounds}

/-- One fixed list of generators in this solve. Sometimes we need
exact independence of angles; this is the `flat` flag. -/
structure Rack (p : CostBounds) where
  gen : Gen → World
  flat : Prop

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev ScaleField := ℝ → World → ℝ

def dx (i : Fin 3) (f : ℝ → World → E) (t : ℝ) : World → E :=
  diflat (unitVec i) (f t)

structure Gauge (R : Rack p) (m k : ℕ) (f : ℝ → World → E) (B Q : ℝ → ℝ) : Prop where
  good : Good f
  cyclic (t) : Cyclic (f t)
  blank : R.flat → ∀ t x β γ, f t (x, β) = f t (x, γ)
  wave (t) : Waveform m (f t)
  sharp (t β) : Sharp p k (slice (f t) β) (B t)
  qc (t) : QC p k p.T R.gen (f t) univ univ (Q t)

abbrev Bare (R : Rack p) (k : ℕ) (f : ℝ → World → E) (C : ℝ) :=
  Gauge R 0 k f (fun _ => C) (fun _ => C)

variable {R : Rack p} {m k : ℕ} {f g : ℝ → World → E} {B Q B' Q' : ℝ → ℝ}

lemma smooth_slice_good (h : Good f) (t β) : ContDiff ℝ ∞ (slice (f t) β) :=
  smooth_slice (h.smooth t) β

lemma diff_slice (h : Good f) (t β) : Differentiable ℝ (slice (f t) β) :=
  (smooth_slice_good h t β).differentiable (by simp)

lemma good_dx [CompleteSpace E] (h : Good f) (i) : Good (dx i f) :=
  h.jac.clm (.const _)

namespace Gauge

lemma quiet (h : Gauge R 0 k f B Q) (t s z) : f t (probeShift s z) = f t z :=
  (wave_zero_iff _).mp (h.wave t) s z

lemma bp (h : Gauge R m k f B Q) (t) : 0 ≤ B t := (h.sharp t 0).nonneg univ_nonempty
lemma qp (h : Gauge R m k f B Q) (t) : 0 ≤ Q t := (h.qc t).nonneg

lemma modify (h : Gauge R m k f B Q) (hs : ∀ t β, Sharp p k (slice (f t) β) (B' t)) :
    Gauge R m k f B' Q := { h with sharp := hs }

lemma weaken (h : Gauge R m k f B Q) (hb : B ≤ B') (hq : Q ≤ Q') :
    Gauge R m k f B' Q' :=
  { h with
    sharp := fun t β => (h.sharp t β).weaken (hb t)
    qc := fun t => (h.qc t).weaken (hq t) }

lemma order (h : Gauge R m k f B Q) {l} (hl : l ≤ k) :
    Gauge R m l f B Q :=
  { h with
    sharp := fun t β => (h.sharp t β).order hl
    qc := fun t => (h.qc t).order hl }

lemma zero : Gauge R m k (0 : ℝ → World → E) (fun _ => 0) (fun _ => 0) :=
  ⟨.zero, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => by simp,
    fun _ _ => .zero, fun _ => .zero⟩

lemma of_time {u : ℝ → E} {C : ℝ} (hr : ContinuousOnR u univ) (hb : ∀ t, ‖u t‖ ≤ C) :
    Gauge R 0 k (fun t _ => u t) (fun t => ‖u t‖) (fun t => ‖u t‖) :=
  ⟨.param hr hb, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ => (wave_zero_iff _).mpr fun _ _ => rfl, fun _ _ => .const _, fun _ => .const _⟩

lemma bare (h : Gauge R 0 k f B Q) {C : ℝ} (hq : ∀ t, Q t ≤ C) : Bare R k f C :=
  ⟨h.good, h.cyclic, h.blank, h.wave, fun t _ => ((h.qc t).weaken (hq t)).eOn trivial,
    fun t => (h.qc t).weaken (hq t)⟩

variable [CompleteSpace E]

lemma add (h : Gauge R m k f B Q) (h' : Gauge R m k g B' Q') :
    Gauge R m k (f + g) (fun t => B t + B' t) (fun t => Q t + Q' t) where
  good := h.good.add h'.good
  cyclic t := (h.cyclic t).add (h'.cyclic t)
  blank r t x b c := congrArg₂ (·+·) (h.blank r t x b c) (h'.blank r t x b c)
  wave t s z := by
    simp only [Pi.add_apply]
    rw [h.wave t s, h'.wave t s, smul_add, smul_add, add_add_add_comm]
  sharp t β := (h.sharp t β).add (h'.sharp t β)
  qc t := (h.qc t).add (h'.qc t)

lemma triple {u : Fin 3 → ℝ → World → E} (h : ∀ i, Gauge R m k (u i) B Q) :
    Gauge R m k (fun t z => ∑ i, u i t z) (fun t => 3 * B t) (fun t => 3 * Q t) := by
  simp only [Fin.sum_univ_three]
  exact (((h 0).add (h 1)).add (h 2)).weaken
    (fun _ => by dsimp; linarith) (fun _ => by dsimp; linarith)

lemma map_le (h : Gauge R m k f B Q) (L : E →L[ℝ] F) {C} (hl : ‖L‖ ≤ C) :
    Gauge R m k (fun t z => L (f t z)) (fun t => C * B t) (fun t => C * Q t) where
  good := h.good.map L
  cyclic t := (h.cyclic t).map L
  blank r t x b c := congrArg L (h.blank r t x b c)
  wave t s z := by dsimp only; rw [h.wave t s, map_add, map_smul, map_smul]
  sharp t β := ((h.sharp t β).map L).weaken (mul_le_mul_of_nonneg_right hl (h.bp t))
  qc t := ((h.qc t).map L).weaken (mul_le_mul_of_nonneg_right hl (h.qp t))

lemma map (h : Gauge R m k f B Q) (L : E →L[ℝ] F) (hl : ∀ x, ‖L x‖ ≤ ‖x‖) :
    Gauge R m k (fun t z => L (f t z)) B Q := by
  simpa using h.map_le L (L.opNorm_le_bound zero_le_one fun x => by simpa using hl x)

lemma const_smul (h : Gauge R m k f B Q) (c : ℝ) :
    Gauge R m k (c • f) (fun t => |c| * B t) (fun t => |c| * Q t) :=
  h.map_le (c • ContinuousLinearMap.id ℝ E)
    (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) (fun _ => norm_smul_le ..))

lemma neg (h : Gauge R m k f B Q) : Gauge R m k (-f) B Q := by
  simpa using h.const_smul (-1)

lemma sub (h : Gauge R m k f B Q) (h' : Gauge R m k g B' Q') :
    Gauge R m k (f - g) (fun t => B t + B' t) (fun t => Q t + Q' t) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma smul {u : ScaleField} (hu : Gauge R 0 k u B Q) (h : Gauge R m k f B' Q') :
    Gauge R m k (fun t z => u t z • f t z)
      (fun t => 2 * (B t * B' t)) (fun t => (p.T + 1 : ℝ) * (2 * (Q t * Q' t))) where
  good := hu.good.smul h.good
  cyclic t x b c hc := congrArg₂ _ (hu.cyclic t x b c hc) (h.cyclic t x b c hc)
  blank r t x b c := congrArg₂ _ (hu.blank r t x b c) (h.blank r t x b c)
  wave t s z := by dsimp only; rw [hu.quiet, hu.quiet, h.wave t s, smul_add, smul_comm (cosine ..),
      smul_comm (sine ..)]
  sharp t β := (hu.sharp t β).smul (h.sharp t β)
  qc t := (hu.qc t).smul (h.qc t)

lemma diff [p.Ready] (h : Gauge R m (k + 1) f B Q) :
    Gauge R m k (fun t => jac (f t))
      (fun t => (k + 1 : ℝ) * p.V * B t) (fun t => (k + 1 : ℝ) * p.V * Q t) where
  good := h.good.jac
  cyclic t := (h.cyclic t).deriv_spatial
  blank r t x b c := congrArg (fderiv ℝ · x)
    (show slice (f t) b = _ from funext fun y => h.blank r t y b c)
  wave t := by
    rw [← mode_self_iff m (h.good.jac.smooth t).continuous (h.cyclic t).deriv_spatial,
      mode_jac (h.good.smooth t),
      (mode_self_iff m (h.good.smooth t).continuous (h.cyclic t)).mpr (h.wave t)]
  sharp t b := ((h.sharp t b).fderiv (inv_pos.mpr p.V_pos)).weaken (by simp)
  qc t := (h.qc t).deriv_spatial p.V_pos

lemma pdX [p.Ready] (h : Gauge R m (k + 1) f B Q) (i) :
    Gauge R m k (dx i f) (fun t => (k + 1 : ℝ) * p.V * B t) (fun t => (k + 1 : ℝ) * p.V * Q t) :=
  h.diff.map (ContinuousLinearMap.apply ℝ E (unitVec i))
    (fun x => (x.le_opNorm (unitVec i)).trans (by simp))

end Gauge

/-! ## Solving by finite Duhamel corrections -/

structure Span (a b : ℝ) : Prop where
  le : a ≤ b
  duration : b - a ≤ 2

def CompactX {Y : Type} [Zero Y] (v : ℝ → World → Y) :=
  ∃ K, IsCompact K ∧ ∀ t, Lives (v t) K

variable {a b : ℝ} {v u : Gas}

namespace Trail
variable {v w f g : ℝ → R3}

lemma cong (h : Trail a b v f) (he : ∀ t, f t = g t) : Trail a b v g :=
  (funext he) ▸ h

lemma zero : Trail a b 0 0 := ⟨rfl, fun _ => rfl, .const ..⟩

lemma add (h : Trail a b v f) (k : Trail a b w g) : Trail a b (v + w) (f + g) :=
  ⟨by simp [h.start, k.start], fun t => by simp [h.hold, k.hold], h.dt.add k.dt⟩

lemma smul (h : Trail a b v f) (r : ℝ) : Trail a b (r • v) (r • f) :=
  ⟨by simp [h.start], fun t => by simp [h.hold],
    h.dt.map (r • ContinuousLinearMap.id ℝ R3)⟩

end Trail

abbrev Elements := Fin 3 → Fin 3 → ScaleField

def Bath.glass (d : Bath p) (i j : Fin 3) : ScaleField := fun t _ => mentry (d.A t) i j

/-- Principal element action; order `i, j` means `∂i ∂j`. -/
def principal (p : CostBounds) (H : Elements) (v : Gas) (t : ℝ) (z : World) :=
  ∑ i, ∑ j, p.ν • H i j t z • dx i (dx j v) t z

lemma principal_glass (d : Bath p) (v t z) :
    matrixLap (p.ν • d.A t) (slice (v t) z.2) z.1 = principal p d.glass v t z := by
  unfold matrixLap principal
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mentry_smul, mul_smul]
  rfl

lemma principal_mix (H D) (t z) :
    principal p (H + D) v t z = principal p H v t z + principal p D v t z := by
  simp only [principal, Pi.add_apply, add_smul, smul_add, Finset.sum_add_distrib]

lemma dx_add (h : Good f) (h' : Good g) (i) : dx i (f + g) = dx i f + dx i g :=
  funext fun t => funext fun z =>
    partialDeriv_add i (diff_slice h t z.2 z.1) (diff_slice h' ..)

lemma principal_add (hv : Good v) (hu : Good u) (H t z) :
    principal p H (v + u) t z = principal p H v t z + principal p H u t z := by
  simp only [principal, dx_add hv hu, dx_add (good_dx hv _) (good_dx hu _),
    Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma principal_zero (H t z) : principal p H 0 t z = 0 := by
  simpa using (principal_add (p := p) .zero .zero H t z).symm

variable {d : Bath p} {D : Elements}

/-- Diffusivity perturbation. -/
structure Draft (d : Bath p) (R : Rack p) (k : ℕ) (D : Elements) : Prop where
  compact : ∃ K, IsCompact K ∧ ∀ i j t, Lives (D i j t) K
  gauge i j : Gauge R 0 k (D i j)
    (fun t => d.c t / p.a 700.4) (fun t => d.c t * p.a 894.2)

structure Fuel (d : Bath p) (R : Rack p) (m k : ℕ) (u : Gas) (B Q : ℝ → ℝ) : Prop where
  compact : CompactX u
  gauge : Gauge R m k u (fun t => d.c t * B t) (fun t => d.c t * Q t)
  b : Monotone B
  q : Monotone Q

namespace Fuel

lemma coal (h : Fuel d R m k u B Q) : Coal u := .of_compact h.gauge.good h.gauge.cyclic h.compact
lemma bp (h : Fuel d R m k u B Q) (t) : 0 ≤ B t :=
  nonneg_of_mul_nonneg_right (h.gauge.bp t) (d.pos t)
lemma qp (h : Fuel d R m k u B Q) (t) : 0 ≤ Q t :=
  nonneg_of_mul_nonneg_right (h.gauge.qp t) (d.pos t)

private lemma before {r t} (h : r ∈ Ico a (clip a b t)) : r ≤ t := by
  rcases lt_max_iff.mp h.2 with h'|h'
  · exact (h.1.not_gt h').elim
  · exact h'.le.trans (min_le_left ..)

private lemma duration (τ : Span a b) (t) : clip a b t - a ≤ 2 :=
  (sub_le_sub_right (clip_mem τ.le t).2 a).trans τ.duration

private lemma sharp (h : Fuel d R m k u B Q) (t β) {s} (hs : s ∈ Ico a (clip a b t)) :
    Sharp p k (slice (u s) β) (d.c s * B t) :=
  (h.gauge.sharp s β).weaken (mul_le_mul_of_nonneg_left (h.b (before hs)) (d.pos s).le)

end Fuel

variable [p.Ready] [Moments p]

namespace Fuel

lemma loaded (h : Fuel d R m k u B Q) (τ : Span a b) :
    Gauge R m (k + 2) (d.run a b u)
      (fun t => p.a 894.1 * B t) (fun t => p.a 894.1 * Q t) where
  good := h.coal.run_good d τ.le
  cyclic := d.run_cyclic h.gauge.cyclic a b
  blank hr t x β γ := congrFun
    (d.same_slice (β := β) (γ := γ) (fun s => funext fun y => h.gauge.blank hr s y β γ) t) x
  wave := h.coal.run_waveform h.gauge.wave d a b
  sharp t β := h.coal.run_sharp d τ.le (duration τ t) (h.bp t)
    (fun _ hs => h.sharp t β hs)
  qc t := by
    refine ⟨by spend [h.qp t], (h.coal.run_good d τ.le).smooth t, fun l hl β _ => ?_⟩
    rw [h.coal.run_dirs, mul_left_comm]
    apply (h.coal.dirs R.gen l).run_sharp d τ.le (duration τ t)
      (mul_nonneg (by positivity) (h.qp t))
    intro s hs
    rw [mul_left_comm]
    exact ((h.gauge.qc s).weaken
      (mul_le_mul_of_nonneg_left (h.q (before hs)) (d.pos s).le)).bound l hl β trivial

lemma refill (h : Fuel d R m k u B Q) (τ : Span a b) (hD : Draft d R k D)
    (hk : k ≤ 400) :
    Fuel d R m k (principal p D (d.run a b u))
      (fun t => (1 / 2) * B t) (fun t => p.a 894.3 * Q t) where
  compact := by
    obtain ⟨K, hc, hK⟩ := hD.compact
    refine ⟨K, hc, fun t x hx β => ?_⟩
    simp [principal, show ∀ i j, D i j t (x, β) = 0 from fun i j => hK i j t x hx β]
  gauge := by
    have hd i j := (((h.loaded τ).pdX j).pdX i).modify
      (B' := fun t => p.V ^ 2 * p.a 700.1 * B t)
      (fun t β => h.coal.dd_sharp d (duration τ t) (h.bp t) (fun _ hs => h.sharp t β hs) i j)
    unfold principal
    have hi i j := ((hD.gauge i j).smul (hd i j)).const_smul p.ν
    refine (Gauge.triple (fun i => Gauge.triple (hi i))).weaken ?_ ?_
    · intro t; dsimp only
      spend [d.pos t, h.bp t]
    · intro t; dsimp only
      have h' : (k : ℝ) ≤ 400 := by exact_mod_cast hk
      push_cast
      spend [d.pos t, h.qp t, h', Nat.cast_nonneg (α := ℝ) k]
  b _ _ ht := mul_le_mul_of_nonneg_left (h.b ht) (by norm_num)
  q _ _ ht := mul_le_mul_of_nonneg_left (h.q ht) (by spend [])

/-- Finite residual iteration. -/
lemma loop (h : Fuel d R m k u B Q) (τ : Span a b) (hD : Draft d R k D)
    (hk : k ≤ 400) (n : ℕ) :
    ∃ v e,
      Gauge R m (k + 2) v (fun t => (2 * p.a 894.1) * B t)
        (fun t => p.a 894.4 ^ n * Q t) ∧
      Gauge R m k e (fun t => d.c t * ((1 / 2) ^ n * B t))
        (fun t => d.c t * (p.a 894.4 ^ n * Q t)) ∧
      ∀ z, Trail a b (fun t => v t z)
        (fun t => principal p (d.glass + D) v t z + u t z + e t z) := by
  induction n generalizing u B Q with
  | zero =>
    simp only [pow_zero, one_mul]
    refine ⟨0, -u, Gauge.zero.weaken (fun t => ?_) h.qp, h.gauge.neg,
      fun z => Trail.zero.cong fun t => ?_⟩
    · dsimp; spend [h.bp t]
    · simp [principal_zero]
  | succ n ih =>
    have hn := one_le_pow₀ (n := n) (show 1 ≤ p.a 894.4 by spend [])
    obtain ⟨v, e, hv, he, htrail⟩ := ih (h.refill τ hD hk)
    refine ⟨d.run a b u + v, e, ((h.loaded τ).add hv).weaken ?_ ?_, he.weaken ?_ ?_,
      fun z => ((h.coal.trail d τ.le z).add (htrail z)).cong fun t => ?_⟩
    · intro t; dsimp; exact le_of_eq (by ring)
    · intro t; dsimp; rw [pow_succ]; spend [h.qp t, hn]
    · intro t; simp [pow_succ, mul_assoc]
    · intro t; dsimp; rw [pow_succ]; spend [h.qp t, hn, d.pos t]
    · simp only [Pi.add_apply, principal_glass, principal_add
        (h.loaded τ).good hv.good, principal_mix]
      abel

end Fuel

omit [Moments p] in
private lemma turn_count : ∃ n : ℕ, (1 / 2 : ℝ) ^ n ≤ (p.V ^ 2)⁻¹ ∧ p.a 894.4 ^ n ≤ p.x 2 := by
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h; linarith
  refine ⟨⌈p.S⌉₊, ?_, ?_⟩
  · rw [one_div, inv_pow, inv_le_inv₀ (by positivity) (by spend []),
      ← Real.log_le_log_iff (by spend []) (by positivity), Real.log_pow, Real.log_pow,
      CostBounds.Ready.log_V]
    spend [Nat.le_ceil p.S, htwo]
  · have h : p.a 894.4 ≤ Real.exp p.L := by
      rw [← CostBounds.Ready.log_V, Real.exp_log p.V_pos]
      spend []
    refine (pow_le_pow_left₀ (by spend []) h _).trans ?_
    rw [← Real.exp_nat_mul, CostBounds.Ready.x_eq, Real.exp_le_exp]
    push_cast
    spend [Nat.ceil_lt_add_one p.S_pos.le, Nat.cast_nonneg (α := ℝ) ⌈p.S⌉₊]

lemma burn (τ : Span a b) (hD : Draft d R k D) (hk : k ≤ 400)
    (h : Gauge R m k u B Q) (hc : CompactX u) (hb : Monotone B) (hq : Monotone Q) :
    ∃ v e,
      Gauge R m (k + 2) v (fun t => p.a 894.4 * B t) (fun t => p.x 3 * Q t) ∧
      Gauge R m k e (fun t => p.V⁻¹ * B t) (fun t => p.x 3 * Q t) ∧
      ∀ z, Trail a b (fun t => v t z)
        (fun t => principal p (d.glass + D) v t z + u t z + e t z) := by
  have hh : Fuel d R m k u (fun t => p.a 894 * B t) (fun t => p.a 894 * Q t) := by
    refine ⟨hc, h.weaken ?_ ?_, fun _ _ ht => mul_le_mul_of_nonneg_left (hb ht) (by spend []),
      fun _ _ ht => mul_le_mul_of_nonneg_left (hq ht) (by spend [])⟩
    · intro t; dsimp; spend [d.lower t, h.bp t]
    · intro t; dsimp; spend [d.lower t, h.qp t]
  obtain ⟨n, hhalf, hl⟩ := turn_count (p := p)
  obtain ⟨v, e, hv, he, ht⟩ := hh.loop τ hD hk n
  have hn := pow_nonneg (show 0 ≤ p.a 894.4 by spend []) n
  have hn' := pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n
  refine ⟨v, e, hv.weaken ?_ ?_, he.weaken ?_ ?_, ht⟩ <;>
    intro t <;> dsimp <;> spend [d.pos t, d.upper t, h.qp t, h.bp t, hhalf, hl, hn, hn']

end Burn

/-!
## One thermal box

Here we solve on the whole space for a source with static window,
after linearizing the principal form as a small perturbation of a
spatially constant thermal tensor. The window sits in an outer mask
throughout which we assume small *relative* value variation of the
principal coefficients. Only entries in fast-fast directions need
this hypothesis; if either index is slow, the twice differentiated
quantity is cheap in Sharp using the combined QC and Sharp controls.
The construction has a very small residual in Sharp; it is a solution
for the windowed source and this residual together.

* `Box` bundles geometry coefficients and hypotheses.
* `Box.draft` gives the small perturbation.
* `Box.solve` uses `burn` and estimates the remaining errors, including
  the lower-order term and commutation with the window.

-/

variable {p : CostBounds} {R : Rack p} {m k : ℕ} {a b : ℝ} {B Q : ℝ → ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Sheet := ℝ → World → Mat 3 3

def cells (W : Sheet) : Elements := fun i j t z => mentry (W t z) i j

def gram (W : Sheet) : Elements :=
  fun i j t z => ∑ k, cells W i k t z * cells W j k t z

def lap (p : CostBounds) (W : Sheet) (v : Gas) : Gas := fun t z =>
  p.ν • frameLap (slice (W t) z.2) (slice (v t) z.2) z.1

/-- Cheap *unscaled* spatial derivatives. -/
def Mild (p : CostBounds) (k : ℕ) (u : ℝ → World → E) (C : ℝ) :=
  ∀ i t β, Sharp p k (slice (dx i u t) β) C

structure Mask (R : Rack p) (k : ℕ) (u : ScaleField) (C : ℝ) : Prop where
  bare : Bare R (k + 1) u C
  mild : Mild p k u C

/-- Slow directions admit cheap first derivatives from combined norms. -/
structure Lag (R : Rack p) (J : Set (Fin 3)) : Prop where
  tap {m k : ℕ} {v : Gas} {B Q}
    (h : Gauge R m (k + 1) v B Q) (hk : k ≤ 400)
    {i} (hi : i ∈ J) (t β) (hr : Q t ≤ p.x 70 * B t) :
    Sharp p k (slice (dx i v t) β) (p.a 894 * B t)

structure Box (d : Bath p) (R : Rack p) (J : Set (Fin 3)) (k : ℕ) (W : Sheet)
    (μ χ : World → ℝ) : Prop where
  lag : Lag R J
  order : k ≤ 348
  frame : Bare R (k + 1) W (p.a 894)
  row (i j) (hi : i ∉ J) : Mild p k (cells W i j) (p.a 894)
  window : Mask R (k + 1) (fun _ => μ) (p.a 894)
  outer : Mask R k (fun _ => χ) (p.a 894)
  compact : ∃ K, IsCompact K ∧ Lives χ K
  over (z) (hz : μ z ≠ 0) : χ z = 1
  small (i j) (hi : i ∉ J) (hj : j ∉ J) (t z) :
    |χ z * (gram W i j t z - d.glass i j t z)| ≤ d.c t / p.a 700.6

variable {d : Bath p} {W : Sheet} {J : Set (Fin 3)} {μ χ : World → ℝ} {v u : Gas}

def wt (r : ScaleField) (f : ℝ → World → E) := fun t z => r t z • f t z

lemma dx_wt {r : ScaleField} {f : ℝ → World → E} (hr : Good r) (hf : Good f) (i) :
    dx i (wt r f) = wt (dx i r) f + wt r (dx i f) :=
  funext fun t => funext fun z =>
    partialDeriv_smul i (diff_slice hr t z.2 z.1) (diff_slice hf ..)

variable {r s : ScaleField} {C D : ℝ}

namespace Mask

lemma weaken (h : Mask R k r C) (hle : C ≤ D) : Mask R k r D :=
  ⟨h.bare.weaken (fun _ => hle) (fun _ => hle),
   fun i t β => (h.mild i t β).weaken hle⟩

lemma add (h : Mask R k r C) (g : Mask R k s D) : Mask R k (r + s) (C + D) :=
  ⟨h.bare.add g.bare, fun i t β => by
    rw [dx_add h.bare.good g.bare.good]
    exact (h.mild i t β).add (g.mild i t β)⟩

lemma wrap (h : Mask R k r C) (hs : Good s)
    (cheap : ∀ t β, Sharp p k (slice (s t) β) D) (mild : Mild p k s D)
    {A} (le : 2 * (2 * (C * D)) ≤ A) :
    Mild p k (wt r s) A := by
  intro i t β
  rw [dx_wt h.bare.good hs]
  rw [two_mul] at le
  exact (((h.mild i t β).smul (cheap t β)).add
    (((h.bare.order (Nat.le_succ k)).sharp t β).smul (mild i t β))).weaken le

lemma mul (h : Mask R k r C) (g : Mask R k s D) :
    Mask R k (wt r s) (((p.T : ℝ) + 2) * (2 * (C * D))) := by
  have h' : 0 ≤ 2 * (C * D) := mul_nonneg (by norm_num) (mul_nonneg (h.bare.bp 0) (g.bare.bp 0))
  refine ⟨(h.bare.smul g.bare).bare (fun _ => ?_),
    h.wrap g.bare.good (g.bare.order (Nat.le_succ k)).sharp g.mild ?_⟩
  · gcongr; norm_num
  · gcongr; simp

lemma triple {w : Fin 3 → ScaleField} (h : ∀ i, Mask R k (w i) C) :
    Mask R k (fun t z => ∑ i, w i t z) (3 * C) := by
  simp only [Fin.sum_univ_three]
  exact (((h 0).add (h 1)).add (h 2)).weaken (by linarith)

lemma time {r : ℝ → ℝ} (hr : ContinuousOnR r univ) (hb : ∀ t, ‖r t‖ ≤ C) :
    Mask R k (fun t _ => r t) C :=
  ⟨(Gauge.of_time hr hb).bare hb, fun i t _ => by
    change Sharp p k (partialDeriv i (fun _ => r t)) C
    rw [show partialDeriv i (fun _ => r t) = 0 from funext fun _ => partialDeriv_const ..]
    exact HolderJetOn.zero.weaken ((norm_nonneg _).trans (hb t))⟩

end Mask

namespace Box

open Classical in
def draftField (d : Bath p) (J : Set (Fin 3)) (W : Sheet) (χ : World → ℝ) : Elements :=
  fun i j => if i ∉ J ∧ j ∉ J then wt (fun _ => χ) (gram W i j - d.glass i j) else 0

variable (h : Box d R J k W μ χ)

lemma glass_neg (d : Bath p) (i j) : Mask R k (-d.glass i j) (p.a 894) :=
  .time (r := fun t => -mentry (d.A t) i j)
    (fun t ht => ((mentryCLM ℝ i j).continuous.continuousAt.comp_continuousWithinAt
      (d.right t ht)).neg)
    (fun t => by rw [norm_neg]; exact (norm_mentry_le ..).trans (d.bound t))

include h

lemma cell (i j) : Bare R (k + 1) (cells W i j) (p.a 894) :=
  h.frame.map (mentryCLM ℝ i j) (fun _ => norm_mentry_le ..)

lemma cancel {i j} (hi : i ∉ J) (hj : j ∉ J) (t z) (hz : μ z ≠ 0) :
    (d.glass + draftField d J W χ) i j t z = gram W i j t z := by
  simp [draftField, hi, hj, wt, h.over z hz]

variable [p.Ready]

lemma hBare (i j) : Bare R k (gram W i j) (p.a 894.1) :=
  ((Gauge.triple fun l => (h.cell i l).smul (h.cell j l)).order (Nat.le_succ _)).bare
    (fun _ => by spend [])

lemma draft : Draft d R k (draftField d J W χ) where
  compact := by
    obtain ⟨K, hc, hK⟩ := h.compact
    refine ⟨K, hc, fun i j t x hx β => ?_⟩
    unfold draftField
    split
    · simp [wt, hK x hx β]
    · rfl
  gauge i j := by
    unfold draftField
    split
    · next hij =>
        let r := wt (fun _ => χ) (gram W i j - d.glass i j)
        have cell' i j hi : Mask R k (cells W i j) (p.a 894) :=
          ⟨h.cell i j, h.row i j hi⟩
        have hh : Mask R k r (p.a 894.1) :=
          (h.outer.mul ((Mask.triple fun l => (cell' i l hij.1).mul (cell' j l hij.2)).add
            (glass_neg d i j))).weaken (by spend [])
        have g := (hh.bare.order (Nat.le_succ k)).weaken le_rfl
          (Q' := fun t => d.c t * p.a 894.2) (fun t => by spend [d.lower t])
        refine g.modify fun t β => ?_
        have sh : Sharp p k (fderiv ℝ (slice (r t) β)) (3 * p.a 894.1) :=
          HolderJetOn.d_of_partialDeriv (fun l => hh.mild l t β)
        exact ((sh.of_fderiv_value (fun x _ => h.small i j hij.1 hij.2 t (x, β))
          (smooth_slice_good g.good ..) (convex_univ) (by constructor <;> norm_num)
          (by spend [])).order (Nat.le_succ _)).weaken (by spend [d.lower t])
    · exact Gauge.zero.weaken (fun t => by spend [d.pos t]) (fun t => by spend [d.pos t])

lemma mixBare (i j) :
    Bare R k ((d.glass + draftField d J W χ) i j) (p.a 894.3) := by
  have g := ((glass_neg (R := R) (k := k) d i j).bare.order (Nat.le_succ k)).neg
  rw [neg_neg] at g
  exact (g.add (h.draft.gauge i j)).bare (fun t => by spend [d.upper t, d.pos t])

end Box

/-- The lower-order operator, without the viscosity factor. -/
def lower (W : Sheet) (v : Gas) : Gas := fun t z =>
  ∑ l, ∑ i, ∑ j, cells W i l t z • dx i (cells W j l) t z • dx j v t z

lemma lap_expand (h : Good W) (hv : Good v) (t : ℝ) (z : World) :
    lap p W v t z = p.ν • lower W v t z + principal p (gram W) v t z := by
  obtain ⟨x, β⟩ := z
  let U l y := W t (y, β) (unitVec l)
  let f := slice (v t) β
  let b i l := slice (cells W i l t) β
  have db j l : Differentiable ℝ (b j l) :=
    diff_slice (h.map (mentryCLM ℝ j l)) t β
  have df j : Differentiable ℝ (partialDeriv j f) :=
    diff_slice (good_dx hv j) t β
  have h1 i l : partialDeriv i (advect (U l) f) x =
      ∑ j, (partialDeriv i (b j l) x • partialDeriv j f x +
        b j l x • partialDeriv i (partialDeriv j f) x) :=
    (partialDeriv_sum i (fun j _ => (db j l x).smul (df j x))).trans
      (Finset.sum_congr rfl fun j _ => partialDeriv_smul i (db j l x) (df j x))
  change p.ν • (∑ l, ∑ i, b i l x • partialDeriv i (advect (U l) f) x) = _
  simp only [h1, Finset.smul_sum, smul_add, Finset.sum_add_distrib,
    lower, principal, gram, Finset.sum_smul, mul_smul]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

namespace Box

variable (h : Box d R J k W μ χ)

include h
lemma kl : k + 1 ≤ 400 := by have := h.order; omega
lemma castk : 0 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 400 :=
  ⟨Nat.cast_nonneg _, by exact_mod_cast (Nat.le_succ _).trans h.kl⟩

variable [p.Ready]

lemma cheap_dir (hv : Gauge R m (k + 2) v B Q)
    (hr : ∀ t, Q t ≤ p.x 70 * B t) {i} (hi : i ∈ J) :
    Gauge R m (k + 1) (dx i v) (fun t => p.a 894 * B t) (fun t => p.a 894 * p.V * Q t) :=
  ((hv.pdX i).modify (fun t β => h.lag.tap hv h.kl hi t β (hr t))).weaken le_rfl
    (fun t => by dsimp; push_cast; spend [h.castk.1, h.castk.2, hv.qp t])

lemma gauge_lower (hv : Gauge R m (k + 2) v B Q)
    (hr : ∀ t, Q t ≤ p.x 70 * B t) :
    Gauge R m k (lower W v)
      (fun t => p.a 894.2 * p.V * B t) (fun t => p.a 894.2 * p.V ^ 2 * Q t) := by
  have g i j l : Gauge R m k (wt (dx i (cells W j l)) (dx j v))
      (fun t => p.a 894.1 * p.V * B t) (fun t => p.a 894.1 * p.V ^ 2 * Q t) := by
    have c := (h.cell j l).pdX i
    by_cases hj : j ∈ J
    · refine (c.smul ((h.cheap_dir hv hr hj).order (Nat.le_succ _))).weaken ?_ ?_ <;>
        intro t <;> dsimp <;> spend [h.castk.1, h.castk.2, hv.bp t, hv.qp t]
    · refine ((c.modify (h.row j l hj i)).smul
        ((hv.order (Nat.le_succ _)).pdX j)).weaken ?_ ?_ <;>
        intro t <;> dsimp <;> spend [h.castk.1, h.castk.2, hv.bp t, hv.qp t]
  refine (Gauge.triple (fun l => Gauge.triple (fun i => Gauge.triple (fun j =>
    ((h.cell i l).order (Nat.le_succ _)).smul (g i j l))))).weaken ?_ ?_ <;>
    intro t <;> dsimp <;> spend [hv.bp t, hv.qp t]

lemma cheap_second (hv : Gauge R m (k + 2) v B Q)
    (hr : ∀ t, Q t ≤ p.x 70 * B t) {i j} (hij : i ∈ J ∨ j ∈ J) :
    Gauge R m k (dx i (dx j v)) (fun t => p.a 894.1 * p.V * B t)
      (fun t => p.a 894.1 * p.V ^ 2 * Q t) := by
  suffices g : ∀ i j, j ∈ J → Gauge R m k (dx i (dx j v)) (fun t => p.a 894.1 * p.V * B t)
      (fun t => p.a 894.1 * p.V ^ 2 * Q t) by
    rcases hij with hi|hj
    · have e : dx i (dx j v) = dx j (dx i v) :=
        funext fun t => funext fun z =>
          partialDeriv_comm i j ((smooth_slice_good hv.good t z.2).contDiffAt.of_le (by decide))
      exact e.symm ▸ g j i hi
    · exact g i j hj
  intro i j hj
  refine ((h.cheap_dir hv hr hj).pdX i).weaken ?_ ?_ <;>
    intro t <;> dsimp <;> spend [h.castk.1, h.castk.2, hv.bp t, hv.qp t]

lemma cut_err (hv : Gauge R m (k + 2) v B Q) (i j) :
    Gauge R m k
      (dx i (dx j (wt (fun _ => μ) v)) - wt (fun _ => μ) (dx i (dx j v)))
      (fun t => p.a 894.1 * p.V * B t)
      (fun t => p.a 894.1 * p.V ^ 2 * Q t) := by
  have g := h.window.bare
  rw [dx_wt g.good hv.good, dx_add, dx_wt g.good (good_dx hv.good _), ← add_assoc,
    add_sub_cancel_right]
  · have m' i := (g.pdX i).modify (h.window.mild i)
    refine ((((m' j).smul (hv.order (Nat.le_succ _))).pdX i).add
      (((m' i).smul (hv.pdX j)).order (Nat.le_succ _))).weaken ?_ ?_ <;>
      intro t <;> dsimp <;> push_cast <;> spend [h.castk.1, h.castk.2, hv.bp t, hv.qp t]
  · exact (good_dx g.good j).smul hv.good
  · exact g.good.smul (good_dx hv.good j)

lemma draft_err (hv : Gauge R m (k + 2) v B Q)
    (hr : ∀ t, Q t ≤ p.x 70 * B t) (i j) :
    Gauge R m k
      (wt (fun _ => μ) (wt ((d.glass + draftField d J W χ) i j - gram W i j) (dx i (dx j v))))
      (fun t => p.a 894.4 * p.V * B t)
      (fun t => p.a 894.4 * p.V ^ 2 * Q t) := by
  by_cases hij : i ∈ J ∨ j ∈ J
  · refine ((h.window.bare.order (show k ≤ k + 1 + 1 by omega)).smul
      (((h.mixBare i j).sub (h.hBare i j)).smul (h.cheap_second hv hr hij))).weaken ?_ ?_ <;>
      intro t <;> dsimp <;> spend [hv.bp t, hv.qp t]
  push Not at hij
  have eq : wt (fun _ => μ)
      (wt ((d.glass + draftField d J W χ) i j - gram W i j) (dx i (dx j v))) = 0 := by
    funext t z
    by_cases hz : μ z = 0
    · simp [wt, hz]
    · simp only [wt, Pi.sub_apply, h.cancel hij.1 hij.2 t z hz, sub_self, zero_smul, smul_zero]
      rfl
  rw [eq]
  exact Gauge.zero.weaken (fun t => by spend [hv.bp t]) (fun t => by spend [hv.qp t])

omit h [p.Ready] in
private lemma weaken_eq (g : Gauge R m k u B Q) (he : v = u) {C D} (hb : B ≤ C) (hq : Q ≤ D) :
    Gauge R m k v C D := he.symm ▸ g.weaken hb hq

lemma principal_err (hv : Gauge R m (k + 2) v B Q) (hr : ∀ t, Q t ≤ p.x 70 * B t) :
    Gauge R m k
      (wt (fun _ => μ) (principal p (d.glass + draftField d J W χ) v) -
        principal p (gram W) (wt (fun _ => μ) v))
      (fun t => p.a 894.5 * p.V⁻¹ * B t) (fun t => p.a 894.5 * Q t) := by
  have g := Gauge.triple (fun i => Gauge.triple (fun j =>
    ((h.draft_err hv hr i j).sub ((h.hBare i j).smul (h.cut_err hv i j))).const_smul p.ν))
  refine weaken_eq g ?_ ?_ ?_
  · funext t z
    simp only [wt, principal, Pi.sub_apply, Finset.smul_sum, ← Finset.sum_sub_distrib,
      Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm (μ z) p.ν, sub_smul, smul_sub (μ z), smul_sub (gram W i j t z),
      smul_comm (μ z) (gram W i j t z), sub_sub_sub_cancel_right, smul_sub]
  all_goals intro t; dsimp; spend [hv.bp t, hv.qp t]

end Box

lemma lap_congr {W W' : R3 → Mat 3 3} {f g : R3 → R3} {x}
    (h : W =ᶠ[𝓝 x] W') (he : f =ᶠ[𝓝 x] g) :
    frameLap W f x = frameLap W' g x := by
  unfold frameLap
  refine Finset.sum_congr rfl fun i _ => advect_congr (by rw [h.self_of_nhds]) ?_
  filter_upwards [h, he.eventuallyEq_nhds] with y hy hey
  exact advect_congr (by rw [hy]) hey

lemma lap_gone {W : R3 → Mat 3 3} {f : R3 → R3} {x} (he : f =ᶠ[𝓝 x] 0) :
    frameLap W f x = 0 :=
  (lap_congr .rfl he).trans (by simp [frameLap])

def Within {Y : Type} [Zero Y] (K : Set R3) (v : ℝ → World → Y) :=
  ∀ t, Lives (v t) K

variable [p.Ready]

lemma Box.solve [Moments p]
    (h : Box d R J k W μ χ) (τ : Span a b)
    {K} (hK : IsClosed K) (hl : Lives μ K)
    {f : Gas} (g : Gauge R m k f B Q) (hc : CompactX f)
    (hb : Monotone B) (hq : Monotone Q) (hr : ∀ t, Q t ≤ p.x 50 * B t) :
    ∃ u e,
      Gauge R m (k + 2) u (fun t => p.a 894.6 * B t) (fun t => p.x 4 * Q t) ∧
      Gauge R m k e (fun t => p.a 894.7 * p.V⁻¹ * B t) (fun t => p.x 5 * Q t) ∧
      Within K u ∧ Within K e ∧
      ∀ z, Trail a b (fun t => u t z) (fun t => lap p W u t z + μ z • f t z + e t z) := by
  obtain ⟨v, e, hv, he, ht⟩ := burn τ h.draft (by have := h.order; omega) g hc hb hq
  let u := wt (fun _ => μ) v
  have hu : Gauge R m (k + 2) u (fun t => p.a 894.6 * B t) (fun t => p.x 4 * Q t) :=
    (h.window.bare.smul hv).weaken
      (fun t => by spend [g.bp t]) (fun t => by spend [g.qp t])
  have wu : Within K u := fun t x hx β => by simp [u, wt, hl x hx β]
  refine ⟨u, wt (fun _ => μ) (principal p (d.glass + draftField d J W χ) v + e) -
    lap p W u, hu, ?_, wu, ?_, ?_⟩
  · have g₀ := h.principal_err hv (fun t => by spend [hr t, g.bp t, g.qp t])
    have g₁ := h.gauge_lower hu (fun t => by spend [hr t, g.bp t, g.qp t])
    have g₂ := (h.window.bare.order (show k ≤ _ by omega)).smul he
    refine weaken_eq ((g₀.sub (g₁.const_smul p.ν)).add g₂) ?_ ?_ ?_
    · funext t z
      simp only [Pi.sub_apply, Pi.add_apply, wt, lap_expand h.frame.good hu.good, smul_add,
        Pi.smul_apply]
      unfold u wt
      abel
    all_goals intro t; dsimp; spend [g.bp t, g.qp t]
  · intro t x hx β
    have he' : slice (u t) β =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using wu t y hy β
    simp [wt, hl x hx β, lap, lap_gone he']
  · intro z
    refine ((ht z).smul (μ z)).cong fun t => ?_
    simp only [wt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_add]
    abel

end PressureFeedback.ChamberPackets.Furnace

end

end OAI.MathematicalPhysics.NavierStokes
