module

public import OAI.MathematicalPhysics.NewtonianGravity.UltraTaylor
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.UltraImplicit
import OAI.MathematicalPhysics.NewtonianGravity.UJetTac.UJet

/-!
# Direct steps and jet control via plots

In the dimer argument (§F) we want maps between physical stations, with:

* good jet estimates when **restricting to suitable smaller scales**,
  even after flights with enormous expansion and contraction;
* openness and spatial bounds on a tube of some controlled exponential size.

These requirements have different uses and scales. The former is needed for
reading sharp modulations and limits, the latter for return robustness.

Our organizing principle here: work with the direct steps on the state space,
and **preserve moderation on plots**. Along any such plot we can then upgrade
from sharp exponential value estimates on a monad to sharp jet estimates,
by interpolation. We pay a separate cost (exponent) for isotropic tube sizes.

This is helpful when the values on important subsets, say on planar states,
are estimated by entirely different methods such as solving the action equations.
The upgrading requires neither those methods' differentiability nor additional
control of any intermediate states.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Ul
open scoped Gauge

variable [World] {E F G : Type}

structure Step (E F : Type) where
  f : Ul E → Ul F
  dom : Ul E → Prop

namespace Step

structure Runs (a : Step E F) (x : Ul E) (y : Ul F) : Prop where
  dom : a.dom x
  eqn : a.f x = y

theorem runs {a : Step E F} {x} (h : a.dom x) : a.Runs x (a.f x) := ⟨h, rfl⟩

def trans (a : Step E F) (b : Step F G) : Step E G where
  f x := b.f (a.f x)
  dom x := a.dom x ∧ b.dom (a.f x)

theorem Runs.trans {a : Step E F} {b : Step F G} {x y z}
    (h : a.Runs x y) (k : b.Runs y z) : (a.trans b).Runs x z := by
  cases h.eqn
  exact ⟨⟨h.dom, k.dom⟩, k.eqn⟩

end Step

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section

variable (s : Gauge.Scale (Ul ℝ))

/-- Moderately expensive plot: some fixed power loss suffices to control
all jets (uniform cost exponent with increasing derivative order). -/
def Moderate (p : Ul E → Ul F) (x : Ul E) : Prop :=
  ∃ c, Good s.gauge ⊤ p x (s c)

/-- Control over the direct step at cost exponent `c`. -/
structure Step.Safe (a : Step E F) (c : ℚ) : Prop where
  nonneg : 0 ≤ c
  diff {x} : a.dom x → UCont 1 a.f x
  lip {x y} : a.dom x → un (y - x) ≺⟦s.gauge⟧ s c →
    a.dom y ∧ un (a.f y - a.f x) ≼⟦s.gauge⟧ s (-c) * un (y - x)
  plot {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {p : Ul P → Ul E} {x} : Moderate s p x →
    (∀ y, un (y - x) ≺⟦s.gauge⟧ 1 → a.dom (p y)) →
    Moderate s (fun y => a.f (p y)) x

end

variable {s : Gauge.Scale (Ul ℝ)}

theorem Moderate.improve_scale {p : Ul E → Ul F} {x : Ul E} (h : Moderate s p x)
    (hs : s.Small) {c : ℚ} (hv : ∀ y, un (y-x) ≺⟦s.gauge⟧ 1 → un (p y) ≼⟦s.gauge⟧ s c) :
    Good s.gauge ⊤ p x (s c) := by
  obtain ⟨_, hp⟩ := h
  exact hp.improve_scale hs hv

namespace Step

variable {a : Step E F} {b : Step F G} {c d : ℚ}

theorem Safe.mono (h : a.Safe s c) (hs : s.Small) (hle : c ≤ d) : a.Safe s d where
  nonneg := h.nonneg.trans hle
  diff := h.diff
  lip hx hy :=
    let z := h.lip hx (hy.trans_le (hs.le hle))
    ⟨z.1, z.2.trans ((hs.le (neg_le_neg hle)).mul (.refl ..))⟩
  plot hp := h.plot hp

theorem Safe.trans (h : a.Safe s c) (k : b.Safe s d) (hs : s.Small) :
    (a.trans b).Safe s (c + d) where
  nonneg := add_nonneg h.nonneg k.nonneg
  diff hx := (h.diff hx.1).post (k.diff hx.2)
  lip hx hy := by
    obtain ⟨ay, h1⟩ := h.lip hx.1 (hy.trans_le (hs.le (le_add_of_nonneg_right k.nonneg)))
    obtain ⟨by', h2⟩ := k.lip hx.2 (h1.trans_lt <| by
      simpa only [← s.add, neg_add_cancel_left] using
        (Gauge.LE.refl _ _).mul_lt hy (s.pos (-c)).ne')
    refine ⟨⟨ay, by'⟩, h2.trans ?_⟩
    rw [neg_add_rev, s.add, mul_assoc]
    exact (Gauge.LE.refl ..).mul h1
  plot hp hd := k.plot (h.plot hp fun y hy => (hd y hy).1) fun y hy => (hd y hy).2

theorem Safe.ud_trans (h : a.Safe s c) (k : b.Safe s d) {x y}
    (hr : a.Runs x y) (hy : b.dom y) (v : Ul E) :
    ud (a.trans b).f x v = ud b.f y (ud a.f x v) := by
  cases hr.eqn
  exact ud_post (h.diff hr.dom) (k.diff hy) v

end Step

/-! ## Builder by plots alone -/

section Patch

variable (s : Gauge.Scale (Ul ℝ))

@[ultra] def around (x : Ul E) (d : ℚ) (v : Ul E) : Ul E :=
  x + s d • v

@[ultra] def coord (x : Ul E) (d : ℚ) (y : Ul E) : Ul E :=
  s (-d) • (y - x)

theorem around_coord (x : Ul E) (d : ℚ) (y) : around s x d (coord s x d y) = y := by
  unfold around coord
  rw [smul_smul, ← s.add, add_neg_cancel, s.zero, one_smul, add_sub_cancel]

variable {s} {x y v : Ul E} {d b c : ℚ}

theorem around_lt (hv : un v ≺⟦s.gauge⟧ 1) :
    un (around s x d v - x) ≺⟦s.gauge⟧ s d := by
  rw [around, add_sub_cancel_left, un_smul, abs_of_pos (s.pos _)]
  simpa only [mul_one] using (Gauge.LE.refl _ _).mul_lt hv (s.pos d).ne'

theorem un_coord : un (coord s x d y) = s (-d) * un (y - x) := by
  rw [coord, un_smul, abs_of_pos (s.pos _)]

theorem coord_lt (hy : un (y - x) ≺⟦s.gauge⟧ s d) :
    un (coord s x d y) ≺⟦s.gauge⟧ 1 := by
  rw [un_coord]
  simpa only [← s.add, neg_add_cancel, s.zero] using
    (Gauge.LE.refl _ _).mul_lt hy (s.pos (-d)).ne'

theorem good_around (hx : un x ≼⟦s.gauge⟧ s b) (hd : s d ≼⟦s.gauge⟧ s b) :
    Good s.gauge ⊤ (around s x d) 0 (s b) := by
  have hid : un (0 : Ul E) ≼⟦s.gauge⟧ 1 := by rw [un_zero]; exact Gauge.zero_le _ _
  exact ((Good.const x).mono hx).add (((Good.const (s d)).smul (Good.id hid)).mono (by
    rwa [un_real, abs_of_pos (s.pos _), mul_one]))

variable {f : Ul E → Ul F}

theorem cont_of_around (h : UCont 1 (fun v => f (around s x d v)) 0) :
    UCont 1 f x := by
  have he : f = fun y => f (around s x d (coord s x d y)) := funext fun y => by rw [around_coord]
  rw [he]
  have hc : UCont 1 (coord s x d) x := (UCont.const _).smul (.sub .id (.const _))
  exact hc.post (g := fun v => f (around s x d v)) (by rw [coord, sub_self, smul_zero]; exact h)

theorem lip_of_around (h : Good s.gauge ⊤ (fun v => f (around s x d v)) 0 (s (-c)))
    (hy : un (y - x) ≺⟦s.gauge⟧ s d) :
    un (f y - f x) ≼⟦s.gauge⟧ s (-(d + c)) * un (y - x) := by
  have hh := h.lip (y := coord s x d y) le_top (by rw [sub_zero]; exact coord_lt hy)
  rw [around_coord, around, smul_zero, add_zero, sub_zero, un_coord] at hh
  rwa [neg_add_rev, s.add, mul_assoc]

end Patch

theorem Step.safe_of_plots {a : Step E F} (hs : s.Small)
    (b d c : ℚ) (hb : b ≤ d) (hc : 0 ≤ c) (hdc : 0 ≤ d + c)
    (bound : ∀ x, a.dom x → un x ≼⟦s.gauge⟧ s b)
    (stable : ∀ x y, a.dom x → un (y - x) ≺⟦s.gauge⟧ s d → a.dom y)
    (plots : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
        {p : Ul P → Ul E} {x}, Good s.gauge ⊤ p x (s b) →
      (∀ y, un (y - x) ≺⟦s.gauge⟧ 1 → a.dom (p y)) →
      Good s.gauge ⊤ (fun y => a.f (p y)) x (s (-c))) :
    a.Safe s (d + c) := by
  have patch {x} (hx : a.dom x) : Good s.gauge ⊤ (fun v => a.f (around s x d v)) 0 (s (-c)) :=
    plots (good_around (bound x hx) (hs.le hb)) fun v hv =>
      stable x _ hx (around_lt (by rwa [sub_zero] at hv))
  exact {
    nonneg := hdc
    diff hx := cont_of_around ((patch hx).ucont.of_le le_top)
    lip hx hy :=
      let h := hy.trans_le (hs.le (le_add_of_nonneg_right hc))
      ⟨stable _ _ hx h, lip_of_around (patch hx) h⟩
    plot hp h := ⟨_, plots (hp.improve_scale hs fun y hy => bound _ (h y hy)) h⟩ }

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-! Additional helpers for safe steps. -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Step

open Ul
open scoped Gauge

variable [World] {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Gauge.Scale (Ul ℝ)}

def onMonad (g : Gauge (Ul ℝ)) (f : Ul E → Ul F) (x : Ul E) : Step E F :=
  ⟨f, fun y => un (y-x) ≺⟦g⟧ 1⟩

theorem safe_onMonad (hs : s.Small) {f : Ul E → Ul F} {x}
    (hf : Good s.gauge ⊤ f x 1) (hx : un x ≼⟦s.gauge⟧ 1) :
    (onMonad s.gauge f x).Safe s 0 := by
  rw [← add_zero (0 : ℚ)]
  refine safe_of_plots hs 0 0 0 le_rfl le_rfl (add_nonneg le_rfl le_rfl) ?_ ?_ ?_
  · rw [s.zero]
    exact fun y (hy : un (y-x) ≺⟦s.gauge⟧ 1) => by trop [hx, hy]
  · intro y z hy hz
    change un (y-x) ≺⟦s.gauge⟧ 1 at hy
    change un (z-x) ≺⟦s.gauge⟧ 1
    rw [s.zero] at hz
    rw [← sub_add_sub_cancel z y x]
    trop [hy, hz]
  · rw [neg_zero, s.zero]
    intro P _ _ p y hp hd
    exact hp.post (hf.shift (hd y (by rw [sub_self]; trop))) le_top

def prepend {E F : Type} (y : Ul F) : Step E (F × E) :=
  ⟨fun x => pair y x, fun _ => True⟩

theorem safe_prepend (hs : s.Small) {y : Ul F} (hy : un y ≼⟦s.gauge⟧ 1) :
    (prepend (E := E) y).Safe s 0 where
  nonneg := le_rfl
  diff _ := (UCont.const y).pair UCont.id
  lip {x z} _ _ := by
    refine ⟨trivial, ?_⟩
    have e : pair y z - pair y x = pair 0 (z-x) := by
      transfer
      exact Prod.ext (sub_self _) rfl
    change un (pair y z - pair y x) ≼⟦_⟧ _
    rw [e, neg_zero, s.zero]
    trop
  plot hp _ := by
    obtain ⟨c, hp⟩ := hp
    exact ⟨min 0 c, ((Good.const y).mono (hy.trans (by
      rw [← s.zero]; exact hs.le (min_le_left ..)))).pair
        (hp.mono (hs.le (min_le_right ..)))⟩

variable {a : Step E F} {c : ℚ} {x : Ul E}

theorem Safe.ball (h : a.Safe s c) (hs : s.Small) (hx : a.dom x) :
    ∃ r > 0, ∀ y, un (y-x) < r → a.dom y :=
  ⟨s (c+1), s.pos _, fun _ hy =>
    (h.lip hx ((s.gauge.of_le (un_nonneg _) hy.le).trans_lt
      (hs.lt (lt_add_of_pos_right _ one_pos)))).1⟩

theorem Safe.ud_congr (h : a.Safe s c) (hs : s.Small) (hx : a.dom x)
    {f g : Ul E → Ul G} (hf : Internal f) (hg : Internal g)
    (he : ∀ y, a.dom y → f y = g y) (v) :
    ud f x v = ud g x v := by
  apply OAI.MathematicalPhysics.NewtonianGravity.ud_congr
  obtain ⟨r, hr, hd⟩ := h.ball hs hx
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨g, rfl⟩ := hg
  have he' := fun y hy => he y (hd y hy)
  transfer [hr, he']
  intro hr he
  exact Metric.eventually_nhds_iff.mpr ⟨_, hr, fun {y} hy => he y (by rwa [← dist_eq_norm])⟩

theorem Safe.ud_right (h : a.Safe s c) (hs : s.Small) (hx : a.dom x)
    {g : Ul F → Ul E} (hg : UCont 1 g (a.f x))
    (he : ∀ y, a.dom y → g (a.f y) = y) (v) :
    ud g (a.f x) (ud a.f x v) = v := by
  have hi : UCont 1 (fun y => y) x := .id
  rw [← ud_comp hg (h.diff hx), h.ud_congr hs hx (hg.comp (h.diff hx)).internal hi.internal he,
    ud_id]

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Step

/-!
## Direct step by inverting a projection

We will use the following mechanism to invert a calibrated passage
projection on its natural domain.

If the input radius (monad) is scaled by a power sʳ that also lower
bounds the derivative at center, we can invert with regular control in
an anisotropic output window. Use the central derivative itself to
describe the output window. In these affine charts the map is good
(linear cancellation; also use interpolation for higher derivative
estimates).

We encapsulate the inverse in the language of safe steps; that way
we needn't carry around the anisotropic window.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Ul
open scoped Gauge

variable [World] {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Opening (s : Gauge.Scale (Ul ℝ)) (f : Ul E → Ul F) (x : Ul E)
    (r : ℚ) (o : Step F E) : Prop where
  safe : o.Safe s (r + r)
  right {v} : o.dom v → un (o.f v - x) ≺⟦s.gauge⟧ s r ∧ f (o.f v) = v
  left {y} : un (y-x) ≺⟦s.gauge⟧ s r → o.Runs (f y) y

variable {s : Gauge.Scale (Ul ℝ)}

theorem Moderate.one {p : Ul E → Ul F} {x : Ul E} (h : Moderate s p x)
    (hs : s.Small) (hv : ∀ y, un (y-x) ≺⟦s.gauge⟧ 1 → un (p y) ≼⟦s.gauge⟧ 1) :
    Good s.gauge ⊤ p x 1 := by
  rw [← s.zero]
  apply h.improve_scale hs
  rw [s.zero]
  exact hv

theorem un_uclm (B : Ul (F →L[ℝ] E)) (z) :
    un (uclm B z) ≤ un B * un z := by
  transfer
  exact ContinuousLinearMap.le_opNorm _ _

theorem uclm_left_zero (z) : uclm (0 : Ul (F →L[ℝ] E)) z = 0 := by transfer; rfl

namespace Opening

variable (s) (r : ℚ) (B : Ul (F →L[ℝ] E))

private def chart (v y : Ul F) := (s r)⁻¹ • uclm B (y - v)

variable {s r B} {v : Ul F}

private theorem chart_inj {A : Ul (E →L[ℝ] F)}
    (hright : ∀ y, uclm A (uclm B y) = y) :
    Function.Injective (chart s r B v) := by
  intro y z h
  have hh := congrArg (fun t => uclm A (s r • t)) h
  simpa only [chart, smul_smul, mul_inv_cancel₀ (s.pos r).ne', one_smul,
    hright, sub_left_inj] using hh

private theorem chart_stable {y z}
    (hB : un B ≼⟦s.gauge⟧ (s r)⁻¹)
    (hy : un (chart s r B v y) ≺⟦s.gauge⟧ 1) (hz : un (z-y) ≺⟦s.gauge⟧ s (r + r)) :
    un (chart s r B v z) ≺⟦s.gauge⟧ 1 := by
  rw [s.add] at hz
  have e : chart s r B v z = (s r)⁻¹ • uclm B (z-y) + chart s r B v y := by
    rw [chart, chart, ← smul_add, ← uclm_add_input, sub_add_sub_cancel]
  rw [e]
  trop [un_uclm B (z-y), hB, hy, hz]

private theorem moderate_chart
    (hB : un B ≼⟦s.gauge⟧ (s r)⁻¹) (hv : un v ≼⟦s.gauge⟧ 1)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : Ul P → Ul F} {z} (hp : Good s.gauge ⊤ p z 1) :
    Moderate s (fun y => chart s r B v (p y)) z := by
  refine ⟨-r + -r, ?_⟩
  rw [s.add, s.neg]
  unfold chart
  ujet [hp]
  trop [hB, hv]

variable (s r B) (f : Ul E → Ul F) (x : Ul E)

private def normalized (v : Ul E) := chart s r B (f x) (f (around s x r v))

private theorem at_zero : normalized s r B f x 0 = 0 := by
  rw [normalized, around, smul_zero, add_zero, chart, sub_self, uclm_zero_input, smul_zero]

variable {s r B f x}

private theorem derivative (hf : Good s.gauge ⊤ f x 1)
    (hl : ∀ v, uclm B (ud f x v) = v) (v) :
    ud (normalized s r B f x) 0 v = v := by
  unfold normalized chart around
  udiff [hf.ucont]
  · simp only [smul_zero, add_zero, zero_smul, uclm_left_zero, zero_add, sub_zero, hl,
      smul_smul, inv_mul_cancel₀ (s.pos r).ne', one_smul]
  rw [smul_zero, add_zero]

private theorem normalized_good
    (hs : s.Small) (hsmall : s r ≺⟦s.gauge⟧ 1)
    (hf : Good s.gauge ⊤ f x 1) (hx : un x ≼⟦s.gauge⟧ 1)
    (hB : un B ≼⟦s.gauge⟧ (s r)⁻¹)
    (hl : ∀ v, uclm B (ud f x v) = v) :
    Good s.gauge ⊤ (normalized s r B f x) 0 1 := by
  have ha : Good s.gauge ⊤ (fun v => f (around s x r v)) 0 1 := by
    unfold around
    ujet [hf]
    all_goals try rw [smul_zero, add_zero, sub_self]
    all_goals trop [hx, hsmall]
  refine (moderate_chart hB hf.val ha).one hs ?_
  intro v hv
  rw [sub_zero] at hv
  have ht := hf.taylor_one le_top (v := s r • v) (by trop [hv, hsmall])
  apply Gauge.LT.le
  apply chart_stable hB (y := f x + ud f x (s r • v))
  · rw [chart, add_sub_cancel_left, hl, smul_smul, inv_mul_cancel₀ (s.pos r).ne', one_smul]
    exact hv
  · rw [around, s.add]
    trop [hv, ht, s.pos r]

variable (s r B f x) (i : Ul E → Ul E)

private def step : Step F E where
  dom y := un (chart s r B (f x) y) ≺⟦s.gauge⟧ 1
  f y := around s x r (i (chart s r B (f x) y))

variable {s r B f x i}

private theorem safe_step
    (hs : s.Small) (hr : 0 < r) (hx : un x ≼⟦s.gauge⟧ 1)
    (hv : un (f x) ≼⟦s.gauge⟧ 1)
    (hB : un B ≼⟦s.gauge⟧ (s r)⁻¹)
    (hi : Good s.gauge ⊤ i 0 1)
    (bound : ∀ y, (step s r B f x i).dom y → un y ≼⟦s.gauge⟧ 1) :
    (step s r B f x i).Safe s (r + r) := by
  rw [← add_zero (r + r)]
  have hr' := add_nonneg hr.le hr.le
  refine Step.safe_of_plots hs 0 _ 0 hr' le_rfl (add_nonneg hr' le_rfl) ?_
    (fun _ _ => chart_stable hB) ?_
  · rw [s.zero]
    exact bound
  intro P _ _ p z hp hd
  rw [s.zero] at hp
  change ∀ y, _ → un (chart s r B (f x) (p y)) ≺⟦s.gauge⟧ 1 at hd
  have hc := (moderate_chart hB hv hp).one hs (fun y hy => (hd y hy).le)
  have hh := hc.post (d := i)
    (hi.shift (by rw [sub_zero]; exact hd z (by rw [sub_self]; trop))) le_top
  change Good _ _ (fun y => x + s r • i (chart s r B (f x) (p y))) z _
  rw [neg_zero, s.zero]
  ujet! [id hh]
  · exact hx
  trop [hs.lt_one hr]

theorem get [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hs : s.Small) (hr : 0 < r)
    (hx : un x ≼⟦s.gauge⟧ 1) (hf : Good s.gauge ⊤ f x 1)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (lower : ∀ v, un v ≼⟦s.gauge⟧ 1 → un (ud f x v) ≺⟦s.gauge⟧ s r →
      un v ≺⟦s.gauge⟧ 1) :
    ∃ o, Opening s f x r o := by
  obtain ⟨B, hleft, hright, hB⟩ := ULower.inverse (A := ufderiv f x) lower hd (s.pos r).ne'
  have hn := normalized_good hs (hs.lt_one hr) hf hx hB hleft
  let := FiniteDimensional.complete ℝ E
  obtain ⟨i, hi⟩ := hn.inverse_id ⟨_, (s.pos 1).ne', hs.tiny⟩ le_top (by trop)
    fun _ _ => by rw [derivative hf hleft, sub_self]; trop
  have he (v : Ul E) (hv : un v ≺⟦s.gauge⟧ 1) :
      un (i v) ≺⟦s.gauge⟧ 1 ∧ normalized s r B f x (i v) = v := by
    have hv' : un (v - normalized s r B f x 0) ≺⟦s.gauge⟧ 1 := by rwa [at_zero, sub_zero]
    simpa only [sub_zero] using And.intro (hi.near hv') (hi.right hv')
  let o := step s r B f x i
  have right {y} (hy : o.dom y) :
      un (o.f y - x) ≺⟦s.gauge⟧ s r ∧ f (o.f y) = y :=
    ⟨around_lt (he _ hy).1, chart_inj (s := s) (r := r) (v := f x) hright (he _ hy).2⟩
  refine ⟨o, safe_step hs hr hx hf.val hB (by simpa only [at_zero] using hi.good) ?_, right, ?_⟩
  · intro y hy
    rw [← (right hy).2]
    exact (hf.shift ((right hy).1.trans (hs.lt_one hr))).val
  intro y hy
  let v := coord s x r y
  have hv : un v ≺⟦s.gauge⟧ 1 := coord_lt hy
  rw [← show around s x r v = y from around_coord ..]
  constructor
  · have := hn.close le_top one_ne_zero (y := v) (by rwa [sub_zero])
    rw [at_zero, sub_zero] at this
    exact this
  · exact congrArg (around s x r) (hi.left (by rwa [sub_zero]))

end Opening
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
