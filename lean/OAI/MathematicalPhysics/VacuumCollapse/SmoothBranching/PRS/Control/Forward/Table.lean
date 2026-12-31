module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Panning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Fast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Coefficient estimates

Pointwise, in arbitrary observing frames, independent of how the
WKB profile is made. See interaction calculation III.G.

We use an abstract quadratic form and a set of fields (`Script`): base,
mean and lifting in an angle variable. For the coefficients, compare
the calibrated linearization of this oscillatory field (`model`) with
a divergence-form equation (`slow`) using the principal symbol on the
mean field and the divergence-form drift from the base linearization.
The **table** is the contrast, dimensionless, multiplied by frequency
over amplitude. To estimate it we use:

* a local observer `Obi` of radius `r`, with a phase choice;
* magnification estimates (`Script.Lamp`) for the mean and base;
* the oscillatory description in that frame (`Script.Bright`), in
  terms of a model harmonic and remainder weights (`Obi.Flash`).

The small parameters are amplitude `a` and `loss` (wavelength over
`r`, which need only be small away from the diffraction core). Implicit
costs are subpowers. All table estimates are on demodulated jets.
We get:

* odd table of size inverse radius, a harmonic (`response`) to
  relative precision loss + amplitude²;
* even table costs amplitude extra as a factor. Its order-zero part
  gains another loss + amplitude². (The whole table needn't have
  that gain: we have used the raw drift.)
* `Bright.cancel`: given negligible angle derivative of the
  residual, we get the crucial cancellation between odd coefficient
  and leading amplitude in the quarter-turn polarization; also
  small transport error for that polarization.

For interaction with a comparison solution we also need the
first-order cost (`bend`) and potential (`toll`) in divergence
form. The latter is itself nearly harmonic. Its harmonic projection
(`song`) lets us exploit frequency gaps without ever needing to
extend the observing phase globally.

We close with some further panning lemmas (including `Veil`)
for changing scales and phases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option genSizeOf false
set_option genInjectivity false

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix Ultra.Grow

section
open SmoothBranching.Extensions
open Ultra Stab.Laser Stab.Laser.Focus WJ _root_.Filter
open scoped Real Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {I : Type} [Fintype I]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "U" => I → ℝ
local notation "lv" => Budget.level 1

structure Script (W : Scale) (F : QForm P I) where
  baseP : Hy (X → P)
  base : Hy (X → U)
  p : Hy (X → P)
  v : Hy (X → U)
  u : Hy (Room → U)

variable {W : Scale} {F : QForm P I}

namespace Script

variable (d : Script W F)

def raw : Hy (X → LC I ℝ) :=
  fun x => (F.form 1).lin (d.baseP x, j2 d.base x)

def mean : Hy (X → LC I ℝ) :=
  fun x => (F.form 1).lin (d.p x, j2 d.v x)

def model : Hy (Room → LC I ℝ) :=
  fun z => (F.form 1).lin (d.p z.1, j2 (freeze d.u z.2) z.1)

def error : Hy (Room → U) :=
  fun z => (F.form W.K⁻¹).resid (d.p z.1, readJet W.K d.u z)

def G : Hy (X → Mat 4 4) := fun x => (d.mean x).a
def G₀ : Hy (X → Mat 4 4) := fun x => (d.raw x).a

section
variable [DecidableEq I]

def drift : Hy (X → Drift I) := tilt d.raw
def slow : Hy (X → LC I ℝ) := divergenceForm d.G d.drift 0

def change : Hy (Room → LC I ℝ) := fun z => d.model z - d.slow z.1

def table : Hy (Room → LC I ℝ) :=
  fun z => (W.K/W.a) • scaleLC W.K⁻¹ (d.change z)

def odd : Hy (Room → LC I ℝ) := oddPart d.table
def even : Hy (Room → LC I ℝ) := evenPart d.table

def bend : Hy (Room → Drift I) := fun z => tilt (freeze d.change z.2) z.1
def toll : Hy (Room → Square I) := fun z => gain (freeze d.change z.2) z.1

def coeff (φ : Hy (X → ℝ)) : Hy (X → U) :=
  fun x => weight F (d.baseP x, d.base x) (grad φ x) 1

end

/-! ## The evaluation argument -/

/-- Argument of the smooth map giving the coefficients or residual. -/
abbrev Arg (P I : Type) := (ℝ × P) × Jet2 (I → ℝ)

def state (q : Arg P I) : P × U := (q.1.2, q.2.1.1)

def read (F : QForm P I) (q : Arg P I) : LC I ℝ :=
  (F.form q.1.1).lin (q.1.2, q.2)

def play (F : QForm P I) (q : Arg P I) : U :=
  (F.form q.1.1).resid (q.1.2, q.2)

def atScale (t : ℝ) (p : X → P) (u : X → U) (x : X) : Arg P I :=
  ((t, p x), scaleJ t (j2 u x))

def bare (t : Hy ℝ) : Hy (X → Arg P I) := atScale t d.baseP d.base
def middle (t : Hy ℝ) : Hy (X → Arg P I) := atScale t d.p d.v
def input : Hy (Room → Arg P I) := fun z => ((W.K⁻¹, d.p z.1), readJet W.K d.u z)
def zeroed (v : P × U) : Arg P I := ((0, v.1), cst v.2)
def seed : Hy (X → Arg P I) := fun x => zeroed (d.baseP x, d.base x)

lemma cd_read {q : Arg P I} (h : F.Smooth (state q)) :
    ContDiffAt ℝ ∞ (read F) q :=
  smooth_lin h contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd

lemma cd_play {q : Arg P I} (h : F.Smooth (state q)) :
    ContDiffAt ℝ ∞ (play F) q :=
  QForm.Smooth.resid h contDiffAt_fst.fst (contDiffAt_fst.snd.prodMk contDiffAt_snd)

lemma rescale {t : ℝ} {p : X → P} {v : X → U} {x : X} (ht : t ≠ 0)
    (h : F.Smooth (p x, v x)) :
    scaleLC t ((F.form 1).lin (p x, j2 v x)) = read F (atScale t p v x) := by
  rw [scale_lin h ht, mul_one]
  rfl

def OpenState (F : QForm P I) (q : Hy (Arg P I)) : Prop :=
  Ev (∀ᶠ y in 𝓝 (state q), F.Smooth y)

namespace OpenState
variable {q : Hy (Arg P I)}

lemma near (h : OpenState F q) :
    Ev (∀ᶠ z in 𝓝 q, F.Smooth (state z)) :=
  h.mono fun h => (continuous_fst.snd.prodMk continuous_snd.fst.fst).continuousAt.eventually h

lemma calm_read (h : OpenState F q) : Calm q (read F) :=
  h.near.mono fun h => h.mono fun _ k => cd_read k
lemma calm_play (h : OpenState F q) : Calm q (play F) :=
  h.near.mono fun h => h.mono fun _ k => cd_play k

lemma neighborhood {r : Hy (Arg P I)} (h : OpenState F q) (n : NearStd 1 q r) :
    Ev (∀ᶠ z in 𝓝 r, F.Smooth (state z)) :=
  n.ev (.const _) (h.near.mono fun h => h.eventually_nhds)

end OpenState

lemma OpenState.germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Hy (Arg P I)} {s : Prop} {b : Budget} {u : Hy (E → Arg P I)} {x : Hy E}
    (h : OpenState F q) (n : Still s b q u x) :
    Ev (∀ᶠ z in 𝓝 x, F.Smooth (state (u z))) := by
  filter_upwards [h.neighborhood n.near, (n.safe.jet 0).cd] with i k e
  exact e.continuousAt.eventually k

end Script

/-! ### Passing to the observing frame -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Tally
variable {s : Prop} {b : Budget} {m : Hy ℝ} {f : Hy (X → E)} {x : Hy X}

lemma gradient (h : JAt s b m f x) : JAt s b m (grad f) x :=
  .pi fun i => h.pd i

lemma hessian (h : JAt s b m f x) : JAt s b m (hess f) x :=
  .pi fun i => .pi fun j => (h.pd j).pd i

lemma two (h : JAt s b m f x) : JAt s b m (j2 f) x :=
  (h.prodMk (gradient h)).prodMk (hessian h)

lemma split_scale {c : Hy ℝ} {g : Hy (X → E)}
    (hc : Ev (c ≠ 0)) (h : JAt s b m (fun y => c • f y - c • g y) x) :
    JAt s b (m * c⁻¹) (fun y => f y - g y) x :=
  divide c hc ((h.mono (by ugrow [hc])).congr (.of_forall (.of_forall fun _ => smul_sub ..)))

end Tally

namespace Obi
variable {o : Obi W} {m : Hy ℝ} {f : Hy (X → E)}

lemma zoom (h : SmoothJetAt W.sub m f o.x) : o.Mag m f :=
  (h.congr_point (o.ok.center.mono Eq.symm)).comp_centered
    (o.ok.offset.congr (o.ok.center.mono fun e => .of_forall fun _ => by rw [e]))

lemma Mag.hessian (h : o.Mag m f) : o.Mag (m*o.r⁻¹*o.r⁻¹) (hess f) := by
  refine .pi fun i => .pi fun j => ?_
  have k : o.Mag (m*o.r⁻¹) (pd j f) := h.gradient.apply j
  exact k.gradient.apply i

lemma Mag.scaled {t : Hy ℝ} (h : o.Mag m f) (ht : t ≲[W.sub] o.r) :
    o.Mag m (fun x => scaleJ t (j2 f x)) :=
  (h.prodMk ((Tally.smul _ h.gradient).mono (by ugrow [ht]))).prodMk
    ((Tally.smul _ h.hessian).mono (by ugrow [ht]))

lemma Mag.scaled_sub {g : Hy (X → E)} {t : Hy ℝ}
    (h : o.Mag m (f-g)) (hg : Ev (ContDiffAt ℝ ∞ g o.x))
    (ht : t ≲[W.sub] o.r) :
    o.Mag m (fun x => scaleJ t (j2 f x) - scaleJ t (j2 g x)) := by
  refine (h.scaled ht).near ?_
  filter_upwards [hg, h.cd] with i hg hfg
  have hf : ContDiffAt ℝ ∞ f o.x :=
    sub_add_cancel f g ▸ hfg.add hg
  have c : (2:ℕ∞ω) ≤ ∞ := by decide
  filter_upwards [(hf.of_le c).eventually (by decide), (hg.of_le c).eventually (by decide)]
    with x hf hg
  rw [j2_sub hf hg, scaleJ_sub]

lemma Mag.grad_gap {g : Hy (X → E)} (h : o.Mag m (f-g))
    (hg : Ev (ContDiffAt ℝ ∞ g o.x)) :
    o.Mag (m*o.r⁻¹) (grad f - grad g) := by
  refine h.gradient.near ?_
  filter_upwards [h.cd, hg] with i h k
  have l : ContDiffAt ℝ ∞ f o.x := sub_add_cancel f g ▸ h.add k
  have c : (1:ℕ∞ω) ≤ ∞ := by decide
  filter_upwards [(l.of_le c).eventually (by decide), (k.of_le c).eventually (by decide)] with x l k
  exact funext fun j => (pd_sub (l.differentiableAt one_ne_zero) (k.differentiableAt one_ne_zero)).symm

lemma Flash.transmit {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {u h : Hy (Room → E)} {v w : Hy (X → E)} {q : Hy E} {g : E → G}
    (k : o.Flash u v h) (a : o.Frame q v) (b : o.Frame q w)
    (c : Calm q g) (d : o.Mag (W.a^2) (fun x => v x - w x)) :
    o.Flash (fun z => g (u z)) (fun x => g (v x)) (fun z => fderiv ℝ g (w z.1) (h z)) := by
  apply (k.through a c).change_model
  intro θ
  have gap : o.Mag (W.a^2) (fun x => fderiv ℝ g (v x) - fderiv ℝ g (w x)) :=
    a.gap b c.derivative d
  exact ((gap.still θ).clm_apply (k.main θ)).mono (by ugrow [o.prices.2.2.1])

end Obi

namespace Script

variable (d : Script W F)

/-- Hypotheses used for both raw and mean coefficients. -/
structure Base (x : Hy X) : Prop where
  base : SmoothJetAt lv 1 d.base x
  param : SmoothJetAt lv 1 d.baseP x
  start : ∃ z : Hy (P × U), NearStd 1 z (d.baseP x, d.base x) ∧ Ev (∀ᶠ y in 𝓝 z, F.Smooth y)

structure Lamp (o : Obi W) : Prop extends d.Base o.x where
  level : lv ≤ W.sub
  range : o.r ≲[lv] 1
  mean_gap : o.Mag (W.a^2) (d.v - d.base)
  param_gap : o.Mag (W.a^2) (d.p - d.baseP)

namespace Base
variable {d} {x : Hy X} (h : d.Base x)
include h

lemma bare {t : Hy ℝ} (ht : t ≲[lv] 1) :
    SmoothJetAt lv 1 (d.bare t) x :=
  (.prodMk (.prodMk (JAt.const ht.abs) h.param)
    ((h.base.prodMk ((Tally.smul _ (Tally.gradient h.base)).mono (by ugrow [ht]))).prodMk
      ((Tally.smul _ (Tally.hessian h.base)).mono (by ugrow [ht]))))

lemma halo {t : Hy ℝ} (ht : t ≲[lv] 1) :
    ∃ q : Hy (Arg P I), OpenState F q ∧ Still True lv q (d.bare t) x := by
  obtain ⟨z, zn, zo⟩ := h.start
  have b := h.bare ht
  obtain ⟨s, ns⟩ := NearStd.of_bounded b.fst.fst.val
  obtain ⟨g, ng⟩ := NearStd.of_bounded b.snd.val
  exact ⟨((s, z.1), (z.2, g.1.2), g.2), zo, le_rfl,
    (ns.prod zn.fst).prod ((zn.snd.prod ng.fst.snd).prod ng.snd), b⟩

lemma raw : SmoothJetAt lv 1 d.raw x := by
  obtain ⟨_, o, n⟩ := h.halo (t := 1) .rfl
  refine (n.through o.calm_read).safe.congr (.of_forall (.of_forall fun y => ?_))
  dsimp only [Script.raw, Script.bare, atScale, read]
  simp only [scaleJ, one_smul, one_pow]

lemma drift [DecidableEq I] : SmoothJetAt lv 1 d.drift x :=
  h.raw.snd.fst.sub ((Tally.gradient h.raw.fst).map (divPrincipal I))

end Base

/-! ## The mean pass, compared at scale r -/

variable {d} {o : Obi W}

open Obi

private lemma ice (W : Scale) : W.a^2 ≺[W.sub] 1 := by ugrow [W.a_sub]

namespace Lamp
variable (h : d.Lamp o)
include h

lemma base_mag : o.Mag 1 d.base := Obi.zoom (h.base.mono_budget h.level)
lemma param_mag : o.Mag 1 d.baseP := Obi.zoom (h.param.mono_budget h.level)
lemma raw_mag : o.Mag 1 d.raw := Obi.zoom (h.toBase.raw.mono_budget h.level)
lemma v_mag : o.Mag 1 d.v :=
  Tally.via (h.mean_gap.mono (ice W).bound) h.base_mag
lemma p_mag : o.Mag 1 d.p :=
  Tally.via (h.param_gap.mono (ice W).bound) h.param_mag

lemma argument_gap {t : Hy ℝ} (ht : t ≲[W.sub] o.r) :
    o.Mag (W.a^2) (fun x => d.middle t x - d.bare t x) := by
  unfold middle bare atScale
  simp only [Prod.mk_sub_mk, sub_self]
  exact .prodMk (.prodMk JAt.zero h.param_gap) (h.mean_gap.scaled_sub h.base.sm ht)

lemma frame {t : Hy ℝ} (ht' : t ≲[lv] 1) (ht : t ≲[W.sub] o.r) :
    ∃ q : Hy (Arg P I), OpenState F q ∧ o.Frame q (d.bare t) ∧ o.Frame q (d.middle t) := by
  obtain ⟨q, a, k⟩ := h.toBase.halo ht'
  have n : o.Frame q (d.bare t) :=
    Frame.init h.level (Obi.zoom (k.safe.mono_budget h.level)) k.near
  exact ⟨q, a, n, n.move (h.argument_gap ht) (ice W)⟩

lemma at_radius :
    o.Mag (W.a^2) (fun y => scaleLC o.r (d.mean y) - scaleLC o.r (d.raw y)) := by
  obtain ⟨_, a, n, m⟩ := h.frame h.range .rfl
  refine (m.gap n a.calm_read (h.argument_gap .rfl)).congr ?_
  filter_upwards [a.germ n, a.germ m, o.ok.pos] with i b c rp
  filter_upwards [b, c] with x b c
  exact congrArg₂ _ (rescale rp.ne' c) (rescale rp.ne' b)

lemma G_gap : o.Mag (W.a^2) (d.G - d.G₀) :=
  h.at_radius.fst

lemma G : o.Mag 1 d.G :=
  Tally.via (h.G_gap.mono (ice W).bound) h.raw_mag.fst

lemma b_gap :
    o.Mag (W.a^2 * o.r⁻¹) (fun x => (d.mean x).b - (d.raw x).b) :=
  Tally.split_scale (o.ok.pos.mono fun h => h.ne') h.at_radius.snd.fst

lemma c_gap :
    o.Mag (W.a^2 * (o.r^2)⁻¹) (fun x => (d.mean x).c - (d.raw x).c) :=
  Tally.split_scale (o.ok.pos.mono fun h => pow_ne_zero _ h.ne') h.at_radius.snd.snd

variable [DecidableEq I]

lemma slow_b_gap :
    o.Mag (W.a^2 * o.r⁻¹) (fun x => (d.slow x).b - (d.raw x).b) := by
  refine ((h.G_gap.grad_gap h.toBase.raw.fst.sm).map (divPrincipal I)).congr
    (.of_forall (.of_forall fun _ => ?_))
  change _ + ((d.raw _).b - _) - (d.raw _).b = _
  dsimp only
  rw [Pi.sub_apply, map_sub, ←add_sub_assoc, sub_right_comm, add_sub_cancel_right]
  rfl

lemma slow_b : o.Mag o.r⁻¹ (fun x => (d.slow x).b) :=
  Tally.via (h.slow_b_gap.mono (by ugrow [(ice W).bound]))
    (h.raw_mag.snd.fst.mono (by ugrow [o.ok.pos, o.ok.cost]))

lemma bias_b : o.Mag (W.a^2 * o.loss) (fun x =>
    (scaleLC W.K⁻¹ (d.mean x)).b - (scaleLC W.K⁻¹ (d.slow x)).b) := by
  have p : o.Mag (W.a^2 * o.r⁻¹) (fun x => (d.mean x).b - (d.slow x).b) := by
    refine (h.b_gap.sub h.slow_b_gap).congr
      (.of_forall (.of_forall fun _ => ?_))
    dsimp
    abel
  exact ((Tally.smul W.K⁻¹ p).mono (by unfold loss; ugrow [])).congr
    (.of_forall (.of_forall fun _ => (smul_sub ..).symm))

lemma bias_c : o.Mag (W.a^2 * o.loss * o.gap) (fun x =>
    (scaleLC W.K⁻¹ (d.mean x)).c - (scaleLC W.K⁻¹ (d.slow x)).c) := by
  have y := Tally.smul (W.K⁻¹^2) h.raw_mag.snd.snd
  refine ((y.mono ?_).add ((Tally.smul (W.K⁻¹^2) h.c_gap).mono ?_)).congr
    (.of_forall (.of_forall fun _ => ?_))
  · ugrow [W.a_pow, o.ok.cost, o.prices]
  · ugrow [o.prices]
  change _ - W.K⁻¹^2 • (0 : Square I) = _ + _
  rw [smul_zero, sub_zero, smul_sub]
  exact (add_sub_cancel ..).symm

lemma bias : o.Mag (W.a^2 * o.loss) (fun x =>
    scaleLC W.K⁻¹ (d.mean x) - scaleLC W.K⁻¹ (d.slow x)) :=
  .prodMk (JAt.zero.congr (.of_forall (.of_forall fun _ => sub_self _)))
    (h.bias_b.prodMk (h.bias_c.mono (by ugrow [o.prices.2.2.2])))

lemma slow_low : o.Mag o.loss (fun x => (scaleLC W.K⁻¹ (d.slow x)).2) :=
  .prodMk ((Tally.smul _ h.slow_b).mono (by unfold loss; ugrow []))
    (JAt.zero.congr (.of_forall (.of_forall fun _ => smul_zero _)))

end Lamp

/-! ## Reference response at zero scale -/

lemma Lamp.seed_gap (h : d.Lamp o) :
    o.Mag (W.a^2) (fun x => d.middle W.K⁻¹ x - d.seed x) := by
  apply Tally.through (h.argument_gap o.ok.normal)
  refine Obi.zoom (o := o) (f := fun x => d.bare W.K⁻¹ x - d.seed x) ?_
  simp only [bare, atScale, seed, zeroed, cst, scaleJ, j2, j1, Prod.mk_sub_mk, sub_zero, sub_self]
  have g := h.base.mono_budget h.level
  refine .prodMk (.prodMk (.const ?_) JAt.zero) (.prodMk (.prodMk JAt.zero
    ((Tally.smul _ (Tally.gradient g)).mono ?_)) ((Tally.smul _ (Tally.hessian g)).mono ?_))
  all_goals ugrow [W.a_pow, W.a_sub]

lemma Lamp.frames (h : d.Lamp o) :
    ∃ q : Hy (Arg P I), OpenState F q ∧ o.Frame q (d.middle W.K⁻¹) ∧ o.Frame q d.seed := by
  obtain ⟨q, a, -, m⟩ := h.frame ((show W.K⁻¹ ≺[W.sub] 1 by ugrow [W.K_sub]).antitone h.level).bound
    o.ok.normal
  exact ⟨q, a, m, m.move (Tally.symm h.seed_gap) (ice W)⟩

end Script

def token (K : ℝ) (φ : X → ℝ) (A : X → E × E) : Room → Jet2 E :=
  fun z => carrier (grad φ z.1) (A z.1) (z.2 + K * φ z.1)

def shift (δ : ℝ) (f : Room → E) : Room → E := fun z => f (z.1, z.2+δ)

lemma spin_shift (δ : ℝ) (f : Room → E) :
    spin (shift δ f) = shift δ (spin f) :=
  funext fun z => deriv_comp_add_const (fun t => f (z.1, t)) δ z.2

lemma leaned_shift (q : X) (δ : ℝ) (f : Room → E) :
    leaned q (shift δ f) = shift δ (leaned q f) := by
  funext z
  rw [leaned, spin_shift, spin_shift]
  rfl

lemma leaned_spin (K : ℝ) (φ : X → ℝ) (A : X → E × E) (z : Room) :
    leaned (grad φ z.1) (spin (solo K φ A)) z =
      carrier (grad φ z.1) (A z.1) (z.2 + K * φ z.1 + π/2) := by
  have h : spin (solo K φ A) = shift (π/2) (solo K φ A) := funext fun z => by
    rw [spin_solo, add_right_comm]
    rfl
  rw [h, leaned_shift, shift, leaned_solo]
  dsimp
  rw [add_right_comm]

namespace Script
open Obi

variable (d : Script W F)

def impulse (_ : Script W F) (φ : Hy (X → ℝ)) (A : Hy (X → U × U)) : Hy (Room → Arg P I) :=
  fun z => (0, token W.K φ A z)

def response (φ : Hy (X → ℝ)) (A : Hy (X → U × U)) : Hy (Room → LC I ℝ) :=
  fun z => fderiv ℝ (read F) (d.seed z.1) (d.impulse φ A z)

structure Bright (o : Obi W) (A : Hy (X → U × U)) : Prop extends d.Lamp o where
  flash : o.Flash d.u d.v (solo W.K o.φ A)

namespace Bright
variable {d} {o : Obi W} {A : Hy (X → (I → ℝ) × (I → ℝ))} (h : d.Bright o A)
include h

lemma input_flash :
    o.Flash d.input (d.middle W.K⁻¹) (d.impulse o.φ A) := by
  have k := h.flash.read h.toLamp.v_mag
  simp_rw [leaned_solo] at k
  exact k.pair_shift (fun x => (W.K⁻¹, d.p x))

lemma setup :
    ∃ q : Hy (Arg P I), OpenState F q ∧ o.Frame q (d.middle W.K⁻¹) ∧ o.Frame q d.seed ∧
      ∀ θ : Hy ℝ, o.SetUp q θ d.input := by
  obtain ⟨q, a, m, s⟩ := h.toLamp.frames
  exact ⟨q, a, m, s, h.input_flash.setup m⟩

lemma error (θ : Hy ℝ) : o.Pan θ 1 d.error := by
  obtain ⟨_, a, -, -, k⟩ := h.setup
  exact ((k θ).through a.calm_play).safe

lemma neighborhood (θ : Hy ℝ) :
    Ev (∀ᶠ z in 𝓝 (o.x, θ), F.Smooth (state (d.input z))) := by
  obtain ⟨_, a, -, -, k⟩ := h.setup
  filter_upwards [a.neighborhood (k θ).on, (k θ).pan.cd] with i e s
  exact s.continuousAt.eventually e

lemma model_eq (θ : Hy ℝ) :
    Ev ((fun z => scaleLC W.K⁻¹ (d.model z)) =ᶠ[𝓝 (o.x, θ)] fun z => read F (d.input z)) := by
  filter_upwards [h.neighborhood θ, W.K_pos] with i n pos
  exact n.mono fun _ g => rescale (inv_ne_zero pos.ne') g

lemma model_flash :
    o.Flash (fun z => scaleLC W.K⁻¹ (d.model z)) (fun x => scaleLC W.K⁻¹ (d.mean x))
      (d.response o.φ A) := by
  obtain ⟨_, a, m, s, -⟩ := h.setup
  have t := h.input_flash.transmit m s a.calm_read h.toLamp.seed_gap
  refine t.change_germ h.model_eq ?_
  filter_upwards [a.neighborhood m.on, m.mag.cd, W.K_pos] with i n c pos
  exact (c.continuousAt.eventually n).mono fun _ g => rescale (inv_ne_zero pos.ne') g

end Bright

variable [DecidableEq I]

lemma table_eq [UIdx] (z : Room) :
    d.table z = (W.K/W.a) • (scaleLC W.K⁻¹ (d.model z) - scaleLC W.K⁻¹ (d.slow z.1)) := by
  rw [table, change, scaleLC_sub]

lemma odd_eq [UIdx] (z : Room) :
    d.odd z = (W.K/W.a) • oddPart (fun y => scaleLC W.K⁻¹ (d.model y)) z := by
  rw [odd, oddPart, table_eq, table_eq]
  have c : (flip z).1 = z.1 := rfl
  rw [←smul_sub, c, sub_sub_sub_cancel_right, smul_comm]
  rfl

lemma even_eq [UIdx] (z : Room) :
    d.even z = (W.K/W.a) • (evenPart (fun y => scaleLC W.K⁻¹ (d.model y)) z -
      scaleLC W.K⁻¹ (d.slow z.1)) := by
  rw [even, evenPart, table_eq, table_eq]
  have c : (flip z).1 = z.1 := rfl
  rw [c, ←smul_add, smul_comm, sub_add_sub_comm, ←two_smul ℝ,
    smul_sub (1/2:ℝ), smul_smul, div_mul_cancel₀ _ (by norm_num), one_smul]
  rfl

namespace Bright

variable {d} {o : Obi W} {A : Hy (X → (I → ℝ) × (I → ℝ))} (h : d.Bright o A)
include h

lemma odd_response (θ : Hy ℝ) :
    o.Pan θ (o.gap / o.r) (fun z => d.odd z - d.response o.φ A z) := by
  refine (((h.model_flash.odd θ).times (W.K/W.a)).lower (by ugrow [o.prices])).joint ?_
  filter_upwards [W.K_pos, W.a_pos] with i k a
  exact .of_forall fun z => by
    dsimp
    rw [odd_eq, smul_sub, smul_smul,
      show W.K/W.a*(W.a/W.K)=1 by field_simp, one_smul]

lemma odd (θ : Hy ℝ) : o.Pan θ o.r⁻¹ d.odd :=
  Tally.via ((h.odd_response θ).mono (by ugrow [o.prices.2.2.2])) (h.model_flash.main θ)

private lemma even_raw (θ : Hy ℝ) :
    o.Pan θ (W.a * o.gap / o.r)
      (fun z => d.even z -
        (W.K/W.a) • (scaleLC W.K⁻¹ (d.mean z.1) - scaleLC W.K⁻¹ (d.slow z.1))) := by
  refine (((h.model_flash.even θ).times (W.K/W.a)).lower (by ugrow [o.prices])).joint ?_
  exact .of_forall (.of_forall fun z => by
    dsimp
    rw [even_eq, ←smul_sub, sub_sub_sub_cancel_right])

lemma even (θ : Hy ℝ) : o.Pan θ (W.a/o.r) d.even :=
  Tally.via ((h.even_raw θ).mono (by ugrow [o.prices.2.2.2]))
    (((h.toLamp.bias.still θ).times _).mono (by ugrow [o.prices]))

lemma even_c (θ : Hy ℝ) :
    o.Pan θ (W.a * o.gap / o.r) (fun z => (d.even z).c) :=
  Tally.via (h.even_raw θ).snd.snd
    (((h.toLamp.bias_c.still θ).times _).mono (by ugrow [o.prices]))

lemma table (θ : Hy ℝ) : o.Pan θ o.r⁻¹ d.table :=
  (((h.even θ).lower (by ugrow [W.a_sub])).plus (h.odd θ)).joint
    (.of_forall (.of_forall fun _ => (split_half ..).symm))

lemma defect (θ : Hy ℝ) :
    o.Pan θ ((W.a+o.loss) / o.r) (fun z => d.table z - d.response o.φ A z) := by
  have s : o.gap ≲[W.sub] W.a+o.loss := by
    unfold gap loss
    ugrow [W.a_pos, W.K_pos, W.a_sub, o.ok.pos]
  have t : W.a ≲[W.sub] W.a+o.loss := by unfold loss; ugrow [W.a_pos, W.K_pos, o.ok.pos]
  refine (((h.even θ).lower (by ugrow [t])).plus
    ((h.odd_response θ).lower (by ugrow [s]))).joint ?_
  exact .of_forall (.of_forall fun _ => by
    dsimp only [Script.even, Script.odd]
    rw [←add_sub_assoc, split_half])

/-! ## Cancellation -/

omit [DecidableEq I] in
lemma u (θ : Hy ℝ) : o.Pan θ 1 d.u :=
  h.flash.whole h.toLamp.v_mag θ

lemma spin_eq (θ : Hy ℝ) :
    Ev (spin d.error (o.x, θ) =
      (scaleLC W.K⁻¹ (d.slow o.x) + (W.a/W.K) • d.table (o.x, θ)).resid
        (readJet W.K (spin d.u) (o.x, θ))) := by
  filter_upwards [h.model_eq θ, h.neighborhood θ, (h.u θ).cd, W.K_pos, W.a_pos] with i m n s k a
  have me := m.self_of_nhds
  dsimp only at me
  rw [table_eq, smul_smul, show W.a/W.K*(W.K/W.a) = 1 by field_simp, one_smul,
    add_sub_cancel, me]
  let F₁ := F.form W.K⁻¹
  let j := readJet W.K d.u (o.x, θ)
  have u : F₁.smoothAt (d.p o.x, j.1.1) := n.self_of_nhds.form _
  let z := (d.p o.x, j)
  change _ = (F₁.lin z).resid _
  have r : HasDerivAt (fun t => (d.p o.x, readJet W.K d.u (o.x, t)))
      (0, readJet W.K (spin d.u) (o.x, θ)) θ :=
    (hasDerivAt_const _ _).prodMk (readJet_angle W.K s)
  rw [Form.smoothAt.lin_resid u]
  exact (((u.resid (z := z)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    θ (f := fun t => (d.p o.x, readJet W.K d.u (o.x, t))) r).deriv

lemma cancel {θ : Hy ℝ}
    (hs : symb (d.G o.x) (grad o.φ o.x) ≲[W.sub] o.loss)
    (hsample : ∀ t : Hy ℝ, ‖spin d.error (o.x, t)‖ ≺[W.poly] 1) :
    ‖(d.odd (o.x, θ)).resid
      (carrier (grad o.φ o.x) (A o.x) (θ + W.K * o.φ o.x + π/2))‖ ≲[W.sub] o.gap / o.r^2 ∧
    ‖(scaleLC W.K⁻¹ (d.slow o.x)).resid (readJet W.K (spin (solo W.K o.φ A)) (o.x, θ))‖ ≲[W.sub]
      o.loss * o.gap / o.r := by
  have negligible (t : Hy ℝ) :=
    (Budget.Bound.norm_ev_eq ((h.spin_eq t).mono fun e => e.symm)).trans_strict (hsample t)
  have k := h.flash.cancel h.toLamp.v_mag (l := scaleLC W.K⁻¹ (d.slow o.x))
    h.toLamp.G.value h.toLamp.slow_low.value hs (h.even θ).value (h.odd θ).value (θ := θ)
  simp only [Script.even, Script.odd, split_half, split_turn] at k
  obtain ⟨h₁, h₂⟩ := k (negligible θ) (negligible (θ+π))
  exact ⟨(Budget.Bound.norm_ev_eq (.of_forall (congrArg _
    (leaned_spin _ _ _ (o.x, θ)).symm))).trans h₁, h₂⟩

end Bright

/-! ## First harmonic and interaction potential -/

private lemma line {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f : E → G} (hf : ContDiffAt ℝ ∞ f x) (y : E) :
    HasDerivAt (fun t : ℝ => f (x + t • y)) (fderiv ℝ f x y) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have d := (hf.differentiableAt (by decide)).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt 0 (f := fun t : ℝ => x + t • y) (by simpa using d) h

private lemma read_lead {z : P × U} (h : F.Smooth z) (j : Jet2 U) :
    fderiv ℝ (read F) (zeroed z) (0, j) = lead F z (Jet1.ident 0) 1 j := by
  refine (line (cd_read h) (0, j)).unique ?_
  refine (line (smooth_op (b := Focus.flat z (Jet1.ident 0) 1) h) (0, j)).congr_of_eventuallyEq
    (.of_forall fun t => ?_)
  simp only [zeroed, read, Focus.flat, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, op]
  rw [← Jet2.ident, Jet2.comp_ident, LC.push_ident, one_smul]

omit [DecidableEq I] in
lemma response_shift (φ : Hy (X → ℝ)) (A : Hy (X → U × U)) [UIdx] (x : X) (θ δ : ℝ) :
    d.response φ A (x, θ+δ) =
      wavelet (d.response φ A (x, θ), d.response φ A (x, θ+π/2)) δ := by
  simp only [response, impulse, token]
  rw [add_right_comm θ δ, carrier_shift, add_right_comm θ (π/2)]
  simp only [wavelet, ← map_add, ← map_smul, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]

lemma response_c (φ : Hy (X → ℝ)) (A : Hy (X → U × U)) [UIdx] {x : X}
    (h : F.Smooth (d.baseP x, d.base x)) (θ : ℝ) (v : U) :
    (d.response φ A (x, θ)).c *ᵥ v =
      (d.coeff φ x ⬝ᵥ v) • wavelet (A x) (θ + W.K * φ x) := by
  simp only [response, seed, impulse, token]
  rw [read_lead h, lead_c h, Jet1.jac_ident, Matrix.transpose_one, Matrix.one_mulVec]
  rfl

omit [DecidableEq I] in
lemma response_zero (φ : Hy (X → ℝ)) (A : Hy (X → U × U)) [UIdx] {x : X}
    (h : A x = 0) (θ : ℝ) :
    d.response φ A (x, θ) = 0 := by
  simp only [response, impulse, token, h, carrier_zero]
  exact map_zero _

variable {d} {o : Obi W}

omit [DecidableEq I] in
lemma Base.regular {x : Hy X} (h : d.Base x) :
    Ev (F.Smooth (d.baseP x, d.base x)) := by
  obtain ⟨_, n, a⟩ := h.start
  exact n.ev (.const _) a

lemma Lamp.coeff (h : d.Lamp o) :
    o.Mag 1 (d.coeff o.φ) := by
  obtain ⟨z, n, a⟩ := h.start
  have c : Calm z F.a := a.mono fun e => e.mono fun _ j => j.1
  have f : o.Frame z (fun y => (d.baseP y, d.base y)) :=
    Frame.init h.level (h.param_mag.prodMk h.base_mag) n
  have g : o.Mag 1 (fun y => fderiv ℝ F.a (d.baseP y, d.base y)) := f.slope c
  have p : o.Mag 1 (grad o.φ) := o.ok.slope
  unfold Script.coeff weight
  simp only [one_mul]
  refine .pi fun i => ?_
  fjgrow [g, p]

end Script

/-! ## Through two divergences -/

def miss (δ : ℝ) (f : Room → E) (z : Room) : E :=
  f (z.1, z.2+δ) - wavelet (f z, f (z.1, z.2+π/2)) δ

namespace Obi

def tollError (o : Obi W) : Hy ℝ := W.a + o.loss

structure Chime (o : Obi W) (m : Hy ℝ) (f : Hy (Room → E)) : Prop where
  pan (θ : Hy ℝ) : o.Pan θ m f
  harmony (θ δ : Hy ℝ) : o.Pan θ (m * o.tollError) (miss δ f)

namespace Chime

variable {o : Obi W} {m n : Hy ℝ} {f g : Hy (Room → E)}
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma lower (h : o.Chime m f) (b : m ≲[W.sub] n) : o.Chime n f :=
  ⟨fun θ => (h.pan θ).lower b, fun θ δ => (h.harmony θ δ).lower (b.mul .rfl)⟩

lemma minus (h : o.Chime m f) (k : o.Chime m g) :
    o.Chime m (fun z => f z - g z) where
  pan θ := (h.pan θ).minus (k.pan θ)
  harmony θ δ :=
    ((h.harmony θ δ).minus (k.harmony θ δ)).joint (.of_forall (.of_forall fun _ => by
      simp only [miss, wavelet, smul_sub]; abel))

lemma congr (h : o.Chime m f) (e : Ev (g = f)) : o.Chime m g where
  pan θ := (h.pan θ).joint (e.mono fun e => by rw [e])
  harmony θ δ := (h.harmony θ δ).joint (e.mono fun e => by rw [e])

lemma times (c : Hy ℝ) (h : o.Chime m f) :
    o.Chime (c*m) (fun z => c • f z) where
  pan θ := (h.pan θ).times _
  harmony θ δ :=
    (((h.harmony θ δ).times c).lower (by ugrow [])).joint (.of_forall (.of_forall fun _ => by
      dsimp only [miss, wavelet]; rw [smul_sub, smul_add]
      rw [smul_comm _ c, smul_comm (Real.sin _) c]))

lemma map (L : E →L[ℝ] G) (h : o.Chime m f) :
    o.Chime m (fun z => L (f z)) where
  pan θ := (h.pan θ).map L
  harmony θ δ :=
    ((h.harmony θ δ).map L).congr (.of_forall (.of_forall fun _ => by
      simp only [miss, wavelet, map_sub, map_add, map_smul]))

private lemma near_diff {f : Room → E} {z : Room} (h : ContDiffAt ℝ ∞ f z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (freeze f y.2) y.1 := by
  filter_upwards [(h.of_le (m := 1) (by decide)).eventually (by decide)] with y h
  exact (freeze_cd h).differentiableAt one_ne_zero

lemma gradient (h : o.Chime m f) :
    o.Chime (m*W.K) (fun z => grad (freeze f z.2) z.1) where
  pan θ := (h.pan θ).gradient .rfl o.inv
  harmony θ δ := by
    refine (((h.harmony θ δ).gradient .rfl o.inv).lower (by ugrow [])).joint ?_
    filter_upwards [(h.pan θ).cd, (h.pan (θ+δ)).cd, (h.pan (θ+π/2)).cd] with i p q r
    have t (s : ℝ) : Tendsto (fun z => (z.1, z.2+s)) (𝓝 (o.x, θ)) (𝓝 (o.x, θ+s)) :=
      (continuous_fst.prodMk (continuous_snd.add continuous_const)).tendsto _
    filter_upwards [near_diff p, (t δ).eventually (near_diff q), (t (π/2)).eventually (near_diff r)]
      with z p q r
    funext j
    change _ = pd j (freeze f (z.2+δ) -
      (Real.cos δ • freeze f z.2 + Real.sin δ • freeze f (z.2+π/2))) _
    have c := p.const_smul (Real.cos δ)
    have s := r.const_smul (Real.sin δ)
    rw [pd_sub q (c.add s), pd_add c s, pd_const_smul, pd_const_smul]
    rfl

lemma of_approximation
    (p : ∀ θ : Hy ℝ, o.Pan θ m f)
    (a : ∀ θ : Hy ℝ, o.Pan θ (m * o.tollError) (fun z => f z - g z))
    (law : Ev (∀ z δ, g (z.1, z.2+δ) = wavelet (g z, g (z.1, z.2+π/2)) δ)) :
    o.Chime m f := by
  refine ⟨p, fun θ δ => ?_⟩
  have w := sj_wavelet ((a θ).prodMk ((a (θ+π/2)).shift (π/2))) (θ := fun _ => δ)
    (by simp only [sub_self]; exact JAt.zero)
  refine (((a (θ+δ)).shift δ).sub w).congr (law.mono fun law => .of_forall fun z => ?_)
  dsimp only [miss]
  rw [law]
  simp only [wavelet, smul_sub]
  abel

end Chime
end Obi

namespace Script

variable [DecidableEq I] (d : Script W F)

lemma change_c [UIdx] (z : Room) (k : 0 < W.K) (a : 0 < W.a) :
    (d.change z).c = (W.a * W.K) • (d.table z).c := by
  change _ = _ • (W.K/W.a) • W.K⁻¹^2 • (d.change z).c
  rw [smul_smul, smul_smul, show W.a * W.K * (W.K/W.a) * W.K⁻¹^2 = 1 by field_simp, one_smul]

namespace Bright

open Obi

variable {d} {o : Obi W} {A : Hy (X → (I → ℝ) × (I → ℝ))} (h : d.Bright o A)
include h

lemma chime : o.Chime o.r⁻¹ d.table :=
  Chime.of_approximation h.table (fun θ => (h.defect θ).lower
    (by unfold tollError; ugrow [])) (.of_forall fun _ _ => response_shift ..)

lemma change_a : o.Chime (W.a * o.loss) (fun z => (d.change z).a) := by
  have x : o.Chime o.r⁻¹ (fun z => (d.table z).a) :=
    h.chime.map (.fst ..)
  refine ((x.times (W.a/W.K)).lower (by unfold loss; ugrow [])).congr ?_
  filter_upwards [W.a_pos, W.K_pos] with i a k
  funext z
  change _ = _ • (W.K/W.a) • (d.change z).a
  rw [smul_smul, show W.a/W.K*(W.K/W.a)=1 by field_simp, one_smul]

lemma change_b : o.Chime (W.a/o.r) (fun z => (d.change z).b) := by
  have x : o.Chime o.r⁻¹ (fun z => (d.table z).b) :=
    (h.chime.map (.snd ..)).map (.fst ..)
  refine ((x.times W.a).lower (by ugrow [])).congr ?_
  filter_upwards [W.a_pos, W.K_pos] with i a k
  funext z
  change _ = _ • (W.K/W.a) • W.K⁻¹ • (d.change z).b
  rw [smul_smul, smul_smul, show W.a*(W.K/W.a)*W.K⁻¹=1 by field_simp, one_smul]

lemma bend : o.Chime (W.a/o.r) d.bend :=
  h.change_b.minus
    ((h.change_a.gradient.map (divPrincipal I)).lower
      (by unfold loss; ugrow []))

lemma toll : o.Chime (W.a * W.K / o.r) d.toll := by
  have x : o.Chime o.r⁻¹ (fun z => (d.table z).c) :=
    (h.chime.map (.snd ..)).map (.snd ..)
  have y : o.Chime (W.a * W.K / o.r) (fun z => (d.change z).c) :=
    ((x.times (W.a*W.K)).lower (by ugrow [])).congr
      ((W.K_pos.and W.a_pos).mono fun r => funext fun _ => d.change_c _ r.1 r.2)
  exact y.minus ((h.bend.gradient.map divFlux).lower (by ugrow []))

end Bright
end Script

/-! ## First-harmonic projection -/

open _root_.Set MeasureTheory

local notation "cycle" => 2 * π

def probe (f : Room → E) (z : Room) (δ t : ℝ) : E :=
  wavelet (f (z.1, z.2+t), f (z.1, z.2+t+π/2)) (-t+δ)

/-- The song exactly in tune. Probe and average; this doesn't require
choosing a phase globally. -/
def tune (f : Room → E) (z : Room) : E :=
  (2*π)⁻¹ • ∫ t in (0:ℝ)..cycle, probe f z 0 t

section
variable {f : Room → E} {z : Room}

private lemma tune_shift (p : ∀ θ, f (z.1, θ+cycle) = f (z.1, θ)) (δ : ℝ) :
    tune f (z.1, z.2+δ) = (2*π)⁻¹ • ∫ t in (0:ℝ)..cycle, probe f z δ t := by
  have w : Function.Periodic (probe f z δ) cycle := by
    intro t
    simp only [probe, ← add_assoc]
    rw [p, add_right_comm _ (2*π) (π/2), p,
      show -(t+cycle)+δ = -t+δ-cycle by ring]
    simp only [wavelet, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have u (t : ℝ) : probe f (z.1, z.2+δ) 0 t = probe f z δ (δ+t) := by
    simp only [probe, add_assoc, add_zero, neg_add_rev, neg_add_cancel]
  simp_rw [tune, u]
  rw [intervalIntegral.integral_comp_add_left, add_zero, w.intervalIntegral_add_eq _ 0, zero_add]

private lemma probe_cont (c : Continuous (fun θ => f (z.1, θ))) (δ : ℝ) :
    Continuous (probe f z δ) :=
  ((Real.continuous_cos.comp (continuous_id.neg.add continuous_const)).smul
    (c.comp (continuous_const.add continuous_id))).add
    ((Real.continuous_sin.comp (continuous_id.neg.add continuous_const)).smul
      (c.comp ((continuous_const.add continuous_id).add continuous_const)))

lemma tune_harmonic (c : Continuous (fun θ => f (z.1, θ)))
    (p : ∀ θ, f (z.1, θ+cycle) = f (z.1, θ)) (δ : ℝ) :
    tune f (z.1, z.2+δ) = wavelet (tune f z, tune f (z.1, z.2+π/2)) δ := by
  have u (t : ℝ) :
      probe f z δ t = Real.cos δ • probe f z 0 t + Real.sin δ • probe f z (π/2) t := by
    rw [probe, wavelet_shift, probe, add_zero]
    rfl
  rw [tune_shift p, tune_shift p]
  simp_rw [u]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_smul, intervalIntegral.integral_smul,
    smul_add, smul_comm _ (Real.cos _), smul_comm _ (Real.sin _)]
  · rfl
  all_goals exact (continuous_const.smul (probe_cont c _)).intervalIntegrable ..

lemma tune_zero (p : ∀ θ, f (z.1, θ) = f z) : tune f z = 0 := by
  have c : Continuous (fun θ => f (z.1, θ)) := by simp_rw [p]; exact continuous_const
  have h := tune_harmonic c (fun θ => (p _).trans (p θ).symm) π
  rw [show tune f (z.1, z.2+π) = tune f z by simp only [tune, probe, p]] at h
  have h' : tune f z = -tune f z := by simpa [wavelet] using h
  have : (2:ℝ) • tune f z = 0 := by rwa [two_smul, add_eq_zero_iff_eq_neg]
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

lemma tune_error [CompleteSpace E] {m : ℝ} (c : Continuous (fun θ => f (z.1, θ)))
    (h : ∀ t, ‖miss (-t) f (z.1, z.2+t)‖ ≤ m) :
    ‖f z - tune f z‖ ≤ m := by
  have p : 0 < cycle := by positivity
  have h' (t : ℝ) : ‖f z - probe f z 0 t‖ ≤ m := by
    simpa only [miss, probe, add_neg_cancel_right, add_zero] using h t
  have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := cycle)
    (fun t _ => h' t)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((probe_cont c 0).intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
      abs_of_pos p] at k
  apply le_of_mul_le_mul_right _ p
  rwa [mul_comm, ← Real.norm_of_nonneg p.le, ←norm_smul, Real.norm_of_nonneg p.le,
    smul_sub, tune, smul_smul, mul_inv_cancel₀ p.ne', one_smul]
end

lemma offset_jet {b : Budget} {x : Hy E} : SmoothJetAt b 1 (fun y => y-x) x :=
  (JAt.comp_add_left (-x) (JAt.id (by simp only [neg_add_cancel, norm_zero]; ugrow []))).congr
    (.of_forall (.of_forall fun y => sub_eq_neg_add ..))

namespace Obi

variable {o : Obi W} {m : Hy ℝ} {f : Hy (Room → E)}

private lemma probe_jet (h : ∀ θ : Hy ℝ, o.Pan θ m f) (θ t : Hy ℝ) :
    SmoothJetAt W.sub m (fun z => probe f (o.scene θ z.1) 0 z.2) (0, t) := by
  have a : SmoothJetAt W.sub 1 (fun z : Room × ℝ => (z.1, z.2-t)) (0, t) :=
    offset_jet.congr (.of_forall (.of_forall fun _ => Prod.ext (sub_zero _).symm rfl))
  have k (δ : Hy ℝ) :
      SmoothJetAt W.sub m (fun z => f ((o.scene θ z.1).1, (o.scene θ z.1).2+z.2+δ)) (0, t) := by
    refine ((a.fst.fst.prodMk (a.fst.snd.add a.snd)).comp_left
      ((h (θ+t+δ)).congr_point (.of_forall (by intro i; simp; rfl)))).congr
        (.of_forall (.of_forall fun z => ?_))
    exact congrArg f (Prod.ext rfl (by dsimp [scene]; abel))
  have j := k 0
  simp only [add_zero] at j
  unfold probe
  refine sj_wavelet (θ := fun z : Room × ℝ => -z.2+0) (j.prodMk (k (π/2)))
    (a.snd.neg.congr (.of_forall (.of_forall fun _ => ?_)))
  dsimp
  abel

lemma pan_tune (h : ∀ θ : Hy ℝ, o.Pan θ m f) (θ : Hy ℝ) : o.Pan θ m (tune f) := by
  let K := Icc 0 cycle
  have hi : SmoothJetAt W.sub (m * volume.real K)
      (fun z => ∫ t in K, probe f (o.scene θ z) 0 t) 0 := by
    refine ⟨AllJetAt.setIntegral_compact (.of_forall (by intro i; exact isCompact_Icc))
      (fun t _ => (probe_jet h θ t).jet), fun _ => ?_⟩
    have s : Ev (∀ t, ContDiffAt ℝ ∞ (fun z => probe f (o.scene θ z.1) 0 z.2) (0, t)) :=
      ev_forall.mpr fun t => (probe_jet h θ t).sm
    exact s.mono fun s => contDiffAt_setIntegral_compact isCompact_Icc
      (fun t _ => s t) (by decide)
  refine ((Tally.smul (2*π)⁻¹ hi).mono (by ugrow [])).congr (.of_forall (.of_forall fun z => ?_))
  dsimp only [K]
  rw [tune, intervalIntegral.integral_of_le (by positivity), ←integral_Icc_eq_integral_Ioc]

lemma angle_cd (h : ∀ θ : Hy ℝ, o.Pan θ m f) :
    Ev (Continuous (fun θ => f (o.x, θ))) := by
  have : Ev (∀ θ, ContDiffAt ℝ ∞ f (o.x, θ)) := ev_forall.mpr fun θ => (h θ).cd
  exact this.mono fun e => continuous_iff_continuousAt.2 fun θ =>
    (e θ).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

lemma Chime.tune_gap [CompleteSpace E] (h : o.Chime m f) (θ : Hy ℝ) :
    ‖f (o.x, θ) - tune f (o.x, θ)‖ ≲[W.sub] m * o.tollError := by
  obtain ⟨C, k, s, u⟩ := W.sub.uniform (fun _ => True)
    (fun t => ‖miss (-t) f (o.x, θ+t)‖) (fun _ => m * o.tollError)
    (fun t _ => (h.harmony (θ+t) (-t)).value)
  refine ⟨C, k, s, ?_⟩
  filter_upwards [u, angle_cd h.pan] with i u c
  simp only [abs_norm] at *
  exact tune_error c (fun t => u t trivial)

end Obi

namespace Script
variable (d : Script W F)

section
variable [UIdx] {x : X} {θ η : ℝ} (h : freeze d.u θ =ᶠ[𝓝 x] freeze d.u η)
include h

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma error_same : d.error (x, θ) = d.error (x, η) := by
  dsimp only [error, readJet]
  rw [j2_congr h]

variable [DecidableEq I]

lemma change_same : d.change (x, θ) = d.change (x, η) := by
  dsimp only [change, model]
  rw [j2_congr h]

lemma table_same : d.table (x, θ) = d.table (x, η) := by
  rw [table, table, d.change_same h]

lemma toll_same : d.toll (x, θ) = d.toll (x, η) := by
  have e : freeze d.change θ =ᶠ[𝓝 x] freeze d.change η :=
    h.eventually_nhds.mono fun _ e => d.change_same e
  have b : tilt (freeze d.change θ) =ᶠ[𝓝 x] tilt (freeze d.change η) :=
    e.eventually_nhds.mono fun _ => tilt_congr
  dsimp only [toll, gain, flux]
  rw [grad_congr b, e.self_of_nhds]

end

variable [DecidableEq I]

def song : Hy (Room → Square I) := tune d.toll

lemma parity [UIdx] {x : X}
    (h : ∀ᶠ y in 𝓝 x, ∀ θ, d.u (y, θ+cycle) = d.u (y, θ)) (θ : ℝ) :
    d.odd (x, θ+π) = -d.odd (x, θ) ∧ d.even (x, θ+π) = d.even (x, θ) :=
  parity_half (p := (x, θ)) (d.table_same (h.mono fun _ e => e θ))

lemma silent [UIdx] {x : X}
    (h : ∀ᶠ y in 𝓝 x, ∀ θ, d.u (y, θ) = d.v y) (θ : ℝ) :
    d.odd (x, θ) = 0 ∧ d.song (x, θ) = 0 := by
  have e (θ η : ℝ) : freeze d.u θ =ᶠ[𝓝 x] freeze d.u η :=
    h.mono fun _ p => (p θ).trans (p η).symm
  constructor
  · dsimp only [odd, oddPart, flip]
    rw [d.table_same (e θ (θ+π)), sub_self, smul_zero]
  · exact tune_zero fun η => d.toll_same (e η θ)

namespace Bright

open Obi
variable {d} {o : Obi W} {A : Hy (X → (I → ℝ) × (I → ℝ))} (h : d.Bright o A)
include h

lemma song (θ : Hy ℝ) :
    o.Pan θ (W.a * W.K / o.r) d.song :=
  pan_tune h.toll.pan θ

lemma harmonic
    (p : Ev (∀ᶠ y in 𝓝 o.x, ∀ θ, d.u (y, θ+cycle) = d.u (y, θ))) :
    Ev (∀ θ δ, d.song (o.x, θ+δ) = wavelet (d.song (o.x, θ), d.song (o.x, θ+π/2)) δ) := by
  filter_upwards [p, angle_cd h.toll.pan] with i e c θ δ
  exact tune_harmonic (z := (o.x, θ)) c (fun t => d.toll_same (e.mono fun _ p => p t)) δ

end Bright
end Script

/-! ## Undoing the magnification -/

lemma Tally.of_pd_step {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : Budget} {m : Hy ℝ} {k : ℕ} {x : Hy (ι → ℝ)} {f : Hy ((ι → ℝ) → E)}
    (hc : Ev (ContDiffAt ℝ (k+1) f x)) (hv : ‖f x‖ ≲[b] m)
    (hp : ∀ i : ι, JetAt b k m (pd i f) x) : JetAt b (k+1) m f x := by
  have s (Z : Finset ι) : (∑ i ∈ Z, jnorm k (pd i f) x) ≲[b] m := by
    induction Z using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; ugrow []
    | insert i _ he ih => simp only [Finset.sum_insert he]; exact (hp i).bound.add ih
  refine .of_bound (hv.max (s Finset.univ)) ?_
  filter_upwards [hc] with _ h
  exact ⟨by simpa using h, jnorm_succ_le_of_pd fun i => h.pd i le_rfl⟩

lemma Obi.Pan.unfreeze {o : Obi W} {θ m : Hy ℝ} {f : Hy (Room → E)} (h : o.Pan θ m f) :
    SmoothJetAt W.poly m (freeze f θ) o.x := by
  refine ⟨fun j => ?_, fun _ => h.cd.mono fun c => freeze_cd c⟩
  induction j generalizing f m with
  | zero =>
    exact .of_order_zero (h.cd.mono fun c => (freeze_cd c).of_le (by decide)) (h.value.mono W.sub_le)
  | succ j ih =>
    refine Tally.of_pd_step ?_ (h.value.mono W.sub_le)
      (fun i => (ih (h.pd .rfl o.inv i)).mono (by ugrow [W.K_poly]))
    exact h.cd.mono fun c => (freeze_cd c).of_le
      (by simp)

lemma Obi.Mag.unzoom {o : Obi W} {m : Hy ℝ} {g : Hy (X → E)} (h : o.Mag m g) :
    SmoothJetAt W.poly m g o.x :=
  (h.still 0).unfreeze

/-! ## Returning to physical values

We permit the profile and parameters to match actual data only up
to negligible errors. Here we compare the calibrated coefficient
and residual of the model with those for such actual data.
-/

def Gone (W : Scale) (x : Hy X) (f : Hy (X → E)) : Prop :=
  ∃ m : Hy ℝ, m ≺[W.poly] 1 ∧ AllJetAt W.poly m f x

lemma Gone.of {x : Hy X} {f : Hy (X → E)}
    (h : ∀ k : ℕ, Ev (ContDiffAt ℝ k f x) ∧ jnorm k f x ≺[W.poly] 1) :
    Gone W x f := by
  obtain ⟨n, u, t⟩ := overspill
    (fun k => W.K ^ (k:ℝ) * |jnorm k f x| < |1|)
    (fun k => W.huge.strict_poly_iff.mp (h k).2 k (.const (k : ℝ)))
  refine ⟨jnorm n f x, W.huge.strict_poly_iff.mpr fun d hd => ?_, fun k => ?_⟩
  · obtain ⟨a, e⟩ := std_zero_iff.mp hd
    obtain ⟨k, hk⟩ := exists_nat_gt a
    filter_upwards [e, W.huge.one_lt, t, u.eventually (eventually_ge_atTop k)] with _ e h t g
    rw [e]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h.le ?_)
      (abs_nonneg _)) t
    exact hk.le.trans (by exact_mod_cast g)
  · refine ⟨(h k).1, .of_abs_le ?_⟩
    filter_upwards [u.eventually (eventually_ge_atTop k)] with _ g
    rw [abs_of_nonneg (jnorm_nonneg ..), abs_of_nonneg (jnorm_nonneg ..)]
    exact jnorm_mono g

namespace Gone
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {x : Hy X} {f g : Hy (X → E)}

lemma value (h : Gone W x f) : ‖f x‖ ≺[W.poly] 1 := by
  obtain ⟨_, s, j⟩ := h
  exact j.val.trans_strict s

lemma two {g : Hy (X → G)} (h : Gone W x f) (k : Gone W x g) :
    ∃ m : Hy ℝ, m ≺[W.poly] 1 ∧ JAt False W.poly m f x ∧ JAt False W.poly m g x := by
  obtain ⟨a, s, i⟩ := h
  obtain ⟨b, t, j⟩ := k
  exact ⟨|a|+|b|, by ugrow [s, t], ⟨i.mono (by ugrow []), False.elim⟩, ⟨j.mono (by ugrow []), False.elim⟩⟩

lemma congr (h : Gone W x f) (e : Ev (g =ᶠ[𝓝 x] f)) : Gone W x g := by
  obtain ⟨_, s, i⟩ := h
  exact ⟨_, s, i.congr e⟩

lemma symm (h : Gone W x (f-g)) : Gone W x (g-f) := by
  obtain ⟨_, s, i⟩ := h
  exact ⟨_, s, i.neg.congr (.of_forall (.of_forall fun _ => (neg_sub ..).symm))⟩

lemma trans {k : Hy (X → E)} (h : Gone W x (f-g)) (j : Gone W x (g-k)) :
    Gone W x (f-k) := by
  obtain ⟨_, s, i, j⟩ := h.two j
  exact ⟨_, s, (Tally.through i j).jet⟩

private lemma restore {f : Hy (X → LC I ℝ)} (h : Gone W x (fun y => scaleLC W.K⁻¹ (f y))) :
    Gone W x f := by
  obtain ⟨m, s, j⟩ := h
  refine ⟨_, s, j.fst.prodMk (AllJetAt.prodMk ?_ ?_)⟩
  · refine (((j.snd.fst.const_smul W.K_poly.1).mono (by ugrow [])).congr ?_)
    filter_upwards [W.K_pos] with _ k
    exact .of_forall fun _ => (smul_inv_smul₀ k.ne' _).symm
  · refine (((j.snd.snd.const_smul (W.Kpow_poly 2).1).mono (by ugrow [])).congr ?_)
    filter_upwards [W.K_pos] with _ k
    exact .of_forall fun _ => by
      dsimp only [scaleLC]
      rw [inv_pow, smul_inv_smul₀ (pow_ne_zero _ k.ne')]

end Gone

namespace Script
variable {d : Script W F} {o : Obi W} {A : Hy (X → (I → ℝ) × (I → ℝ))}
variable {p : Hy (X → P)} {u : Hy (X → (I → ℝ))}

private lemma Bright.arguments (h : d.Bright o A)
    (hp : Gone W o.x (p-d.p)) (hu : Gone W o.x (u-freeze d.u 0)) :
    Gone W o.x (atScale W.K⁻¹ p u - freeze d.input 0) := by
  obtain ⟨m, s, i, j⟩ := hp.two hu
  refine ⟨_, s, ?_⟩
  have b : JAt False W.poly m (fun x => scaleJ W.K⁻¹ (j2 (u-freeze d.u 0) x)) o.x := by
    unfold scaleJ
    have r := Tally.two j
    exact (r.fst.fst.prodMk ((Tally.smul _ r.fst.snd).mono (by ugrow [W.K_poly]))).prodMk
      ((Tally.smul _ r.snd).mono (by ugrow [W.K_poly]))
  refine (((JAt.zero (F := ℝ)).prodMk i).prodMk b).jet.congr ?_
  filter_upwards [(h.u 0).unfreeze.sm, (j.jet 2).cd] with _ c k
  have t := c.of_le (m := 2) (by decide)
  have r : ContDiffAt ℝ 2 u o.x := sub_add_cancel u (freeze d.u 0) ▸ k.add t
  filter_upwards [r.eventually (by decide), t.eventually (by decide)] with x r t
  rw [j2_sub r t, scaleJ_sub]
  simp only [atScale, Pi.sub_apply, freeze, input, Prod.mk_sub_mk, sub_self]
  rfl

lemma Bright.matching (h : d.Bright o A)
    (hp : Gone W o.x (p-d.p)) (hu : Gone W o.x (u-freeze d.u 0))
    (he : Ev ((F.form 1).resid (p o.x, j2 u o.x) = 0)) :
    Gone W o.x ((fun x => (F.form 1).lin (p x, j2 u x)) - freeze d.model 0) ∧
    ‖d.error (o.x, 0)‖ ≺[W.poly] 1 := by
  obtain ⟨m, s, j⟩ := h.arguments hp hu
  obtain ⟨q, e, -, -, k⟩ := h.setup
  have n : Still False W.poly q (freeze d.input 0) o.x :=
    ⟨h.level.trans W.sub_le, (k 0).on, ⟨(k 0).pan.unfreeze.jet, False.elim⟩⟩
  have J : JAt False W.poly m (fun x => atScale W.K⁻¹ p u x - freeze d.input 0 x) o.x :=
    ⟨j, False.elim⟩
  have t := n.move J s
  constructor
  · apply Gone.restore
    refine ⟨_, s, (t.gap n e.calm_read J).jet.congr ?_⟩
    filter_upwards [e.germ t, e.germ n, W.K_pos] with _ a b K
    filter_upwards [a, b] with x a b
    rw [Pi.sub_apply, scaleLC_sub]
    exact congrArg₂ _ (rescale (inv_ne_zero K.ne') a) (rescale (inv_ne_zero K.ne') b)
  · refine Budget.Bound.trans_strict (.of_ev_eq ?_)
      ((t.gap n e.calm_play J).val.trans_strict s)
    filter_upwards [he] with _ c
    have a := F.scale_resid W.K⁻¹ 1 (p o.x) (j2 u o.x)
    rw [mul_one, c, smul_zero] at a
    change play F (atScale W.K⁻¹ p u o.x) = 0 at a
    rw [a, zero_sub, norm_neg]
    rfl

end Script

end

/-!
# Changing scales and phases

In addition to observations normalized to a physical reference phase
(`Obi`) we allow arbitrary demodulations. The charts can zoom in
beyond the wavelength. Used for instance in getting arbitrary-order
jet bounds for odd profiles on fine scales, in the parity argument.

* `Obi.Closer`: zoom in, potentially changing phase, for crude
  bounds at width ≥ order K⁻². This is also panning at a new
  scale (K²) and allows differentiating the profiles.
* `Orbit`: anisotropic zooming in radar coordinates, with radial
  reference phase (`Hue`). Can zoom in further, changing phase
  to radar time (`Orbit.closer`); and control rotations.
-/

open Ultra Stab.Laser Stab.Laser.Focus WJ Filter
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {W : Scale} {b : Budget} {m n : Hy ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Jet bound on a demodulated profile in some observation chart. -/
def Veil (b : Budget) (σ : Hy (X → X)) (q : Hy (X → ℝ)) (m : Hy ℝ) (f : Hy (Room → E)) :
    Prop :=
  ∀ θ : Hy ℝ,
    SmoothJetAt b m (fun y : Room => f (σ y.1, θ + y.2 - q y.1)) 0

variable {f : Hy (Room → E)} {σ : Hy (X → X)} {q : Hy (X → ℝ)}

lemma Obi.veil_iff {o : Obi W} (hq : Ev (q =ᶠ[𝓝 0] fun y => W.K * o.φ (o.σ y))) :
    Veil W.sub o.σ q m f ↔ ∀ θ : Hy ℝ, o.Pan θ m f := by
  constructor
  · intro h θ
    refine (h (θ + W.K * o.φ o.x)).congr ?_
    filter_upwards [hq] with i e
    filter_upwards [((continuous_fst.tendsto (0 : Room)).eventually e)] with y e
    refine congrArg f (Prod.ext rfl ?_)
    dsimp only [scene]
    rw [e]
    ring
  · intro h θ
    refine (h (θ - W.K * o.φ o.x)).congr ?_
    filter_upwards [hq] with i e
    filter_upwards [((continuous_fst.tendsto (0 : Room)).eventually e)] with y e
    refine congrArg f (Prod.ext rfl ?_)
    dsimp only [scene]
    rw [e]
    ring

namespace Veil

lemma mono (h : Veil b σ q m f) (e : m ≲[b] n) : Veil b σ q n f :=
  fun θ => (h θ).mono e

lemma replace {g : Hy (Room → E)} {x : Hy X} (h : Veil b σ q m f)
    (t : Ev (Tendsto σ (𝓝 0) (𝓝 x)))
    (e : Ev (∀ᶠ y in 𝓝 x, ∀ θ, g (y,θ) = f (y,θ))) :
    Veil b σ q m g := by
  intro θ
  refine (h θ).congr ?_
  filter_upwards [t,e] with i t e
  exact ((t.comp (continuous_fst.tendsto (0 : Room))).eventually e).mono fun _ p => p _

lemma along {g : Hy (F → X)} {z : Hy F} {a : Hy (F → ℝ)}
    (h : Veil b σ q m f)
    (hc : Ev (g z = 0)) (hg : SmoothJetAt b 1 g z)
    (ha : SmoothJetAt b 1 (fun y => a y - a z) z) :
    SmoothJetAt b m (fun y => f (σ (g y), a y - q (g y))) z := by
  have c : Ev ((0 : Room) = (g z, a z - a z)) :=
    hc.mono fun e => Prod.ext e.symm (sub_self _).symm
  refine ((hg.prodMk ha).comp_left ((h (a z)).congr_point c)).congr ?_
  exact .of_forall (.of_forall fun _ => by simp only [add_sub_cancel])

lemma trim {g τ : Hy (X → X)} {p : Hy (X → ℝ)}
    (h : Veil b σ q m f) (hc : Ev (g 0 = 0)) (hg : SmoothJetAt b 1 g 0)
    (e : Ev (τ =ᶠ[𝓝 0] σ ∘ g))
    (hp : SmoothJetAt b 1 (fun y => q (g y) - p y - (q (g 0) - p 0)) 0) :
    Veil b τ p m f := by
  intro θ
  have id := (sj_id_zero Room).mono_budget (Budget.base_le b)
  refine (h.along (a := fun y : Room => θ + y.2 + (q (g y.1) - p y.1)) hc
    (id.fst.comp_left hg) ?_).congr ?_
  · refine (id.snd.add (id.fst.comp_left hp)).congr ?_
    exact .of_forall (.of_forall fun _ => by dsimp; ring)
  · filter_upwards [e] with i e
    exact ((continuous_fst.tendsto (0 : Room)).eventually e).mono fun _ e =>
      congrArg f (Prod.ext e (by dsimp; ring))

lemma still {g : Hy (X → E)} (h : SmoothJetAt b m (g ∘ σ) 0) :
    Veil b σ q m (fun y => g y.1) :=
  fun _ => (((sj_id_zero Room).mono_budget (Budget.base_le b)).fst.comp_left h)

lemma of_turn {v : Hy (X → E × E)}
    (h : SmoothJetAt b m (fun y =>
      (wavelet (v (σ y)) (-q y), wavelet (v (σ y)) (-q y + π/2))) 0) :
    Veil b σ q m (fun y => wavelet (v y.1) y.2) := by
  intro θ
  have id := (sj_id_zero Room).mono_budget (Budget.base_le b)
  refine (sj_wavelet (θ := fun y => θ + y.2) (id.fst.comp_left h) ?_).congr ?_
  · refine id.snd.congr ?_
    exact .of_forall (.of_forall fun _ => by dsimp; ring)
  · exact .of_forall (.of_forall fun _ => by
      dsimp only
      rw [← wavelet_shift, sub_eq_neg_add])

lemma swap {p : Hy (X → ℝ)}
    (hp : SmoothJetAt b 1 (fun y => q y - p y - (q 0 - p 0)) 0) :
    Veil b σ p m f ↔ Veil b σ q m f := by
  have i := (sj_id_zero X).mono_budget (Budget.base_le b)
  constructor
  · intro a
    refine a.trim (g := id) (.of_forall rfl) i (.of_forall (.refl _ _)) (hp.neg.congr ?_)
    exact .of_forall (.of_forall fun _ => by dsimp only [id]; abel)
  · exact fun a => a.trim (g := id) (.of_forall rfl) i (.of_forall (.refl _ _)) hp

end Veil

lemma Tally.pay_comp {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {u : Hy (E → F)} {v : Hy (F → G)} {x : Hy E}
    (hv : SmoothJetAt b m v 0) (hu : SmoothJetAt b n u x)
    (hz : Ev (u x = 0)) (hn : n ≲[b] 1) :
    SmoothJetAt b (m*n) (fun t => v (u t) - v 0) x := by
  refine ⟨.comp_sub (hu.sub .zero).jet (hu.mono hn).jet .zero (fun z h => (hv.congr_point ?_).jet),
    fun _ => ?_⟩
  · filter_upwards [hz, h] with i e h
    exact Eq.symm (by simpa [e] using h)
  · filter_upwards [hv.sm, hu.sm, hz] with i a b e
    rw [← e] at a
    exact (a.comp _ b).sub contDiffAt_const

lemma h_pay (W : Scale) : Ev (0 < h W) ∧ W.K⁻¹ ≺[W.sub] h W ∧ h W ≺[W.sub] 1 := by
  unfold h
  ugrow [W.a_pos, W.K_pos, W.a_sub, W.a_pow]

private lemma sq_facts (W : Scale) :
    Huge 0 (W.K^2) ∧ Budget.poly 0 (W.K^2) = W.poly ∧ Budget.subpow 0 (W.K^2) = W.sub :=
  W.huge.scale_eq (by ugrow [W.K_pos]) (by ugrow [W.K_sub]) (by ugrow [W.K_poly])

private def squared (W : Scale) : Scale := ⟨W.K^2, (sq_facts W).1⟩

private lemma square_budget (W : Scale) : (squared W).sub = W.sub := (sq_facts W).2.2
private lemma square_poly (W : Scale) : (squared W).poly = W.poly := (sq_facts W).2.1

namespace Obi

variable {o : Obi W}

/-! ## A closer look -/

def load (o : Obi W) : Hy (X → ℝ) := fun y => W.K * o.φ (o.σ y)

-- Use explicit widths h and r for the fine chart.

def closerZoom (W : Scale) (r : Hy ℝ) : Hy (X → X) := Focus.zoom (h W) r 0

structure Closer (o : Obi W) (r : Hy ℝ) (τ : Hy (X → X)) (p : Hy (X → ℝ)) : Prop where
  pos : Ev (0 < r)
  lower : o.r⁻¹ ≲[W.sub] W.K^2 * r
  upper : r ≲[W.sub] h W
  chart : Ev (τ = o.σ ∘ closerZoom W r)
  shift :
    let δ : Hy (X → ℝ) := o.load ∘ closerZoom W r - p
    SmoothJetAt W.sub 1 (fun y => δ y - δ 0) 0

variable {r : Hy ℝ} {τ : Hy (X → X)} {p : Hy (X → ℝ)}

private lemma close_zero : Ev (closerZoom W r 0 = 0) :=
  .of_forall (zoom_zero ..)

namespace Closer

variable (k : o.Closer r τ p)
include k

private lemma small : SmoothJetAt W.sub (h W) (closerZoom W r) 0 :=
  (Magnify.centered 0 .rfl k.upper).congr
    (.of_forall (.of_forall fun _ => (sub_zero _).symm))

private lemma reduce : SmoothJetAt W.sub 1 (closerZoom W r) 0 :=
  k.small.mono (h_pay W).2.2.bound

lemma offset : SmoothJetAt W.sub (h W) (fun y => τ y - o.x) 0 := by
  refine ((Tally.pay_comp o.ok.offset k.small close_zero (h_pay W).2.2.bound).mono
    (by ugrow [])).congr ?_
  filter_upwards [k.chart,o.ok.center] with i e c
  exact .of_forall fun _ => by simp only [e,Function.comp_apply,c,sub_self,sub_zero]

lemma center : Ev (τ 0 = o.x) := by
  filter_upwards [k.chart,o.ok.center] with i e c
  rw [e,Function.comp_apply]
  exact (congrArg o.σ (zoom_zero ..)).trans c

lemma mag {u : Hy (X → E)} (hu : o.Mag m u) :
    SmoothJetAt W.sub m (u ∘ τ) 0 :=
  (k.reduce.comp_left (hu.congr_point (close_zero.mono Eq.symm))).congr
    (k.chart.mono fun e => by rw [e]; exact .refl _ _)

lemma veil (hu : ∀ θ : Hy ℝ, o.Pan θ m f) : Veil W.sub τ p m f :=
  ((Obi.veil_iff (q := o.load) (.of_forall (.refl _ _))).mpr hu).trim close_zero k.reduce
    (k.chart.mono fun e => by rw [e]) k.shift

lemma tendsto : Ev (Tendsto τ (𝓝 0) (𝓝 o.x)) := by
  filter_upwards [k.offset.sm,k.center] with i t c
  rw [← c]
  have d : ContinuousAt τ 0 := by
    simpa only [sub_add_cancel] using (t.add (contDiffAt_const (c := o.x))).continuousAt
  exact d

omit k in
private lemma component {s r : ℝ} {β : X → X} {x : X}
    (hβ : DifferentiableAt ℝ β x) (i j : Fin 4) :
    grad (unzoom s r 0 ∘ β) x i j = (factor s r j)⁻¹ • grad β x i j := by
  have d := ((cd_unzoom (n := 1) s r 0).differentiable one_ne_zero (β x)).comp x hβ
  change pd i (unzoom s r 0 ∘ β) x j = (factor s r j)⁻¹ • pd i β x j
  have e : (fun y => (unzoom s r 0 ∘ β) y j) = (factor s r j)⁻¹ • fun y => β y j := by
    funext y
    rw [Function.comp_apply, unzoom_apply, Pi.zero_apply, sub_zero, div_eq_inv_mul]
    rfl
  rw [← pd_apply d, ← pd_apply hβ, e, pd_const_smul]

private lemma scaled (j : Fin 4) :
    (factor (h W) r j)⁻¹ * o.r⁻¹ ≲[W.sub] W.K^2 := by
  have z : r ≲[W.sub] factor (h W) r j := by
    cases j using Fin.cases with
    | zero => simpa [factor] using k.upper
    | succ j => simp [factor]; exact .rfl
  ugrow [z,k.lower]

private lemma inverse :
    SmoothJetAt W.sub (W.K^2) (grad (unzoom (h W) r 0 ∘ o.β) ∘ τ) 0 := by
  have b := k.mag o.ok.inv
  refine .pi fun i => .pi fun j => ?_
  let c : Hy ℝ := (factor (h W) r j)⁻¹
  have hc : SmoothJetAt W.sub c (fun _ : X => c) 0 := by fjgrow []
  refine ((hc.smul ((b.apply i).apply j)).mono (k.scaled j)).congr ?_
  filter_upwards [k.tendsto,o.ok.smooth] with idx t hβ
  filter_upwards [t.eventually ((hβ.of_le (m := 1) (by decide)).eventually (by decide))]
    with y d
  exact component (d.differentiableAt one_ne_zero) i j

private def lens : Obi (squared W) where
  x := o.x
  r := (W.K^2)⁻¹
  σ := τ
  β := unzoom (h W) r 0 ∘ o.β
  φ := fun x => W.K⁻¹ • o.φ x
  ok := {
    pos := by ugrow [W.K_pos]
    cost := by rw [square_budget]; ugrow [W.K_sub]
    normal := .rfl
    center := k.center
    left := by
      filter_upwards [k.chart,o.ok.left,k.reduce.sm,close_zero,k.pos,(h_pay W).1] with i e f s c r t
      rw [e]
      have td := s.continuousAt.tendsto
      rw [c] at td
      exact (td.eventually f).mono fun y eq =>
        (congrArg (unzoom (h W) _ 0) eq).trans (unzoom_zoom t.ne' r.ne' ..)
    right := by
      filter_upwards [k.chart,o.ok.right,k.pos,(h_pay W).1] with i e f r t
      rw [e]
      exact f.mono fun y eq =>
        (congrArg o.σ (zoom_unzoom t.ne' r.ne' ..)).trans eq
    smooth := o.ok.smooth.mono fun d =>
      (cd_unzoom ..).comp_contDiffAt _ d
    offset := by
      rw [square_budget]
      exact k.offset.mono (h_pay W).2.2.bound
    inv := by
      rw [square_budget]
      simpa only [inv_inv] using k.inverse
    phase := o.ok.phase.mono fun d => d.const_smul _
    slope := by
      rw [square_budget]
      have s := k.mag o.ok.slope
      have d : SmoothJetAt W.sub 1 (fun y => W.K⁻¹ • (grad o.φ ∘ τ) y) 0 := by
        fjgrow [s,W.K_sub]
      exact d.congr (.of_forall (.of_forall fun _ => grad_const_smul ..))
  }

private lemma equivalence :
    Veil W.sub τ p m f ↔ ∀ θ : Hy ℝ, k.lens.Pan θ m f := by
  rw [Veil.swap k.shift, ← square_budget]
  refine Obi.veil_iff (o := k.lens) (f := f) ?_
  filter_upwards [k.chart,W.K_pos] with i e z
  refine .of_forall fun y => ?_
  change W.K * o.φ (o.σ _) = W.K^2 * (W.K⁻¹ * o.φ (τ y))
  rw [e,Function.comp_apply]
  field_simp

lemma cd (hu : Veil W.sub τ p m f) (θ : Hy ℝ) :
    Ev (ContDiffAt ℝ ∞ f (o.x,θ)) :=
  (k.equivalence.mp hu θ).cd

lemma freeze_poly (hu : Veil W.sub τ p m f) (θ : Hy ℝ) :
    SmoothJetAt W.poly m (freeze f θ) o.x := by
  rw [← square_poly]
  exact (k.equivalence.mp hu θ).unfreeze

lemma jet (hu : Veil W.sub τ p m f) :
    Veil W.sub τ p (m * W.K^4) (fun z => j2 (freeze f z.2) z.1) := by
  have g : Veil W.sub τ p (m*(W.K^2)) (fun z => grad (freeze f z.2) z.1) :=
    k.equivalence.mpr fun θ => (k.equivalence.mp hu θ).gradient .rfl k.lens.inv
  have h : Veil W.sub τ p (m*(W.K^2)*(W.K^2)) (fun z => hess (freeze f z.2) z.1) :=
    k.equivalence.mpr fun θ => (k.equivalence.mp hu θ).hess .rfl k.lens.inv
  exact fun θ => (((hu θ).mono (by ugrow [W.K_sub])).prodMk
    ((g θ).mono (by ugrow [W.K_sub]))).prodMk ((h θ).mono (by ugrow []))

end Closer
end Obi

/-! ## Radial phases -/

variable {y : Hy X} {μ : Hy (X → ℝ)}

def Hue (W : Scale) (y : Hy X) (μ : Hy (X → ℝ)) : Prop :=
  Ev (μ =ᶠ[𝓝 y] fun z => z 0) ∨ ∃ i : Bool,
    Ev (μ =ᶠ[𝓝 y] cone i) ∧ W.K⁻¹ ≲[W.sub] radius y

namespace Hue

private lemma positive (h : W.K⁻¹ ≲[W.sub] radius y) : Ev (0 < radius y) := by
  ugrow [h, W.K_pos, (show Ev (0 ≤ radius y) from .of_forall (radius_nonneg _))]

lemma rotation (c : Hue W y μ) (i j : Fin 3) :
    Ev (DifferentiableAt ℝ μ y ∧ rot i j μ y = 0) := by
  rcases c with e | ⟨a,e,h⟩
  · filter_upwards [e] with _ e
    refine ⟨((differentiable_apply _).differentiableAt).congr_of_eventuallyEq e, ?_⟩
    rw [rot_congr i j e]
    simp [rot,pd_proj, Ne.symm (Fin.succ_ne_zero _)]
  · filter_upwards [e,positive h] with _ e p
    exact ⟨((cd_cone p (n := 1) a).differentiableAt one_ne_zero).congr_of_eventuallyEq e,
      (rot_congr i j e).trans (rot_cone ..)⟩

lemma tick (c : Hue W y μ) :
    Ev (∀ᶠ z in 𝓝 y, sp z = sp y → μ z = μ y + z 0 - y 0) := by
  rcases c with e | ⟨a,e,_⟩
  · filter_upwards [e] with _ e
    exact e.mono fun z eq _ => by rw [eq,e.self_of_nhds]; ring
  · filter_upwards [e] with _ e
    exact e.mono fun z eq hz => by
      rw [eq,e.self_of_nhds]
      unfold cone radius
      rw [hz]
      ring

private lemma radius_zoom {r : Hy ℝ} (t : Hy ℝ) (hp : Ev (0 < radius y))
    (hr : r ≲[b] radius y) :
    SmoothJetAt b r (fun v => radius (zoom t r y v) - radius y) 0 := by
  have d := (sj_id_zero X).mono_budget (Budget.base_le b)
  have u : SmoothJetAt b (r / radius y) (fun v : X => (r / radius y) • v) 0 := by
    fjgrow [d]
  refine ((Tally.pay_comp (mag_radius 1 hp .rfl) u (.of_forall (smul_zero _)) (by ugrow [hr])).mono
    (by ugrow [])).congr ?_
  filter_upwards [hp] with _ p
  refine .of_forall fun v => ?_
  dsimp only
  rw [zoom_zero]
  congr 1
  unfold radius
  rw [sp_zoom, sp_zoom, sp_smul, smul_smul]
  unfold radius at p
  rw [mul_div_cancel₀ _ p.ne']

lemma spatial {r : Hy ℝ} (c : Hue W y μ) (t : Hy ℝ) (hr : r ≲[W.sub] W.K⁻¹) :
    Magnify W.sub t r y 1
      (fun z => W.K*μ z - W.K*z 0 - (W.K*μ y - W.K*y 0)) := by
  rcases c with e | ⟨a,e,h⟩
  · refine Magnify.local_eq (u := fun _ => 0) .zero ?_
    filter_upwards [e] with _ e
    exact e.mono fun z eq => by dsimp only; rw [eq,e.self_of_nhds]; ring
  · have h' : Magnify W.sub t r y 1 (fun z => W.K * sign a * (radius z - radius y)) :=
      ((JAt.const (show ‖W.K * sign a‖ ≲[W.sub] W.K by ugrow [])).mul
        (radius_zoom t (positive h) (hr.trans h))).mono (by ugrow [hr])
    refine h'.local_eq ?_
    filter_upwards [e] with _ e
    exact e.mono fun z eq => by dsimp only; rw [eq,e.self_of_nhds]; unfold cone; ring

end Hue

/-! ## The radar zoom and fine chart -/

def fine (W : Scale) (y : Hy X) : Hy (X → X) :=
  zoom (h W) (W.K^2)⁻¹ y

def beat (W : Scale) (y : Hy X) : Hy (X → ℝ) :=
  fun v => W.K * fine W y v 0

structure Orbit (o : Obi W) (χ : Hy (X → X)) (y : Hy X) : Prop where
  chart : Ev (o.σ = χ ∘ zoom 1 (rr W.K y) y)
  r : Ev (o.r = rr W.K y)
  hue : Hue W y (o.φ ∘ χ)

namespace Orbit

variable {o : Obi W} {χ : Hy (X → X)} (k : Orbit o χ y)
include k

omit k in
private lemma zoom_zoom :
    Ev (fine W y = zoom 1 (rr W.K y) y ∘ Obi.closerZoom W ((W.K^2)⁻¹ / rr W.K y)) := by
  filter_upwards [rr_ne W y] with _ p
  funext v i
  unfold fine Obi.closerZoom
  rw [Function.comp_apply, zoom_apply, zoom_apply, zoom_apply, Pi.zero_apply, zero_add]
  cases i using Fin.cases with
  | zero => simp [factor]
  | succ j =>
    rw [← mul_assoc]
    simp [factor,mul_div_cancel₀ _ p]

lemma closer : o.Closer ((W.K^2)⁻¹ / rr W.K y) (χ ∘ fine W y) (beat W y) := by
  have g : Ev (χ ∘ fine W y = o.σ ∘ Obi.closerZoom W ((W.K^2)⁻¹ / rr W.K y)) := by
    filter_upwards [k.chart,zoom_zoom (W := W) (y := y)] with _ e z
    rw [e,z]
    rfl
  refine ⟨by ugrow [W.K_pos,rr_size W y], by ugrow [k.r,W.K_pos],
    by ugrow [W.K_pos,rr_size W y,h_pay W],g,?_⟩
  dsimp only
  refine (k.hue.spatial (r := (W.K^2)⁻¹) (h W) (by ugrow [W.K_sub])).congr ?_
  filter_upwards [g] with _ e
  have a (v : X) : χ (fine W y v) = o.σ (Obi.closerZoom W ((W.K^2)⁻¹ / rr W.K y) v) :=
    congrFun e _
  refine .of_forall fun v => ?_
  dsimp only [Obi.load, Function.comp, Pi.sub_apply]
  rw [← a, ← a]
  unfold beat fine
  rw [zoom_zero]

lemma center : Ev (χ y = o.x) := by
  filter_upwards [k.chart,o.ok.center] with _ e c
  rwa [e,Function.comp_apply,zoom_zero] at c

lemma spin_mag (hu : ∀ θ : Hy ℝ, o.Pan θ m f) (θ : Hy ℝ) :
    Magnify W.sub 1 (rr W.K y) y m
      (fun z => f (χ z, θ - W.K * (o.φ (χ z) - o.φ (χ y)))) := by
  refine ((((sj_id_zero X).mono_budget (Budget.base_le _)).prodMk .zero).comp_left (hu θ)).congr ?_
  filter_upwards [k.chart,k.center] with _ e c
  exact .of_forall (by simp [Obi.scene,e,c])

omit k in
private lemma sync {χ : X → X} {f : Room → E} {y : X} {μ : X → ℝ} {θ : ℝ}
    (i j : Fin 3)
    (c : DifferentiableAt ℝ χ y) (d : DifferentiableAt ℝ f (χ y,θ))
    (b : DifferentiableAt ℝ μ y) (r : rot i j μ y = 0) (z : μ y = θ) :
    rot i j (freeze f θ ∘ χ) y = rot i j (fun z => f (χ z, μ z)) y := by
  subst θ
  have t := differentiableAt_const (μ y) (x := y) (𝕜 := ℝ)
  have eq : rot i j (fun z => (χ z, μ y)) y = rot i j (fun z => (χ z, μ z)) y := by
    unfold rot
    simp only [pd_prodMk c t, pd_prodMk c b, pd_const, Prod.smul_mk, smul_zero, Prod.mk_sub_mk,
      sub_self]
    exact Prod.ext rfl r.symm
  refine (rot_comp i j (f := fun z => (χ z, μ y)) d (c.prodMk t)).trans ?_
  rw [eq]
  exact (rot_comp i j (f := fun z => (χ z, μ z)) d (c.prodMk b)).symm

lemma smooth : Ev (ContDiffAt ℝ ∞ χ y) := by
  filter_upwards [k.chart,o.smooth,rr_ne W y] with _ e s p
  have z : unzoom 1 (rr W.K y) y y = 0 := by
    simpa only [zoom_zero] using (unzoom_zoom one_ne_zero p y 0)
  rw [← z] at s
  refine (s.comp y (cd_unzoom ..).contDiffAt).congr_of_eventuallyEq (.of_forall fun _ => ?_)
  rw [e, Function.comp_apply, Function.comp_apply, zoom_unzoom one_ne_zero p]

omit k in
lemma mag_rot {u : Hy (X → E)} (hu : Magnify W.sub 1 (rr W.K y) y m u) (i j : Fin 3) :
    ‖rot i j u y‖ ≲[W.sub] m := by
  have e (i : Fin 3) : y i.succ ≲[W.sub] rr W.K y := by
    change sp y i ≲[W.sub] rr W.K y
    vgrow [size_radius y, rr_size W y, W.K_pos]
  have d := hu.dx (.of_forall one_ne_zero) (rr_ne W y)
  unfold rot
  vgrow [e i,e j,(d i).value,(d j).value]

lemma rotate (hu : ∀ θ : Hy ℝ, o.Pan θ m f) (θ : Hy ℝ) (i j : Fin 3) :
    ‖rot i j (freeze f θ ∘ χ) y‖ ≲[W.sub] m := by
  have e : Ev (rot i j (freeze f θ ∘ χ) y =
      rot i j (fun z => f (χ z, θ - W.K * (o.φ (χ z) - o.φ (χ y)))) y) := by
    filter_upwards [k.smooth,(hu θ).cd,k.center,k.hue.rotation i j] with _ s d c h
    rw [← c] at d
    let g := fun t => θ - W.K * (t - o.φ (χ y))
    have dg : Differentiable ℝ g := by unfold g; fun_prop
    refine sync i j (μ := g ∘ o.φ ∘ χ) (s.differentiableAt (by decide))
      (d.differentiableAt (by decide)) ((dg _).comp y h.1) ?_ (by simp [g])
    rw [rot_comp i j (dg _) h.1,h.2,map_zero]
  vgrow [e, mag_rot (k.spin_mag hu θ) i j]

end Orbit

/-! ## Fine chart without radar -/

def plain (W : Scale) (x : Hy X) : Hy (X → X) :=
  zoom (h W) (h W) x

def beam (W : Scale) (x : Hy X) (φ : Hy (X → ℝ)) : Hy (X → ℝ) :=
  fun v => W.K * φ (plain W x v)

lemma Obi.plain_closer {o : Obi W} (hx : Ev (o.σ = fun v => o.x + v)) :
    o.Closer (h W) (plain W o.x) (beam W o.x o.φ) := by
  have e : Ev (plain W o.x = o.σ ∘ Obi.closerZoom W (h W)) := by
    filter_upwards [hx] with _ e
    rw [e]
    ext v
    simp [plain, Obi.closerZoom, Focus.zoom]
  refine ⟨(h_pay W).1, by ugrow [h_pay W,W.K_pos,o.inv],.rfl,e,?_⟩
  dsimp only
  refine JAt.zero.congr ?_
  filter_upwards [e] with _ e
  refine .of_forall fun _ => ?_
  dsimp only [Pi.sub_apply,beam]
  rw [e]
  simp [Obi.load]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
