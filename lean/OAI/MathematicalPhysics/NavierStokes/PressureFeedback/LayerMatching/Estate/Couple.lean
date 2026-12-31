module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.PicardRelabeling
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.ColorAlgebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
import OAI.Analysis.AsymptoticField.MotionOperators
import OAI.Analysis.AsymptoticField.Signature.Sig.Panel
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField AnalyticDisc
open Signature
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LayerMatching

open Analysis.AsymptoticField MovingDomain Set
open PressureFeedback NonlinearStack
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Estate

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "Pot" => AsymptoticVector3 → 𝓡
local notation "Vec" => ST → AsymptoticVector3
local notation "Ten" => ST → AsymptoticMatrix3

open Real (exp exp_pos exp_le_exp)
open Motor

variable [Scale]
/-! ## Cabin -/

@[expose] public section
variable (E : Estate)

/-- Compact Loan ball (for pre-velocity correction or stress). -/
def Ball {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (f : ST → X) (A : ℝ) : Prop :=
  MovingDomain.LineExtensionBound E.L f A ∧ MovingDomain.Inside E.dom E.core f

/-- Picard radius. -/
abbrev radius := exp (10 ^ 50 * E.p) / E.d ^ 3
/-- Stress window. -/
abbrev window := exp (10 ^ 30 * E.p) / E.d ^ 4
/-- Output radius of the Picard update. -/
abbrev small := exp (10 ^ 40 * E.p) / E.d ^ 3

/-- Picard input. -/
structure TrialRun (π : Pot) (r : Vec) : Prop where
  seed : E.Seed π
  ball : E.Ball r E.radius

/-- Output of hull step, before enforcing the stress balance. -/
structure Docked (π : Pot) (h : Hull) : Prop where
  kept : E.Kept π h
  move : MovingDomain.Move E.dom (E.root h)
  y : MovingDomain.LineExtensionBound E.L (E.root h - E.S) (exp (100 * E.p) / E.d ^ 2)
  start : ∀ x ∈ E.Ω, E.root h (E.start, x) = E.S (E.start, x)
  image {t} : t ∈ E.U → MovingDomain.freeze (E.root h) t '' E.Ω = E.range t
  wind {t} : t ∈ E.U → ∀ y,
    MovingDomain.glow E.dom (E.root h) (MovingDomain.dot (E.root h)) (t, y) = E.wind h (t, y)

/-- Completing dock with balance. -/
def Balance (π : Pot) (h : Hull) (σ : Ten) : Prop :=
  MovingDomain.Euler E.dom E.core (E.root h)
    (E.H ∘ MovingDomain.along (E.root h)) (0 - MovingDomain.sdivY (E.root h) σ) ∧
    MovingDomain.Starts E.dom (E.root h)
      (MovingDomain.dot (E.root h)) E.start (fun x => π x • asymptoticUnitVec 2)

/-- Cabin: responds to one Picard trial, before and after receipt of stress. -/
structure Cabin where
  hull : Pot → Vec → Hull
  step : Hull → Ten → Vec

/-- Promises of the cabin, for one Picard trial. -/
structure Preview (C : Cabin) (π : Pot) (r : Vec) : Prop where
  dock : E.Docked π (C.hull π r)
  impulse : (C.hull π r).w = E.drift π + r
  step {σ} : E.Ball σ E.window → E.Ball (C.step (C.hull π r) σ) E.small
  fixed {σ} : E.Ball σ E.window → EqOn (C.step (C.hull π r) σ) r E.dom →
    E.Balance π (C.hull π r) σ
  quiet : EqOn π 0 E.Ω → EqOn r 0 E.dom →
    E.Still (C.hull π r) ∧ EqOn (C.step (C.hull π r) 0) 0 E.dom
  lit {s} : E.Light s → Lit s (π ∘ Prod.snd) → Lit s r →
    E.Shines s (C.hull π r) ∧ Lit s (C.step (C.hull π r) 0)

/-- Disc family of trials for cabin, optional stress later. -/
structure Testing (π : 𝓡 → Pot) (r : 𝓡 → Vec) : Prop where
  trial : ∀ z, ‖z‖ < 1 → E.TrialRun (π z) (r z)
  potential : Pulse E.Ω π
  pulse : Pulse E.dom r

structure CabinOK (C : Cabin) : Prop where
  preview {π r} : E.TrialRun π r → E.Preview C π r
  plot {π r} : E.Testing π r → E.Plot (fun z => C.hull (π z) (r z))
  pulse {π r σ} : E.Testing π r →
    (∀ z, ‖z‖ < 1 → E.Ball (σ z) E.window) → Pulse E.dom σ →
    Pulse E.dom (fun z => C.step (C.hull (π z) (r z)) (σ z))

class CabinTheory : Prop where
  offer [Scale] {E : Estate} : E.OK → ∃ C, E.CabinOK C

/-! ## Forge -/

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
variable (b : Banner I J)

/-- Forge: wave algorithm (to play slots) that can act on any docked hull. -/
structure Forge (I : Type) (J : ℕ) where
  stress : Node J → Cast I J → Hull → Ten
  play : Node J → Cast I J → Hull → Player I

/-- Promises of the forge for one hull, in particular if balance holds. -/
structure Firing (G : Forge I J) (j : Node J) (c : Cast I J) (h : Hull) : Prop where
  hull : (G.play j c h).h = h
  ball : E.Ball (G.stress j c h) E.window
  zero : j = 0 → G.stress j c h = 0
  earn : E.Balance c.π h (G.stress j c h) →
    (j = 0 → EqOn c.π 0 E.Ω → E.Still h) → Earned E b j c (G.play j c h)
  y : ∀ p ∈ (E.stage b).S, ‖(G.play j c h).Y p - aside E.S p‖ ≤ E.fee / E.d ^ 2
  upgrade {j'} : j ≤ j' → Valid E b j' c →
    E.Ball (G.stress j' c h - G.stress j c h) (‖b.ell j‖ ^ 2 * E.window) ∧
    ∀ p ∈ (E.stage b).S,
      ‖(G.play j' c h).Y p - (G.play j c h).Y p‖ ≤ ‖b.ell j‖ * (E.fee / E.d ^ 2)

/-- Evenness on-domain. -/
def Par {α β : Type} (S : Set α) (f : 𝓡 → α → β) : Prop :=
  ∀ z, ‖z‖ < 1 → EqOn (f (-z)) (f z) S

/-- Disc family and parity promises of the forge. -/
structure Flaring (G : Forge I J) (j : Node J) (c : 𝓡 → Cast I J) (h : 𝓡 → Hull) :
    Prop where
  pulse : Pulse E.dom (fun z => G.stress j (c z) (h z))
  recital : Recital E b (fun z => G.play j (c z) (h z))
  par {k} : Shaded E b j k c → Par E.dom (fun z => (h z).w) → Par E.dom (E.root ∘ h) →
    Par E.dom (fun z => G.stress j (c z) (h z)) ∧ Tinted E k (fun z => G.play j (c z) (h z))

structure ForgeOK (G : Forge I J) : Prop where
  fire {j c h} : Valid E b j c → E.Docked c.π h → E.Firing b G j c h
  same {j c c'} : Same j c c' →
    G.play j c = G.play j c' ∧ G.stress j c = G.stress j c'
  flare {j c h} : Trial E b j c → (∀ z, ‖z‖ < 1 → E.Docked (c z).π (h z)) →
    E.Plot h → E.Flaring b G j c h

end

/-! ## Picard -/

open Sig Filter Topology

variable {E : Estate}

namespace OK
variable (e : E.OK)
include e

theorem radius : 0 < E.radius :=
  div_pos (exp_pos _) (pow_pos e.d _)
theorem window : 0 < E.window :=
  div_pos (exp_pos _) (pow_pos e.d _)
theorem small : 0 < E.small :=
  div_pos (exp_pos _) (pow_pos e.d _)

theorem small_lt : E.small < E.radius := by
  unfold Estate.small Estate.radius
  trop [e.d, lin% e.p]

end OK

namespace Ball

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] {f g : ST → X} {A B : ℝ}

theorem zero (ha : 0 ≤ A) : E.Ball (0 : ST → X) A :=
  ⟨(LineExtensionBound.zero _).mono ha, .zero⟩

theorem mono (h : E.Ball f A) (m : A ≤ B) : E.Ball f B :=
  ⟨h.1.mono m, h.2⟩

variable [ModelVectorSpace X X₀]

theorem add (h : E.Ball f A) (k : E.Ball g A) : E.Ball (f + g) A :=
  ⟨h.1.add_same k.1, h.2.add k.2⟩

theorem smul (h : E.Ball f A) (c : 𝓡) : E.Ball (c • f) (‖c‖ * A) :=
  ⟨(LineExtensionBound.const _ _).smul h.1, h.2.smul (fun _ => c)⟩

/-- Disc interpolation on the input ball. -/
theorem lip {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [IsUltrametricDist Y] [CompleteSpace Y] (L : (ST → X) → Y)
    (bound : ∀ ⦃f⦄, E.Ball f A → ‖L f‖ ≤ B)
    (pulse : ∀ h, (∀ z, ‖z‖ < 1 → E.Ball (h z) A) → Pulse E.dom h → Disc (L ∘ h))
    (hf : E.Ball f A) (hg : E.Ball g A)
    {δ : ℝ} (d : 0 < δ) (hd : E.Ball (f - g) (δ * A)) : ‖L f - L g‖ ≤ δ * B := by
  refine BDisc.line_bound (K := 𝓡) L d (bound hf) (bound hg) fun w hw _ => ?_
  let k := w⁻¹ • (f - g)
  have hk : E.Ball k A := (hd.smul _).mono (by rw [norm_inv, hw, inv_mul_cancel_left₀ d.ne'])
  let u (z : 𝓡) := g + z • k
  have hu z (hz : ‖z‖ < 1) : E.Ball (u z) A :=
    hg.add ((hk.smul z).mono (mul_le_of_le_one_left hk.1.nonneg hz.le))
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  have : CompleteSpace X := ModelVectorSpace.complete
  exact (pulse u hu (fun _ _ => (Disc.const _).add
    (Disc.id.smul (Disc.const _)))).bdisc (fun z hz => bound (hu z hz))

end Ball

abbrev TrialBall (E : Estate) (r : Vec) := E.Ball r E.radius
abbrev panel (E : Estate) := Panel.field E.dom AsymptoticVector3
abbrev converge (E : Estate) (F : Vec → Vec) := E.panel.fp F

/-- A self-map through a strictly smaller ball, preserving discs. -/
structure Press (E : Estate) (F : Vec → Vec) : Prop where
  estate : E.OK
  push : ∀ ⦃r⦄, E.TrialBall r → E.Ball (F r) E.small
  pulse : ∀ r, (∀ z, ‖z‖ < 1 → E.TrialBall (r z)) → Pulse E.dom r →
    Pulse E.dom (F ∘ r)

namespace Press

theorem box (e : E.OK) : BoxOn E.dom E.TrialBall where
  zero := Ball.zero e.radius.le
  add _ _ := Ball.add
  smul _ _ hz h := (Ball.smul h _).mono (mul_le_of_le_one_left e.radius.le hz)
  bound := ⟨_, fun _ h _ hp => h.1.bound hp⟩
  closed _ _ h t :=
    ⟨.uniform_seq (fun n => (h n).1) t tendsto_const_nhds, MovingDomain.inside_iff.mpr fun _ hp out =>
      tendsto_nhds_unique_of_eventuallyEq (t.tendsto_at hp) tendsto_const_nhds
        (.of_forall fun n => (h n).2.eq_zero hp out)⟩

variable {F : Vec → Vec} (h : E.Press F)
include h

theorem strict : E.panel.Strict E.TrialBall (E.small / E.radius) F := by
  let e := h.estate
  have hp := div_pos e.small e.radius
  have lt := (div_lt_one e.radius).mpr e.small_lt
  have norm := Geo.norm_rod hp
  rw [← norm]
  refine (box e).panel.strict_of_gain ?_
    ⟨norm_pos_iff.mp (norm.symm ▸ hp), norm.trans_lt lt⟩ (box e).zero ?_
  · exact fun r hr p => Panel.field_plot.mpr
      (h.pulse r hr (Panel.field_plot.mp p))
  · intro y hy
    rw [sub_zero]
    exact ((h.push hy).smul _).mono (by
      rw [norm_inv, norm]
      trop [e.small, e.radius])

theorem stays (n) : E.TrialBall (F^[n] 0) := h.strict.iterate_mem (box h.estate).zero n

theorem fixed : EqOn (F (E.converge F)) (E.converge F) E.dom :=
  (Panel.field_same.mp h.strict.fp_eq).symm

theorem mem : E.TrialBall (E.converge F) := h.strict.fp_mem

theorem tendsto : TendstoUniformlyOn (fun n => F^[n] 0) (E.converge F) atTop E.dom :=
  Panel.field_unif.mp h.strict.unif

theorem vanish (f : EqOn (F 0) 0 E.dom) :
    EqOn (E.converge F) 0 E.dom :=
  Panel.field_same.mp (h.strict.unique h.mem h.strict.fp_eq (box h.estate).zero
    (Panel.field_same.mpr f.symm))

end Press

theorem OK.diff {f g : Vec} {A : ℝ} (e : E.OK)
    (hf : E.TrialBall f) (hg : E.TrialBall g) (ha : 0 ≤ A)
    (h : ∀ p ∈ E.dom, ‖f p - g p‖ ≤ A) : E.Ball (f - g) A :=
  ⟨e.reprice (hf.1.sub hg.1).filed ha h, hf.2.sub hg.2⟩

/-- Effect of changing the iteration by a small amount. -/
theorem Press.compare {F F' : Vec → Vec} (h' : E.Press F') (h : E.Press F)
    {δ : ℝ} (d : 0 < δ)
    (change : ∀ r, E.TrialBall r → ∀ p ∈ E.dom, ‖F' r p - F r p‖ ≤ δ * E.small) :
    E.Ball (E.converge F' - E.converge F) (δ * E.radius) := by
  let e := h.estate
  have pos := (mul_pos d e.radius).le
  have iter (n : ℕ) : ∀ p ∈ E.dom, ‖F'^[n] 0 p - F^[n] 0 p‖ ≤ δ * E.radius := by
    induction n with
    | zero => intro p hp; simpa using pos
    | succ n ih =>
      have dis := e.diff (h'.stays n) (h.stays n) pos ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro p hp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left e.small_lt.le d.le)
      exact um_trans (change _ (h'.stays n) p hp)
        (Ball.lip (fun r => F r p) (fun _ hr => (h.push hr).1.bound hp)
          (fun r hr q => h.pulse r hr q p hp) (h'.stays n) (h.stays n) d dis)
  exact e.diff h'.mem h.mem pos fun _ hp =>
    le_of_tendsto ((h'.tendsto.tendsto_at hp).sub (h.tendsto.tendsto_at hp)).norm
      (.of_forall fun n => iter n _ hp)

theorem pulse_fp {F : 𝓡 → Vec → Vec} (h : ∀ z, ‖z‖ < 1 → E.Press (F z))
    (p : ∀ r, (∀ z, ‖z‖ < 1 → E.TrialBall (r z)) → Pulse E.dom r →
      Pulse E.dom (fun z => F z (r z))) :
    Pulse E.dom (fun z => E.converge (F z)) :=
  Panel.field_plot.mp (Panel.plot_fp (fun z hz => (h z hz).strict)
    fun r b q => Panel.field_plot.mpr (p r b (Panel.field_plot.mp q)))

/-! ## Plain launch -/

variable {C : Cabin}

def Cabin.idle (C : Cabin) (π : Pot) (r : Vec) := C.step (C.hull π r) 0

theorem Testing.steady {π : Pot} (h : E.Seed π) {r}
    (b : ∀ z, ‖z‖ < 1 → E.TrialBall (r z)) (p : Pulse E.dom r) :
    E.Testing (fun _ => π) r :=
  ⟨fun _ hz => ⟨h, b _ hz⟩, fun _ _ => Disc.const _, p⟩

namespace CabinOK

variable (c : E.CabinOK C) (e : E.OK)
include c e

theorem idle_pulse {π r} (t : E.Testing π r) :
    Pulse E.dom (fun z => C.idle (π z) (r z)) :=
  c.pulse t (fun _ _ => Ball.zero e.window.le) (fun _ _ => Disc.const _)

theorem idle {π} (h : E.Seed π) : E.Press (C.idle π) where
  estate := e
  push _ b := (c.preview ⟨h, b⟩).step (.zero e.window.le)
  pulse _ b p := c.idle_pulse e (.steady h b p)

theorem still {π} (h : E.Seed π) (zero : EqOn π 0 E.Ω) :
    E.Still (C.hull π (E.converge (C.idle π))) :=
  let a := c.idle e h
  let v := c.preview ⟨h, Ball.zero e.radius.le⟩
  ((c.preview ⟨h, a.mem⟩).quiet zero (a.vanish (v.quiet zero (fun _ _ => rfl)).2)).1

theorem plain {π} (h : E.Seed π) : E.Plain π (C.hull π (E.converge (C.idle π))) := by
  let a := c.idle e h
  let v := c.preview ⟨h, a.mem⟩
  obtain ⟨eu, start⟩ := v.fixed (.zero e.window.le) a.fixed
  have fzero (Y : Vec) : 0 - MovingDomain.sdivY Y 0 = 0 :=
    sub_eq_zero.mpr (funext fun _ => MovingDomain.sdivY_const 0).symm
  rw [fzero] at eu
  refine {
    kept := v.dock.kept
    pose := {
      euler := eu
      launch := start
      start := v.dock.start
      image := v.dock.image
      exterior := fun ht _ => v.dock.wind ht _
      passive := fun _ _ => rfl
      close := v.dock.kept.close
    }
    wind := v.dock.wind
    still := c.still e h
    light := ?_
  }
  intro s hs hl
  have lit (n) : Lit s ((C.idle π)^[n] 0) := by
    induction n with
    | zero => exact Lit.const _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((c.preview ⟨h, a.stays n⟩).lit hs hl ih).2
  have box : s.box ⊆ E.dom :=
    prod_mono (e.ord.out (hs.launch.symm ▸ e.start) hs.gate) hs.dom.subset
  exact (v.lit hs hl (Lit.closed hs.stable lit (a.tendsto.mono box))).1

theorem plain_service : E.PlainService (fun π => C.hull π (E.converge (C.idle π))) where
  plain := c.plain e
  plot seeds pulse := by
    have a z hz := c.idle e (seeds z hz)
    exact c.plot ⟨fun z hz => ⟨seeds z hz, (a z hz).mem⟩, pulse,
      pulse_fp a fun _ b p =>
        c.idle_pulse e ⟨fun z hz => ⟨seeds z hz, b z hz⟩, pulse, p⟩⟩

end CabinOK

omit [Scale] in
public theorem plainTheory [CabinTheory] : PlainTheory where
  service e :=
    let ⟨_, c⟩ := CabinTheory.offer e
    ⟨_, c.plain_service e⟩

/-! ## With slots -/

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}

structure Coupled (E : Estate) (b : Banner I J) (C : Cabin) (G : Forge I J) : Prop where
  e : E.OK
  pass : Pass b E
  cabin : E.CabinOK C
  forge : E.ForgeOK b G

namespace Coupled

section
variable (C : Cabin) (G : Forge I J)

def run (j) (c : Cast I J) (r : Vec) :=
  let h := C.hull c.π r
  C.step h (G.stress j c h)

def finalHull (E : Estate) (j) (c : Cast I J) :=
  C.hull c.π (E.converge (run C G j c))

def finalPlayer (E : Estate) (j) (c : Cast I J) :=
  G.play j c (finalHull C G E j c)

end

variable {b : Banner I J} {G : Forge I J}
variable {j : Node J} {c : Cast I J} (u : Coupled E b C G)
include u

theorem fire (v : Valid E b j c) {r} (hr : E.TrialBall r) :
    E.Firing b G j c (C.hull c.π r) :=
  u.forge.fire v (u.cabin.preview ⟨v.seed, hr⟩).dock

theorem flare {c : 𝓡 → Cast I J} (t : Trial E b j c) {r}
    (h : E.Testing (fun z => (c z).π) r) :
    E.Flaring b G j c (fun z => C.hull (c z).π (r z)) :=
  u.forge.flare t (fun _ hz => (u.cabin.preview (h.trial _ hz)).dock) (u.cabin.plot h)

theorem pulse {c : 𝓡 → Cast I J} (t : Trial E b j c) {r}
    (b : ∀ z, ‖z‖ < 1 → E.TrialBall (r z)) (p : Pulse E.dom r) :
    Pulse E.dom (fun z => run C G j (c z) (r z)) :=
  let h : E.Testing (fun z => (c z).π) r :=
    ⟨fun z hz => ⟨(t.valid z hz).seed, b z hz⟩, t.π, p⟩
  u.cabin.pulse h (fun z hz => (u.fire (t.valid z hz) (b z hz)).ball) (u.flare t h).pulse

omit u in
theorem steady (v : Valid E b j c) : Trial E b j (fun _ => c) :=
  ⟨fun _ _ => v, fun _ _ => Disc.const _, fun _ _ _ _ => Disc.const _⟩

theorem press (v : Valid E b j c) : E.Press (run C G j c) where
  estate := u.e
  push _ hr := (u.cabin.preview ⟨v.seed, hr⟩).step (u.fire v hr).ball
  pulse _ := u.pulse (steady v)

theorem same {c'} (s : Same j c c') :
    finalPlayer C G E j c = finalPlayer C G E j c' := by
  obtain ⟨a, g⟩ := u.forge.same s
  unfold finalPlayer finalHull run
  rw [a, s.1, g]

theorem earned (v : Valid E b j c) : Earned E b j c (finalPlayer C G E j c) := by
  have a := u.press v
  have f := u.fire v a.mem
  have h := u.cabin.preview ⟨v.seed, a.mem⟩
  refine f.earn (h.fixed f.ball a.fixed) (fun cut zero => (h.quiet zero (a.vanish ?_)).1)
  have z := (Press.box u.e).zero
  dsimp only [run]
  rw [(u.fire v z).zero cut]
  exact ((u.cabin.preview ⟨v.seed, z⟩).quiet zero (fun _ _ => rfl)).2

theorem test_final {c : 𝓡 → Cast I J} (t : Trial E b j c) :
    E.Testing (fun z => (c z).π) (fun z => E.converge (run C G j (c z))) :=
  let a z hz := u.press (t.valid z hz)
  ⟨fun z hz => ⟨(t.valid z hz).seed, (a z hz).mem⟩, t.π, pulse_fp a (fun _ => u.pulse t)⟩

theorem recital {c : 𝓡 → Cast I J} (t : Trial E b j c) :
    Recital E b (finalPlayer C G E j ∘ c) :=
  (u.flare t (u.test_final t)).recital

/-! ### Passing on a prefix estimate -/

/-- Player position variation induced by Picard input. -/
theorem y_lip (v : Valid E b j c) {f g} (hf : E.TrialBall f) (hg : E.TrialBall g)
    {δ : ℝ} (d : 0 < δ) (hd : E.Ball (f - g) (δ * E.radius))
    {p} (hp : p ∈ (E.stage b).S) :
    ‖(G.play j c (C.hull c.π f)).Y p - (G.play j c (C.hull c.π g)).Y p‖ ≤
      δ * (E.fee / E.d ^ 2) := by
  rw [← sub_sub_sub_cancel_right _ _ (aside E.S p)]
  exact Ball.lip (fun r => (G.play j c (C.hull c.π r)).Y p - aside E.S p)
    (fun _ h => (u.fire v h).y p hp)
    (fun _ b q => ((u.flare (steady v) (.steady v.seed b q)).recital.y p hp).sub (.const _))
    hf hg d hd

theorem step_lip (v : Valid E b j c) {r} (hr : E.TrialBall r)
    {σ τ} (a : E.Ball σ E.window) (b : E.Ball τ E.window)
    {δ : ℝ} (d : 0 < δ) (hd : E.Ball (σ - τ) (δ * E.window))
    {p} (hp : p ∈ E.dom) :
    ‖C.step (C.hull c.π r) σ p - C.step (C.hull c.π r) τ p‖ ≤ δ * E.small :=
  let t : E.Testing (fun _ => c.π) (fun _ => r) :=
    .steady v.seed (fun _ _ => hr) (fun _ _ => .const _)
  Ball.lip (fun s => C.step (C.hull c.π r) s p)
    (fun _ h => ((u.cabin.preview ⟨v.seed, hr⟩).step h).1.bound hp)
    (fun _ h q => u.cabin.pulse t h q p hp) a b d hd

theorem impulse (v : Valid E b j c) :
    (finalPlayer C G E j c).h.w =
      E.drift c.π + E.converge (run C G j c) := by
  have a := (u.press v).mem
  unfold finalPlayer finalHull
  rw [(u.fire v a).hull]
  exact (u.cabin.preview ⟨v.seed, a⟩).impulse

theorem upgrade {j'} (h : j ≤ j') (v' : Valid E b j' c) :
    Upgrade E b j (finalPlayer C G E j c) (finalPlayer C G E j' c) := by
  have v : Valid E b j c := ⟨v'.seed, v'.loud.mono h⟩
  have a := u.press v
  have a' := u.press v'
  obtain ⟨_, _, w⟩ := u.pass.warrant
  have d := pow_pos (norm_pos_iff.mpr (w.ok.ell j).ne') 2
  have dif := a'.compare a d fun r hr _ hp =>
    let f := u.fire v hr
    let f' := u.fire v' hr
    u.step_lip v hr f'.ball f.ball d (f.upgrade h v').1 hp
  constructor
  · rw [u.impulse v, u.impulse v', add_sub_add_left_eq_sub]
    refine u.e.jet_of (dif.1.mono ?_)
    unfold Estate.radius
    trop [u.e.d, lin% u.e.p]
  · intro p hp
    rw [mul_div_assoc]
    refine um_trans ((u.y_lip v' a'.mem a.mem d dif hp).trans ?_)
      (((u.fire v a.mem).upgrade h v').2 p hp)
    trop [u.e.d, w.ell j]

end Coupled

/-! ### Evenness in a colored trial

Evenness is only required on-domain. For steps through the cabin
preservation follows formally from pulse preservation: a family
switching between inputs identical on-domain is a test disc! -/

open Classical in
def switch (z x : 𝓡) := if x = 0 then -z else z

theorem switch_norm {z : 𝓡} (hz : ‖z‖ < 1) (x) : ‖switch z x‖ < 1 := by
  unfold switch
  split <;> simpa

section

variable {α X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [IsUltrametricDist X] [CompleteSpace X] {S : Set α} {f : 𝓡 → α → X}

omit [IsUltrametricDist X] [CompleteSpace X] in
theorem Par.switch_pulse (h : Par S f) {z} (hz : ‖z‖ < 1) :
    Pulse S (f ∘ switch z) := by
  intro p hp
  refine (Disc.const (f z p)).congr fun x _ => ?_
  dsimp only [Function.comp_apply, switch]
  split
  · exact (h z hz hp).symm
  · rfl

theorem par_switch (h : ∀ z, ‖z‖ < 1 → Pulse S (f ∘ switch z)) :
    Par S f := by
  intro z hz p hp
  have d := (h z hz p hp).differentiableAt (z := 0) (by simp)
  simpa [switch] using tendsto_nhds_unique_of_eventuallyEq
    (d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds (x := f z p) (f := 𝓝[≠] 0))
    (by filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0); simp [switch, hx])

end

namespace Coupled

variable {b : Banner I J} {G : Forge I J}
variable {j : Node J} {k : I} {c : 𝓡 → Cast I J}
variable (u : Coupled E b C G) (t : Shaded E b j k c)
include u t

/-- Parity step given a disc iterate with parity. -/
theorem par_step {r} (test : E.Testing (fun z => (c z).π) r) (e : Par E.dom r) :
    Par E.dom (fun z => run C G j (c z) (r z)) ∧
    Tinted E k (fun z => G.play j (c z) (C.hull (c z).π (r z))) := by
  have ep : Par E.Ω (fun z => (c z).π) := t.even
  have q (z) (hz : ‖z‖ < 1) :
      E.Testing ((fun z => (c z).π) ∘ switch z) (r ∘ switch z) :=
    ⟨fun x _ => test.trial _ (switch_norm hz x), ep.switch_pulse hz, e.switch_pulse hz⟩
  obtain ⟨even, tint⟩ := (u.flare t.toTrial test).par t
    (par_switch fun z hz => (u.cabin.plot (q z hz)).w)
    (par_switch fun z hz => (u.cabin.plot (q z hz)).root)
  refine ⟨par_switch fun z hz => ?_, tint⟩
  refine u.cabin.pulse (q z hz) ?_ (even.switch_pulse hz)
  exact fun x _ =>
    (u.fire (t.valid _ (switch_norm hz x)) (test.trial _ (switch_norm hz x)).ball).ball

theorem tint : Tinted E k (finalPlayer C G E j ∘ c) := by
  have a z hz := u.press (t.valid z hz)
  let r n z := (run C G j (c z))^[n] 0
  have b n z hz : E.TrialBall (r n z) := (a z hz).stays n
  have i (n) : Pulse E.dom (r n) ∧ Par E.dom (r n) := by
    induction n with
    | zero => exact ⟨fun _ _ => Disc.const _, fun _ _ _ _ => rfl⟩
    | succ n ih =>
      have test : E.Testing (fun z => (c z).π) (r n) :=
        ⟨fun z hz => ⟨(t.valid z hz).seed, b n z hz⟩, t.π, ih.1⟩
      simp only [r, Function.iterate_succ_apply']
      exact ⟨u.pulse t.toTrial (b n) ih.1, (u.par_step t test ih.2).1⟩
  exact (u.par_step t (u.test_final t.toTrial) (fun z hz _ hp =>
    tendsto_nhds_unique_of_eventuallyEq
      ((a (-z) (by simpa)).tendsto.tendsto_at hp)
      ((a z hz).tendsto.tendsto_at hp)
      (.of_forall fun n => (i n).2 z hz hp))).2

omit t
theorem service : Service E b (finalPlayer C G E) where
  play := u.earned
  same := u.same
  upgrade h _ v s := by
    rw [u.same s]
    exact u.upgrade h v
  recital := u.recital
  tinted h := u.tint h

end Coupled

/-- Coupling solver: the forge yields the full service. -/
public theorem ForgeOK.service [CabinTheory] {b : Banner I J} {G : Forge I J}
    (g : E.ForgeOK b G) (e : E.OK) (p : Pass b E) : ∃ f, Service E b f :=
  let ⟨_, c⟩ := CabinTheory.offer e
  ⟨_, (Coupled.mk e p c g).service⟩

end Estate
end PressureFeedback.LayerMatching

end

end OAI.MathematicalPhysics.NavierStokes
