module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeSetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TangencyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.FitsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Undisturbed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Contact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Jump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Track
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Trace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily

/-!
# Tangent interface to the augmented system

For ESlow.4, .5, .7. Forward trimming is exact on the tangent represented
by a linearized solution, by the alignment correction estimate with
vanishing price on a first-order parameter jet.

An admissible direction on a raw line yields an Aug tangent (with
the induced force), via tangency of curves including the trim. This
holds without periodicity, including for growing directions, since
all operations work on past-germs. Periodic preservation will only be
used for uniformly bounded directions.

Used only in `Inverse`. Guide:

* `Sweep.tracks`: main interface from trimming to Aug tangency calculus.
* Ancillary properties of such lines; `response` for periodic ones.
* `Target.realized`: main calculation of what happens when we
  run this construction starting from a `Target` (augmented solution).
  Its trimmed curve indeed induces the given tangent on the wedge; the proof
  goes via slot-error cancellation + recovery on the wedge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

noncomputable section

open StableAttractors.Extensions
open scoped Price

open Wedge Cyl ER Aug Gauge Set Topology _root_.Filter _root_.Function
open scoped Accelerate FastAdditive

attribute [local instance] Setup.ready Setup.ladder
variable [Epoch]

@[expose] public section
abbrev Orb := Run cfg ℝ

section
variable [Cur]

/-- Echo even on global extensions. -/
structure Echo (z : Orb) : Prop where
  slots : Function.Periodic z.slots Δ
  g : Cyl.Periodic z.g Δ

/-- The trim on a raw line through still. -/
def path (x : Draft) (s : ℝ) := Draft.trim (still + s • x)

/-- Variation of augmented variables through trim. -/
def vary (x : Draft) : Orb :=
  (still.dlab x, fun t ↦ deriv (fun s ↦ (path x s).slots t) 0)

/-- Decode a run (profile variation zero) to variation of Draft. -/
def decode (z : Orb) : Draft :=
  (((fun t ↦ (z.slots t).1), deck.linTail 0 z), 0)

/-- Augmented tangent identities on this line. -/
structure Tracks (x : Draft) : Prop where
  reg : deck.Reg univ cfg.W (vary x)
  lin (f : TenF) :
    deck.Lin univ (0, x.msg, f) (vary x) ↔
      EqOn (still.dacc x) (f ∘ deck.phi) deck.D
  frame : (still.dtrim x).frame = fun t ↦ ((vary x).slots t).1
  tail : EqOn (still.dtrim x).rem (deck.linTail (.ofProfile x.msg) (vary x)) deck.D

end

/-- Controlled augmented linear solution. -/
structure Target (S : Spool) (w : ℋ (ℝ → ℝ)) (f : ℋ TenF) (z : ℋ Orb) : Prop where
  ok : S.Ok
  step : K.g.StepEnv w
  lin : Ev (deck.Lin univ (.ofForce f) z)
  slots (t : ℋ ℝ) : K.g.Sym ⊤ z.slots t (fun _ ↦ S.R) (w t)
  tail : Split K.g S.slow kRem nTail w (deck.linTail 0 z)

end

variable {S : Spool} {w : ℋ (ℝ → ℝ)} {x : ℋ Draft} {f : ℋ TenF} {z : ℋ Orb}

public theorem Target.small (h : Target S w f z) : S.Small w (decode z) :=
  Spool.Small.mk (fun t ↦ (h.slots t).fst) h.tail Spool.Msg.zero

/-! ## Sweep a line, controlling even periodicity -/

/-- Cost along the raw line. -/
def scale (w : ℋ (ℝ → ℝ)) : ℋ (ℝ → ℝ) :=
  fun t ↦ (trimSmall)⁻¹ * w t

def line (x : ℋ Draft) : ℋ (X 1 → Draft) :=
  fun q ↦ still + q 0 • x

def pc (w : ℋ (ℝ → ℝ)) : ℋ (ℝ → X 1) := fun t _ ↦ scale w t

/-- A variation controlled by some step envelope. We use
forward estimates on this line. -/
structure Sweep (S : Spool) (w : ℋ (ℝ → ℝ)) (x : ℋ Draft) : Prop where
  ok : S.Ok
  step : K.g.StepEnv w
  small : S.Small w x
  valid : Ev (Source.Valid x.msg)
  fwd : Forward
  rest : Rest

theorem trim_small [Cur] : 0 < trimSmall ∧ trimSmall ≤ 1 := by
  unfold trimSmall
  exact ⟨Real.rpow_pos_of_pos H.pos _, Real.rpow_le_one_of_one_le_of_nonpos H.one_lt.le (by norm_num)⟩

theorem cost (t : ℋ ℝ) : K.g.Dom (w t) (scale w t) :=
  Dom.of_le (Ev.all (by
    intro
    unfold scale
    rw [Real.norm_eq_abs, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _)
      ((one_le_inv₀ trim_small.1 |>.mpr trim_small.2).trans (le_abs_self _))))

open Tail.Loft

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Epoch]

variable {u : ℋ (X 1 × E → F)} {y : ℋ E} {a p : ℋ ℝ} {r : ℋ (ι → ℝ)}

def speed (u : X 1 × E → F) (y : E) := deriv (fun s ↦ u (thread s, y)) 0

theorem direction
    (hu : K.g.Sym ⊤ u (0, y) (Sum.elim (fun _ ↦ p) r) a Mask.simple.left) :
    K.g.Sym ⊤ (speed u) y r (a * p) ∧ Ev (HasDerivAt (fun s ↦ u (thread s, y)) (speed u y) 0) := by
  obtain ⟨_, t⟩ := Plot.tracks (f := curry u) hu.uc
  refine ⟨(t.sway hu).congr (t.jet.mono fun j ↦ j.mono fun _ d ↦ d.der.deriv), ?_⟩
  evt [t.jet] with j
  have d := j.self_of_nhds.der
  exact d.differentiableAt.hasDerivAt

theorem free (hu : K.g.Sym ⊤ u (0, y) (Sum.elim (fun _ ↦ p) r) (0 * a) Mask.simple.left) :
    Ev (HasDerivAt (fun s ↦ u (thread s, y)) 0 0) := by
  obtain ⟨hs, hd⟩ := direction hu
  obtain ⟨_, _, hb⟩ := hs.val.factor
  evt [hb, hd] with hb hd
  exact (by simpa using hb.2 : speed u y = 0) ▸ hd

end

namespace Sweep
open scoped EvRW
variable (h : Sweep S w x)
include h

theorem plot : ∃ B : ℋ (X 1 → TenF), S.Plot (pc w) 0 (line x) B := by
  obtain ⟨B, hb⟩ := h.small
  refine ⟨fun q ↦ stillPart + q 0 • B, fun i ↦ ?_, ?_, fun _ ↦ x, fun _ ↦ B,
    Ev.all ?_, Ev.all ?_, fun i ↦ hb.mono fun t ↦ ?_⟩
  · exact h.step.soft.const_mul (Ev.all (inv_pos.mpr trim_small.1))
  · simp only [line, Pi.zero_apply, zero_smul, add_zero, sub_self]
    exact .zero
  · intro q; simp [line]
  · intro q; simp
  · exact Dom.of_le <| Ev.all <| by
      intro
      unfold pc scale
      rw [← mul_assoc, mul_inv_cancel₀ trim_small.1.ne', one_mul, Real.norm_eq_abs]

theorem direct : ∃ B : ℋ (X 1 → TenF), S.Direct (pc w) 0 (line x) B :=
  h.plot.imp fun _ h' ↦ h.fwd.direct h.ok h'

theorem onLine : OnLine S (pc w) (line x) :=
  h.plot.elim fun _ h' ↦ h.rest h.ok h'

/-- Coarse variation bound for any such line. -/
theorem coarse : S.Small (scale w) (still.dtrim x) := by
  obtain ⟨_, d⟩ := h.direct
  -- remainder variation = raw remainder + correction
  have hs := h.small.mono cost
  refine .mk ?_ ?_ hs.msg
  · intro t
    simpa only [one_mul] using! (direction ((d.frame t).mask le_top)).1
  · let u : ℋ (X 1 × X 4 → Ten ℝ) :=
      fun z ↦ ((line x z.1).conf.correction rates).rem z.2
    have step (y : ℋ (X 4)) := direction (u := u) ((d.correction y).mask le_top)
    have eq : Ev ((still.dtrim x).rem = x.rem + speed u) := by
      suffices Ev (∀ y, (still.dtrim x).rem y = x.rem y + speed u y) from this.mono fun h ↦ funext h
      rw [Ev.forall_iff]; intro y
      exact (step y).2.mono fun d ↦ ((hasDerivAt_affine (still.rem y) (x.rem y) 0).add d).deriv
    evrw [eq]
    exact hs.rem.add ⟨speed u, fun y ↦ .of_sym (fun _ ↦ by simpa only [one_mul] using! (step y).1)⟩

end Sweep

/-- Take periodicity along a short segment of the line through the variation. -/
public theorem periodic {c : ℋ ℝ} (fw : Forward) (ok : S.Ok)
    (hx : S.Small (fun _ ↦ c) x) (hp : Ev x.Periodic) :
    Ev (Echo (vary x) ∧ Cyl.Periodic (still.dacc x) Δ) := by
  let P : ℋ (ℝ → Prop) := fun s ↦ Cyl.Periodic (path x s).lab Δ ∧
    Cyl.Periodic (path x s).acc Δ ∧ Function.Periodic (path x s).slots Δ
  have segment : Ev (∀ s : ℝ, |s * c| < trimSmall → P s) := by
    rw [Ev.forall_iff]; intro s; rw [Ev.imp_iff]; intro hs
    have close : S.Close (still + s • x) := by
      unfold Spool.Close
      simp only [add_sub_cancel_left]
      exact (hx.const_smul s).mono fun _ ↦ Dom.of_le (hs.mono fun h ↦ by price)
    evt [(fw.proper ok close).periodic, fw.periodic, hp] with he hs hp
    refine (he ⟨fun t ↦ ?_, fun y ↦ ?_⟩).2.2
    · exact congrArg₂ (fun a b ↦ a + s • b) (hs.frame t) (hp.frame t)
    · exact congrArg₂ (fun a b ↦ a + s • b) (hs.rem y) (hp.rem y)
  evt [segment]
  have e : ∀ᶠ s in 𝓝 (0 : ℝ), |s * c| < trimSmall :=
    (continuousAt_id.mul continuousAt_const).abs.eventually
      (gt_mem_nhds (by simpa using trim_small.1))
  have he := e.mono segment
  exact ⟨⟨fun t ↦ EventuallyEq.deriv_eq (he.mono fun _ h ↦ h.2.2 t),
          fun y ↦ EventuallyEq.deriv_eq (he.mono fun _ h ↦ h.1 y)⟩,
         fun y ↦ EventuallyEq.deriv_eq (he.mono fun _ h ↦ h.2.1 y)⟩

/-! ## The sweep yields an augmented tangent -/

section
variable [Cur]

def play (x : Draft) (s : ℝ) : Aug.Play cfg :=
  deck.withVars (deck.feed + s • Feed.ofProfile x.msg)
    ((path x s).lab, (path x s).slots)

omit [Cur] in
theorem cusp_zero (g : Ten ℝ) (s : Source.Slots cfg) (b : Rates) (L : ℝ)
    {φ} (h : Source.Valid φ) (t : ℝ) :
    Source.cusp g s b L (fun _ ↦ φ) t focus = 0 := by
  apply Source.cusp_eq_zero
  intro n hn
  exact h.offAxis _ hn (by funext i; simp [Source.locate, X.tail, dil])

theorem play_rates (ha : Anchored) (x : Draft) (s : ℝ) : (play x s).rates = rates := by
  change station.v + s • (0 : Rates) = _
  simpa using ha.rate

theorem play_tail (ha : Anchored) {x : Draft} (hx : Source.Valid x.msg)
    {s : ℝ} {y : X 4} (hv : ((play x s).pose (y 0)).Valid) :
    (play x s).tail y = (path x s).rem y := by
  let p := play x s
  let d := path x s
  have field u (hu : u 0 = y 0) : p.G u = d.host u := by
    change d.host (Source.unchart p.pose (Source.chart _ u)) = _
    rw [Source.unchart_chart (by simpa [hu] using hv)]
  have axis : p.g (p.ray (y 0)) = d.conf.axis (y 0) := by
    rw [show p.g (p.ray (y 0)) = _ from field (X.cons _ focus) rfl]
    unfold Draft.host Cfg.host
    have msg : Source.Valid d.msg := ha.station_ok.profile.add (hx.smul s)
    simp [Cfg.cusp, cusp_zero _ _ _ _ msg, Cfg.axis]
  change p.G y - p.cusp y = _
  have hb : p.rates = rates := play_rates ha x s
  have hl : p.L = Δ := ha.period
  rw [field _ rfl, Play.cusp, axis, hb, hl]
  exact add_sub_cancel_right _ _

end

theorem lab_reg [Cur] {k : ℕ∞} (ha : Anchored) {y : X 4}
    (z : ℝ → ℝ → Source.Pose cfg) (f : ℝ → TenF)
    (he : z 0 = deck.pose) (hr : CAt k (uncurry z) (0, y 0))
    (hf : CAt k (uncurry f) (0, y)) :
    CAt k (fun a ↦ f a.1 (Source.unchart (z a.1) a.2)) (0, deck.phi y) := by
  have hv : (z 0 (y 0)).Valid := by rw [he]; exact ha.host.solves.sol.ok.pose _ trivial
  let x := deck.phi y
  have t : CAt k (fun a ↦ a.2 0) ((0 : ℝ), x) := by unfold CAt; fun_prop
  have p := CAt.thenPost (f := fun a : ℝ × X 4 ↦ (a.1, a.2 0))
    (x := (0, x)) (contDiffAt_fst.prodMk t) hr
  have q := p.prodMk (contDiffAt_snd.xtail)
  have back : CAt k (fun a ↦ Source.unchart (z a.1) a.2) (0, x) :=
    t.xcons (CAt.thenPost q ((hv.smooth_back _).lower le_top))
  refine CAt.thenPost (g := uncurry f) (contDiffAt_fst.prodMk back) ?_
  rw [he, show Source.unchart deck.pose x = y from ha.host.solves.charts.psi_phi y]
  exact hf

omit [Epoch] in
theorem thread_cat {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {k : ℕ∞}
    {y : A} {u : X 1 × A → B} (hu : CAt k u (0, y)) :
    CAt k (fun a ↦ u (thread a.1, a.2)) (0, y) :=
  CAt.thenPost (f := fun a : ℝ × A ↦ (thread a.1, a.2)) (g := u) (by unfold CAt thread; fun_prop) hu

section
variable [Setup]

theorem one : 1 ≤ (cfg.W : ℕ∞) :=
  (by decide : (1 : ℕ∞) ≤ 2).trans cfg.two_W

theorem Tracks.of_tangent [Cur] {x : Draft}
    (hs : ∀ t, CAt (6 * cfg.W : ℕ) (fun a ↦ (play x a.1).slots a.2) (0, t))
    (tan : deck.Tangency false univ (.ofProfile x.msg) (play x))
    (he : ∀ y, ∀ᶠ s in 𝓝 (0 : ℝ), (play x s).tail y = (path x s).rem y) :
    Tracks x := by
  have reg : deck.Reg univ cfg.W (vary x) := tan.reg.lower (by omega)
  have acc y (hy : y ∈ deck.D) :
      still.dacc x y = deck.law.linF deck.g (vary x).g (deck.phi y) := by
    have hd := (tan.defect y ⟨hy, trivial⟩).deriv
    have e r : deck.defect false (play x r) y = (path x r).acc y := by
      let p := play x r
      change (_ - p.force (p.phi y)) = _
      have hz : p.force = 0 := by
        change 0 + r • (0 : TenF) = 0
        simp
      rw [hz, Pi.zero_apply, sub_zero]
      rfl
    simp_rw [e] at hd
    refine hd.trans ?_
    exact sub_zero _
  refine ⟨reg, fun f ↦ ⟨fun lin y hy ↦ ?_, fun eq ↦ ⟨reg, ?_, tan.slots⟩⟩, ?_, ?_⟩
  · exact (acc y hy).trans (lin.wave ⟨y, ⟨hy, trivial⟩, rfl⟩)
  · rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
    exact (acc y hy).symm.trans (eq hy)
  · funext t
    have dif := (hs t).left.diff (one.trans (by norm_cast; omega))
    exact dif.hasDerivAt.fst_val.deriv
  · intro y hy
    have d := HasDerivAt.fst_val (tan.snap (y 0) trivial (X.tail y) (by
      change X.cons (y 0) (X.tail y) ∈ deck.D
      rwa [X.cons_tail]))
    change HasDerivAt (fun s ↦ (play x s).tail (X.cons _ _))
      (deck.linTail _ _ (X.cons _ _)) 0 at d
    rw [X.cons_tail] at d
    exact (d.congr_of_eventuallyEq (EventuallyEq.symm (he y))).deriv

theorem core_depth : 6 * cfg.W ≤ kRem := by
  change 6 * (1000 * srcDepth) ≤ 65 * root / 100
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
  have : Ladder := Setup.ladder
  price

namespace Sweep
variable (h : Sweep S w x)
include h

/-- Apply the augmented tangency calculus on this curve. -/
theorem tracks : Ev (Tracks x) := by
  obtain ⟨_, d⟩ := h.direct
  have germ := h.onLine.1
  let n := 6 * cfg.W
  have slots : Ev (∀ t, CAt n (fun a ↦ (play x a.1).slots a.2) (0, t)) := by
    rw [Ev.forall_iff]; intro t
    evt [(d.slots t).uc n le_top] with hr
    exact thread_cat hr
  have field : Ev (∀ y ∈ deck.D, CAt n (fun a ↦ (path x a.1).host a.2) (0, y)) := by
    rw [Ev.forall_iff]; intro y; rw [Ev.imp_iff]; intro hy
    evt [(d.host y).uc hy n (by exact_mod_cast core_depth)] with hr
    exact thread_cat hr
  evt [germ, h.valid, slots, field, h.fwd.lab, h.fwd.slots, h.fwd.trim, Setup.anchored] with
    hg hv hs hf kl ks kt ha
  have eq : play x 0 = deck := by
    simp only [play, path, zero_smul, add_zero, kt, kl, ks]
    rfl
  refine Tracks.of_tangent hs (ha.host.tangency_univ ⟨hv, 0, CBd.zero⟩
    (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ rfl)
    (by rw [eq]; exact .refl ..) hs ?_ ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact lab_reg ha (fun s ↦ (play x s).pose) (fun s ↦ (path x s).host)
      (congrArg Play.pose eq) (hs _).fst.fst (hf y hy.1)
  · intro t
    filter_upwards [needle.tend.eventually (hg t)] with s hs
    rw [Play.velocity, play_rates ha]
    exact hs
  · intro y
    have val : ((play x 0).pose (y 0)).Valid := by
      rw [eq]; exact ha.host.solves.sol.ok.pose _ trivial
    have tend : ContinuousAt (fun s ↦ (play x s).pose (y 0)) 0 :=
      (hs (y 0)).left.fst.fst.continuousAt
    exact (tend.eventually val.eventually).mono fun _ ↦ play_tail ha hv

end Sweep

/-! ## Periodic response, through the snapshot condition -/

/-- To upgrade a periodic tangent to an orbit in the stability
class, it suffices to control the aligned tail — agreement on
the wedge with a small remainder suffices. -/
public theorem orbit {a : ℋ (Feed ℝ)} {c : ℋ ℝ}
    (hs : S.Ok) (hx : S.Small (fun _ ↦ c) x)
    (hv : Ev (Source.Valid a.profile)) (he : Ev (Echo z))
    (hl : Ev (deck.Lin univ a z ∧ EqOn x.rem (deck.linTail a z) deck.D)) :
    Ev (deck.LinOrbit a z) := by
  have good := hs.good Setup.rims
  let g : ℋ TenF := Tail.extend deck.D x.rem
  let j := Aug.work cfg
  have hn : (j : ℝ) + 1 ≤ nTail := by
    change ((root + 10 : ℕ) : ℝ) + 1 ≤ root + α * srcDepth / 1000
    have : Ladder := Setup.ladder
    price
  let b : ℋ ℝ := S.R ^ j * c
  have sup := budget_sup (g := g) (j := j) (b := fun _ ↦ b) (fun y ↦
    spend (hx.rem.sym_extend good (fun _ _ _ ↦ Dom.refl) hn y) hs.one_le)
  evt [sup, hl, hv, he, Setup.nominal.tidy.wedge.1, Setup.anchored, good.wedge_dense]
    with hb hl hv he hd ha hs
  have e : deck.L = Δ := ha.period
  refine ⟨hl.1, ?_, e.symm ▸ he.slots, e.symm ▸ he.g⟩
  obtain ⟨m, hm⟩ := hb ⟨_, fun _ ↦ le_rfl⟩
  let v := z.slots
  obtain ⟨_, _, est⟩ := snap_estimate cfg j (by unfold j Aug.work; omega)
  obtain ⟨u, hu, he⟩ := est 0 g v _ (hm.mono (le_max_left ..)) (le_max_right ..)
  have has : (Snap.fromPair v g 0).Has (deck.slice 0) j :=
    Snap.hasC_iff.mpr ⟨u, ⟨_, hu⟩, he.mono (fun _ hy ↦ ha.host.stage.small hy)⟩
  apply has.congr
  refine ⟨rfl, fun y hy ↦ ?_⟩
  have eq : EqOn g (deck.linTail a z) deck.D := (hd.eqOn _).trans hl.2
  have ht' := ha.host.linTail_reg (u := a) hv hl.1.reg (X.cons 0 y) ⟨hy, trivial⟩
  exact Prod.ext (eq hy) (pd_eq_boundary (hs hy) (eq.eventuallyEq_of_mem self_mem_nhdsWithin)
    0 ((hm.cAt _).lower (by exact_mod_cast show 1 ≤ j by unfold j Aug.work; omega))
    (ht'.lower one))

/-- Periodic response to a raw line, with compatible external force. -/
public theorem response (fw : Forward) (rest : Rest)
    {c : ℋ ℝ} (hs : S.Ok) (hx : S.Small (fun _ ↦ c) x)
    (hp : Ev x.Periodic) (hv : Ev (Source.Valid x.msg))
    (hf : Ev (EqOn (still.dacc x) (f ∘ deck.phi) deck.D)) :
    Ev (deck.LinOrbit (0, x.msg, f) (vary x)) ∧
    Ev (Tracks x) ∧
    Ev (Cyl.Periodic (still.dacc x) Δ) ∧
    ∃ c : ℋ ℝ, S.Small (fun _ ↦ c) (still.dtrim x) := by
  have h : Sweep S (fun _ ↦ 1 + |c|) x :=
    ⟨hs, StepEnv.const (Ev.all (by intro; positivity)),
     hx.mono (fun _ ↦ Dom.of_le (Ev.all (by intro; price))), hv, fw, rest⟩
  obtain ⟨he, hp⟩ := Ev.and_iff.mp (periodic fw hs hx hp)
  refine ⟨orbit hs h.coarse hv he ?_, h.tracks, hp, _, h.coarse⟩
  evt [h.tracks, hf] with ht hf
  exact ⟨(ht.lin f).mpr hf, ht.tail⟩

end

/-! ## Agreement and recognition -/

section
variable [Cur]

/-- Deck variation with feed fixed. -/
def probe (z : Orb) (s : ℝ) : Play cfg :=
  deck.withVars deck.feed (deck.path + s • z)

theorem cusp_deriv (z : Orb) (y : X 4) :
    deck.linCusp 0 z y = deriv (fun s ↦ (probe z s).cusp y) 0 := by
  unfold Play.linCusp Play.lin
  simp only [smul_zero, add_zero]
  rfl

theorem tail_zero (ha : Anchored) (z : Orb) (hs : z.slots = 0) :
    EqOn z.g 0 (deck.lab univ) ↔ EqOn (deck.linTail 0 z) 0 deck.D := by
  have fixed (hr : ∀ t, z.g (deck.ray t) = 0) (y) :
      deck.linTail 0 z y = z.g (deck.phi y) :=
    deck.linTail_fixed 0 hs (hr _)
  constructor
  · intro h y hy
    rw [fixed (fun t ↦ h ⟨_, ⟨ha.host.stage.ray t, trivial⟩, rfl⟩)]
    exact h ⟨y, ⟨hy, trivial⟩, rfl⟩
  · intro h
    have hr t : z.g (deck.ray t) = 0 := by
      have e s : (probe z s).cusp (X.cons t focus) = 0 := by
        rw [Play.cusp, X.tail_cons]
        exact cusp_zero _ _ _ _ ha.station_ok.profile _
      have hz : deck.linCusp 0 z (X.cons t focus) = 0 := by simp [cusp_deriv, e]
      have zero := h (ha.host.stage.ray t)
      rw [Play.linTail, Pi.sub_apply, hz, sub_zero, deck.linG_fixed hs] at zero
      exact zero
    rintro _ ⟨y, hy, rfl⟩
    exact (fixed hr y).symm.trans (h hy.1)

variable [Setup]

/-- Recover lab variation from slots plus remainder.
No hypothesis on solution. -/
public theorem Anchored.tail_iff (ha : Anchored) {x y : Orb}
    (hx : deck.Reg univ cfg.W x)
    (hy : deck.Reg univ cfg.W y) :
    deck.Same univ x y ↔
      x.slots = y.slots ∧ EqOn (deck.linTail 0 x) (deck.linTail 0 y) deck.D := by
  have sub : EqOn (deck.linTail 0 (x - y)) (deck.linTail 0 x - deck.linTail 0 y) deck.D := by
    intro z hz
    have hv : Source.Valid (0 : Feed ℝ).profile := .zero
    have h := ha.host.linSnap_sub hv hx (mem_univ (z 0)) hv hy
    rw [sub_self] at h
    have hm : X.tail z ∈ deck.slice (z 0) := by
      change X.cons (z 0) _ ∈ deck.D
      rwa [X.cons_tail]
    rw [← X.cons_tail z]
    exact congrArg Prod.fst (h.2 hm)
  constructor
  · intro h
    have hs := funext fun t ↦ h.slots (mem_univ t)
    have hh := (tail_zero ha (x - y) (sub_eq_zero.mpr hs)).mp
      (fun _ hy ↦ sub_eq_zero.mpr (h.g hy))
    exact ⟨hs, fun _ hy ↦ sub_eq_zero.mp ((sub hy).symm.trans (hh hy))⟩
  · rintro ⟨hs, h⟩
    have hh := (tail_zero ha (x - y) (sub_eq_zero.mpr hs)).mpr
      (fun _ hy ↦ (sub hy).trans (sub_eq_zero.mpr (h hy)))
    exact ⟨fun _ _ ↦ congrFun hs _, fun _ hy ↦ sub_eq_zero.mp (hh hy)⟩

/-- Track coming from a decoded run. -/
theorem Tracks.recovers {f : TenF} {z : Orb}
    (h : Tracks (decode z)) (ha : Anchored)
    (hz : deck.Lin univ (.ofForce f) z)
    (fix : still.dtrim (decode z) = decode z)
    (slots : (vary (decode z)).slots = z.slots) :
    EqOn (still.dacc (decode z)) (f ∘ deck.phi) deck.D := by
  apply (h.lin f).mp
  have he := h.tail
  rw [fix] at he
  have hh := (ha.tail_iff hz.reg h.reg).mpr ⟨slots.symm, he⟩
  exact hz.congr_open ha.host isOpen_univ isLowerSet_univ hh h.reg

end

/-! ## Slot-error cancellation on decoding

Under the lower barrier, the cusp vanishes. Thus decoding preserves
the metric and its first variation there, in moving and hence also
in fixed coordinates. This suffices even for operations reading
jets right at the axis, by continuity from the interior. -/

namespace Target

omit [Epoch] in
/-- Slot velocity sees matching lab jets to first order on a curve. -/
theorem velocity_contact {c : Source.Config} {k : Frozen} {b : Rates} {t : ℝ}
    {z : Source.Slots c} {g dg : TenF} {u : ℝ → TenF}
    (hok : Source.Usable (c.arity + 1) k g b t z)
    (hd : CAt (c.arity + 1) dg (z.pose.event t))
    (hr : CAt (c.arity + 1) (uncurry u) (0, z.pose.event t))
    (he : JEq (z.pose.event t) (c.arity + 1) (u 0) g)
    (he' : JEq (z.pose.event t) c.arity (fun x ↦ deriv (fun s ↦ u s x) 0) dg)
    (dz : Source.Slots c) :
    Source.Run 0 (fun s ↦ Source.velocity k (u s) b t (z + s • dz))
      (Source.velocity k g b t z)
      (Source.linVelocity k g dg b 0 t z dz) := by
  have hu : Source.Usable (c.arity + 1) k (u 0) b t z :=
    { hok with temporal := by unfold tensor; rw [he.value]; exact hok.temporal
               reg := he.left }
  constructor
  · rw [zero_smul, add_zero, Source.velocity_eq (hu.of_le le_self_add),
      Source.velocity_eq (hok.of_le le_self_add), he.tape le_self_add]
  · have d := Source.velocity_curve hu hr (hasDerivAt_const _ b)
      (hasDerivAt_affine z dz 0) rfl (by simp)
    rw [he.tape (by simp), he'.tape le_rfl] at d
    rw [Source.linVelocity_eq hok hd]
    exact d

/-- Residual on the line through decode, using actual slot variation
of the target. -/
def mis [Cur] (z : Orb) (s : ℝ) : ℝ → Source.Slots cfg :=
  (still + s • decode z).conf.residual rates deck.law.base
    (fun t ↦ (station.slots t).2 + s • (z.slots t).2)

section
variable [Cur]

abbrev under := Spool.plain.slow.under

def raw (z : Orb) (s : ℝ) : Cfg cfg := (still + s • decode z).conf

theorem silent (ha : Anchored) {y : X 4} (hy : y ∈ under) (L : ℝ) (a : Ten ℝ) (v : Source.Slots cfg) :
    Source.cusp a v rates L (fun _ ↦ station.profile) (y 0) (X.tail y) = 0 := by
  by_cases hp : X.tail y = focus
  · rw [hp]
    exact cusp_zero _ _ _ _ ha.station_ok.profile _
  obtain ⟨_, hs⟩ := ha.deck_ok.nest.sturdy
  exact ((Tail.silent_lo hs.center hs.weights hp hy.2).self_of_nhds
    _ _ (fun _ ↦ ha.deck_ok.fits) _).2 a v

theorem base (ha : Anchored) {y : X 4} (hy : y ∈ under) : still.rem y = deck.G y := by
  change deck.G y - Source.cusp _ _ _ _ _ _ _ = _
  rw [silent ha hy, sub_zero]

theorem delta (ha : Anchored) (z : Orb) {y : X 4} (hy : y ∈ under) :
    (decode z).rem y = deck.linG z y := by
  have hz s : (probe z s).cusp y = 0 := by
    rw [Play.cusp, show (probe z s).rates = rates from ha.rate]
    exact silent ha hy _ _ _
  change deck.linG z y - deck.linCusp 0 z y = _
  simp [cusp_deriv, hz]

/-- Decoder test at one index. -/
structure Exact (f : TenF) (z : Orb) : Prop where
  anchor : Anchored
  solution : deck.Lin univ (.ofForce f) z
  axis (t : ℝ) : X.cons t focus ∈ under
  dense : under ⊆ closure (interior under)
  inside : under ⊆ deck.D
  stillReg : COn cfg.W still.rem deck.D

namespace Exact
variable {g : TenF} {v : Orb} (h : Exact g v)
include h

variable {y : X 4}

omit h in
theorem pose_zero (v : Orb) : (raw v 0).pose = deck.pose := by
  simp only [raw, zero_smul, add_zero]; rfl

omit h [Epoch] [Cur] in
theorem affine_joint {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f g : A → B} {y : A} {n : ℕ∞}
    (hf : CAt n f y) (hg : CAt n g y) :
    CAt n (fun a ↦ f a.2 + a.1 • g a.2) ((0 : ℝ), y) :=
  (CAt.thenPost contDiffAt_snd hf).add (contDiffAt_fst.smul (CAt.thenPost contDiffAt_snd hg))

theorem image_open : IsOpen (deck.phi '' interior under) :=
  h.anchor.host.solves.charts.homeo.isOpenMap _ isOpen_interior

theorem mem (hy : y ∈ under) : deck.phi y ∈ deck.lab univ :=
  ⟨_, ⟨h.inside hy, trivial⟩, rfl⟩

theorem val : EqOn (raw v 0).lab deck.g (deck.phi '' interior under) := by
  rintro _ ⟨y, hy, rfl⟩
  simp only [raw, zero_smul, add_zero]
  change still.rem (deck.psi (deck.phi y)) = _
  rw [h.anchor.host.solves.charts.psi_phi]
  exact base h.anchor (interior_subset hy)

theorem dense_jets {f g : TenF} {n : ℕ∞} {t : ℝ} (hf : CAt n f (deck.ray t))
    (hg : CAt n g (deck.ray t)) (he : EqOn f g (deck.phi '' interior under)) :
    JEq (deck.ray t) n f g := by
  apply JEq.of_closure hf hg
  apply closure_mono _ (mem_closure_image
    h.anchor.host.solves.charts.homeo.continuous.continuousAt
    (h.dense (h.axis t)))
  exact interior_maximal he h.image_open

variable [Setup]

theorem lab (hy : y ∈ under) :
    CAt cfg.W (uncurry fun s ↦ (raw v s).lab) (0, deck.phi y) := by
  have hd := h.inside hy
  exact lab_reg h.anchor (fun s ↦ (raw v s).pose) (fun s ↦ (raw v s).rem) (pose_zero v)
    (affine_joint (h.anchor.host.solves.sol.reg.slots _ trivial).fst.fst
      (h.solution.reg.slots _ trivial).fst.fst)
    (affine_joint (h.stillReg _ hd)
      (h.anchor.host.linTail_reg (u := 0) Source.Valid.zero h.solution.reg _ ⟨hd, trivial⟩))

/-- The decoded raw metric has the prescribed derivative on the silent interior. -/
theorem derivative :
    EqOn (fun x ↦ deriv (fun s ↦ (raw v s).lab x) 0) v.g
      (deck.phi '' interior under) := by
  rintro _ ⟨y, hy', rfl⟩
  have hy := interior_subset hy'
  have hv := h.anchor.host.solves.sol.ok.pose (y 0) trivial
  let p := fun s ↦ (raw v s).chart y
  have pe : p 0 = deck.phi y := congrArg (Source.chart · y) (pose_zero v)
  have dp : HasDerivAt p (deck.displace v y) 0 := Play.dphi (p := deck) (z := y) 0 v hv
  have dr : HasDerivAt (fun s ↦ (raw v s).lab (p s)) (deck.linG v y) 0 := by
    rw [←delta h.anchor v hy]
    refine (hasDerivAt_affine (still.rem y) ((decode v).rem y) 0).congr_of_eventuallyEq ?_
    have tend : ContinuousAt (fun s ↦ (raw v s).pose (y 0)) 0 :=
      (hasDerivAt_affine (deck.pose (y 0)) (v.slots (y 0)).1.1 0).continuousAt
    rw [← pose_zero v] at hv
    filter_upwards [tend.eventually hv.eventually] with s hs
    change (raw v s).rem (Source.unchart _ (Source.chart _ y)) = _
    rw [Source.unchart_chart hs]
    rfl
  have d := (h.lab hy).diff one
  have pair : HasDerivAt (fun s ↦ (s, p s)) (1, deck.displace v y) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk dp
  have e := (d.along_path pair (Prod.ext rfl pe)).unique dr
  rw [fderiv_uncurry d, (h.val.eventuallyEq_of_mem (h.image_open.mem_nhds ⟨_, hy', rfl⟩)).fderiv_eq,
    Play.linG_eq hv ((h.anchor.host.solves.sol.reg.g _ (h.mem hy)).diff one)
      ((h.solution.reg.g _ (h.mem hy)).diff one)] at e
  exact add_right_cancel e

/-- Slot-error cancellation on decoding (raywise at one index). -/
theorem accurate (t : ℝ) : Source.Run 0 (fun s ↦ mis v s t) 0 0 := by
  have sol := h.anchor.host.solves.sol.slots t trivial
  have mis_eq (s : ℝ) : mis v s t =
      (deck.velocity t + s • deck.linVelocity (.ofForce g) v t) -
        Source.velocity deck.par.base (raw v s).lab deck.rates t (deck.slots t + s • v.slots t) := by
    have d := sol.add ((h.solution.slots t trivial).const_smul s)
    unfold mis Cfg.residual
    rw [← d.deriv, show deck.rates = rates from h.anchor.rate]
    rfl
  simp_rw [mis_eq]
  -- Lab variations from the silent interior determine ray velocity.
  have hu := h.anchor.host.usable t
  have hx := h.axis t
  have hr := (h.lab hx).lower cfg.arity_one_W
  have hd := (h.solution.reg.g _ (h.mem hx)).lower cfg.arity_one_W
  have val := h.dense_jets hr.right hu.reg h.val
  have der := h.dense_jets
    ((hr.fderiv_fst le_rfl).right.clm_apply (CAt.const 1))
    (hd.lower le_self_add) h.derivative
  let a := deck.velocity t
  let b := deck.linVelocity (.ofForce g) v t
  have r : Source.Run 0 _ a b :=
    velocity_contact (u := fun s ↦ (raw v s).lab) hu hd hr val der (v.slots t)
  simpa only [sub_self] using (Source.Run.line a b).sub r

end Exact
end

theorem accurate [Setup] (h : Target S w f z) (fw : Forward) :
    Ev (∀ t, Source.Run 0 (fun s ↦ mis z s t) 0 0) := by
  have stillReg : Ev (∀ y ∈ deck.D, CAt cfg.W still.rem y) := by
    rw [Ev.forall_iff]; intro y; rw [Ev.imp_iff]; intro hy
    exact (fw.tiny.rem y).uc hy _ (by
      exact_mod_cast show cfg.W ≤ kRem from le_trans (by omega) core_depth)
  have good := fw.plain.good Setup.rims
  evt [Setup.anchored, h.lin, good.under_axis, good.under_dense, good.under_wedge, stillReg]
    with ha hl hr hd hi hs
  exact (show Exact f z from ⟨ha, hl, hr, hd, hi, hs⟩).accurate

/-! ## Vanishing first-order correction -/

def dial (S : Spool) (w : ℋ (ℝ → ℝ)) (T : ℋ ℝ) : Dial (X 1) (Fin 1) :=
  ⟨K.g, 0, T, S.R, pc w, .simple⟩

def voices (z : ℋ Orb) : ℋ (X 1 → ℝ → Source.Voices cfg) :=
  fun q t ↦ (station.slots t).2 + q 0 • (z.slots t).2

variable (h : Target S w f z) (fw : Forward) (rest : Rest)
include h fw rest

theorem sweep : Sweep S w (decode z) :=
  ⟨h.ok, h.step, h.small, Ev.all Source.Valid.zero, fw, rest⟩

theorem primed (T : ℋ ℝ) : (dial S w T).Primed rates
    (fun q ↦ (line (decode z) q).conf)
    (fun _ ↦ deck.law.base)
    (voices z) :=
  (h.sweep fw rest).onLine.2 (fun t ↦ (z.slots t).2) (fun t ↦ (h.slots t).snd.mono (cost t)) T

theorem regular (t : ℋ ℝ) : UCAt ⊤ (uncurry fun q ↦
    (line (decode z) q).conf.residual rates deck.law.base (voices z q)) (0, t) := by
  have hp := h.primed fw rest t
  have tr := hp.trace.sym t (Ev.all le_rfl)
  have dt := tr.fst.pd_fiber () (l := ⊤) le_top
  intro n _
  evt [dt.uc n le_top, tr.uc n le_top, hp.germ, (hp.safe t (Ev.all le_rfl)).mem] with d r g m
  have vel := CAt.thenPost r ((Cfg.Trace.rate_reg hp.good _ m).lower le_top)
  refine CAt.congr (d.sub vel) ?_
  exact g.mono fun _ h ↦ congrArg (_ - ·) (Source.velocity_eq (h _ le_rfl))

variable [Setup]

theorem armed (T : ℋ ℝ) : (dial S w T).Armed rates
    (fun q ↦ (line (decode z) q).conf)
    (fun _ ↦ deck.law.base)
    (voices z) 0 := by
  have hp := h.primed fw rest T
  have ha := h.accurate fw
  refine ⟨hp, ?_, ?_, .inr (ha.mono fun h t _ ↦ (h t).eq)⟩
  · apply Dom.of_le
    exact Ev.all (by intro; simp)
  · intro t _
    exact Track.blend (a := 0) (b := 0) ⟨h.regular fw rest t,
      ha.mono fun e ↦ Eventually.of_forall e⟩ Sym.zero Sym.zero

theorem slots_fixed :
    Ev (∀ t, HasDerivAt (fun s ↦ (path (decode z) s).slots t) (z.slots t) 0) := by
  rw [Ev.forall_iff]; intro t
  have c := (h.armed fw rest t).trim.change.sym t (Ev.all le_rfl)
  evt [free c] with e
  have a : HasDerivAt (fun s ↦
      (path (decode z) s).slots t - (deck.slots t + s • z.slots t)) 0 0 :=
    HasDerivAt.fst_val e
  simpa using a.fun_add (hasDerivAt_affine (deck.slots t) (z.slots t) 0)

theorem fixed :
    Ev (still.dtrim (decode z) = decode z ∧ (vary (decode z)).slots = z.slots) := by
  have trim (T : ℋ ℝ) := (h.armed fw rest T).trim
  have rem : Ev (∀ y, HasDerivAt (fun s ↦ (path (decode z) s).rem y) ((decode z).rem y) 0) := by
    rw [Ev.forall_iff]; intro y
    evt [free ((trim (y 0)).correction y (Ev.all le_rfl))] with e
    have d := (hasDerivAt_affine (still.rem y) ((decode z).rem y) 0).add e
    rw [add_zero] at d
    exact d
  evt [rem, h.slots_fixed fw rest] with hr hs
  exact ⟨Prod.ext (Prod.ext (funext fun t ↦ (HasDerivAt.fst_val (hs t)).deriv)
    (funext fun y ↦ (hr y).deriv)) rfl, funext fun t ↦ (hs t).deriv⟩

/-- Hence these decoded directions are fixed by trim to first order,
and have the desired linearized acceleration. -/
public theorem realized :
    Ev (still.dtrim (decode z) = decode z ∧
        EqOn (still.dacc (decode z)) (f ∘ deck.phi) deck.D) := by
  evt [h.fixed fw rest, (h.sweep fw rest).tracks, Setup.anchored, h.lin] with hx ht ha hz
  exact ⟨hx.1, ht.recovers ha hz hx.1 hx.2⟩

end Target

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom
