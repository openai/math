module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Glass.Test
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

/-!
# Families through the aperture

Near-internality of the tape through families of parameters. This
includes joint dependence of the readings on the pulse call inputs (here
we vary appointment and patch parameters, not the test side or bump
itself). Also records linearity in NI tests, and localization on the
sensor side.

* Joint near-internality
* Analytic tape lemmas (also later for spatial analyticity)
* Application to synthetic readings: `Hearing.OK`
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Glass

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Estimates FastMatrix
open PlaneKinematics Sharp KernelSynthesis PressureLaw

-- Calibrate lemmas under common hypotheses throughout each stage.

variable [Scale] [params : Params] [HarmonicTransfer.FarApart]

variable [Trip]
open Trip Beam GramTriple Loom

/-! ### Joint near-internality -/

section
open Function (uncurry)
section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

/-- Joint NI on the tape. -/
abbrev Joint (S : Set X) {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    (f : X → 𝓡 → Y) :=
  NearlyInternalOn (uncurry f) (S ×ˢ tape)

variable {S : Set X}

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] {f : X → 𝓡 → Y}

section

omit [HarmonicTransfer.FarApart]

lemma joint_const {a : X → Y} (h : NearlyInternalOn a S) : Joint S (fun x _ => a x) :=
  h.comp NearlyInternalOn.id.fst (fun _ hx => hx.1)

lemma joint_at (h : Joint S f) {t : X → 𝓡} (ht : NearlyInternalOn t S) (mem : MapsTo t S tape) :
    NearlyInternalOn (fun x => f x (t x)) S :=
  h.comp (NearlyInternalOn.id.prod ht) (fun _ hx => ⟨hx, mem hx⟩)

lemma joint_watch (h : Joint S f) : NearlyInternalOn (uncurry f) (S ×ˢ finalWatch) :=
  h.mono (prod_mono Subset.rfl watch_tape)

lemma joint_intervalIntegral {f : X → 𝓡 → 𝓡} (h : Joint S f) {e} (he : e ∈ tape) :
    Joint S (fun x t => intervalIntegral e t (f x)) :=
  NearlyInternalOn.intervalIntegral_joint h tape_ord he

end

end

variable {g v : X → Test}

omit [HarmonicTransfer.FarApart] in
lemma joint_hor (h : Joint S g) {e} (he : e ∈ tape) {a} (ni : NearlyInternalOn a S) :
    Joint S (fun x => Shape.hor (a x) e (g x)) :=
  Shape.niOn_hor_joint tape_ord he (g := g) h ni

/-- A legal positive shape family on a tape; operations below act on
the whole reel at once. -/
structure Reel (S : Set X) (g : X → Test) : Prop where
  ni : Joint S g
  pos : ∀ x ∈ S, ∀ t ∈ tape, (g x t).Pos

namespace Reel

variable (h : Reel S g)
include h

section

omit [HarmonicTransfer.FarApart]

lemma joint_pos : ∀ p ∈ S ×ˢ tape, (g p.1 p.2).Pos :=
  fun _ hp => h.pos _ hp.1 _ hp.2

lemma congr {g'} (eq : ∀ x ∈ S, EqOn (g' x) (g x) tape) : Reel S g' :=
  ⟨h.ni.congr (fun _ hp => eq _ hp.1 hp.2), fun _ hx _ ht => (eq _ hx ht).symm ▸ h.pos _ hx _ ht⟩

lemma Q : Joint S (fun x t => (g x t).Q) := h.ni.fst.fst
lemma η : Joint S (fun x t => (g x t).η) := h.ni.fst.snd
lemma D : Joint S (fun x t => (g x t).D) := h.ni.snd
lemma r : Joint S (fun x t => (g x t).r) := h.Q.div h.D (fun _ hp => (h.joint_pos _ hp).2.ne')

lemma clock : Joint S (fun x => pathT (g x)) :=
  Shape.niOn_clock_joint tape_ord tape_launch (g := g) h.ni

lemma hor {a} (ni : NearlyInternalOn a S) : Reel S (fun x => Shape.hor (a x) launch (g x)) :=
  ⟨joint_hor h.ni tape_launch ni, fun _ hx _ ht => (h.pos _ hx _ ht).shift _⟩

end

variable {f : X → Flag} (nf : NearlyInternalOn f S) (det : ∀ x, (f x).det = 1)
include nf det

omit [HarmonicTransfer.FarApart] in
lemma rotate : Reel S (fun x t => (f x).rotate (g x t)) :=
  ⟨Flag.niOn_rotate (joint_const nf) (fun _ _ => det _) h.ni h.joint_pos,
    fun _ hx _ ht => (h.pos _ hx _ ht).rotate (det _)⟩

omit [HarmonicTransfer.FarApart] in
lemma drotate (nv : Joint S v) :
    Joint S (fun x t => (f x).drotate (g x t) (v x t)) :=
  Flag.niOn_drotate (joint_const nf) (fun _ _ => det _) h.ni h.joint_pos nv

end Reel

/-- Family prerequisites: pointwise design hypotheses on a common
timeline; axes shape data jointly NI in both sensor inclinations. -/
structure Lineup (S : Set X) (d : X → Fix) : Prop where
  law : ∀ x ∈ S, (d x).Law
  f : NearlyInternalOn (fun x => (d x).f) S
  b : NearlyInternalOn (fun x => (d x).b) S
  shapes : ∀ a, Sight a → Joint S (fun x => (d x).o.g a)

namespace Fix

variable (d : Fix)

/-- Intermediate nominal or perturbed ideal-script shapes and tests. -/
def spun (g : Test) (t) := d.pivot.rotate (d.wire.lens g t)
def dspun (e) (g v : Test) (t) :=
  d.pivot.drotate (d.wire.lens g t) (Shape.hor d.L e v t)

omit [HarmonicTransfer.FarApart] in
lemma current (g t) : d.wire.shape g t = d.tip.rotate (d.wire.kick g t) := rfl
omit [HarmonicTransfer.FarApart] in
lemma testing (e g v t) : d.wire.test e g v t =
    d.tip.drotate (d.wire.kick g t) (d.wire.dkick e g v t) := rfl

end Fix

namespace Lineup

variable {d : X → Fix} (h : Lineup S d)
include h

section

omit [HarmonicTransfer.FarApart]

lemma reel {a} (ha : Sight a) : Reel S (fun x => (d x).o.g a) :=
  ⟨h.shapes a ha, fun _ hx _ ht => ((h.law _ hx).true.moves a).pos _ (route ht)⟩

lemma center : MapsTo (fun x => (d x).f) S tape := fun _ hx => (h.law _ hx).center

lemma pivot : NearlyInternalOn (fun x => (d x).pivot) S :=
  (h.b.neg.prod (.const _)).prod (.const _)

lemma hinge : NearlyInternalOn (fun x => (d x).h) S :=
  (NearlyInternalOn.const 1).add ((NearlyInternalOn.const δ).mul h.b)

lemma tip : NearlyInternalOn (fun x => (d x).tip) S :=
  ((NearlyInternalOn.const δ).prod h.hinge.neg).prod ((NearlyInternalOn.const 1).prod h.b.neg)

lemma T {a} (ha : Sight a) : Joint S (fun x => (d x).o.T a) := (h.reel ha).clock

end

omit h [HarmonicTransfer.FarApart] in
lemma turn_tape : turn ∈ tape := ⟨launch_le, turn_gate.trans gate_finish⟩

lemma power : NearlyInternalOn (fun x => (d x).L) S :=
  h.b.div (joint_at (h.T .base) (.const _) (fun _ _ => turn_tape))
    (fun _ hx => ((h.law _ hx).true.turn_pos .base).ne')

lemma lens (r : Reel S g) : Reel S (fun x => (d x).wire.lens (g x)) :=
  r.hor h.power

lemma spun (r : Reel S g) : Reel S (fun x => (d x).spun (g x)) :=
  (h.lens r).rotate h.pivot (fun x => (d x).pivot_det)

lemma spun_nominal : Reel S (fun x => (d x).gP) :=
  (h.spun (h.reel .base)).congr (fun _ hx => (h.law _ hx).pivot_eq)

lemma gain : NearlyInternalOn (fun x => (d x).C) S :=
  (((NearlyInternalOn.const _).div h.hinge (fun _ hx => (h.law _ hx).pivoted)).sub
      (joint_at h.spun_nominal.η h.f h.center)).div
    (joint_at h.spun_nominal.clock h.f h.center)
    (fun _ hx => norm_pos_iff.mp (by trop [(h.law _ hx).parked]))

lemma kick : NearlyInternalOn (fun x => (d x).kick) S :=
  (h.b.div ((NearlyInternalOn.const 1).sub ((NearlyInternalOn.const α).mul h.b))
    (fun _ hx => (h.law _ hx).licensed)).prod h.gain

lemma focus : NearlyInternalOn (fun x => (d x).focus) S := by
  refine (h.f.prod (((h.hinge.pow 2).mul (joint_at h.spun_nominal.r h.f h.center)).inv ?_)).prod
    ((joint_at (h.reel .base).D h.f h.center).prod h.power)
  exact fun _ hx => mul_ne_zero (pow_ne_zero _ (h.law _ hx).pivoted) (r_pos
    (h.spun_nominal.pos _ hx _ (h.center hx))).ne'

section
variable (r : Reel S g)
include r

lemma script : Reel S (fun x => (d x).wire.kick (g x)) :=
  (h.spun r).hor h.gain

lemma current : Reel S (fun x => (d x).wire.shape (g x)) :=
  (h.script r).rotate h.tip (fun x => (d x).tip_det)

lemma state : Joint S (fun x => (d x).wire.state (g x)) :=
  (h.current r).ni.prod (h.current r).clock

variable {e} (he : e ∈ tape) (nv : Joint S v)
include he nv

lemma dspun : Joint S (fun x => (d x).dspun e (g x) (v x)) :=
  (h.lens r).drotate h.pivot (fun x => (d x).pivot_det) (joint_hor nv he h.power)

lemma test : Joint S (fun x => (d x).wire.test e (g x) (v x)) :=
  (h.script r).drotate h.tip (fun x => (d x).tip_det) (joint_hor (h.dspun r he nv) he h.gain)

omit he in
lemma hear [Terminal] [Terminal.Law] (side : Bool)
    (good : ∀ x ∈ S, Terminal.Late (d x).focus gate finish ((d x).wire.state (g x))) :
    NearlyInternalOn (fun x => (d x).hear side (g x) (v x)) S :=
  Terminal.Law.ni side good h.focus (joint_watch (h.state r))
    (joint_watch (h.test r (end_mem side) nv))

end
end Lineup

/-! ### Call through a family -/

omit [HarmonicTransfer.FarApart] in
lemma Fix.pitch (d : Fix) (c : Call) (B : Toot c.bump) (t) :
    deriv (d.tone c) (d.o.T c.a t) =
      (d.o.g c.a d.f).r / d.width c * (dirDerivWithin univ 1 c.note (d.y c t) * (1 / d.width c)) := by
  rw [d.tone_eq, ← deriv_as_dirDerivWithin]
  have dh (z) : HasDerivAt c.note (deriv c.note z) z :=
    ((c.regular B).diff.differentiableAt Filter.univ_mem).hasDerivAt
  have step := ((hasDerivAt_id' (d.o.T c.a t)).sub_const (d.o.T c.a d.f)).div_const (d.width c)
  exact (((dh _).comp (d.o.T c.a t) step).const_mul _).deriv

namespace Lineup

variable {d : X → Fix} (h : Lineup S d) (c : Call)
include h

section

omit [HarmonicTransfer.FarApart]

lemma sensor : Reel S (fun x => (d x).o.g c.a) := h.reel (view _)

lemma width : NearlyInternalOn (fun x => (d x).width c) S :=
  (joint_at (h.sensor c).Q h.f h.center).mul (.const _)

lemma y : Joint S (fun x => (d x).y c) :=
  let j := h.T (view c.θ)
  (j.sub (joint_const (joint_at j h.f h.center))).div (joint_const (h.width c))
    (fun _ hp => ((h.law _ hp.1).width_pos c).ne')

end

variable (B : Toot c.bump)
include B

section

omit [HarmonicTransfer.FarApart]

lemma impulse : Joint S (fun x => (d x).impulse c) := by
  have n : Joint S (fun x t => dirDerivWithin univ 1 c.note ((d x).y c t)) :=
    ((c.regular B).cd uniqueDiffOn_univ 1).ni.comp (h.y c) (mapsTo_univ ..)
  have nz := fun x hx => ((h.law x hx).width_pos c).ne'
  have high := (joint_at (h.sensor c).r h.f h.center).div (h.width c) nz
  have q : Joint S (fun x t => deriv ((d x).tone c) ((d x).o.T c.a t)) :=
    ((joint_const high).mul
      (n.mul (joint_const ((NearlyInternalOn.const 1).div (h.width c) nz)))).congr
      (fun _ _ => Fix.pitch _ _ B _)
  exact ((NearlyInternalOn.const _).mul (h.sensor c).D).mul q

lemma push : Joint S (fun x => (d x).push c) :=
  (h.sensor c).Q.mul (joint_intervalIntegral (h.impulse c B) c.tip)

lemma height : Joint S (fun x => (d x).height c) :=
  joint_intervalIntegral (h.push c B) c.tip

lemma sway : Joint S (fun x => (d x).sway c) :=
  let eta := (h.sensor c).η
  (eta.mul (h.height c B)).sub (joint_intervalIntegral
    (f := fun x t => ((d x).o.g c.a t).η * (d x).push c t)
    (eta.mul (h.push c B)) c.tip)

lemma pulse : Joint S (fun x => (d x).pulse c) :=
  (((h.sensor c).Q.mul (h.height c B)).prod (h.sway c B)).prod (.const _)

lemma beginTest : Joint S (fun x => (d x).beginTest c) :=
  (h.sensor c).drotate (.const _) (fun _ => c.det) (h.pulse c B)

end

lemma answer [Terminal] [Terminal.Law] : NearlyInternalOn (fun x => (d x).answer c) S :=
  h.hear (h.reel .base) (h.beginTest c B) c.side (fun _ hx => (h.law _ hx).nominal)

end Lineup

/-! ### Single tape; linearity and causality -/

omit [HarmonicTransfer.FarApart] in
lemma joint_repeat {v : Test} (nv : NearlyInternalOn v tape) : Joint S (fun _ => v) :=
  nv.comp NearlyInternalOn.id.snd (fun _ hp => hp.2)

omit [HarmonicTransfer.FarApart] in
lemma joint_row {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] {v : X → 𝓡 → Y}
    (j : Joint S v) {x} (hx : x ∈ S) : NearlyInternalOn (v x) tape :=
  j.comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id) (fun _ ht => ⟨hx, ht⟩)

variable {g' : Test}

structure Single (g : Test) : Prop where
  ni : NearlyInternalOn g tape
  pos : ∀ t ∈ tape, (g t).Pos

omit [HarmonicTransfer.FarApart] in
lemma Single.reel (r : Single g') : Reel S (fun _ => g') :=
  ⟨joint_repeat r.ni, fun _ _ => r.pos⟩

end

variable {g v g' w : Test} {e : 𝓡}

/-- Affine-style linear combination, as equality through a tape only. -/
def Combo (a : 𝓡) (v w z : Test) := ∀ t ∈ tape, z t = a • v t + w t

namespace Combo
variable {a : 𝓡} {z : Test}

omit [HarmonicTransfer.FarApart] in
lemma spin (c : Combo a v w z) (g : Test) (hg : ∀ t ∈ tape, (g t).Pos)
    {f : Flag} (hf : f.det = 1) :
    Combo a
      (fun t => f.drotate (g t) (v t))
      (fun t => f.drotate (g t) (w t))
      (fun t => f.drotate (g t) (z t)) := by
  intro t ht
  dsimp only
  rw [c t ht, Flag.drotate_linear hf (hg t ht)]

open Shape

omit [HarmonicTransfer.FarApart] in
lemma hor (c : Combo a v w z) (he : e ∈ tape)
    (hv : NearlyInternalOn v tape) (hw : NearlyInternalOn w tape) (L) :
    Combo a (hor L e v) (hor L e w) (hor L e z) := by
  intro t ht
  have sub := tape_ord.uIcc_subset he ht
  have x := (niOn_Q hv).mono sub
  have y := (niOn_Q hw).mono sub
  have q : clock z e t = a • clock v e t + clock w e t := by
    rw [clock, clock, clock, ← intervalIntegral_smul x, ← intervalIntegral_add
      ((NearlyInternalOn.const _).smul x) y]
    refine intervalIntegral_congr (fun s hs => ?_)
    rw [c s (sub hs), add_Q, smul_Q, smul_eq_mul]
  rw [Shape.hor, Shape.hor, Shape.hor, q, c t ht]
  refine Shape.ext ?_ ?_ ?_ <;>
    simp [add_Q, smul_Q, add_η, smul_η, add_D, smul_D]
  ring

end Combo

namespace Fix

variable (d : Fix)

open PlaneKinematics.Shape (hor_agrees clock_agrees) in
omit [HarmonicTransfer.FarApart] in
lemma respects {I : Set 𝓡} (ord : I.OrdConnected) (ha : launch ∈ I) (he : e ∈ I)
    (x : EqOn g g' I) (y : EqOn v w I) :
    EqOn (d.wire.state g) (d.wire.state g') I ∧
    EqOn (d.wire.test e g v) (d.wire.test e g' w) I := by
  have L : EqOn (d.wire.lens g) (d.wire.lens g') I := hor_agrees ord ha x d.L
  have p : EqOn (d.spun g) (d.spun g') I := fun _ ht => congrArg _ (L ht)
  have k : EqOn (d.wire.kick g) (d.wire.kick g') I := hor_agrees ord ha p d.C
  have s : EqOn (d.wire.shape g) (d.wire.shape g') I := fun _ ht =>
    congrArg d.tip.rotate (k ht)
  have dp : EqOn (d.dspun e g v) (d.dspun e g' w) I := by
    intro t ht
    rw [dspun, dspun, L ht, hor_agrees ord he y d.L ht]
  have dk : EqOn (d.wire.dkick e g v) (d.wire.dkick e g' w) I := hor_agrees ord he dp d.C
  refine ⟨fun _ ht => Prod.ext (s ht) (clock_agrees ord ha s ht), ?_⟩
  intro t ht
  rw [testing, testing, k ht, dk ht]

namespace Law

variable {d} (H : d.Law)
include H

omit [HarmonicTransfer.FarApart] in
lemma single₀ : Single (d.o.g α) :=
  ⟨(H.true.moves _).reg.ni.mono route, fun _ ht => (H.true.moves _).pos _ (route ht)⟩

omit [HarmonicTransfer.FarApart] in
lemma constant {X : Type} {X₀ : ℕ → Type} [Model X X₀] (S : Set X) :
    Lineup S (fun _ => d) :=
  ⟨fun _ _ => H, .const _, .const _, fun _ _ =>
    joint_repeat ((H.true.moves _).reg.ni.mono route)⟩

variable (r : Single g)
include r

lemma dspun_ni (he : e ∈ tape) (hv : NearlyInternalOn v tape) :
    NearlyInternalOn (d.dspun e g v) tape :=
  joint_row ((H.constant tape).dspun r.reel he (joint_repeat hv)) he

lemma test_ni (he : e ∈ tape) (hv : NearlyInternalOn v tape) :
    NearlyInternalOn (d.wire.test e g v) tape :=
  joint_row ((H.constant tape).test r.reel he (joint_repeat hv)) he

lemma state_ni : NearlyInternalOn (d.wire.state g) tape :=
  joint_row ((H.constant tape).state r.reel) tape_launch

lemma combo (he : e ∈ tape) (hv : NearlyInternalOn v tape) (hw : NearlyInternalOn w tape) (a : 𝓡) :
    Combo a (d.wire.test e g v) (d.wire.test e g w) (d.wire.test e g (a • v + w)) := by
  have c : Combo a v w (a • v + w) := fun _ _ => rfl
  have b : Combo a (d.dspun e g v) (d.dspun e g w) (d.dspun e g (a • v + w)) :=
    (c.hor he hv hw d.L).spin (d.wire.lens g)
      (((H.constant tape).lens r.reel).pos _ he) d.pivot_det
  exact (b.hor he (H.dspun_ni r he hv) (H.dspun_ni r he hw) d.C).spin
    (d.wire.kick g) (((H.constant tape).script r.reel).pos _ he) d.tip_det

variable [Terminal] [Terminal.Law]

omit r
variable (side : Bool)

lemma linear (hv : NearlyInternalOn v tape) (hw : NearlyInternalOn w tape) (a : 𝓡) :
    d.hear side (d.o.g α) (a • v + w) = a * d.hear side (d.o.g α) v + d.hear side (d.o.g α) w := by
  have nv := (H.test_ni H.single₀ (end_mem side) hv).mono watch_tape
  have nw := (H.test_ni H.single₀ (end_mem side) hw).mono watch_tape
  unfold hear
  rw [← Terminal.Law.linear a H.nominal nv nw]
  exact Terminal.Law.congr H.nominal (fun _ _ => rfl)
    (fun _ ht => H.combo H.single₀ (end_mem side) hv hw a _ (watch_tape ht.1))

lemma sensor (agree : EqOn v w (Icc launch d.f)) :
    d.hear false (d.o.g α) v = d.hear false (d.o.g α) w := by
  have start : launch ∈ Icc launch d.f := left_mem_Icc.mpr H.center.1
  have test := (d.respects (g := d.o.g α) ordConnected_Icc start start (fun _ _ => rfl) agree).2
  refine Terminal.Law.congr H.nominal (fun _ _ => rfl) ?_
  intro t ht
  exact test ⟨(watch_tape ht.1).1, (show t < d.f from ht.2).le⟩

end Law
end Fix

end

/-!
### Analytic plots through the ideal shape script

For a shape plot we keep track of analytic reciprocals as well. For
a rotated plot the only extra reciprocal needed is the new Q itself,
even to propagate *tangent* plots through the rotation.
-/

open Terminal (units)

/-- Tape of pointwise-in-time analytic plots. -/
abbrev LitDisc {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (g : 𝓡 → 𝓡 → Y) :=
  ∀ t ∈ tape, Disc (fun z => g z t)

abbrev LitPane (g : 𝓡 → Test) :=
  ∀ t ∈ tape, Pane (fun z => g z t)

section

omit [HarmonicTransfer.FarApart]

lemma lit_intervalIntegral {g} (h : Joint units g) (d : LitDisc g) {e} (he : e ∈ tape) :
    LitDisc (fun z t => intervalIntegral e t (g z : 𝓡 → 𝓡)) :=
  fun _ ht =>
    let sub := tape_ord.uIcc_subset he ht
    Disc.ci (fun _ hs => d _ (sub hs)) (fun _ hz => (joint_row h (unit_mem hz)).mono sub)

lemma lit_clock {g} (h : Joint units g) (d : LitDisc g) {e} (he : e ∈ tape) :
    LitDisc (fun z => Shape.clock (g z) e) :=
  lit_intervalIntegral (g := fun z t => (g z t).Q) h.fst.fst (fun _ ht => (d _ ht).fst.fst) he

lemma lit_hor {g} (h : Joint units g) (d : LitDisc g) {e} (he : e ∈ tape) {a} (da : Disc a) :
    LitDisc (fun z => Shape.hor (a z) e (g z)) :=
  fun _ ht =>
    let i := d _ ht
    (i.fst.fst.prodMk (i.fst.snd.add (da.mul (lit_clock h d he _ ht)))).prodMk i.snd

lemma LitPane.disc {g} (d : LitPane g) : LitDisc g := fun _ ht => (d _ ht).disc

lemma LitPane.hor {g} (d : LitPane g) (h : Joint units g) {a} (da : Disc a) :
    LitPane (fun z => Shape.hor (a z) launch (g z)) :=
  fun _ ht => ⟨lit_hor h d.disc tape_launch da _ ht, (d _ ht).invQ, (d _ ht).invD⟩

end

/-- Disc premises through the aperture slots for nominal or
perturbed readings. -/
structure ReelPlot (d : 𝓡 → Fix) (g : 𝓡 → Test) : Prop where
  group : Lineup units d
  input : Reel units g
  pane : LitPane g
  power : Disc (fun z => (d z).L)
  pivot : Disc (fun z => (d z).pivot)
  spun : LitPane (fun z => (d z).spun (g z))
  gain : Disc (fun z => (d z).C)
  tip : Disc (fun z => (d z).tip)
  current : LitPane (fun z => (d z).wire.shape (g z))

namespace ReelPlot

variable {d g} (h : ReelPlot d g)
include h

omit [HarmonicTransfer.FarApart] in
lemma lens : LitPane (fun z => (d z).wire.lens (g z)) :=
  h.pane.hor h.input.ni h.power

lemma script : LitPane (fun z => (d z).wire.kick (g z)) :=
  h.spun.hor (h.group.spun h.input).ni h.gain

lemma state : LitDisc (fun z => (d z).wire.state (g z)) :=
  let i := h.current.disc
  let c := lit_clock (h.group.current h.input).ni i tape_launch
  fun _ ht => (i _ ht).prodMk (c _ ht)

variable {e} (he : e ∈ tape) {v : 𝓡 → Test} (nv : Joint units v) (dv : LitDisc v)
include he nv dv

omit [HarmonicTransfer.FarApart] in
lemma dspun : LitDisc (fun z => (d z).dspun e (g z) (v z)) :=
  fun _ ht => (h.lens _ ht).drotate h.pivot (h.spun _ ht).Q (lit_hor nv dv he h.power _ ht)

lemma test : LitDisc (fun z => (d z).wire.test e (g z) (v z)) :=
  fun _ ht => (h.script _ ht).drotate h.tip (h.current _ ht).Q
    (lit_hor (h.group.dspun h.input he nv) (h.dspun he nv dv) he h.gain _ ht)

omit he in
lemma hear [Terminal] [Terminal.Law] (side : Bool)
    (plot : Terminal.Plot gate finish (fun z => (d z).focus) (fun z => (d z).wire.state (g z))) :
    Disc (fun z => (d z).hear side (g z) (v z)) :=
  Terminal.Law.disc side _ plot (joint_watch (h.group.test h.input (end_mem side) nv))
    (fun _ ht => h.test (end_mem side) nv dv _ (watch_tape ht))

end ReelPlot

/-!
### Synthetic perturbed readings

Along a fixed aperture chain. A coarse stability check suffices here:
the oracle must accept plots on a *tiny* tube around its reference shape
history. We only need a finite number of rational operations through
fixed-cost rotations.
-/

open Oracle (radius)

variable {K H : ℝ}
variable {t : 𝓡}

/-- Coarse price for taking the perturbed chart through the tape. -/
structure Tracks (K : ℝ) (x y : Test) : Prop where
  fst : Single x
  snd : Single y
  cost : ∀ t ∈ tape, FrameTag radius K (x t) (y t)

namespace Tracks

variable {x y : Test} (p : Tracks K x y)
include p

section

omit [HarmonicTransfer.FarApart]

lemma mono (le : K ≤ H) : Tracks H x y :=
  ⟨p.fst, p.snd, fun _ ht => (p.cost _ ht).mono le⟩

lemma signs (small : radius * K ^ 2 < 1) (ht : t ∈ tape) :
    ‖(y t).Q‖ = ‖(x t).Q‖ ∧ ‖(y t).D‖ = ‖(x t).D‖ :=
  let h := (p.cost _ ht).strict small (p.fst.pos _ ht)
  ⟨h.1, h.2.1⟩

lemma clock (ht : t ∈ tape) : PriceTag radius K (pathT x t) (pathT y t) := by
  have sub := tape_ord.uIcc_subset tape_launch ht
  have nx := (Shape.niOn_Q p.fst.ni).mono sub
  have ny := (Shape.niOn_Q p.snd.ni).mono sub
  have short := short_tour (route ht) launch_mem
  constructor
  · exact norm_intervalIntegral_le_short nx short (fun _ hu => (p.cost _ (sub hu)).Q.size)
  · rw [pathT, pathT, Shape.clock, Shape.clock, ← intervalIntegral_sub ny nx]
    exact norm_intervalIntegral_le_short (ny.sub nx) short (fun _ hu => (p.cost _ (sub hu)).Q.error)
  · exact (p.cost _ ht).Q.unit

end

variable (big : 1 ≤ K)
include big

omit [HarmonicTransfer.FarApart] in
lemma hor {a : 𝓡} (ha : ‖a‖ ≤ K) : Tracks (K ^ 2) (Shape.hor a launch x) (Shape.hor a launch y) :=
  let step {g} (r : Single g) : Single (Shape.hor a launch g) :=
    ⟨Shape.niOn_hor tape_ord tape_launch r.ni a, fun _ ht => (r.pos _ ht).shift _⟩
  ⟨step p.fst, step p.snd, fun _ ht => ((p.cost _ ht).mono (by trop [big])).shift
    (((PriceTag.same (p.cost _ ht).Q.unit ha).mul (p.clock ht)).mono (by trop [big]))⟩

omit [HarmonicTransfer.FarApart] in
lemma rotate (small : radius * K ^ 10 < 1) {f : Flag} (det : f.det = 1) (hf : ‖f‖ ≤ K)
    (uq : ∀ t ∈ tape, ‖(f.rotate (x t)).Q‖ ≤ K) :
    Tracks (K ^ 20) (fun t => f.rotate (x t)) (fun t => f.rotate (y t)) :=
  let step {g} (r : Single g) : Single (fun t => f.rotate (g t)) :=
    ⟨Flag.niOn_rotate (.const _) (fun _ _ => det) r.ni r.pos, fun _ ht => (r.pos _ ht).rotate det⟩
  ⟨step p.fst, step p.snd, fun _ ht => (p.cost _ ht).rotate big small hf
    ((step p.fst).pos _ ht) (uq _ ht)⟩

end Tracks

namespace Fix

abbrev shake (d : Fix) (g) := Hearing.Near tape (d.o.g α) radius g

namespace Law

variable {d : Fix} (l : d.Law)
include l

section
variable {g} (h : d.shake g)
include h

lemma entry (ht : t ∈ tape) :
    FrameTag radius (cap 800.01) (d.o.g α t) (g t) := by
  have raw := l.true.all .base (route ht)
  refine (FrameTag.entry (K := cap 800.005) (by tfast) (l.single₀.pos _ ht)
    (by trop []) ?_ (by trop [raw.Q]) (by trop [raw.D]) (h.close _ ht)).mono (by trop [])
  change max (max ‖(d.o.g α t).Q‖ ‖(d.o.g α t).η‖) ‖(d.o.g α t).D‖ ≤ _
  exact max_le (max_le (by trop [raw.Q]) (by trop [raw.η])) (by trop [raw.D])

lemma start : Tracks (cap 800.01) (d.o.g α) g :=
  ⟨l.single₀, ⟨h.ni, fun _ ht => ((l.entry h ht).strict (by trop []) (l.single₀.pos _ ht)).2.2⟩,
    fun _ => l.entry h⟩

lemma trackP : Tracks (cap 800.02) (d.spun (d.o.g α)) (d.spun g) := by
  have pre : Tracks ((cap 800.01) ^ 2) (d.wire.lens (d.o.g α)) (d.wire.lens g) :=
    (l.start h).hor (a := d.L) (by tfast) (by trop [l.power])
  refine (pre.rotate (by trop []) (by trop []) d.pivot_det ?_ ?_).mono (by trop [])
  · simp only [Fix.pivot, kicker, Prod.norm_def]; trop [l.bin_size]
  · intro u hu
    have e := l.pivot_eq hu
    dsimp only at e
    rw [← e]
    trop [l.quick (route hu)]

lemma track₂ : Tracks (cap 800.03) (d.wire.shape (d.o.g α)) (d.wire.shape g) := by
  have pre : Tracks ((cap 800.02) ^ 2) (d.wire.kick (d.o.g α)) (d.wire.kick g) :=
    (l.trackP h).hor (a := d.C) (by tfast) (by trop [l.brake])
  refine (pre.rotate (by trop []) (by trop []) d.tip_det ?_ ?_).mono (by trop [])
  · simp only [Fix.tip, incline, Prod.norm_def]; trop [l.bin_size]
  · intro u hu
    rw [← d.current, ← l.final_eq hu]
    change ‖(d.image u).shape.Q‖ ≤ _
    rw [norm_Q]
    trop [l.window (route hu)]

lemma state_error (ht : t ∈ tape) :
    ‖d.wire.state g t - d.state t‖ ≤ (cap 800.1)⁻¹ := by
  rw [l.state_eq ht]
  have tr := l.track₂ h
  exact (max_le (tr.cost _ ht).error (tr.clock ht).error).trans (by trop [])

lemma trial : Terminal.Late d.focus gate finish (d.wire.state g) :=
  l.terminal ((l.state_ni (l.start h).snd).mono watch_tape)
    (fun _ ht => l.state_error h (watch_tape ht))

end

lemma trial_reel {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {U : Set X} {g} (n : Joint U g) (h : ∀ x ∈ U, d.shake (g x)) :
    Reel U g :=
  ⟨n, fun _ hx => (l.start (h _ hx)).snd.pos⟩

section
variable {g} (pl : Hearing.Plot tape g) (h : ∀ z ∈ units, d.shake (g z))
include pl h

lemma trial_reelPlot : ReelPlot (fun _ => d) g := by
  have group := l.constant units
  have r := l.trial_reel pl.ni h
  have panes : LitPane g := fun _ ht =>
    .auto (pl.disc _ ht)
      (fun _ hz => ((l.start (h _ hz)).signs (by trop []) ht).1)
      (fun _ hz => ((l.start (h _ hz)).signs (by trop []) ht).2)
  have L : LitPane (fun z => d.wire.lens (g z)) := panes.hor pl.ni (.const d.L)
  have P : LitPane (fun z => d.spun (g z)) := fun _ ht =>
    (L _ ht).roll (.const d.pivot)
      (fun _ hz => ((l.trackP (h _ hz)).signs (by trop []) ht).1)
  have G : LitPane (fun z => d.wire.kick (g z)) := P.hor (group.spun r).ni (.const d.C)
  exact ⟨group, r, panes, .const _, .const _, P, .const _, .const _, fun _ ht =>
    (G _ ht).roll (.const d.tip)
      (fun _ hz => ((l.track₂ (h _ hz)).signs (by trop []) ht).1)⟩

lemma trial_plot :
    Terminal.Plot gate finish (fun _ => d.focus) (fun z => d.wire.state (g z)) := by
  have reel := l.trial_reelPlot pl h
  have err (z) (hz : z ∈ units) (u) (hu : u ∈ finalWatch) :
      ‖d.wire.state (g z) u - d.wire.state (g 0) u‖ ≤ (cap 751)⁻¹ := by
    rw [← sub_sub_sub_cancel_right _ _ (d.state u)]
    trop [l.state_error (h z hz) (watch_tape hu), l.state_error (h 0 unit₀) (watch_tape hu)]
  have proj (x y : State) : ‖x.D - y.D‖ ≤ ‖x - y‖ :=
    (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨fun _ hz => l.trial (h _ hz), .const _, .const _,
    joint_watch (reel.group.state reel.input), fun _ ht => reel.state _ (watch_tape ht),
    fun _ _ => rfl, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_,
    fun z hz u hu => (proj _ _).trans (err z hz u hu),
    fun _ hz _ hu => (err _ hz _ hu).trans (by trop [])⟩ <;>
      rw [sub_self] <;> trop []

end

/-- Synthetic oracle legality, at the reference chart. -/
theorem hearing [Terminal] [Terminal.Law] (side) :
    Hearing.OK tape (d.o.g α) radius (d.hear side) where
  ni n h v :=
    (l.constant _).hear (l.trial_reel n h) v side (fun _ hx => l.trial (h _ hx))
  congr h x y :=
    let p := d.respects tape_ord tape_launch (end_mem side) x y
    Terminal.Law.congr (l.trial h) (p.1.mono watch_tape) (fun _ ht => p.2 (watch_tape ht.1))
  plot pl h v := (l.trial_reelPlot pl h).hear v.ni v.disc side (l.trial_plot pl h)
  linear := l.linear side

end Law
end Fix

end PressureFeedback.ShearAmplifier.Glass

end

end OAI.MathematicalPhysics.NavierStokes
