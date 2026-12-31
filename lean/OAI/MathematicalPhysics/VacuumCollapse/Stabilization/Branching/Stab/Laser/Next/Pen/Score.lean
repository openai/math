module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Boardwalk
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Pen.Gain

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Pen

open scoped Names

open_stabilization_methods

/-!
# Estimates for clipped deck equations

See also `Gain` for the core prolongation estimate. This is the main
quantitative toolkit for `EditAPI`. With deck and firm levels fixed,
states and frequency allowed to vary, we obtain:

* Taylor estimates in scaled jets (`Setting`)
* nonlinear slice-energy comparison from `Low` (`low_gap`)
* high-order comparison from low-order control (`top`,
  `linear_top`)

Throughout, frequency can actually be arbitrary, typically chosen as
the WKB frequency itself for high accuracy at moderate orders, or some
large power for polynomial control at much higher orders.

* `Tone P A n a`: scaled jets through order n on A, cost a.
* `Tune P A n a`: input norm (slot cost and `Tone` on first jet).
* `Setting` allows using Taylor estimates through order n.
* `Build` allows using propagation (`top`) to order n (before Sobolev loss).
* `Station` bundles equation setup and geometry.
* `Resident` is an input close at low order; see `build` for constructing
  the hypotheses of propagation about such a state.

Uses of order n involve estimates on classical derivatives;
to go between these and `Iso` we accept order losses.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open scoped SmoothBranching.Ultra.Grow

variable {d : Deck} {q b n m : ℕ} {P a e : Hy ℝ} {A A' : Set Sp}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : Hy (Sp → E)}

/-- Uniform scaled jet estimates on a set, in the uncurried convention.
Definitionally `Sharp` on grounds. -/
def Tone (P : Hy ℝ) (A : Set Sp) (n : ℕ) (a : Hy ℝ) (f : Hy (Sp → E)) :=
  ∀ x : Hy Sp, Ev (x ∈ A) → Wig P x n a f

lemma jet_j1 {x : Hy Sp} (h : AtCost (n+1) a f x) : AtCost n a (WJ.j1 f) x :=
  (h.less n.le_succ).prodMk (JetAt.pi fun i =>
    h.fderiv.map (ContinuousLinearMap.apply ℝ E (Pi.single i 1 : Sp)))

namespace Tone
open SmoothBranching.Extensions

lemma lower (h : Tone P A n a f) (le : m ≤ n) : Tone P A m a f :=
  fun _ hx => (h _ hx).lower le

lemma mono (h : Tone P A n a f) (le : a ≲ e) : Tone P A n e f :=
  fun _ hx => (h _ hx).mono le

lemma congr (h : Tone P A n a f) (eq : Ev (f = g)) : Tone P A n a g :=
  fun _ hx => (h _ hx).congr eq

lemma agree (h : Tone P A n a f) (o : IsOpen A) (eq : Ev (EqOn f g A)) : Tone P A n a g :=
  fun _ hx => (h _ hx).germ ((eq.and hx).mono fun ⟨t, hx⟩ =>
    Eventually.mono (o.mem_nhds hx) fun _ hy => t hy)

lemma restrict (h : Tone P A n a f) (s : A' ⊆ A) : Tone P A' n a f :=
  fun _ hx => h _ (hx.mono fun x => s x)

lemma add (h : Tone P A n a f) (k : Tone P A n a g) : Tone P A n a (f + g) :=
  fun _ hx => (h _ hx).add (k _ hx)

lemma sub (h : Tone P A n a f) (k : Tone P A n a g) : Tone P A n a (f - g) :=
  fun _ hx => (h _ hx).sub (k _ hx)

lemma scale (h : Tone P A n a f) (r : Hy ℝ) : Tone P A n (r * a) (r • f) :=
  fun _ hx => (h _ hx).scale _

lemma zero : Tone P A n a (0 : Hy (Sp → E)) :=
  fun _ _ => Wig.zero

lemma fst {f : Hy (Sp → E × F)} (h : Tone P A n a f) :
    Tone P A n a (fun z => (f z).1) :=
  fun _ hx => (h _ hx).fst

lemma prod {g : Hy (Sp → F)} (h : Tone P A n a f) (k : Tone P A n a g) :
    Tone P A n a (fun z => (f z, g z)) :=
  fun _ hx => (h _ hx).prod (k _ hx)

lemma sharp {u : Hy (Ground E)} :
    Tone P A n a u.uncurry ↔ Sharp P A n a u :=
  Iff.rfl

lemma sharp1 {u : Hy (Ground E)} :
    Tone P A n a (WJ.j1 u.uncurry) ↔ Sharp P A n a u.j1 := by
  simp only [← sharp, uncurry_j1]

lemma jb (h : Tone P A n a f) (hP : Ev (1 ≤ P)) : JB A n (P ^ n * a) f :=
  fun _ hx => SharpAt.to_jet (h _ hx) hP

lemma jb_one (h : Tone 1 A n a f) : JB A n a f := by
  simpa only [one_pow, one_mul] using h.jb (.of_forall le_rfl)

lemma of_jb (h : JB A n a f) (hP : Ev (1 ≤ P)) : Tone P A n a f :=
  fun _ hx => SharpAt.of_jet (h _ hx) hP

lemma j1 (h : JB A (n+1) a f) (hP : Ev (1 ≤ P)) : Tone P A n a (WJ.j1 f) :=
  of_jb (fun _ hx => jet_j1 (h _ hx)) hP

lemma low (h : Tone P A n a (WJ.j1 f)) (cd : Ev (ContDiff ℝ 2 f)) :
    JB A 1 a f := by
  apply jb_one
  intro x hx
  have h := h x hx
  refine Wig.step (cd.mono fun c => .of_forall (c.differentiable (by decide))) h.fst.val
    (fun i => ?_)
  simp only [inv_one, one_smul]
  exact Wig.init (cd.mono fun c => c.contDiffAt.pd i (by decide)) (h.snd.app i).val

lemma hess (h : Tone P A (n+1) a (WJ.j1 f)) (hP : Ev (1 ≤ P)) :
    Tone P A n (P * a) (WJ.hess f) :=
  fun _ hx => .pi fun i => .pi fun j => ((h _ hx).snd.app j).pd_full hP i

end Tone
end

lemma bank : (slotsGauge (E := ℝ)).Valid :=
  Gauge.pi_valid fun _ => Gauge.pi_valid fun _ => Gauge.ofNorm_valid

abbrev Cd (u : State) := ContDiff ℝ 2 u.uncurry
def notes (u : State) := WJ.j1 u.uncurry

lemma sub_notes {u v : State} (hu : Cd u) (hv : Cd v) :
    notes (u - v) = notes u - notes v :=
  funext fun x => Laser.j1_sub (hu.differentiable (by decide) x) (hv.differentiable (by decide) x)

lemma scale_notes (r : ℝ) (u : State) : notes (r • u) = r • notes u :=
  funext fun _ => j1_const_smul r

/-- Bounds for an input (dial, state), through order `n` on first jets. -/
structure Tune (P : Hy ℝ) (A : Set Sp) (n : ℕ) (a : Hy ℝ) (x : Hy Request) : Prop where
  cd : Ev (Cd x.2)
  dial : x.1 ≲g[slotsGauge] a
  tone : Tone P A n a (notes x.2)

variable {x y : Hy Request}

namespace Tune

lemma lower (h : Tune P A n a x) (le : m ≤ n) : Tune P A m a x :=
  ⟨h.cd, h.dial, h.tone.lower le⟩

lemma mono (h : Tune P A n a x) (he : a ≲ e) : Tune P A n e x :=
  ⟨h.cd, h.dial.trans_base he, h.tone.mono he⟩

lemma congr (h : Tune P A n a x) (he : Ev (x = y)) : Tune P A n a y :=
  ⟨(h.cd.and he).mono fun ⟨c, e⟩ => e ▸ c, h.dial.congr (he.mono (congrArg _)),
    h.tone.congr (he.mono (congrArg (notes ∘ Prod.snd)))⟩

lemma sub (h : Tune P A n a x) (k : Tune P A n a y) : Tune P A n a (x - y) :=
  ⟨(h.cd.and k.cd).mono fun ⟨c, d⟩ => c.sub d, bank.evValid.sub h.dial k.dial,
    (h.tone.sub k.tone).congr ((h.cd.and k.cd).mono fun ⟨c, d⟩ => (sub_notes c d).symm)⟩

lemma scale (h : Tune P A n a x) (r : Hy ℝ) : Tune P A n (r * a) (r • x) :=
  ⟨h.cd.mono fun c => (contDiff_const (c := r)).smul c, bank.evValid.smul .rfl h.dial,
    (h.tone.scale r).congr (.of_forall (scale_notes _ _).symm)⟩

lemma add (h : Tune P A n a x) (k : Tune P A n a y) : Tune P A n a (x + y) := by
  simpa only [neg_smul, one_smul, sub_neg_eq_add] using
    h.sub ((k.scale (-1)).mono (by ugrow []))

lemma low (h : Tune P A n a x) : JB A 1 a x.2.uncurry :=
  h.tone.low h.cd

lemma sense (h : Tune P A n a x) (d : Deck) : Ev (d.Senses x.2) :=
  h.cd.mono fun c _ _ => c.contDiffAt.of_le (by decide)

lemma quiet (h : Tune P A n a x) (sub : d.active ⊆ A) : d.Quiet a x.2 :=
  Or.inl fun _ hz => (h.low.restrict sub).val hz

end Tune

/-! ## Affine dependence on the Hessian

Split the nonlinearity as
`F x = α(z x) (base x)`, with a bounded state `z` containing the
environment and first jet, a fixed smooth map α, and an input
`base` consisting of a constant and the Hessian, appearing linearly.
This proves not only losses of at most one frequency power, but also
that we needn't have *difference gains* on Hessians to get twice-small
errors in Taylor expansion.
-/

abbrev G := Ten ℝ
abbrev frame (d : Deck) := (clip d.γ).form
abbrev Variables := Reduced.Param × Jet1 G
abbrev Data := ℝ × Hess G
abbrev Full := Reduced.Param × Jet2 G

section
open ContinuousLinearMap

def alpha (d : Deck) (z : Variables) : Data →L[ℝ] G :=
  smulRightL ℝ Data G (fst ..) ((frame d).rhs z) -
    (boxJetL G ((frame d).a (z.1, z.2.1))).comp (snd ..)

def small : Full →L[ℝ] Variables :=
  (fst ..).prod ((fst ..).comp (snd ..))

def large : Full →L[ℝ] Data :=
  (0 : Full →L[ℝ] ℝ).prod ((snd ..).comp (snd ..))

def unit (z : Full) : Data := (1, z.2.2)

lemma alpha_cd (h : FrameOK (frame d)) : ContDiff ℝ ∞ (alpha d) :=
  ((smulRightL ℝ Data G (fst ..)).contDiff.comp h.rhs).sub
    (((boxJetL G).contDiff.comp
        (h.a.comp (contDiff_fst.prodMk contDiff_snd.fst))).clm_comp contDiff_const)

lemma alpha_value (d : Deck) (z : Full) :
    (frame d).resid z = alpha d (small z) (unit z) := by
  change -((_ : G) - _) = (1 : ℝ) • (_ : G) - _
  rw [neg_sub, one_smul]
  rfl

lemma alpha_deriv (h : FrameOK (frame d)) (z v : Full) :
    fderiv ℝ (frame d).resid z v =
      alpha d (small z) (large v) + fderiv ℝ (alpha d) (small z) (small v) (unit z) := by
  have g : HasFDerivAt unit large z :=
    (hasFDerivAt_const (1 : ℝ) z).prodMk
      (((snd ..).comp (snd ..)) : Full →L[ℝ] Hess G).hasFDerivAt
  have a := ((alpha_cd h).differentiable (by simp) (small z)).hasFDerivAt.comp z
    small.hasFDerivAt
  simp only [Function.comp_def] at a
  rw [funext (alpha_value d), (a.clm_apply g).fderiv]
  rfl

end

section
variable (d : Deck) (X Y : Request)

abbrev task := (d.F X.1 X.2).uncurry
abbrev dot := (d.dF X.1 X.2 Y.2 Y.1).uncurry

lemma task_apply (p : Sp) :
    task d X p = (frame d).resid ((d.env X.1 X.2).uncurry p, WJ.j2 X.2.uncurry p) := by
  rw [← uncurry_j2]
  rfl

lemma dot_apply (p : Sp) :
    dot d X Y p = fderiv ℝ (frame d).resid
      ((d.env X.1 X.2).uncurry p, WJ.j2 X.2.uncurry p)
      ((d.de X.2 Y.2 Y.1).uncurry p, WJ.j2 Y.2.uncurry p) := by
  rw [← uncurry_j2, ← uncurry_j2]
  rfl

def args (p : Sp) : Variables := ((d.env X.1 X.2).uncurry p, notes X.2 p)
def dargs (p : Sp) : Variables := ((d.de X.2 Y.2 Y.1).uncurry p, notes Y.2 p)
def card := alpha d ∘ args d X
def dcard (p : Sp) := fderiv ℝ (alpha d) (args d X p) (dargs d X Y p)

def seat (p : Sp) : Data := (1, hess X.2.uncurry p)
def dseat (p : Sp) : Data := (0, hess X.2.uncurry p)

lemma task_eq (p : Sp) : task d X p = card d X p (seat X p) :=
  (task_apply ..).trans (alpha_value ..)

lemma dot_eq (h : FrameOK (frame d)) (p : Sp) :
    dot d X Y p = card d X p (dseat Y p) + dcard d X Y p (seat X p) :=
  (dot_apply ..).trans (alpha_deriv h ..)

lemma seat_sub (cx : Cd X.2) (cy : Cd Y.2) (p : Sp) :
    seat Y p - seat X p = dseat (Y - X) p :=
  Prod.ext (sub_self _) (congrArg (Prod.snd (α := Jet1 G))
    (Laser.j2_sub (x := p) cy.contDiffAt cx.contDiffAt).symm)

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : Hy Sp} {f g : Hy (Sp → E)} {H : E → F}

lemma Wig.act {l : Hy (Sp → E →L[ℝ] F)} (hl : Wig P p n a l) (hf : Wig P p n e f) :
    Wig P p n (a * e) (fun z => l z (f z)) :=
  Wig.bilinear (.id ℝ _) hl hf

variable [ProperSpace E] [CompleteSpace F]

lemma Wig.lip (hf : Wig P p n 1 f) (hg : Wig P p n 1 g) (he : Wig P p n e (f - g))
    (s : ContDiff ℝ ∞ H) : Wig P p n e (H ∘ f - H ∘ g) :=
  JetAt.lip_base hf hg he (s.of_le (WithTop.coe_le_coe.mpr le_top))

lemma Wig.taylor {r : Hy (Sp → E)}
    (hf : Wig P p n 1 f) (hg : Wig P p n 1 g)
    (he : Wig P p n e (f - g)) (ha : Wig P p n a (f - g))
    (hr : Wig P p n (a * e) (f - g - r))
    (s : ContDiff ℝ ∞ H) :
    Wig P p n (a * e) (fun z => H (f z) - H (g z) - fderiv ℝ H (g z) (r z)) := by
  have k : Wig P p n (a * e)
      (fun z => H (f z) - H (g z) - fderiv ℝ H (g z) (f z - g z)) :=
    JetAt.taylor_base hf hg hg he ha (by simp only [sub_self]; exact JetAt.zero)
      (s.of_le (WithTop.coe_le_coe.mpr le_top))
  have d := hg.smooth (s.fderiv_right (by simp))
  refine (k.add ((d.act hr).mono (by ugrow []))).congr (.of_forall ?_)
  intro
  funext z
  rw [Pi.add_apply, Function.comp_apply, Pi.sub_apply, Pi.sub_apply, map_sub _ _ (r z),
    ← add_sub_assoc, sub_add_cancel]

end

/-- Setup for estimates on the operator through order `n`. -/
structure Setting (d : Deck) (b : ℕ) (P : Hy ℝ) (A : Set Sp) (n : ℕ) : Prop where
  cable : d.Cable b
  cd : FrameOK (frame d)
  freq : Ev (1 ≤ P)
  layer : d.active ⊆ A
  level : n ≤ b-1

namespace Setting

variable {p : Hy Sp} {t : Hy Request}
variable (S : Setting d b P A n)
include S

lemma variables_size (hx : Tune P A (n+1) 1 x) : Tone P A n 1 (args d x) :=
  .prod ((Tone.of_jb
    ((S.cable.env_jb hx.dial (hx.low.restrict S.layer)).lower S.level) S.freq).restrict
      (subset_univ _)) (hx.tone.lower n.le_succ)

lemma dvariables_size (hx : Tune P A (n+1) 1 x) (ht : Tune P A (n+1) a t) :
    Tone P A n a (dargs d x t) :=
  .prod ((Tone.of_jb
    ((S.cable.de_jb (hx.low.restrict S.layer) (ht.sense d) (ht.quiet S.layer)
      ht.dial).lower S.level) S.freq).restrict (subset_univ _))
    (ht.tone.lower n.le_succ)

lemma card_size (hx : Tune P A (n+1) 1 x) : Tone P A n 1 (card d x) :=
  fun _ hp => (S.variables_size hx _ hp).smooth (alpha_cd S.cd)

lemma dcard_size (hx : Tune P A (n+1) 1 x) (ht : Tune P A (n+1) a t) :
    Tone P A n a (dcard d x t) :=
  fun _ hp => (((S.variables_size hx _ hp).smooth
    ((alpha_cd S.cd).fderiv_right (by simp))).act
      (S.dvariables_size hx ht _ hp)).mono (by ugrow [])

lemma seat_size (hx : Tune P A (n+1) 1 x) : Tone P A n P (seat x) :=
  Tone.prod (fun _ _ => Wig.const (by simpa using show 1 ≲ P by ugrow [S.freq]))
    ((hx.tone.hess S.freq).mono (by ugrow []))

lemma dseat_size (ht : Tune P A (n+1) a t) : Tone P A n (P * a) (dseat t) :=
  Tone.zero.prod (ht.tone.hess S.freq)

lemma task_size (hx : Tune P A (n+1) 1 x) : Tone P A n P (task d x) :=
  fun _ hp => (((S.card_size hx _ hp).act (S.seat_size hx _ hp)).mono (by ugrow [])).congr
    (.of_forall (funext fun _ => (task_eq ..).symm))

lemma dot_size (hx : Tune P A (n+1) 1 x) (ht : Tune P A (n+1) a t) :
    Tone P A n (P * a) (dot d x t) := by
  intro p hp
  exact ((((S.card_size hx _ hp).act (S.dseat_size ht _ hp)).mono (by ugrow [])).add
    (((S.dcard_size hx ht _ hp).act (S.seat_size hx _ hp)).mono (by ugrow []))).congr
      (.of_forall (funext fun _ => (dot_eq d x t S.cd _).symm))

section

variable (hx : Tune P A (n+1) 1 x) (hy : Tune P A (n+1) 1 y)
include hx hy

lemma vdiff_pt (quiet : d.Quiet e (y.2 - x.2)) (dial : y.1 - x.1 ≲g[slotsGauge] e)
    (spot : Wig P p n e (notes (y.2 - x.2))) :
    Wig P p n e (args d y - args d x) :=
  Wig.prod (Tone.of_jb ((S.cable.lip (hx.low.restrict S.layer) (hy.low.restrict S.layer)
    quiet dial).lower S.level) S.freq _ (.of_forall trivial))
    (spot.congr ((hy.cd.and hx.cd).mono fun t => sub_notes t.1 t.2))

variable (k : Tune P A (n+1) a (y - x))
include k

lemma vdiff : Tone P A n a (args d y - args d x) :=
  fun _ hp => S.vdiff_pt hx hy (k.quiet S.layer) k.dial ((k.tone _ hp).lower n.le_succ)

lemma verror (le : a ≲ 1) (quiet : d.Quiet e (y.2 - x.2)) :
    Tone P A n (a * e) (args d y - args d x - dargs d x (y - x)) := by
  have h := S.cable.secant (u := x.2) (hx.low.restrict S.layer) le
    (by simp only [sub_self]; exact JB.zero) (k.low.restrict S.layer) quiet x.1 y.1
  refine Tone.prod ((Tone.of_jb (h.lower S.level) S.freq).restrict (subset_univ _))
    (Tone.zero.congr ?_)
  filter_upwards [hx.cd, hy.cd] with _ cx cy
  exact (sub_eq_zero.mpr (sub_notes cy cx).symm).symm

lemma taylor_point (le : a ≲ 1) (hp : Ev (p ∈ A))
    (quiet : d.Quiet e (y.2 - x.2)) (dial : y.1 - x.1 ≲g[slotsGauge] e)
    (spot : Wig P p n e (notes (y.2 - x.2))) :
    Wig P p n (P * a * e) (task d y - task d x - dot d x (y - x)) := by
  have vx := S.variables_size hx _ hp
  have vy := S.variables_size hy _ hp
  have gap := S.vdiff_pt hx hy quiet dial spot
  have diff : Wig P p n e (card d y - card d x) := vy.lip vx gap (alpha_cd S.cd)
  have err : Wig P p n (a * e) (card d y - card d x - dcard d x (y - x)) :=
    vy.taylor vx gap (S.vdiff hx hy k _ hp) (S.verror hx hy k le quiet _ hp) (alpha_cd S.cd)
  refine (((err.act (S.seat_size hx _ hp)).mono (by ugrow [])).add
    ((diff.act (S.dseat_size k _ hp)).mono (by ugrow []))).congr ?_
  filter_upwards [hx.cd, hy.cd] with _ cx cy
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, sub_apply, task_eq,
    dot_eq _ _ _ S.cd, ← seat_sub _ _ cx cy, map_sub]
  abel

lemma taylor (le : a ≲ 1) :
    Tone P A n (P * a * a) (task d y - task d x - dot d x (y - x)) :=
  fun _ hp => S.taylor_point hx hy k le hp (k.quiet S.layer) k.dial
    ((k.tone _ hp).lower n.le_succ)

lemma card_lip : Tone P A n a (card d y - card d x) :=
  fun _ hp => (S.variables_size hy _ hp).lip (S.variables_size hx _ hp)
    (S.vdiff hx hy k _ hp) (alpha_cd S.cd)

lemma task_lip : Tone P A n (P * a) (task d y - task d x) := by
  intro p hp
  refine ((((S.card_lip hx hy k _ hp).act (S.seat_size hx _ hp)).mono (by ugrow [])).add
    (((S.card_size hy _ hp).act (S.dseat_size k _ hp)).mono (by ugrow []))).congr ?_
  filter_upwards [hx.cd, hy.cd] with _ cx cy
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, sub_apply, task_eq, ← seat_sub _ _ cx cy, map_sub]
  abel

variable (ht : Tune P A (n+1) e t)
include ht

lemma dv_lip : Tone P A n (a * e) (dargs d y t - dargs d x t) := by
  have h := S.cable.de_lip (hy.low.restrict S.layer) (hx.low.restrict S.layer)
    (k.low.restrict S.layer) (ht.sense d) (ht.quiet S.layer) t.1
  exact Tone.prod ((Tone.of_jb (h.lower S.level) S.freq).restrict (subset_univ _))
    (show Tone _ _ _ _ (notes t.2 - notes t.2) by simpa only [sub_self] using Tone.zero)

lemma dcard_lip : Tone P A n (a * e) (dcard d y t - dcard d x t) := by
  intro p hp
  have vy := S.variables_size hy _ hp
  have s := (alpha_cd S.cd).fderiv_right (m := ∞) (by simp)
  refine (((vy.lip (S.variables_size hx _ hp) (S.vdiff hx hy k _ hp) s).act
    (S.dvariables_size hx ht _ hp)).add
      (((vy.smooth s).act (S.dv_lip hx hy k ht _ hp)).mono (by ugrow []))).congr
        (.of_forall (funext fun z => ?_))
  simp only [Pi.add_apply, Pi.sub_apply, sub_apply, Function.comp_apply, dcard, map_sub]
  abel

lemma dot_lip : Tone P A n (P * a * e) (dot d y t - dot d x t) := by
  intro p hp
  have c := (S.card_lip hx hy k _ hp).act (S.dseat_size ht _ hp)
  have f := (S.dcard_lip hx hy k ht _ hp).act (S.seat_size hx _ hp)
  have g := (S.dcard_size hy ht _ hp).act (S.dseat_size k _ hp)
  refine ((c.mono (by ugrow [])).add
    ((f.mono (by ugrow [])).add (g.mono (by ugrow [])))).congr ?_
  filter_upwards [hx.cd, hy.cd] with _ cx cy
  funext z
  simp only [Pi.add_apply, Pi.sub_apply, sub_apply, dot_eq _ _ _ S.cd, ← seat_sub _ _ cx cy,
    map_sub]
  abel

end
end Setting

/-! ## Supports and low nonlinear estimate -/

lemma shaded {u : State} (firm : d.Firm q b) (v : d.Vanishes u) : Shade d u.uncurry := by
  have c := firm.height.cd.continuous
  rw [uncurry_curry] at c
  intro p hp
  have e : d.h p < 0 := by
    rcases hp with ⟨i, j⟩ | h
    · have : ¬ -d.depth < d.h p := fun h => j ⟨i, h⟩
      linarith [firm.deep]
    · exact h
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds e)] with z hz
  exact v _ _ (show d.h (tx (z 0) (sp z)) < 0 by rw [tx_sp]; exact hz)

lemma Shade.notes {u : State} (s : Shade d u.uncurry) : Shade d (notes u) := by
  intro p hp
  filter_upwards [(s p hp).eventually_nhds] with z hz
  rw [Pen.notes, j1_congr hz, j1_zero]
  rfl

lemma cube_member (firm : d.Firm q b) {p} (hp : p ∈ d.field) : sp p ∈ cube := by
  rw [cube, Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad _).trans (((show _ < d.R from hp).le.trans firm.radius.2).trans (by norm_num))

/-- A supported perturbation leaves zero variation through the inactive
part of the chamber. No dials enter this locality. -/
lemma dot_zero (firm : d.Firm q b) (cable : d.Cable b) {X T : Request}
    (v : d.Vanishes T.2) {p} (i : p ∈ d.field) (j : p ∉ d.active) :
    dot d X T p = 0 := by
  rw [dot_apply, cable.de_collar _ _ _ (cube_member firm i) (.inl j),
    j2_congr (shaded firm v p (.inl ⟨i, j⟩)), j2_zero]
  exact map_zero _

lemma task_off (firm : d.Firm q b) (cable : d.Cable b) {X Y : Request}
    (v : d.Vanishes (Y.2 - X.2)) {p} (i : p ∈ d.field) (j : p ∉ d.active) :
    task d Y p = task d X p := by
  have h : Y.2.uncurry =ᶠ[𝓝 p] X.2.uncurry :=
    (shaded firm v p (.inl ⟨i, j⟩)).mono fun _ h => sub_eq_zero.mp h
  rw [task_apply, task_apply, cable.env_collar _ _ (cube_member firm i) (.inl j),
    cable.env_collar _ _ (cube_member firm i) (.inl j), j2_congr h]

namespace Energy

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Hy (Sp → E)}

lemma uniform (h : ∀ x : Hy Sp, Ev (x ∈ d.active) → ‖f x‖ ≲ a)
    (zero : Ev (∀ x ∈ d.field, x ∉ d.active → f x = 0)) : Energy d a f := by
  simpa only [one_mul] using of_tests (b := 1)
    ((test_spec d a).mono fun _ hz => (h _ hz.1).trans (by ugrow [hz.2])) zero

lemma sub (h : Energy d a f) (k : Energy d a g) : Energy d a (f - g) :=
  valid.evValid.sub h k

lemma absorb (h : Energy d e f) {b : Hy ℝ} (small : b ≺ 1)
    (step : ∀ z : Hy ℝ, Energy d z f → (Energy d a f ∨ Energy d (b * z) f)) :
    Energy d a f := by
  have v := (valid (d := d) (E := E)).evValid
  rcases step (d.sl.norm (Ground.curry f)) (v.iff.mpr ⟨GBound.mem h, .rfl⟩) with l | r
  · exact l
  have le := Budget.bound_base.mp (v.norm r)
  exact r.mono (by ugrow [le, small])

end

variable {u : Hy State} {κ : Scale}

lemma quiet (h : Energy d a (notes u)) : d.Quiet a u :=
  Or.inr (raw.mp (h.dom fun z _ => .of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_fst_le (notes u z)))))

lemma low (l : d.Low κ x.1 x.2) (hu : Ev (d.Ext W u)) (v : Ev (d.Vanishes u))
    (src : Energy d a (dot d x (0, u))) :
    Energy d (κ.K ^ 10 * a) (notes u) := by
  have := raw.mpr (l.estimate _ _ hu v (raw.mp src))
  simpa only [notes, uncurry_j1] using this

end Energy

lemma Energy.congr {E : Type} [NormedAddCommGroup E] {f g : Hy (Sp → E)}
    (h : Energy d a f) (eq : Ev (f = g)) : Energy d a g :=
  GBound.congr h (eq.mono (congrArg _))

section

variable (firm : d.Firm q b) (S : Setting d b P d.active 0)
    (hx : Tune P d.active 1 1 x) (hy : Tune P d.active 1 1 y)
    (gap : Tune P d.active 1 a (y - x))
    (v : Ev (d.Vanishes (y.2 - x.2))) (same : Ev (y.1 = x.1))

include firm S hx hy gap v same

lemma low_error (le : a ≲ 1) (h : Energy d e (notes (y.2 - x.2))) :
    Energy d (P * a * e) (task d y - task d x - dot d x (y - x)) := by
  refine Energy.of_tests ?_ (v.mono fun t p i j => ?_)
  · filter_upwards [test_spec d e, h.tested] with z hz test
    exact (S.taylor_point hx hy gap le hz.1 (h.mono hz.2).quiet
      (bank.evValid.zero.congr (same.mono fun e => (sub_eq_zero.mpr e).symm))
      (.init (by simpa only [Nat.cast_zero] using!
        ((gap.tone _ hz.1).lower (Nat.zero_le _)).cd S.freq) test)).val
  · rw [Pi.sub_apply, Pi.sub_apply, task_off firm S.cable t i j,
      dot_zero firm S.cable t i j, sub_self, sub_zero]

/-- Low nonlinear estimate between two states at a common dial.
A sufficiently small a priori gap through second derivatives lets
us absorb the nonlinear Taylor error in slice energy. -/
theorem low_gap {κ : Scale} (le : a ≲ 1) (small : κ.K ^ 10 * (P * a) ≺ 1)
    (ext : Ev (d.Ext W (y.2 - x.2))) (low : d.Low κ x.1 x.2)
    (src : ∀ p : Hy Sp, Ev (p ∈ d.active) → ‖task d y p - task d x p‖ ≲ e) :
    Energy d (κ.K ^ 10 * e) (notes (y.2 - x.2)) := by
  have f : Energy d e (task d y - task d x) :=
    .uniform src (v.mono fun t _ i j => sub_eq_zero.mpr (task_off firm S.cable t i j))
  have seed : Energy d a (notes (y.2 - x.2)) :=
    .uniform (fun _ i => (gap.tone _ i).val) (v.mono fun t p i j =>
      ((shaded firm t).notes p (.inl ⟨i, j⟩)).self_of_nhds)
  refine seed.absorb small fun z h => ?_
  have err := low_error firm S hx hy gap v same le h
  have k (r : Hy ℝ) (u : e ≲ r) (w : P * a * z ≲ r) :=
    Energy.low (x := x) low ext v (((f.mono u).sub (err.mono w)).congr (same.mono fun t => by
      rw [sub_sub_cancel, show y - x = (0, y.2 - x.2) from Prod.ext (sub_eq_zero.mpr t) rfl]))
  by_cases c : P * a * z ≲ e
  · exact .inl (k _ .rfl c)
  · exact .inr ((k _ (by ugrow [c]) .rfl).mono (by ugrow []))

end

/-! ## High nonlinear estimate -/

def leaf (d : Deck) (X : Request) : Page Reduced.Param SymIx :=
  ⟨(d.env X.1 X.2).uncurry, X.2.uncurry⟩

def operator (d : Deck) (X : Request) :=
  (leaf d X).coeff (frame d)

lemma force_eq (d : Deck) (X : Request) :
    (leaf d X).force (frame d) = task d X :=
  funext fun _ => (task_apply ..).symm

abbrev Tall (j : ℕ) (u : Hy State) := Ev (High j u.uncurry)

/-- Setup for propagation to `n` derivatives around `x`. -/
structure Build (d : Deck) (b : ℕ) (P : Hy ℝ) (n : ℕ) (x : Hy Request) : Prop where
  setting : Setting d b P d.active (n+2)
  armor : ∀ j ∈ Icc 1 n, Armor d j (operator d x)
  high : Tall (W+n) x.2

namespace Setting

variable (S : Setting d b P d.active (n+2))
include S

lemma lower (le : m ≤ n+2) : Setting d b P d.active m :=
  ⟨S.cable, S.cd, S.freq, S.layer, le.trans S.level⟩

lemma leaf_smooth (hx : Tune P d.active m 1 x) (high : Tall (W+n) x.2) :
    Ev ((leaf d x).Smooth ∧ High (W+n) (leaf d x).u) := by
  have e := S.cable.env_jb hx.dial hx.low
  filter_upwards [high, (e.lower ((show 2 ≤ n+2 from Nat.le_add_left ..).trans S.level)).cd]
    with _ h c
  exact ⟨⟨contDiff_iff_contDiffAt.mpr (fun p => c p trivial),
    h.cd (m := 3) (by unfold W; omega)⟩, h⟩

set_option synthInstance.maxSize 512 in
lemma load (hx : Tune P d.active m 1 x) (le : m ≤ n+1) :
    Tone P d.active m 1 (leaf d x).load :=
  Tone.prod ((Tone.j1 ((S.cable.env_jb hx.dial hx.low).lower
    ((Nat.succ_le_succ le).trans S.level)) S.freq).restrict (subset_univ _)) hx.tone

end Setting

set_option synthInstance.maxSize 512 in
/-- High-order nonlinear comparison. Allow a gap in a priori high-order
bounds between the two states. The armor (via geometry of reference
and low-order proximity to it) must apply to the *second*, less regular,
state. -/
theorem top {k : ℕ} (firm : d.Firm q b) (B : Build d b P n y)
    (hx : Tune P d.active (n+1) 1 x) (hy : Tune P d.active m 1 y)
    (half : n ≤ 2 * m) (high : Tall (W+n) x.2) (v : Ev (d.Vanishes (y.2 - x.2)))
    (low : Energy d e (notes (y.2 - x.2))) (dial : y.1 - x.1 ≲g[slotsGauge] e)
    (diff : Tone P d.active n e (task d y - task d x)) (le : k + 4 ≤ n) :
    Tone P d.field k (P ^ 5 * e) (notes (y.2 - x.2)) := by
  have s := B.setting
  have sub := (hy.cd.and hx.cd).mono fun t => sub_notes t.1 t.2
  have cx := s.leaf_smooth hx high
  have cy := s.leaf_smooth hy B.high
  suffices h : Propagate d (frame d) P e n (min m n) (leaf d x) (leaf d y) from
    fun _ i => (h.concludes firm le i).congr (sub.mono Eq.symm)
  refine ⟨s.freq, by omega, s.cd, cx, cy, v.mono (shaded firm), B.armor, ?_, low.congr sub⟩
  intro p hp
  have lip := s.cable.lip hx.low hy.low low.quiet dial
  refine ⟨s.load hx le_rfl _ hp, s.load (hy.lower (min_le_left m n)) (by omega) _ hp, ?_,
    by simp only [force_eq]; exact diff _ hp⟩
  refine (Tone.j1 (lip.lower ((Nat.le_succ _).trans s.level)) s.freq
    _ (.of_forall trivial)).congr ?_
  filter_upwards [cx, cy] with _ c h
  exact funext fun z => Laser.j1_sub (h.1.env.differentiable (by decide) z)
    (c.1.env.differentiable (by decide) z)

lemma dot_scale (c : d.Cable b) (X T : Request) (r : ℝ) :
    dot d X (r • T) = r • dot d X T := by
  funext z
  rw [Pi.smul_apply, dot_apply, dot_apply, ← map_smul, Prod.smul_snd, Prod.smul_fst,
    c.de_smul, show (r • T.2).uncurry = r • T.2.uncurry from rfl, j2_const_smul]
  rfl

lemma tiny_multiplier (a b : Hy ℝ) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ r * a ≲ 1 ∧ r * b ≲ 1 := by
  let c : Hy ℝ := 1 + |a| + |b|
  have ha : a ≲ c := (abs_same _).2.trans (.of_le (.of_forall (abs_nonneg _))
    (.of_forall (by intro; unfold c; linarith [abs_nonneg b])))
  have hb : b ≲ c := (abs_same _).2.trans (.of_le (.of_forall (abs_nonneg _))
    (.of_forall (by intro; unfold c; linarith [abs_nonneg a])))
  exact ⟨c⁻¹, .of_forall (by intro; unfold c; positivity), by ugrow [ha], by ugrow [hb]⟩

section
variable {u : Hy State}

lemma infinitesimal {t : Hy Request} {r : Hy ℝ} (S : Setting d b P A n)
    (hy : Tune P A (n+1) 1 y) (ht : Tune P A (n+1) a t)
    (diff : Tone P A n e (dot d y t)) (small : r * a ≲ 1)
    (le : r * (P * a ^ 2) ≲ e) :
    Tone P A n (r * e) (task d y - task d (y - r • t)) := by
  let z : Hy Request := y - r • t
  have hz : Tune P A (n+1) 1 z := hy.sub ((ht.scale r).mono small)
  have eq : Ev (z - y = (-r) • t) :=
    .of_forall (by intro; rw [neg_smul, ← neg_sub, show y - z = _ from sub_sub_cancel ..])
  have k := S.taylor hy hz ((ht.scale (-r)).congr (eq.mono Eq.symm)) (by ugrow [small])
  refine ((diff.scale r).sub (k.mono (by ugrow [le]))).congr (eq.mono fun h => ?_)
  rw [h, dot_scale S.cable, neg_smul, sub_neg_eq_add, ← sub_sub, sub_right_comm,
    sub_self, zero_sub, neg_sub]

/-- Linear comparison by applying the nonlinear one to an arbitrarily
small perturbation. The bound `a` for the variation in `Tune` may be
arbitrarily bad; it will not enter the final bound.

The tolerance `e` here should be positive (possibly infinitesimal).
-/
theorem linear_top {k : ℕ} {κ : Scale} (firm : d.Firm q b) (B : Build d b P n y)
    (hy : Tune P d.active (n+1) 1 y) (l : d.Low κ y.1 y.2)
    (ht : Tune P d.active (n+1) a (0, u))
    (high : Tall (W+n) u) (ext : Ev (d.Ext W u)) (v : Ev (d.Vanishes u))
    (pos : Ev (0 < e)) (diff : Tone P d.active n e (dot d y (0, u))) (le : k + 4 ≤ n) :
    Tone P d.field k (P ^ 5 * κ.K ^ 10 * e) (notes u) := by
  have src : Energy d e (dot d y (0, u)) :=
    .uniform (fun _ hp => (diff _ hp).val)
      (v.mono fun h _ i j => dot_zero firm B.setting.cable h i j)
  have low := Energy.low l ext v src
  obtain ⟨r, rpos, sm, g⟩ := tiny_multiplier a (P * a ^ 2 * e⁻¹)
  let z : Hy Request := y - r • (0, u)
  have hz : Tune P d.active (n+1) 1 z := hy.sub ((ht.scale r).mono sm)
  have un : Ev (y.2 - z.2 = r • u) := .of_forall (sub_sub_cancel y.2 _)
  have eq : Ev (notes (y.2 - z.2) = r • notes u) :=
    un.mono fun h => (congrArg _ h).trans (scale_notes ..)
  have di := infinitesimal (B.setting.lower (by omega)) hy ht diff sm (by ugrow [pos, g])
  have gain : Tone P d.field k (P ^ 5 * (r * (κ.K ^ 10 * e))) (notes (y.2 - z.2)) := by
    refine top firm B hz hy (by omega) ?_ ?_ ((low.scale r).congr (eq.mono Eq.symm))
      (bank.evValid.zero.congr ?_) (di.mono (by ugrow [one_le_K κ])) le
    · filter_upwards [B.high, high] with _ h t
      exact h.sub (t.scale _)
    · filter_upwards [un, v] with _ h t
      rw [h]
      exact fun s p i => by rw [Pi.smul_apply, Pi.smul_apply, t s p i, smul_zero]
    · exact .of_forall (by intro; simp [z])
  refine (((gain.congr eq).scale r⁻¹).mono (by ugrow [])).congr
    (rpos.mono fun hr => inv_smul_smul₀ hr.ne' _)

end

/-! ## Global variants and qualitative regularity -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform bounded values and a possibly bad bound `P` on jets
give bounded scaled jets at frequency `P`. -/
theorem Tone.boost {f : Hy (Sp → E)} (hP : Ev (1 ≤ P))
    (h : JB A n P f) (v : ∀ p : Hy Sp, Ev (p ∈ A) → ‖f p‖ ≲ 1) : Tone P A n 1 f := by
  intro p hp
  cases n with
  | zero =>
      exact Wig.init (by simpa only [Nat.cast_zero] using (h p hp).cd) (v p hp)
  | succ n =>
      exact Wig.step ((Tone.of_jb h hP p hp).diff hP) (v p hp) fun i =>
        ((((Tone.j1 h hP p hp).snd.app i).scale P⁻¹).mono (by ugrow []))

namespace High

variable {f : Sp → E}

lemma raw {u : Ground E} : High n u.uncurry ↔ Global n u := by
  simp only [High, curry_uncurry]

variable [CompleteSpace E]

/-- With room, get jets uniformly bounded on standard data. -/
lemma jb (h : High n f) (lt : m < n) : JB univ m 1 f := by
  have t := JB.of_iso (Iso_valid.bound_const (h.lower lt).2)
  simpa only [uncurry_curry] using t

lemma second (h : High (n+2) f) (hn : 0 < n) : High n (WJ.j2 f) := by
  have hc := h.reg (show 2 < n+2 by omega)
  obtain ⟨_, i⟩ := h.2
  rw [← uncurry_curry f, ← uncurry_j2, raw]
  exact ⟨h.1.j2 hc .univ, _, Iso_j2 i hc .univ⟩

omit [CompleteSpace E] in
lemma of_jb (h : JB univ n 1 f) (per : (Ground.curry f).Per univ) : High n f :=
  ⟨per, ev_const.mp (JB.iso (u := Ground.curry f) (by simpa only [uncurry_curry] using h)).mem⟩

lemma smooth [FiniteDimensional ℝ E] (h : High n f) (lt : m < n)
    {s : E → F} (cd : ContDiff ℝ ∞ s) :
    High m (s ∘ f) :=
  of_jb (fun _ hp => (h.jb lt _ hp).standard_comp_base
      (cd.of_le (WithTop.coe_le_coe.mpr le_top))) (fun t ht => (h.1 t ht).map s)

end High
end

/-- Ordinary input with qualitative regularity. -/
structure Size (n : ℕ) (X : Request) : Prop where
  dial : slotsGauge.mem X.1
  high : High n X.2.uncurry

lemma purse : (reqGauge n).Valid := bank.prod Iso_valid

lemma req_iff : (x ≲g[reqGauge n] a) ↔
    x.1 ≲g[slotsGauge] a ∧ x.2 ≲g[Iso n univ] a :=
  bank.evValid.prod_iff Iso_valid.evValid

lemma req_lower (h : x ≲g[reqGauge n] a) (le : m ≤ n) : x ≲g[reqGauge m] a :=
  let ⟨g, f⟩ := req_iff.mp h
  req_iff.mpr ⟨g, f.iso_of_le le⟩

lemma Tune.of_req (h : x ≲g[reqGauge n] a) (room : m + 3 ≤ n) (hP : Ev (1 ≤ P)) :
    Tune P A m a x := by
  obtain ⟨d, f⟩ := req_iff.mp (req_lower h room)
  have k := JB.of_iso (n := m+2) f
  exact ⟨((k.lower (Nat.le_add_left 2 m)).cd.mono fun c =>
      contDiff_iff_contDiffAt.mpr (fun z => c z trivial)),
    d, (Tone.j1 (k.lower (Nat.le_succ _)) hP).restrict (subset_univ _)⟩

namespace Size

variable {X : Request}

lemma lower (h : Size n X) (le : m ≤ n) : Size m X :=
  ⟨h.dial, h.high.lower le⟩

lemma bound (h : Size n X) : X ≲g[reqGauge n] 1 :=
  req_iff.mpr ⟨bank.bound_const h.dial, Iso_valid.bound_const (High.raw.mp h.high).2⟩

lemma mem (h : Size n X) : (reqGauge n).mem X :=
  ev_const.mp h.bound.mem

lemma tune (h : Size n X) (le : m + 3 ≤ n) : Tune 1 univ m 1 X :=
  .of_req h.bound le (.of_forall le_rfl)

lemma finite (h : Ev (Size n x)) (le : m + 3 ≤ n) (hP : Ev (1 ≤ P)) :
    ∃ a : Hy ℝ, Tune P A m a x :=
  ⟨_, .of_req (purse.evValid.iff.mpr ⟨h.mono mem, .rfl⟩) le hP⟩

end Size

/-- Fixed equation capabilities used here. -/
structure Book (d : Deck) (b : ℕ) : Prop where
  cable : d.Cable b
  frame_ok : FrameOK (frame d)

def full (d : Deck) (X : Request) (p : Sp) : Full :=
  ((d.env X.1 X.2).uncurry p, WJ.j2 X.2.uncurry p)

def motion (d : Deck) (X T : Request) (p : Sp) : Full :=
  ((d.de X.2 T.2 T.1).uncurry p, WJ.j2 T.2.uncurry p)

lemma lc_full (d : Deck) (X : Request) :
    (d.lc X.1 X.2).uncurry = (frame d).lin ∘ full d X := by
  funext p
  rw [Function.comp_apply, full, ← uncurry_j2]
  rfl

theorem Setting.increment {t : Hy Request} (S : Setting d b P A n)
    (hx : Tune P A (n+1) 1 x) (ht : Tune P A (n+1) a t) (le : a ≲ 1) :
    Tone P A n (P * a * a) (task d (x+t) - task d x - dot d x t) := by
  simpa only [add_sub_cancel_left] using
    S.taylor hx (hx.add (ht.mono le)) (by simpa only [add_sub_cancel_left] using ht) le

lemma Tone.wrap {f : Hy (Sp → G)} (h : Tone 1 univ n a f) :
    Ground.curry f ≲g[Iso n univ] a :=
  JB.iso (by simpa only [uncurry_curry] using h.jb_one)

namespace Book

variable (B : Book d b)
include B

lemma all_setting (le : n ≤ b-1) : Setting d b 1 univ n :=
  ⟨B.cable, B.frame_ok, .of_forall le_rfl, subset_univ _, le⟩

lemma setting (le : n ≤ b-1) (hP : Ev (1 ≤ P)) : Setting d b P d.active n :=
  ⟨B.cable, B.frame_ok, hP, Subset.rfl, le⟩

lemma residual_cd : ContDiff ℝ ∞ (frame d).resid :=
  contDiff_iff_contDiffAt.mpr fun _ => (B.frame_ok.smooth _).resid

variable {X T : Request}

lemma env_high (hx : Size 3 X) : High (b-1) (d.env X.1 X.2).uncurry :=
  let h := hx.tune (m := 0) le_rfl
  High.of_jb (B.cable.env_jb h.dial (h.low.restrict (subset_univ _)))
    (by rw [curry_uncurry]; exact fun _ _ => (B.cable.env_profile ..).per _)

lemma de_high (hx : Size 3 X) (ht : Size 3 T) : High (b-1) (d.de X.2 T.2 T.1).uncurry :=
  let h := hx.tune (m := 0) le_rfl
  let g := ht.tune (m := 0) le_rfl
  High.of_jb (B.cable.de_jb (h.low.restrict (subset_univ _)) (g.sense d)
    (g.quiet (subset_univ _)) g.dial)
    (by rw [curry_uncurry]; exact fun _ _ => (B.cable.de_profile ..).per _)

section

variable (le : n + 1 ≤ b-1) (hx : Size (n+3) X)
include le hx

lemma full_high : High (n+1) (full d X) :=
  ((B.env_high (hx.lower (by omega))).lower le).prod (hx.high.second (Nat.succ_pos n))

lemma motion_high (ht : Size (n+3) T) : High (n+1) (motion d X T) :=
  ((B.de_high (hx.lower (by omega)) (ht.lower (by omega))).lower le).prod
    (ht.high.second (Nat.succ_pos n))

lemma task_high : High n (task d X) := by
  rw [funext (task_apply d X)]
  exact (B.full_high le hx).smooth n.lt_succ_self B.residual_cd

lemma lc_high : High n (d.lc X.1 X.2).uncurry := by
  rw [lc_full]
  exact (B.full_high le hx).smooth n.lt_succ_self
    (contDiff_iff_contDiffAt.mpr fun _ => (B.frame_ok.smooth _).lin)

set_option synthInstance.maxSize 512 in
lemma dot_high (ht : Size (n+3) T) : High n (dot d X T) := by
  rw [funext (dot_apply d X T)]
  exact ((B.full_high le hx).prod (B.motion_high le hx ht)).smooth n.lt_succ_self
    (s := fun z => fderiv ℝ (frame d).resid z.1 z.2)
    (((B.residual_cd.fderiv_right (by simp)).comp contDiff_fst).clm_apply contDiff_snd)

end

/-- Ordinary small-step result, so it can be transferred on internal
rays around inputs with no quantitative control. -/
lemma ray (le : n ≤ b-1) (hx : Size (n+4) X) (ht : Size (n+4) T) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), Iso n univ
      (Ground.curry (task d (X + δ • T) - task d X - δ • dot d X T)) (ε * |δ|) := by
  rw [eventually_iff_near]
  intro δ near
  have s := near_zero_iff.mp near
  have k := ((B.all_setting le).increment (hx.tune (m := n+1) le_rfl)
    ((ht.tune le_rfl).scale δ) (by ugrow [s])).wrap
  simp only [dot_scale B.cable] at k
  exact Iso_valid.evValid.little_iff.mp (k.trans_rel (by ugrow [s])) ε pos

lemma tiny_step {t : Hy Request} (le : n + 1 ≤ b-1) (hx : Ev (Size (n+5) x))
    (ht : Ev (Size (n+5) t)) (pos : Ev (0 < e)) (hP : Ev (1 ≤ P)) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ ∀ δ : Hy ℝ, Ev (δ ∈ Ioo 0 r) →
      Tone P A n (δ * e) (task d (x + δ • t) - task d x - δ • dot d x t) := by
  obtain ⟨r, h⟩ := ev_exists.mp (((hx.and ht).and pos).mono fun h =>
    Metric.eventually_nhds_iff.mp (B.ray le h.1.1 h.1.2 h.2))
  refine ⟨r, h.mono And.left, fun δ hd => Tone.restrict
    (Tone.of_jb ?_ hP) (subset_univ _)⟩
  have k := JB.of_iso (GBound.of_ball ((h.and hd).mono fun s =>
    s.1.2 (y := δ) (by rw [Real.dist_eq, sub_zero, abs_of_pos s.2.1]; exact s.2.2)))
  simpa only [uncurry_curry] using k.mono (show e * |δ| ≲ δ * e by ugrow [])

end Book

/-! ## Low-order proximity and building armor -/

abbrev origin (d : Deck) : Request := (d.ξ, d.u)

structure Station (d : Deck) (q b : ℕ) : Prop extends Book d b where
  firm : d.Firm q b
  good : ∀ z, (frame d).good z

theorem station [CableAPI] [ClipAPI] (firm : d.Firm q b) : Station d q b :=
  ⟨⟨firm.cable, ClipAPI.a_cd _, ClipAPI.rhs_cd _⟩, firm, ClipAPI.good _⟩

/-- State with low closeness; no time-periodicity assumption. -/
structure Resident (d : Deck) (q b : ℕ) (x : Hy Request) : Prop extends Station d q b where
  close : d.Close x.1 x.2
  high : Tall W x.2

lemma tall_lower {u : Hy State} (h : Tall n u) (le : m ≤ n) : Tall m u :=
  h.mono fun t => High.lower t le

namespace Station

variable (S : Station d q b)
include S

lemma qhigh : 100 * W ≤ q := S.firm.large

lemma bhigh : 100 * W ≤ b := S.qhigh.trans S.firm.levels

lemma reference : Size q (origin d) :=
  ⟨S.firm.valid.mem_slots S.firm.periodic,
    High.raw.mpr ⟨S.firm.ext.per, S.firm.ext.iso⟩⟩

lemma smooth0 : Size (10*W) (origin d) :=
  S.reference.lower ((by decide : 10*W ≤ 100*W).trans S.qhigh)

lemma lower_model : Tune 1 univ 1 1 (origin d) :=
  S.smooth0.tune (by decide)

end Station

open ContinuousLinearMap

def crop : LC SymIx ℝ →L[ℝ] LC SymIx ℝ :=
  (fst ..).prod (((fst ..).comp (snd ..)).prod 0)

lemma operator_eq (d : Deck) (X : Request) :
    operator d X = crop ∘ (d.lc X.1 X.2).uncurry := by
  rw [lc_full]
  rfl

lemma curry_op (d : Deck) (X : Request) :
    Ground.curry (operator d X) = fun t p => crop (d.lc X.1 X.2 t p) := by
  rw [operator_eq]
  funext t p
  simp only [curry_apply, Function.comp_apply, uncurry_tx]

lemma op_main (d : Deck) (X : Request) :
    Ground.curry (mainPart (operator d X)) = Deck.principal (d.lc X.1 X.2) := by
  change Deck.principal (Ground.curry (operator d X)) = _
  rw [curry_op]
  rfl

namespace Station

variable (S : Station d q b)
include S

lemma body {X : Request} (hx : Size (W+4) X) : Body (operator d X) := by
  have le : W+1+1 ≤ b-1 := by have := S.bhigh; unfold W at *; omega
  have ho : High (W+1) (operator d X) := by
    rw [operator_eq]
    exact (S.lc_high le hx).map crop
  exact ⟨ho.lower W.le_succ, show High _ ((ContinuousLinearMap.fst ℝ _ _) ∘ operator d X)
    from ho.map _, fun _ => S.good _⟩

end Station

lemma echoes {E : Type} {u : Ground E} (h : Function.Periodic u d.P) :
    Shifts univ d.jump u.uncurry := by
  intro p _
  rw [← tx_sp p, ← Deck.tx_jump, uncurry_tx, uncurry_tx, h]

lemma un_echo {E : Type} {u : Ground E} (h : Shifts univ d.jump u.uncurry) :
    Function.Periodic u d.P := by
  intro t
  funext p
  rw [← uncurry_tx u, ← uncurry_tx u t, Deck.tx_jump, h _ trivial]

lemma Book.full_echo {X : Request} (B : Book d b) (dial : d.setup.Valid d.P X.1)
    (h : Function.Periodic X.2 d.P) :
    Shifts univ d.jump (full d X) :=
  (echoes (B.cable.env_per dial ((echoes h).restrict (subset_univ _)))).prod
    ((echoes h).j2 isOpen_univ)

lemma Book.lc_echo {X : Request} (B : Book d b) (dial : d.setup.Valid d.P X.1)
    (h : Function.Periodic X.2 d.P) : Function.Periodic (d.lc X.1 X.2) d.P := by
  apply un_echo
  rw [lc_full]
  exact (B.full_echo dial h).comp _

lemma Station.period (S : Station d q b) :
    Function.Periodic (operator d (origin d)) d.jump := by
  rw [operator_eq]
  have h := echoes (S.lc_echo (X := origin d) S.firm.valid S.firm.base_per)
  exact fun _ => congrArg crop (h _ trivial)

lemma Station.weather (S : Station d q b) (le : n ≤ b) :
    Weather d n (operator d (origin d)) := by
  rcases S.firm.climate with f | ⟨K, ν, v, i, j, z, r, _, p, g⟩
  · exact .inl f
  refine .inr ⟨K, ν, v, i, j, z, ⟨?_, curry_periodic S.period, ?_⟩, p,
    lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ p.le)) g⟩
  · rw [uncurry_curry, operator_eq]
    exact r.principal
  · rw [curry_op]
    exact r.thermal
  · exact add_le_add (by exact_mod_cast le) (by exact_mod_cast (by decide : 1 ≤ W))

namespace Resident

variable (R : Resident d q b x)
include R

lemma dial : x.1 ≲g[slotsGauge] 1 :=
  (bank.evValid.add R.close.dial.bound R.lower_model.dial).congr (.of_forall (sub_add_cancel ..))

lemma size : Ev (Size W x) :=
  (R.dial.mem.and R.high).mono fun t => ⟨t.1, t.2⟩

lemma tiny : ∃ a : Hy ℝ, a ≺ 1 ∧ Tune 1 univ 0 a (x - origin d) := by
  have close : x - origin d ≺₀g[reqGauge 1] 1 :=
    (bank.evValid.prod_iff Iso_valid.evValid).mpr ⟨R.close.dial, R.close.state⟩
  have hi : Tall W (x - origin d).2 :=
    R.high.mono fun h => High.sub h (R.smooth0.high.lower (by decide))
  obtain ⟨a, v, s⟩ := close
  obtain ⟨dial, t⟩ := req_iff.mp (GBound.of_ball v)
  have cost := JB.of_iso_class t (by
    filter_upwards [hi] with _ h
    simpa only [curry_uncurry] using h.reg (m := 1) (by decide))
  exact ⟨a, by ugrow [s], hi.mono (fun h => h.cd (m := 2) (by decide)), dial,
    Tone.j1 cost (.of_forall le_rfl)⟩

lemma low : Tune 1 univ 0 1 x :=
  let ⟨_, s, k⟩ := R.tiny
  ((k.mono (by ugrow [s])).add (R.lower_model.lower (by decide))).congr
    (.of_forall (sub_add_cancel ..))

end Resident

def heads (d : Deck) (X : Request) (p : Sp) :=
  ((d.env X.1 X.2).uncurry p, X.2.uncurry p)

namespace Station

variable (S : Station d q b)
include S

lemma heads_low (h : Tune 1 univ 0 1 x) : JB univ 1 1 (heads d x) :=
  JB.prod ((S.cable.env_jb h.dial (h.low.restrict (subset_univ _))).lower (by
    have := S.bhigh; unfold W at *; omega)) h.low

lemma heads_gap (hx : Tune 1 univ 0 1 x) (hy : Tune 1 univ 0 1 y)
    (k : Tune 1 univ 0 a (x - y)) :
    JB univ 1 a (heads d x - heads d y) :=
  JB.prod ((S.cable.lip (hy.low.restrict (subset_univ _)) (hx.low.restrict (subset_univ _))
    (k.quiet (subset_univ _)) k.dial).lower (by have := S.bhigh; unfold W at *; omega))
      k.low

lemma args_low (h : Tune 1 univ 0 1 x) : JB univ 0 1 (args d x) :=
  ((S.heads_low h).fst.lower (Nat.zero_le _)).prod h.tone.jb_one

lemma args_gap (hx : Tune 1 univ 0 1 x) (hy : Tune 1 univ 0 1 y)
    (k : Tune 1 univ 0 a (x - y)) :
    JB univ 0 a (args d x - args d y) :=
  ((S.heads_gap hx hy k).fst.lower (Nat.zero_le _)).prod
    (k.tone.jb_one.congr ((hx.cd.and hy.cd).mono fun t => sub_notes t.1 t.2))

end Station

lemma iso_lip {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : Hy (Sp → E)} {H : E → F} (s : ContDiff ℝ ∞ H) (hf : JB univ n 1 f)
    (hg : JB univ n 1 g) (k : JB univ n a (f - g)) (sm : a ≺ 1) :
    Ground.curry (H ∘ f) - Ground.curry (H ∘ g) ≺₀g[Iso n univ] 1 := by
  have t : JB univ n a (H ∘ f - H ∘ g) :=
    fun _ hp => (hf _ hp).lip_base (hg _ hp) (k _ hp)
      (s.of_le (WithTop.coe_le_coe.mpr le_top))
  exact (JB.iso (u := Ground.curry (H ∘ f - H ∘ g))
    (by simpa only [uncurry_curry] using t)).trans_rel (by ugrow [sm])

namespace Resident

variable (R : Resident d q b x)
include R

lemma near :
    Ground.curry (mainPart (operator d x)) - Ground.curry (mainPart (operator d (origin d)))
      ≺₀g[Iso 1 univ] 1 :=
  let ⟨_, s, k⟩ := R.tiny
  let g := R.lower_model.lower (Nat.zero_le _)
  iso_lip (f := heads d x) (H := (frame d).a) R.frame_ok.a (R.heads_low R.low) (R.heads_low g)
    (R.heads_gap R.low g k) s

lemma op_close : Ground.curry (operator d x) - Ground.curry (operator d (origin d))
    ≺₀g[Iso 0 univ] 1 :=
  let ⟨_, s, k⟩ := R.tiny
  let g := R.lower_model.lower (Nat.zero_le _)
  iso_lip R.frame_ok.bare (R.args_low R.low) (R.args_low g) (R.args_gap R.low g k) s

lemma compare (le : n ≤ b) (high : Tall (W+4) x.2) :
    Compare d n (operator d (origin d)) (operator d x) :=
  ⟨R.body (R.smooth0.lower (by decide)),
    (R.dial.mem.and high).mono (fun t => ⟨R.body ⟨t.1, t.2⟩, fun _ => rfl⟩),
    op_main .., R.period, R.weather le, R.near, R.op_close⟩

theorem build [BulwarkAPI] [Gear.ZephyrAPI] (hP : Ev (1 ≤ P)) (lo : 4 ≤ n)
    (le : n + 3 ≤ b) (high : Tall (W+n) x.2) :
    Build d b P n x :=
  ⟨R.setting (by omega) hP, fun _ j =>
    (R.compare (j.2.trans (by omega)) (tall_lower high (by omega))).armor R.firm, high⟩

end Resident

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Pen
