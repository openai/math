module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Join
public import OAI.MathematicalPhysics.NewtonianGravity.Estimates
public import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
public import OAI.MathematicalPhysics.NewtonianGravity.Est

import OAI.MathematicalPhysics.NewtonianGravity.ImplicitEst
import OAI.MathematicalPhysics.NewtonianGravity.Two.Cross.Extend

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Frame

open Asymptotics Filter Metric FrmLin
open scoped ContDiff Topology FastNormed FrameCache FastBox

set_option maxSynthPendingDepth 3

abbrev Z := ℝ × Port 3
abbrev Passage := ℝ → Cross 3

namespace Cache
scoped instance (priority := 1001) : FastBox (Center 3) := {}
scoped instance (priority := 1001) : FastBox (Port 3) := inferInstance
scoped instance (priority := 1001) : FastBox Z := inferInstance
end Cache

open scoped Cache

/-! ## Invariant -/

def atFrame (u : ℝ) (p : Frm) : Z := (u, p.pt 0)

def evalZ (F : Passage) (z : Z) : Port 3 := F z.1 z.2

def transitZ (F : Passage) (z : Z) : ℝ := (F z.1).transit z.2

def send (F : Passage) (u : ℝ) (p : Frm) : Frm := (F u).push p 0

def base (p : Frm) : Center 3 := (p.1, 0)

/-- Coordinates relative to a frame. -/
def read (p : Frm) (c : Center 3) : Center 3 :=
  full (adj p.2) (c - base p)

variable {k : ℕ}

lemma unread {p : Frm} (hp : p.Good) (c : Center 3) :
    full p.2 (read p c) = c - base p :=
  have h : full p.2 * full (adj p.2) = 1 := by
    rw [← full_mul, FrmLin.Good.mul_adj hp, full_one]
  congrArg (fun A => A (c - base p)) h

/-- Test bounds on arbitrary small input jets. -/
def Probe (k : ℕ) (x : Z) (r : ℝ) (v : Z → Z) : Prop :=
  CBound k (fun w => v w - x) 0 r

lemma probe {x z : Z} {r : ℝ} (hz : z ∈ closedBall x r) :
    Probe k x r (fun w => z + r • w) := by
  have h : ‖z - x‖ ≤ r := dist_eq_norm z x ▸ mem_closedBall.mp hz
  apply CBound.of_sub_center
  · simp only [smul_zero, add_zero, sub_sub_sub_cancel_right, add_sub_cancel_left]
    simpa only [sub_zero, abs_of_nonneg ((norm_nonneg _).trans h), mul_one] using
      (CBound.sub_id (x := (0 : Z)) (k := k)).const_smul r
  · simpa only [smul_zero, add_zero] using h

/-- On input jets of size `r` about `x`, the output center in `f` coordinates
has jets of size `b`, and the phase jets have size `B`. The probe device will let
us propagate bounds with sharp leading constants through a junction. -/
def Tests (k : ℕ) (x : Z) (r b B : ℝ) (f : Frm) (F : Passage) : Prop :=
  ∀ v : Z → Z, Probe k x r v →
    CBound k (fun w => read f (evalZ F (v w)).1) 0 b ∧
      CBound k (fun w => (evalZ F (v w)).2) 0 B

def radius (B S : ℝ) : ℝ := (S * B ^ (4 : ℕ))⁻¹
def width (B S : ℝ) : ℝ := S / B ^ (2 : ℕ)

def tick (L : ℝ) : ℝ := Real.exp (-L / 10)

/-- Invariant with cost parameter `B`, precision parameter `L`, size `S = L^α`. -/
structure Stage (T : Setup) (k : ℕ) (B L S u : ℝ) (p : Frm) (F : Passage) :
    Prop where
  pos : 0 < radius B S
  scaled : T.Scaled F (𝓝ˢ (closedBall (atFrame u p) (radius B S)))
  test : Tests k (atFrame u p) (radius B S) (width B S) B (send F u p) F
  rate : ∀ z ∈ closedBall (atFrame u p) (radius B S),
    |Real.log (transitZ F z) + 25.5 * L| ≤ B * Real.sqrt L

variable {T : Setup}

section
variable {F : Passage} {u : ℝ} {p : Frm}

lemma base_send (h : T.Scaled F (𝓝 (atFrame u p))) :
    base (send F u p) = (evalZ F (atFrame u p)).1 :=
  Prod.ext rfl (h.passes.planarAt.self rfl).symm

variable {B L S : ℝ} (h : Stage T k B L S u p F)
include h

lemma Stage.localPass : T.Scaled F (𝓝 (atFrame u p)) :=
  h.scaled.mono (nhds_le_nhdsSet (mem_closedBall_self h.pos.le))

lemma Stage.good (hp : p.Good) : (send F u p).Good :=
  h.localPass.passes.push hp

end

lemma Tests.scaled {F : Passage} {x z : Z} {f : Frm} {r b B : ℝ}
    (h : Tests k x r b B f F) (hf : f.Good) (hr : 0 < r) (hz : z ∈ closedBall x r) :
    CScaled k r (fun z => (evalZ F z).1 - base f) z (‖full f.2‖ * b) ∧
    CScaled k r (fun z => (evalZ F z).2) z B :=
  have t := h _ (probe hz)
  ⟨CScaled.of_rescale hr.ne' ((t.1.clm _).congr
      (Eventually.of_forall fun _ => (unread hf _).symm)),
    CScaled.of_rescale hr.ne' t.2⟩

/-! ## Family of trials for one step

The data for the doubling step are:
* `S` in `[1, B]`,
* incoming frame `p`, target `q`,
* `F` from the stage at `L`,
* `G` from the macro correction, taking `f` (the exact output frame of `F`) very near `q`.

We work in the regime `L, B → ∞`, with bounded frames, `T, k, δ` fixed.
-/

structure Trial where
  L : ℝ
  B : ℝ
  S : ℝ
  u : ℝ
  p : Frm
  q : Frm
  F : Passage
  G : Passage

namespace Trial

variable (i : Trial)

def τ := tick i.L
def r := radius i.B i.S
def b := width i.B i.S

def x := atFrame i.u i.p
def f := send i.F i.u i.p
def y := atFrame i.u i.f
def g := send i.G i.u i.f

/-- The correction scale. -/
def a := i.τ ^ (9 : ℕ)

/-- Nominal size of the joining binding. -/
def d := i.τ ^ (30 : ℕ) * i.r ^ (4 : ℕ)

/-- Pair of interpolation parameters on mesh. -/
def η := Wind.rounded i.d

structure Ready (T : Setup) (k : ℕ) (δ M : ℝ) (i : Trial) : Prop where
  sizes : 1 ≤ i.S ∧ i.S ≤ i.B
  good : i.p.Good
  frames : ‖i.p‖ ≤ M ∧ ‖i.f‖ ≤ M ∧ ‖i.q‖ ≤ M
  stage : Stage T k i.B i.L i.S i.u i.p i.F
  macroPass : Correct T (k+2) δ i.a i.u i.f i.q i.G

/-! Formulas with free binding -/

def lhs (w : Z × ℝ) := Cross.toLeft w.1 w.2
def rhs (w : Z × ℝ) := Cross.toRight i.F w.1 w.2

def gap (w : Z × ℝ) : ℝ :=
  (i.F w.1.1).gap (i.G w.1.1) w.1.2 w.2

def out (w : Z × ℝ) : Port 3 :=
  (i.F w.1.1).product (i.G w.1.1) w.1.2 w.2

def bind (P : Pair) (w : Z × ℝ) : ℝ :=
  Wind.wb P i.η (i.gap w)

/-- We can work around any point on a fixed shrink of the patch. -/
def On (l : Filter Trial) (z : Trial → Z) : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ᶠ i in l, z i ∈ closedBall i.x (c * i.r)

end Trial

open Trial

/-- Hypotheses in force on the trial family. -/
structure Trials (T : Setup) (k : ℕ) (δ M : ℝ) (l : Filter Trial) : Prop where
  setup : T.Good
  two : 2 ≤ k
  pos : 0 < δ
  Ltop : Tendsto L l atTop
  Btop : Tendsto B l atTop
  ready : ∀ᶠ i in l, Ready T k δ M i

lemma on_x (l : Filter Trial) : On l x :=
  ⟨0, zero_lt_one, Eventually.of_forall fun _ => mem_closedBall_self (by rw [zero_mul])⟩

namespace Trials

variable {δ M : ℝ} {l : Filter Trial} (h : Trials T k δ M l)
include h

/-! ## Scale estimates -/

lemma one : 1 ≤ k := Nat.le_trans (by decide) h.two

lemma sizes : ∀ᶠ i in l, 1 ≤ i.S ∧ i.S ≤ i.B :=
  h.ready.mono fun _ t => t.sizes

lemma rpos : ∀ᶠ i in l, 0 < i.r :=
  h.ready.mono fun _ t => t.stage.pos

lemma bpos : ∀ᶠ i in l, 0 < i.b := by
  unfold b width
  growth [h.sizes]

lemma rb : r =O[l] (fun i => i.b ^ (2 : ℕ)) := by
  unfold r b radius width
  growth [h.sizes]

lemma bzero : Tendsto b l (𝓝 0) := by
  unfold b width
  growth [h.sizes, h.Btop]

lemma rzero : Tendsto r l (𝓝 0) := by
  growth [h.rb, h.bzero]

lemma rB : Tendsto (fun i => i.r * i.B) l (𝓝 0) := by
  unfold r radius
  growth [h.sizes, h.Btop]

lemma τzero : Tendsto τ l (𝓝 0) := by
  unfold τ tick
  growth [h.Ltop]

lemma dpos : ∀ᶠ i in l, 0 < i.d := by
  unfold d τ tick
  growth [h.rpos]

lemma tiny : d =o[l] r := by
  unfold d
  growth [h.τzero, h.rzero]

lemma dzero : Tendsto d l (𝓝 0) := by
  growth [h.tiny, h.rzero]

lemma mesh1 : (fun i => i.η.1) =Θ[l] d := by
  have w := h.dpos.mono fun _ t => (Wind.rounded_est t).1
  unfold η
  growth [w, h.dzero, h.dpos]

lemma mesh2 : (fun i => i.η.2) =Θ[l] (fun i => i.d ^ (3/2 : ℝ)) := by
  have w := h.dpos.mono fun _ t => (Wind.rounded_est t).2
  unfold η
  growth [w, h.dzero, h.dpos]

lemma pok : p =O[l] (fun _ => (1 : ℝ)) := by
  growth [h.ready.mono fun _ t => t.frames.1]

lemma fok : f =O[l] (fun _ => (1 : ℝ)) := by
  growth [h.ready.mono fun _ t => t.frames.2.1]

lemma qok : q =O[l] (fun _ => (1 : ℝ)) := by
  growth [h.ready.mono fun _ t => t.frames.2.2]

/-! ## Estimates around points of the shrunk patch -/

variable {z : Trial → Z}

lemma on_mem (hz : On l z) : ∀ᶠ i in l, z i ∈ closedBall i.x i.r := by
  obtain ⟨c, hc, hc'⟩ := hz
  filter_upwards [hc', h.rpos] with i hi hr
  exact closedBall_subset_closedBall (mul_le_of_le_one_left hr.le hc.le) hi

lemma est_F (hz : On l z) :
    CEst k l z r (fun i z => (evalZ i.F z).1 - base i.f) b ∧
    CEst k l z r (fun i z => (evalZ i.F z).2) B := by
  obtain ⟨c, hc, hc'⟩ := hz
  have sub : ∀ᶠ w in near l z r, w.2 ∈ closedBall w.1.x w.1.r := by
    refine eventually_near.mpr ⟨1-c, sub_pos.mpr hc, hc'.mono fun i hi v hv => ?_⟩
    change v ∈ closedBall i.x i.r
    apply mem_closedBall.mpr
    refine (dist_triangle _ (z i) _).trans ?_
    est [mem_closedBall.mp hi, mem_ball.mp hv]
  have both := (sub.and (tendsto_fst_near.eventually h.ready)).mono fun w t =>
    t.2.stage.test.scaled (t.2.stage.good t.2.good) t.2.stage.pos t.1
  have mult : (fun i => ‖full i.f.2‖ * i.b) =O[l] b := by growth [h.fok]
  obtain ⟨D, hD, w⟩ := mult.exists_pos
  refine ⟨⟨h.rpos, D, hD, ?_⟩, ⟨h.rpos, 1, one_pos, ?_⟩⟩
  · filter_upwards [both, tendsto_fst_near.eventually w.bound] with v hv m
    exact hv.1.mono ((le_abs_self _).trans m)
  · exact both.mono fun _ hv => hv.2.mono ((le_abs_self _).trans_eq (one_mul _).symm)

lemma est_G : CEst (k+2) l y (fun _ => 1) (fun i => evalZ i.G) (fun _ => 1) := by
  refine ⟨Eventually.of_forall fun _ => zero_lt_one, δ⁻¹, inv_pos.mpr h.pos, ?_⟩
  refine eventually_near.mpr ⟨δ, h.pos, h.ready.mono fun i hi z hz => ?_⟩
  dsimp only at hz ⊢
  rw [abs_one, mul_one, cScaled_one]
  rw [mul_one] at hz
  exact hi.macroPass.bound _ (ball_subset_closedBall hz)

end Trials

def free (z : Trial → Z) (i : Trial) : Z × ℝ := (z i, 0)

lemma lhs_mem {z : Z} {s t u : ℝ} {p : Frm}
    (hz : z ∈ closedBall (atFrame u p) s) (ht : |t| ≤ s) :
    lhs (z, t) ∈ closedBall (atFrame u p) s := by
  simp only [mem_closedBall, Prod.dist_eq, max_le_iff] at hz ⊢
  exact ⟨hz.1, hz.2.1, hz.2.2.1, show dist t 0 ≤ s by rw [dist_zero_right]; exact ht⟩

namespace Trials

variable {δ M : ℝ} {l : Filter Trial} (h : Trials T k δ M l)
include h

variable {z : Trial → Z}

omit h in
lemma on_lhs (hz : On l z) : On l (fun i => lhs (free z i)) :=
  let ⟨c, hc, w⟩ := hz
  ⟨c, hc, w.mono fun _ hi =>
    lhs_mem hi (by rw [abs_zero]; exact dist_nonneg.trans (mem_closedBall.mp hi))⟩

lemma mov_lhs : CMov k l (free z) r (fun _ => lhs) r :=
  have v : CMov k l (free z) r (fun _ w => w) r := CMov.id h.rpos
  v.fst.fst.prodMk (v.fst.snd.fst.prodMk (v.fst.snd.snd.fst.prodMk v.snd))

lemma est_rhs (hz : On l z) :
    CEst k l (free z) r (fun i w => i.rhs w - i.y) b := by
  have w : CEst k l (free z) r (fun i w => w - free x i) b := by
    apply CEst.mono (w := r) _ (by growth [h.rb, h.bzero])
    refine ((CMov.id h.rpos).sub (CMov.const h.rpos _)).toEst ?_
    have near := (h.on_mem hz).mono fun _ hi => mem_closedBall.mp hi
    unfold free
    growth [near]
  have c := (h.est_F (on_lhs hz)).1.comp_mov h.mov_lhs h.one
  exact w.fst.fst.prodMk (c.prodMk (w.snd.prodMk w.fst.snd.snd.snd))

/-- With the shared binding free, both the crossed output and the gap are `O(B)`. -/
lemma est_free (hz : On l z) :
    CEst k l (free z) r out B ∧ CEst k l (free z) r gap B := by
  have e := h.est_rhs hz
  have v : CMov k l (free z) r rhs b :=
    (e.mov.add (CMov.const h.rpos y)).congr
      (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
  have v' := v.mono (v := fun _ => 1) (by growth [h.bzero])
  have g := h.est_G.of_le (j := k) (by omega)
  have g' : CEst k l (free z) r (fun i w => evalZ i.G (i.rhs w)) B :=
    ((g.move (by growth [e.isBigO, h.bzero])).comp_mov v' h.one).mono (by growth [h.Btop])
  have ph := (h.est_F (on_lhs hz)).2.comp_mov h.mov_lhs h.one
  exact ⟨g'.fst.prodMk (ph.fst.prodMk g'.snd.snd), g'.snd.fst.sub ph.snd⟩

lemma par : Wind.Pos T.toStation.par := h.setup.toGood.par_pos

lemma η1_zero : Tendsto (fun i => i.η.1) l (𝓝 0) := by growth [h.mesh1, h.dzero]

lemma η2 : (fun i => i.η.2) =O[l] r := by growth [h.mesh2, h.tiny, h.dzero, h.dpos]

lemma est_bind (hz : On l z) :
    CEst k l (free z) r (fun i => i.bind T.toStation.par) d := by
  have e := (CEst.const h.rpos h.η2).mul (h.est_free hz).2
  have e₀ : CEst k l (free z) r (fun i _ => i.η.1) d := CEst.const h.rpos h.mesh1.1
  let w (i : Trial) (v : Z × ℝ) : Pair := (i.η.1, i.η.2 * i.gap v)
  have ew : CEst k l (free z) r w (fun _ => 1) :=
    (e₀.mono (by growth [h.dzero])).prodMk (e.mono (by growth [h.rB]))
  have hw : Tendsto (fun i => w i (free z i)) l (𝓝 0) :=
    h.η1_zero.prodMk_nhds (by growth [e.isBigO, h.rB])
  have hc : ContDiffAt ℝ k (fun x : Pair => Wind.factor T.toStation.par x.1 x.2) 0 :=
    Wind.contDiffAt_factor contDiffAt_const contDiffAt_fst contDiffAt_snd h.par.regular_zero
  exact (e₀.mul (ew.post (CEst.fixed hc hw) h.one)).mono (by growth)

end Trials

/-! ## Solving the join -/

namespace Trial

variable (T) (i : Trial)

def c (z : Z) := rootNear (fun t => t - i.bind T.toStation.par (z, t)) 0
def pair (z : Z) := (z, i.c T z)

/-- The joined passage. -/
def H : Passage := fun u p => i.out (i.pair T (u, p))

/-- Its exact output frame. -/
def dest := send (i.H T) i.u i.p

def gapAt (z : Z) (t : ℝ) := i.gap (z, t)

def jac (z : Z) := Wind.jac T.toStation.par i.η (i.gapAt z) (i.c T z)
def atten (z : Z) := Wind.atten T.toStation.par i.η (i.gapAt z) (i.c T z)

structure Solved (δ : ℝ) (z : Z) : Prop where
  diff : DifferentiableAt ℝ (i.c T) z
  joins : Wind.Matches T.toStation.par i.η (i.c T z) (i.gap (i.pair T z))
  left : lhs (i.pair T z) ∈ closedBall i.x i.r
  right : i.rhs (i.pair T z) ∈ closedBall i.y δ

end Trial

namespace Trials

variable {δ M : ℝ} {l : Filter Trial} (h : Trials T k δ M l)
include h

variable {z : Trial → Z}

lemma est_c (hz : On l z) : CEst k l z r (c T) d :=
  ((h.est_bind hz).tiny_fixed h.one h.tiny).1

lemma near_pair (hz : On l z) : (fun i => i.pair T (z i) - free z i) =o[l] r := by
  have alg (i : Trial) : i.pair T (z i) - free z i = (0, i.c T (z i)) :=
    Prod.ext (sub_self _) (sub_zero _)
  simp_rw [alg]
  growth [(h.est_c hz).isBigO, h.tiny]

lemma safe_limit (hz : On l z) :
    Tendsto (fun i => i.η.2 * i.gap (i.pair T (z i))) l (𝓝 0) := by
  have g := ((h.est_free hz).2.move (h.near_pair hz)).isBigO
  growth [g, h.η2, h.rB]

lemma solved (hz : On l z) : ∀ᶠ i in l, i.Solved T δ (z i) := by
  have eq := (tendsto_center_near h.rpos).eventually
    ((h.est_bind hz).tiny_fixed h.one h.tiny).2.1
  have safe := h.par.regular_zero.eventually tendsto_const_nhds h.η1_zero (h.safe_limit hz)
  have ec := h.est_c hz
  have small : ∀ᶠ i in l, |i.c T (z i)| ≤ i.r := by
    growth [ec.isBigO, h.tiny, h.rpos]
  have right : ∀ᶠ i in l, dist (i.rhs (i.pair T (z i))) i.y ≤ δ := by
    growth [((h.est_rhs hz).move (h.near_pair hz)).isBigO, h.bzero, h.pos]
  filter_upwards [ec.jet.contDiffAt, eq, safe, h.on_mem hz, small, right] with i hi he hs hm hc hr
  exact ⟨hi.differentiableAt (by exact_mod_cast (Nat.ne_of_gt h.one)), ⟨he, hs⟩, lhs_mem hm hc, hr⟩

end Trials

lemma uniform {ι E : Type} [Nonempty E] {l : Filter ι} {P Q : ι → E → Prop}
    (hp : ∀ᶠ i in l, ∃ x, P i x)
    (h : ∀ x : ι → E, (∀ᶠ i in l, P i (x i)) → ∀ᶠ i in l, Q i (x i)) :
    ∀ᶠ i in l, ∀ x, P i x → Q i x := by
  have choose_x (i : ι) :
      ∃ x, (∃ y, P i y) → P i x ∧ (Q i x → ∀ y, P i y → Q i y) := by
    by_cases w : ∃ y, P i y
    · by_cases t : ∀ y, P i y → Q i y
      · exact ⟨_, fun _ => ⟨w.choose_spec, fun _ => t⟩⟩
      · push Not at t
        obtain ⟨x, hx, hq⟩ := t
        exact ⟨x, fun _ => ⟨hx, fun h' => (hq h').elim⟩⟩
    · exact ⟨Classical.ofNonempty, fun h' => (w h').elim⟩
  choose x hx using choose_x
  have w := h x (hp.mono fun i hi => (hx i hi).1)
  exact (hp.and w).mono fun i hi => (hx i hi.1).2 hi.2

namespace Trials

variable {δ M : ℝ} {l : Filter Trial} (h : Trials T k δ M l)
include h

variable {θ : ℝ}

lemma solved_patch (hc : θ < 1) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝ˢ (closedBall i.x (θ * i.r)), i.Solved T δ z := by
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hc zero_lt_one)
  have solved' : ∀ᶠ i in l, ∀ z ∈ closedBall i.x (s * i.r), i.Solved T δ z :=
    uniform
      (h.rpos.mono fun _ hr => ⟨_, mem_closedBall_self
        (mul_pos ((max_lt_iff.mp hs).2) hr).le⟩)
      (fun _ hz => h.solved ⟨s, hs', hz⟩)
  filter_upwards [h.rpos, solved'] with i hi t
  have hlt := mul_lt_mul_of_pos_right (max_lt_iff.mp hs).1 hi
  apply mem_nhdsSet_iff_forall.mpr
  intro z hz
  exact mem_of_superset (closedBall_mem_nhds_of_mem
    (closedBall_subset_ball hlt hz)) (fun _ hm => t _ hm)

end Trials

namespace Trial.Solved

variable {z : Z} {i : Trial} {δ : ℝ} (s : i.Solved T δ z)
include s

lemma slice : DifferentiableAt ℝ (fun w => i.c T (z.1, w)) z.2 :=
  s.diff.comp (f := fun w => (z.1, w)) z.2 ((differentiableAt_const _).prodMk differentiableAt_id)

variable {M : ℝ} (t : Ready T k δ M i)
include t

lemma diff_F : DifferentiableAt ℝ (i.F z.1) (lhs (i.pair T z)).2 :=
  (t.stage.scaled.mono (nhds_le_nhdsSet s.left)).passes.diff

lemma diff_G : DifferentiableAt ℝ (i.G z.1) (i.rhs (i.pair T z)).2 :=
  (t.macroPass.scaled.mono (nhds_le_nhdsSet s.right)).passes.diff

lemma diff_H : DifferentiableAt ℝ (i.H T z.1) z.2 :=
  (Cross.Dx_via (z := z.2) (B := fun w => i.c T (z.1, w)) (s.diff_F t) (s.diff_G t) s.slice 0).diff

end Trial.Solved

namespace Trials

variable {δ M : ℝ} {l : Filter Trial} (h : Trials T k δ M l)
include h

lemma scaled {θ : ℝ} (hc : θ < 1) :
    ∀ᶠ i in l, T.Scaled (i.H T) (𝓝ˢ (closedBall i.x (θ * i.r))) := by
  filter_upwards [h.solved_patch hc, h.ready, h.dpos] with i hs t hd
  have f₁ := t.stage.scaled
  have g₁ := t.macroPass.scaled
  apply Cross.Realizes.of_diff f₁.ne _
    (hs.mono fun _ s => s.diff_H t)
  · exact f₁.via_path (B := fun u w => i.c T (u, w)) g₁ h.setup.seam
      (hs.mono fun _ s => s.diff.continuousAt)
      (hs.mono fun _ s => s.joins.filled (Wind.rounded_mesh hd))
      (fun _ a => hs.mono fun _ s => subset_of_mem_nhdsSet a s.left)
      (fun _ a => hs.mono fun _ s => subset_of_mem_nhdsSet a s.right)
  · exact Eventually.of_forall fun _ =>
      ⟨contDiffAt_const, contDiffAt_const, T.spin_contDiff.contDiffAt⟩

/-! ## Transmission through the join -/

variable {z : Trial → Z}

lemma slope_ok (hz : On l z) :
    (fun i => Wind.slope T.toStation.par i.η.1
      (i.η.2 * i.gap (i.pair T (z i)))) =Θ[l] (fun _ => (1 : ℝ)) := by
  have reg := h.par.regular_zero
  have c : ContDiffAt ℝ 1 (fun x : Pair => Wind.slope T.toStation.par x.1 x.2) (0, 0) :=
    Wind.contDiffAt_slope contDiffAt_const contDiffAt_fst contDiffAt_snd reg
  have t := c.continuousAt.tendsto.comp (h.η1_zero.prodMk_nhds (h.safe_limit hz))
  have w : Tendsto (fun i => Wind.slope T.toStation.par i.η.1
      (i.η.2 * i.gap (i.pair T (z i)))) l (𝓝 (Wind.slope T.toStation.par 0 0)) :=
    t
  growth [w, reg.slope_pos]

lemma gap_deriv (hz : On l z) :
    (fun i => deriv (i.gapAt (z i)) (i.c T (z i))) =O[l] (fun i => i.B/i.r) := by
  have e := ((h.est_free hz).2.move (h.near_pair hz)).jet
  have eq : ∀ᶠ i in l, deriv (i.gapAt (z i)) (i.c T (z i)) =
      fderiv ℝ i.gap (i.pair T (z i)) (0, 1) := by
    filter_upwards [e.contDiffAt] with i he
    have d := he.differentiableAt (by exact_mod_cast (Nat.ne_of_gt h.one))
    exact (d.hasFDerivAt.comp_hasDerivAt (f := fun t => (z i, t)) _
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  growth [eq, (e.fderiv h.one).isBigO]

lemma jac_one (hz : On l z) : Tendsto (fun i => i.jac T (z i)) l (𝓝 1) := by
  have alg : ∀ᶠ i in l, i.jac T (z i) - 1 =
      -(i.η.1 * i.η.2 * Wind.slope T.toStation.par i.η.1
        (i.η.2 * i.gap (i.pair T (z i))) * deriv (i.gapAt (z i)) (i.c T (z i))) := by
    filter_upwards [h.solved hz] with i hs
    change 1 - deriv (Wind.wb _ _) (i.gap (i.pair T (z i))) * _ - _ = _
    rw [hs.joins.safe.deriv_wb, sub_sub_cancel_left]
  growth [alg, h.slope_ok hz, h.gap_deriv hz, h.mesh1, h.η2, h.tiny, h.rB]

lemma atten_ok (hz : On l z) :
    (fun i => i.atten T (z i)) =Θ[l] (fun _ => (1 : ℝ)) := by
  change (fun i => Wind.slope T.toStation.par i.η.1
    (i.η.2 * i.gap (i.pair T (z i))) / i.jac T (z i)) =Θ[l] _
  growth [h.jac_one hz, h.slope_ok hz]

lemma linked (hz : On l z) :
    ∀ᶠ i in l, (i.F (z i).1).LinkedAt (i.G (z i).1) T.toStation.par i.η
      (fun w => i.c T ((z i).1, w)) (z i).2 := by
  obtain ⟨θ, hθ, s⟩ := hz
  filter_upwards [h.solved_patch hθ, s] with i hs hz
  have w := hs.filter_mono (nhds_le_nhdsSet hz)
  refine ⟨w.self_of_nhds.slice, ?_⟩
  have t : Tendsto (fun p => ((z i).1, p)) (𝓝 (z i).2) (𝓝 (z i)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (t.eventually w).mono fun _ hv => hv.joins

end Trials

def Trial.gain (T : Setup) (i : Trial) (z : Z) : ℝ :=
  i.η.1 * i.η.2 * i.atten T z * transitZ i.G (i.rhs (i.pair T z))

namespace Trials

variable {δ M : ℝ} {l : Filter Trial} (h : Trials T k δ M l)
include h

variable {z : Trial → Z}

/-- Gain of the correction, with the extra wind joining to the old stage. -/
lemma gain_rule (hz : On l z) :
    ∀ᶠ i in l, transitZ (i.H T) (z i) =
      i.gain T (z i) * transitZ i.F (lhs (i.pair T (z i))) := by
  filter_upwards [h.ready, h.solved hz, h.linked hz,
      (h.jac_one hz).eventually (lt_mem_nhds zero_lt_one)]
    with i t hs hl hj
  have alg (a b c : ℝ) : a * (b * c) = a * c * b := by rw [mul_comm b c, mul_assoc]
  exact (hl.transit (hs.diff_F t) (hs.diff_G t) hj).trans (alg ..)

lemma macro_transit (hz : On l z) :
    (fun i => transitZ i.G (i.rhs (i.pair T (z i)))) =Θ[l] (fun i => i.a ^ (20 : ℕ)) := by
  have w : ∀ᶠ i in l, δ * i.a ^ (20 : ℕ) ≤ |transitZ i.G (i.rhs (i.pair T (z i)))| ∧
      |transitZ i.G (i.rhs (i.pair T (z i)))| ≤ δ⁻¹ * i.a ^ (20 : ℕ) :=
    (h.ready.and (h.solved hz)).mono fun _ hi => hi.1.macroPass.transit _ hi.2.right
  growth [w, h.pos]

lemma gain_size (hz : On l z) :
    (fun i => i.gain T (z i)) =Θ[l] (fun i => i.τ ^ (255 : ℕ) * i.r ^ (10 : ℕ)) := by
  unfold gain
  growth [h.atten_ok hz, h.macro_transit hz, h.mesh1, h.mesh2, h.dpos,
    show ∀ i : Trial, i.a = i.τ ^ (9 : ℕ) from fun _ => rfl,
    show ∀ i : Trial, i.d = i.τ ^ (30 : ℕ) * i.r ^ (4 : ℕ) from fun _ => rfl]

omit h in
lemma τpos (i : Trial) : 0 < i.τ := Real.exp_pos _

lemma gain_ne (hz : On l z) : ∀ᶠ i in l, i.gain T (z i) ≠ 0 := by
  growth [h.gain_size hz, τpos, h.rpos]

lemma gain_log (hz : On l z) :
    (fun i => Real.log (i.gain T (z i)) + 25.5 * i.L) =o[l] B := by
  have w : (fun i => Real.log (i.gain T (z i) / i.τ ^ (255 : ℕ))) =o[l] B := by
    growth [h.gain_size hz, τpos, h.sizes, h.Btop,
      show ∀ i : Trial, i.r = (i.S * i.B ^ (4 : ℕ))⁻¹ from fun _ => rfl]
  refine w.congr' ?_ EventuallyEq.rfl
  filter_upwards [h.gain_ne hz] with i hi
  rw [Real.log_div hi (pow_ne_zero _ (τpos i).ne'), Real.log_pow, τ, tick, Real.log_exp]
  est

lemma rate (hz : On l z) :
    ∀ᶠ i in l,
      |Real.log (transitZ (i.H T) (z i)) + 25.5 * (2 * i.L)| ≤ i.B * Real.sqrt (2 * i.L) := by
  have small : ∀ᶠ i in l, |Real.log (i.gain T (z i)) + 25.5 * i.L| ≤
      (Real.sqrt 2 - 1) * (i.B * Real.sqrt i.L) := by
    growth [h.gain_log hz, h.Ltop, h.Btop, show 0 < Real.sqrt 2 - 1 by est]
  filter_upwards [h.ready, h.solved hz, h.gain_rule hz, h.gain_ne hz, small]
    with i t s e hn hs
  have ne : transitZ i.F (lhs (i.pair T (z i))) ≠ 0 :=
    (t.stage.scaled.mono (nhds_le_nhdsSet s.left)).passes.transit_ne
  rw [e, Real.log_mul hn ne, Real.sqrt_mul (by est)]
  est [t.stage.rate _ s.left, hs]

end Trials

end OAI.MathematicalPhysics.NewtonianGravity.Two.Frame
