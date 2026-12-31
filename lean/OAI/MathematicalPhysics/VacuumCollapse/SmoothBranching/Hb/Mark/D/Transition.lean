module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.TransitionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.WingPorts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR.Plot

/-!
# Differentials of readings; through period repetition

Part of `TransitionAPI`.

For change of kit, the row differentials are compared on the kernel
of detuning differential if this is submersive. Work on a regular
level set in finitely many parameters. There, after an adjustment of
offsets, the readings agree *exactly* near the base point, using
the bridges and slots comparison.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.D

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Matrix Code
open scoped Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix
open MarkKit Stab.MR

open SmoothBranching.Extensions

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {k : MarkKit} {j : Job} {U : Set (V 4)} {g v : Met} {z : Knob → ℝ}

/-! ## First variations -/

lemma toForm (hv : Variation j U v) : Form (1+j.loss) (interior U) j.P v :=
  ⟨hv.cd, fun _ hx => (isOpen_interior.eventually_mem hx).mono hv.symm, hv.periodic⟩

lemma toVariation (h : BasePoint k j U g z) : Variation j U g :=
  ⟨fun x hx => (h.metric x hx).2, fun x hx => (h.metric x hx).1.sliced.isSymm,
    h.accepts.periodic⟩

abbrev Test (j : Job) (U) (g) (z)
    (F : Met → (Knob → ℝ) → Y) :=
  Stable (1+j.loss) (interior U) j.P (↑j.keys) F g z
    (𝓝[≠] (0 : ℝ)) (fun _ => F)

section
variable {F : Met → (Knob → ℝ) → Y} {w : Met}

lemma test_add (h : Test j U g z F) (hv : Variation j U v) (hw : Variation j U w)
    (d e) :
    tangent F g z (v+w) (d+e) = tangent F g z v d + tangent F g z w e := by
  simpa only [one_smul] using h.linear (toForm hv) (toForm hw) d e 1 1

lemma test_smul (h : Test j U g z F) (hv : Variation j U v) (a : ℝ) (d) :
    tangent F g z (a • v) (a • d) = a • tangent F g z v d := by
  simpa only [zero_smul, add_zero] using h.linear (toForm hv) (toForm hv) d d a 0

end

lemma zeroTilt {ι : Type} {l : Filter ι} {x : E} :
    TendsTiltsAt j 1 l (fun _ _ => 0) (fun _ => 0) x :=
  fun _ _ => contDiffAt_const.tendsCAt

section
variable [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma test_of (h : BasePoint k j U g z) {F : Met → (Knob → ℝ) → Y}
    (hf : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {x : X} {M : X → Met} {l : Filter ℝ} {m} {w W},
      Execution k j 1 U l m M w W (fun _ => 0) 0 x →
      TendsCAt 1 l (fun i y => F (m i y) (w i y)) (fun y => F (M y) (W y)) x) :
    Test j U g z F where
  two := by unfold Job.loss; omega
  base := toForm (toVariation h)
  sliced x hx := (h.metric x hx).1.sliced
  plot bg bz hg p pi hz := hf (execute h.works (by rw [bg,bz]; exact h.accepts)
    ⟨hg,p,pi⟩ hz (tendsSlip_zero _ _))

lemma test_detune (h : BasePoint k j U g z) {n} (hn : n ∈ j.c.nodes) :
    Test j U g z (fun m _ => k.detune j m n) :=
  test_of h fun e => (e.detunePlot.detune n hn).of_le (by norm_cast; omega)

lemma test_red (h : BasePoint k j U g z) :
    Test j U g z (fun m _ => k.red j m) :=
  test_of h fun e => e.red

lemma test_eval (h : BasePoint k j U g z) {r} (hr : r ∈ j.rows) :
    Test j U g z (fun m w => k.eval j m w 0 0 r) :=
  test_of h fun e => e.eval zeroTilt hr

lemma linear {j k U g z} (h : BasePoint k j U g z) :
    k.Linear j U g z where
  detune_add hv hw _ hn := test_add (test_detune h hn) hv hw 0 0
  detune_smul hv a _ hn := test_smul (test_detune h hn) hv a 0
  red_add hv hw := test_add (test_red h) hv hw 0 0
  red_smul hv a := test_smul (test_red h) hv a 0
  eval_add hv hw d e _ hr := test_add (test_eval h hr) hv hw d e
  eval_smul hv a d _ hr := test_smul (test_eval h hr) hv a d

lemma straight {j k U g z v} (h : BasePoint k j U g z)
    (hv : Variation j U v) (dz) :
    k.ReadingDerivative j g z v dz (fun t => g + t • v) (fun t => z + t • dz) where
  detune hn := (test_detune h hn).hasDerivAt (toForm hv) dz
  red := (test_red h).hasDerivAt (toForm hv) dz
  eval hr := (test_eval h hr).hasDerivAt (toForm hv) dz

lemma path {j k U g z v dz G Z} (h : BasePoint k j U g z)
    (hv : Variation j U v)
    (hg : MetricPath j (2 + j.loss) (interior U) G 0)
    (he : G 0 = g)
    (hdg : ∀ x ∈ interior U, HasDerivAt (fun t => G t x) (v x) 0)
    (_hz : KnobPath j 1 Z 0)
    (he' : Z 0 = z)
    (hdz : ∀ a ∈ j.keys, HasDerivAt (fun t => Z t a) (dz a) 0) :
    k.ReadingDerivative j g z v dz G Z := by
  subst g z
  have aux {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : _ → _ → Y}
      (hf : Test j U (G 0) (Z 0) F) :
      HasDerivAt (fun t => F (G t) (Z t)) (tangent F (G 0) (Z 0) v dz) 0 :=
    hf.along (toForm hv)
      (fun y hy => (hg.cd y hy).of_le (by norm_cast; omega))
      (fun y hy => (hg.sliced y hy).mono fun _ h => h.isSymm)
      hg.periodic (fun _ hy => (isOpen_interior.eventually_mem hy).mono hdg) hdz
  exact ⟨fun hn => aux (test_detune h hn), aux (test_red h), fun hr => aux (test_eval h hr)⟩

end

lemma privacy_detune [CellAPI] [BridgeAPI] {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
    {g : ι → Met} {g₀ z} {p : Program}
    (hw : k.Works j m) (hm : k.Mounted j U g₀ z p)
    (hg : TendsMetric j j.loss (interior U) l g g₀)
    (hq : ∀ᶠ i in l, ∀ n ∈ j.c.nodes, ∀ t ∈ Icc 0 j.P,
      g₀ =ᶠ[𝓝 (p.bridgePoint g₀ n t)] g i) :
    ∀ᶠ i in l, ∀ n ∈ j.c.nodes,
      k.detune j (g i) n = 0 ∧ ((k.setting n).cell (g i)).dir 0 = p.bridge n := by
  filter_upwards [quietBridge hw hm hg hq] with i hi
  exact fun n hn => ⟨(hi n hn).pinned.zero, (hi n hn).dir.symm.trans (hm.represents.bridge _ hn)⟩

/-! ## Paths through the base point -/

variable {G : E → Met} {Z : E → Knob → ℝ} {p : Program}

structure Path (j : Job) (U) (g) (G : E → Met) : Prop where
  at_zero : G 0 = g
  metric : MetricPath j (1+j.loss) (interior U) G 0

lemma path_of (hg : MetricOn (1+j.loss) (interior U) g) (h : G 0 = g)
    (hv : ∀ x, Variation j U (G x))
    (cd : ∀ y ∈ interior U, ContDiffAt ℝ (1+j.loss : ℕ) (fun z => G z.1 z.2) (0,y)) :
    Path j U g G :=
  ⟨h,cd, fun y hy => (cd y hy).continuousAt.tendsto.eventually_sliced
    (by simpa [h] using (hg y hy).1.sliced)
    ((continuousAt_snd.eventually (isOpen_interior.eventually_mem hy)).mono
      fun z hz => (hv z.1).symm z.2 hz),
    .of_forall fun x => (hv x).periodic⟩

lemma line (h : BasePoint k j U g z) (hv : Variation j U v) :
    Path j U g (fun t : ℝ => g + t • v) :=
  path_of h.metric (by simp) (fun t => (toVariation h).add (hv.smul t))
    (fun y hy => ((h.metric y hy).2.comp _ contDiffAt_snd).add
      (contDiffAt_fst.smul ((hv.cd y hy).comp _ contDiffAt_snd)))

structure Curve (z) (Z : E → Knob → ℝ) : Prop where
  at_zero : Z 0 = z
  cd (a) : ContDiffAt ℝ 1 (fun x => Z x a) 0

lemma stay (z) : Curve z (fun _ : E => z) := ⟨rfl,fun _ => contDiffAt_const⟩

lemma curve_line (z dz) : Curve z (fun t : ℝ => z + t • dz) :=
  ⟨by simp, fun _ => contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)⟩

local notation "⊥₁" => (⊥ : Filter Unit)

lemma Path.motion (d : Path j U g G) (h : BasePoint k j U g z) (c : Curve z Z)
    (l : Filter Unit) :
    Motion k j 1 1 U l (fun _ => G) G (fun _ => Z) Z (fun _ => 0) 0 0 :=
  ⟨h.works, by omega, by rw [d.at_zero,c.at_zero]; exact h.accepts,
    d.metric.plot (by unfold Job.loss; omega),
    fun a _ => (c.cd a).tendsCAt, tendsSlip_zero _ _⟩

section
variable [CompleteSpace E]

lemma Path.reg [Frame.ReadingAPI] (d : Path j U g G) (h : BasePoint k j U g z) :
    ∀ᶠ x in 𝓝 0, Frame.RayReg j.P (G x) (k.source j (G x)) j.loss :=
  have m := d.motion h (stay z) ⊥
  (m.follows.facts m.two).rayReg.mono fun _ hr => hr.mono (by norm_cast; omega)

variable [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

lemma Path.exec (d : Path j U g G) (h : BasePoint k j U g z) (c : Curve z Z) :
    Execution k j 1 U ⊥₁ (fun _ => G) G (fun _ => Z) Z (fun _ => 0) 0 0 :=
  have m := d.motion h c ⊥
  execute h.works m.base m.plot m.knobs m.slip

variable [Frame.IntrinsicAPI]

lemma congr {j k U} {g g' : Met} {z z'} {v v' : Met} {dz dz'}
    (h : BasePoint k j U g z) (hv : Variation j U v)
    (gp : Function.Periodic g' (tx j.P 0))
    (vp : Function.Periodic v' (tx j.P 0))
    (hg : EqOn g g' (interior U))
    (hdg : EqOn v v' (interior U))
    (hz : EqOn z z' ↑j.keys)
    (hdz : EqOn dz dz' ↑j.keys) :
    (∀ n ∈ j.c.nodes, k.dDetune j g v n = k.dDetune j g' v' n) ∧
    k.dRed j g v = k.dRed j g' v' ∧
    (∀ r ∈ j.rows, k.dEval j g z v dz r = k.dEval j g' z' v' dz' r) := by
  have L := line h hv
  have m : ∀ᶠ t : ℝ in 𝓝 0,
      k.Matches j (g+t • v) (g'+t • v') (z+t • dz) (z+t • dz) 0 0 ∧
      k.Matches j (g'+t • v') (g'+t • v') (z+t • dz) (z'+t • dz') 0 0 := by
    filter_upwards [(L.exec h (curve_line z dz)).accepts,L.reg h] with t ha hr
    obtain ⟨ha',M⟩ := localized h.works ha (fun _ => hr) (gp.add (vp.smul t))
      (fun _ hx => congrArg₂ (· + ·) (hg hx) (congrArg (t • ·) (hdg hx)))
    exact ⟨M,(inactive h.works ha'
      (fun _ hx => congrArg₂ (· + ·) (hz hx) (congrArg (t • ·) (hdz hx))) (eqOn_refl ..)).2⟩
  exact ⟨fun n hn => EventuallyEq.deriv_eq (m.mono fun _ h => h.1.detune n hn),
    EventuallyEq.deriv_eq (m.mono fun _ h => h.1.red),
    fun r hr => EventuallyEq.deriv_eq (m.mono fun _ h =>
      (h.1.eval (eqOn_refl ..) hr).trans (h.2.eval (eqOn_refl ..) hr))⟩

end

/-! ## With a mounting at zero -/

structure Reel (k : MarkKit) (j) (U) (g) (z) (p) : Prop where
  base : BasePoint k j U g z
  mount : Mounted k j U g z p

structure Tape (k : MarkKit) (j) (U) (g) (z) (p) (G : E → Met)
    : Prop extends Reel k j U g z p where
  path : Path j U g G

variable {a : Socket} {n : Node}

abbrev spool (k : MarkKit) (G : E → Met) (n : Node) : E → Cell :=
  fun x => (k.setting n).cell (G x)

namespace Tape
variable (t : Tape k j U g z p G)
include t

lemma zero : G 0 = g := t.path.at_zero
lemma job : j.Good := t.base.works.job

lemma mount₀ : Mounted k j U (G 0) z p := t.zero.symm ▸ t.mount

lemma center₀ (ha : a ∈ j.c.sockets) :
    center k j (G 0) z a.cord = p.event a.cord :=
  center_mem_eq t.mount₀ (cord ha)

lemma pass (ha : a ∈ j.c.sockets) :
    KitPass k j (G 0) a (p.event a.cord) := by
  rw [← t.center₀ ha]; exact t.mount₀.accepts.reader a ha

lemma dir (ha : a ∈ j.c.sockets) :
    pickDir k j (G 0) a (p.event a.cord) = p.ray a.cord := by
  rw [← t.center₀ ha]; exact t.mount₀.represents.ray a ha

lemma plot4 (x) (hx : x ∈ interior U) :
    PlotAt 4 ⊥₁ (fun _ => G) G (0,x) :=
  ((t.path.metric.plot (by unfold Job.loss; omega)).plot x hx).of_le
    (by unfold Job.loss; norm_cast; omega)

section
variable (hn : n ∈ j.c.nodes)
include hn

lemma bridge : (spool k G n 0).dir 0 = p.bridge n :=
  t.mount₀.represents.bridge _ hn

lemma detune : (spool k G n 0).chart.d = 0 :=
  t.mount₀.calibrated.zero _ hn

lemma through : Through (G 0) (interior U) 0 ((spool k G n 0).dir 0) j.P :=
  have h := t.mount₀.accepts.bridges
  (through_zero (t.base.works.setting n hn) (h.pass n hn)).mono
    (interior_subset.trans (h.keep n hn))

lemma through_wide (u) (hu : ‖u‖ ≤ (spool k G n 0).win.r) :
    Through (G 0) (interior U) 0 ((spool k G n 0).dir u) j.P :=
  have h := t.mount₀.accepts.bridges
  have c := (t.mount₀.calibrated.cell n hn).chart
  (through_dir (t.base.works.setting n hn) (h.pass n hn)
    (hu.trans c.larger.le)).mono (interior_subset.trans (h.keep n hn))

variable [CompleteSpace E]

lemma cell : TendsCellAt 1 ⊥₁ (fun _ => spool k G n) (spool k G n) 0 :=
  ((t.path.motion t.base (stay z) ⊥).detune.cell n hn).of_le (by omega)

lemma valid : ∀ᶠ x in 𝓝 0, (spool k G n x).Valid j.P (G x) :=
  (t.path.motion t.base (stay z) ⊥).detune.bridges.mono
    fun _ h => (t.base.works.setting n hn).valid (h.pass n hn)

end

variable [CompleteSpace E]

lemma plain_cd [CellAPI] (ha : a ∈ j.c.sockets) :
    ContDiffAt ℝ 1 (fun x : E × V 4 => plain k j (G x.1) a x.2) (0,p.event a.cord) := by
  rw [← t.center₀ ha]
  simpa only [scan_raw, Nat.cast_one] using ((t.path.motion t.base (stay z) ⊥).raw ha).contDiffAt

lemma moving [Frame.ReadingAPI] [FramesAPI] (c : Curve z Z) (ha : a ∈ j.c.sockets) :
    Tendsto (fun x => center k j (G x) (Z x) a.cord) (𝓝 0) (𝓝 (p.event a.cord)) := by
  simpa only [ContinuousAt,c.at_zero,t.center₀ ha] using
    ((t.path.motion t.base c ⊥).event (cord ha)).contDiffAt.continuousAt

end Tape

/-! ## Smooth choice of needed offsets -/

/-- `d` is the requested new offset for matching at a point near
each socket center. Smoothness only needed when evaluated at
the fixed event. `R` is an optional constraint in parameter space.
If each request near the center is spatially constant and common
across one node side (near parameter zero, on constraint),
adjust the offsets smoothly to fulfill all requests there. -/
lemma offset (hj : j.Good) (c : Curve z Z) (p : Program)
    (R : E → Prop) (d : Socket → E → V 4 → ℝ)
    (hd : ∀ a ∈ j.c.sockets,
      ContDiffAt ℝ 1 (fun x => d a x (p.event a.cord)) 0)
    (hb : ∀ n s (h : Socked j.c n s),
      d h.one 0 (p.event h.one.cord) = z (.offset n s))
    (hr : ∀ n ∈ j.c.nodes, ∀ s, ∃ value : E → ℝ, ∀ a, OnSide j.c n s a →
      ∀ᶠ w in 𝓝 (0,p.event a.cord), R w.1 → d a w.1 w.2 = value w.1) :
    ∃ T, Curve z T ∧ (∀ x, ByOffset j (Z x) (T x)) ∧ ∀ a ∈ j.c.sockets,
      ∀ᶠ w in 𝓝 (0,p.event a.cord), R w.1 →
        d a w.1 w.2 = T w.1 (.offset (a.bridge j.c) a.side) := by
  let T (x : E) := trim j.c (Z x) (fun a => d a x (p.event a.cord))
  have f (x) {n s} (h : Socked j.c n s) :
      T x (.offset n s) = d h.one x (p.event h.one.cord) := trim_offset h _ _
  refine ⟨T,⟨?_,?_⟩,?_,?_⟩
  · funext a
    rcases trim_cases j.c a with ⟨n,s,h,rfl⟩ | h
    · exact (f 0 h).trans (hb _ _ h)
    · exact (h _ _).trans (congrFun c.at_zero a)
  · intro a
    rcases trim_cases j.c a with ⟨n,s,h,rfl⟩ | h
    · simpa only [f _ h] using hd _ h.spec.mem
    · simpa only [T,h] using c.cd a
  · intro x a ha
    rcases trim_cases j.c a with ⟨n,s,h,rfl⟩ | h
    · exact (ha ⟨mem_knobs.mpr (h.node hj.valid), trivial⟩).elim
    · exact (h _ _).symm
  · intro a ha
    have h := socked ha
    obtain ⟨_,H⟩ := hr _ (h.node hj.valid) a.side
    filter_upwards [H a ⟨ha,rfl,rfl⟩,
      (continuousAt_fst.prodMk_nhds tendsto_const_nhds).eventually (H _ h.spec)]
      with w h₁ h₂ hw
    exact (h₁ hw).trans ((f _ h).trans (h₂ hw)).symm

lemma sample_U (k : MarkKit) (j g z a y) :
    (k.sample j g z 0).U a y = z (.speed (a.bridge j.c)) *
      (plain k j g a y + j.P * z (.offset (a.bridge j.c) a.side)) := by
  change _ = withClock _ _ _ _ _
  rw [← scan_raw k j g z]
  rfl

/-! ## Repetition -/

variable {m : ℕ} {k' : MarkKit} {z' : Knob → ℝ}

lemma Path.repeatP (d : Path j U g G) (m : ℕ) : Path (j.repeatP m) U g G :=
  ⟨d.at_zero,d.metric.cd,d.metric.sliced,d.metric.periodic.mono fun _ h => by
    have he : tx (j.repeatP m).P (0 : V 3) = m • tx j.P 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← tx_smul, smul_zero]
      rfl
    rw [he]
    exact h.nsmul m⟩

structure Pairing (k : MarkKit) (j) (U) (g) (z) (p) (m) (k') (z') : Prop where
  fst : Reel k j U g z p
  snd : Reel k' (j.repeatP m) U g z' p
  pos : 0 < m

def quiet (k : MarkKit) (j : Job) (G : E → Met) (x : E) : Prop :=
  ∀ n ∈ j.c.nodes, k.detune j (G x) n = 0

namespace Pairing
variable (r : Pairing k j U g z p m k' z') (d : Path j U g G)
include r
local notation "j₂" => j.repeatP m

lemma knob : KnobEq j z z' :=
  fun a ha na => (r.fst.mount.represents.compatible a ha na).trans
    (r.snd.mount.represents.compatible a ha na).symm

include d
lemma left : Tape k j U g z p G := ⟨r.fst,d⟩
lemma right : Tape k' j₂ U g z' p G := ⟨r.snd,d.repeatP m⟩

section
variable [CompleteSpace E] [GaugeAPI]

lemma compare (hn : n ∈ j.c.nodes) :
    RepeatAt m j.P (j₂).P (spool k G n) (spool k' G n) G (interior U) 0 :=
  have l := r.left d
  have h := r.right d
  GaugeAPI.repeatAt rfl isOpen_interior
    (fun x hx => (l.plot4 x hx).of_le (by norm_num))
    (l.cell hn) (h.cell hn)
    ((l.valid hn).and ((h.valid hn).and d.metric.periodic))
    (l.detune hn) (h.detune hn) ((l.bridge hn).trans (h.bridge hn).symm) (l.through hn)

omit d [CompleteSpace E] in
lemma d_detune (hv : Variation j U v) (hn : n ∈ j.c.nodes) :
    k'.dDetune j₂ g v n = (m : ℝ)^2 * k.dDetune j g v n := by
  have h : fderiv ℝ (fun t : ℝ => k'.detune j₂ (g+t • v) n) 0 =
      (m : ℝ)^2 • fderiv ℝ (fun t : ℝ => k.detune j (g+t • v) n) 0 :=
    (r.compare (line r.fst.base hv) hn).detuning
  exact DFunLike.congr_fun h 1

lemma rates :
    ∀ᶠ x in 𝓝 0, quiet k j G x → ∀ w w', ∀ n ∈ j.c.nodes,
      (k.sample j (G x) w 0).rate n = (k'.sample j₂ (G x) w' 0).rate n := by
  filter_upwards [show ∀ᶠ x in 𝓝 0, ∀ n ∈ j.c.nodes,
    (spool k G n x).chart.d = 0 →
    (spool k' G n x).chart.exponent = m * (spool k G n x).chart.exponent from
    (eventually_all_finset _).mpr fun _ hn => (r.compare d hn).pinned.mono
      fun _ hp hz => (hp hz).2.2] with x hx hq _ _ n hn
  change (spool k G n x).chart.exponent / j.P =
    (spool k' G n x).chart.exponent / (m * j.P)
  rw [hx n hn (hq n hn), mul_div_mul_left _ _ (by exact_mod_cast r.pos.ne')]

lemma phases (hn : n ∈ j.c.nodes) (s : End) :
    ∃ δ : E → ℝ, ∀ a, OnSide j.c n s a → ∀ᶠ w in 𝓝 (0,p.event a.cord),
      quiet k j G w.1 →
      plain k' j₂ (G w.1) a w.2 = plain k j (G w.1) a w.2 + δ w.1 := by
  obtain ⟨δ,H⟩ := (r.compare d hn).phases
  refine ⟨δ, ?_⟩
  rintro a ⟨ha,rfl,rfl⟩
  have l := r.left d
  have h := r.right d
  filter_upwards [H (l.pass ha) (h.pass ha) (l.mount₀.accepts.within a ha)
    (h.mount₀.accepts.within a ha) ((l.dir ha).trans (h.dir ha).symm)]
    using fun _ hw hq => hw (hq _ hn)

lemma shift [CellAPI] (c : Curve z Z) :
    ∃ T : E → Knob → ℝ, Curve z' T ∧ (∀ x, ByOffset j (Z x-z) (T x-z')) ∧
      (∀ x, KnobEq j (Z x) (T x)) ∧ ∀ a ∈ j.c.sockets,
        ∀ᶠ w in 𝓝 (0,p.event a.cord), quiet k j G w.1 →
          (k.sample j (G w.1) (Z w.1) 0).U a w.2 =
            (k'.sample j₂ (G w.1) (T w.1) 0).U a w.2 := by
  have l := r.left d
  have h := r.right d
  let dmd a x y := (j.P * Z x (.offset (a.bridge j.c) a.side) +
    (plain k j (G x) a y - plain k' j₂ (G x) a y)) / (j₂).P
  have cv : Curve z' (fun x => Z x - z + z') :=
    ⟨by simp [c.at_zero],fun a => ((c.cd a).sub contDiffAt_const).add contDiffAt_const⟩
  have cd a (ha : a ∈ j.c.sockets) :
      ContDiffAt ℝ 1 (fun x => dmd a x (p.event a.cord)) 0 :=
    ((contDiffAt_const.mul (c.cd _)).add
      (((l.plain_cd ha).sub (h.plain_cd ha)).comp (f := fun x => (x,_)) 0
        (contDiffAt_id.prodMk contDiffAt_const))).div_const _
  have hb n s (hs : Socked j.c n s) :
      dmd hs.one 0 (p.event hs.one.cord) = z' (.offset n s) := by
    dsimp only [dmd]
    rw [c.at_zero, hs.spec.node, hs.spec.side, ← load_count l.base.works l.mount₀ hs,
      mul_div_cancel₀ _ l.job.1.ne', neg_add_eq_sub, sub_right_comm, sub_self, zero_sub]
    exact load_count h.base.works h.mount₀ hs
  obtain ⟨T,c',byOff,H⟩ := offset l.job cv p (quiet k j G) dmd cd hb (by
    intro n hn s
    obtain ⟨δ,H⟩ := r.phases d hn s
    refine ⟨fun x => (j.P * Z x (.offset n s) + -δ x) / (j₂).P, fun a ha => ?_⟩
    filter_upwards [H a ha] with w hw hq
    dsimp only [dmd]
    rw [ha.node, ha.side, hw hq, sub_add_cancel_left])
  have ke x : KnobEq j (Z x) (T x) := by
    intro a ha na
    simpa only [Pi.add_apply, Pi.sub_apply,r.knob a ha na,sub_add_cancel] using
      byOff x a (fun v => na v.2)
  refine ⟨T,c',fun x a ha => eq_sub_of_add_eq (byOff x a ha),ke,?_⟩
  intro a ha
  filter_upwards [H a ha] with w hw hq
  rw [sample_U,sample_U]
  change _ = T w.1 (.speed (a.bridge j.c)) * (_ + _ * T w.1 (.offset (a.bridge j.c) a.side))
  rw [(ke _).speed ((socked ha).node l.job.valid), ← hw hq]
  dsimp only [dmd]
  rw [mul_div_cancel₀ _ h.job.1.ne']
  congr 1
  abel

end

end Pairing

section
variable [CompleteSpace E] [Frame.ReadingAPI]

lemma Tape.capture (t : Tape k j U g z p G) {e : E → Bichar.Phase}
    (he : Tendsto e (𝓝 0) (𝓝 p.source)) :
    ∀ᶠ x in 𝓝 0, pRay (G x) 0 (e x) j.P = e x → k.source j (G x) = e x := by
  have h := t.path.motion t.base (stay z) (𝓝 ())
  obtain ⟨C,hc⟩ := (h.follows.facts h.two).residual
  rw [← t.mount₀.represents.source] at he
  filter_upwards [(tendsto_const_nhds.prodMk (tendsto_id.prodMk_nhds he)).eventually hc]
    with i hi hf
  have hd : dist (e i) (k.source j (G i)) ≤ C * dist (e i) (pRay (G i) 0 (e i) j.P) := hi.2
  rw [hf,dist_self,mul_zero] at hd
  exact (dist_le_zero.mp hd).symm

namespace Pairing
variable (r : Pairing k j U g z p m k' z') (d : Path j U g G)
include r d
local notation "j₂" => j.repeatP m

lemma twins : ∀ᶠ x in 𝓝 0,
    Twins j j₂ (G x) (G x) (k.source j (G x)) (k'.source j₂ (G x)) := by
  have h := d.motion r.fst.base (stay z) ⊥
  have he : Tendsto (fun x => k.source j (G x)) (𝓝 0) (𝓝 p.source) := by
    rw [← (r.left d).mount₀.represents.source]
    exact h.follows.continuous
  filter_upwards [(r.right d).capture he, d.reg r.fst.base,
    (h.follows.facts h.two).present_near] with x he hr hp
  have t := Twins.repeatP r.pos hp (fun _ => hr)
  rw [he t.present'.fixed]
  exact t

omit d [CompleteSpace E] in
lemma d_red (hv : Variation j U v) : k'.dRed j₂ g v = k.dRed j g v :=
  EventuallyEq.deriv_eq ((r.twins (line r.fst.base hv)).mono fun _ ht => ht.red.symm)

variable [FramesAPI] [GaugeAPI] [CellAPI]

lemma sync (c : Curve z Z) :
    ∃ T : E → Knob → ℝ, Curve z' T ∧ (∀ x, ByOffset j (Z x-z) (T x-z')) ∧
      ∀ᶠ x in 𝓝 0, quiet k j G x → ∀ a ∈ j.rows,
        k.eval j (G x) (Z x) 0 0 a = k'.eval j₂ (G x) (T x) 0 0 a := by
  obtain ⟨T,c',ho,ke,hp⟩ := r.shift d c
  refine ⟨T,c',ho,?_⟩
  have ph : ∀ᶠ x in 𝓝 0, ∀ a ∈ j.c.sockets, quiet k j G x →
      SameAt (k.sample j (G x) (Z x) 0) (k'.sample j₂ (G x) (T x) 0) a := by
    refine (eventually_all_finset _).mpr fun a ha => ?_
    filter_upwards [(tendsto_id.prodMk_nhds ((r.left d).moving c ha)).eventually
      (hp a ha).eventually_nhds] with x hx hq
    exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hx).mono fun _ h => h hq
  filter_upwards [ph, r.twins d, r.rates d] with x hx ht hr hq a ha
  have same : Same (k.sample j (G x) (Z x) 0) (k'.sample j₂ (G x) (T x) 0) j :=
    Overlay.same ⟨ht,ke x,fun _ _ => .rfl⟩ (hr hq _ _)
  exact agrees_eval (same.agrees (fun _ _ => .rfl) (fun b hb => hx b hb hq)) (eqOn_refl ..) ha

end Pairing
end

/-! ## Differential on the detuning kernel -/

lemma axis {Z : ℝ → Knob → ℝ} {F : _ → _ → Y} (h : Test j U g z F)
    (hv : Variation j U v) (he : Z 0 = z)
    {d} (hd : ∀ a, HasDerivAt (fun t => Z t a) (d a) 0) :
    HasDerivAt (fun t : ℝ => F (g + t • v) (Z t)) (tangent F g z v d) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  unfold slope
  simp only [vsub_eq_sub, sub_zero, zero_smul, add_zero, he]
  refine h.secant (gi' := fun t => g + t • v) (ki' := Z)
    h.base.moving atKeys_const tendsto_id ?_ ?_
  · have e : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ • (g + t • v - g) = v := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [add_sub_cancel_left, inv_smul_smul₀ ht]
    exact ⟨toForm hv,
      fun x hx => (hv.cd x hx).tendsCAt.congr
        ((tendsto_fst.eventually e).mono fun _ h => congrFun h.symm _) .rfl,
      fun x hx => ((tendsto_fst.eventually e).and
        (tendsto_snd.eventually ((toForm hv).symm x hx))).mono fun _ h => h.1.symm ▸ h.2,
      e.mono fun _ h => h.symm ▸ hv.periodic⟩
  · intro a _
    have s := (hd a).tendsto_slope
    unfold slope at s
    simpa only [vsub_eq_sub,sub_zero,he,id_eq,Pi.smul_apply,Pi.sub_apply] using s

lemma axis_ift [CompleteSpace E] {F : E → E}
    (hc : ContDiffAt ℝ 1 F 0) (he : F 0 = 0) (hd : fderiv ℝ F 0 = .id ..) (u : E) :
    ∃ x : ℝ → E, x 0 = 0 ∧ HasDerivAt x u 0 ∧ ∀ᶠ t in 𝓝 0, F (x t) = t • u := by
  have h : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
    have H := hc.hasStrictFDerivAt one_ne_zero
    rw [hd] at H
    exact H
  have a : (0 : ℝ) • u = F 0 := by simp [he]
  have d : HasDerivAt (fun t : ℝ => t • u) u 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ u).hasFDerivAt
  have e := h.localInverse_apply_image
  have v := h.to_localInverse.hasFDerivAt
  have r := h.eventually_right_inverse
  rw [← a] at e v r
  exact ⟨_, e, v.comp_hasDerivAt (f := fun t : ℝ => t • u) _ d, d.continuousAt.eventually r⟩

lemma on_axis {F : E → Y} (hc : ContDiffAt ℝ 1 F 0) (u : E) :
    HasDerivAt (fun t : ℝ => F (t • u)) (fderiv ℝ F 0 u) 0 := by
  have h : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • u) := by
    rw [zero_smul]; exact (hc.differentiableAt one_ne_zero).hasFDerivAt
  exact h.comp_hasDerivAt (f := fun t : ℝ => t • u) 0
    (ContinuousLinearMap.toSpanSingleton ℝ u).hasFDerivAt

lemma follow_axis {x : ℝ → E} {u} (hx : x 0 = 0) (hd : HasDerivAt x u 0)
    {F : E → Y} (hc : ContDiffAt ℝ 1 F 0)
    {d} (h : HasDerivAt (fun t : ℝ => F (t • u)) d 0) :
    HasDerivAt (fun t => F (x t)) d 0 := by
  rw [h.unique (on_axis hc u)]
  have h' : HasFDerivAt F (fderiv ℝ F 0) (x 0) := by
    rw [hx]; exact (hc.differentiableAt one_ne_zero).hasFDerivAt
  exact h'.comp_hasDerivAt _ hd

section
variable {ι : Type} [Fintype ι]

def span (g : Met) (w : ι → Met) (x : ι → ℝ) : Met :=
  g + ∑ i, x i • w i

lemma span_axis [DecidableEq ι] (g w) (i : ι) (t : ℝ) :
    span g w (t • Pi.single i 1) = g + t • w i := by
  simp [span,Pi.single_apply]

lemma span_path (h : BasePoint k j U g z) {w : ι → Met} (hw : ∀ i, Variation j U (w i)) :
    Path j U g (span g w) := by
  refine path_of h.metric (by simp [span]) ?_ ?_
  · intro x
    refine (toVariation h).add (Finset.sum_induction (fun i => x i • w i) (Variation j U)
      (fun _ _ => Variation.add) Variation.zero (fun i _ => (hw i).smul _))
  · intro y hy
    simp only [span,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
    have f : ContDiffAt ℝ (1+j.loss : ℕ) (fun x : (ι → ℝ) × V 4 => x.1) (0,y) := contDiffAt_fst
    exact ((h.metric y hy).2.comp _ contDiffAt_snd).add
      (ContDiffAt.sum (fun i _ => (contDiffAt_pi.mp f i).smul
        (((hw i).cd y hy).comp _ contDiffAt_snd)))

lemma axes [DecidableEq ι] {F : (ι → ℝ) → ι → ℝ} (hc : ContDiffAt ℝ 1 F 0)
    (h : ∀ i j, HasDerivAt (fun t : ℝ => F (t • Pi.single i 1) j) ((Pi.single i 1 : ι → ℝ) j) 0) :
    fderiv ℝ F 0 = .id .. := by
  refine ContinuousLinearMap.coe_injective ?_
  refine (Pi.basisFun ℝ ι).ext fun i => ?_
  rw [Pi.basisFun_apply]
  exact (on_axis hc _).unique (hasDerivAt_pi.mpr (h i))

end

abbrev Axis (j : Job) := Option (↥j.c.nodes)
abbrev Outer (j : Job) := Axis j → ℝ
def lead (j : Job) : Outer j := Pi.single none 1

section
variable [CellAPI] [FramesAPI] [Frame.ReadingAPI] [Frame.ZoomAPI]

/-- A path in parameter space, tangent to the axis, with exact zero detuning. -/
lemma exact_kernel (r : Reel k j U g z p) (hs : Submersive k j U g)
    (hv : Variation j U v) (hd : ∀ n ∈ j.c.nodes, k.dDetune j g v n = 0) :
    ∃ G : Outer j → Met, Path j U g G ∧ (∀ t : ℝ, G (t • lead j) = g + t • v) ∧
      ∃ x : ℝ → Outer j, x 0 = 0 ∧ HasDerivAt x (lead j) 0 ∧ ∀ᶠ t in 𝓝 0, quiet k j G (x t) := by
  have s (i : Axis j) : ∃ w, Variation j U w ∧
      (∀ n : ↥j.c.nodes, k.dDetune j g w n = (Pi.single i 1 : Outer j) (some n)) ∧
      (i = none → w = v) := by
    cases i with
    | none => exact ⟨v,hv,fun n => by simp [hd n n.2], fun _ => rfl⟩
    | some i =>
      obtain ⟨w,hw,e⟩ := hs (Pi.single i.val 1)
      exact ⟨w,hw, fun n => by rw [e _ n.2]; simp [Pi.single_apply], by simp⟩
  choose w hw dw wv using s
  have d := span_path r.base hw
  refine ⟨_,d,fun t => by rw [lead,span_axis,wv _ rfl],?_⟩
  let F (x : Outer j) : Outer j :=
    fun a => a.elim (x none) (fun n => k.detune j (span g w x) n)
  have hc : ContDiffAt ℝ 1 F 0 := by
    rw [contDiffAt_pi]
    rintro (_|n)
    · exact contDiffAt_pi.mp (contDiffAt_id (x := (0 : Outer j))) none
    · exact ((d.exec r.base (stay z)).detunePlot.detune n n.2).contDiffAt.of_le
        (by norm_cast; omega)
  have h0 : F 0 = 0 := by
    funext a
    cases a with
    | none => rfl
    | some n =>
      change k.detune j (span g w 0) n = 0
      rw [d.at_zero]
      exact r.mount.calibrated.zero _ n.2
  have hf : fderiv ℝ F 0 = .id .. := by
    apply axes hc
    rintro i (_ | n)
    · exact (ContinuousLinearMap.toSpanSingleton ℝ _).hasFDerivAt
    · simp only [F,Option.elim, span_axis, ← dw]
      exact (straight r.base (hw i) 0).detune n.2
  obtain ⟨x,hx,dx,h⟩ := axis_ift hc h0 hf (lead j)
  exact ⟨x,hx,dx,h.mono fun _ ht n hn =>
    (congrFun ht (some ⟨n,hn⟩)).trans (by simp [lead])⟩

lemma track [CompleteSpace E] (h : BasePoint k j U g z)
    (d : Path j U g G) (c : Curve z Z)
    {x : ℝ → E} {u} (hx : x 0 = 0) (dx : HasDerivAt x u 0)
    (hv : Variation j U v) (hg : ∀ t : ℝ, G (t • u) = g + t • v)
    {dz} (hd : ∀ a, HasDerivAt (fun t : ℝ => Z (t • u) a) (dz a) 0)
    {a} (ha : a ∈ j.rows) :
    HasDerivAt (fun t => k.eval j (G (x t)) (Z (x t)) 0 0 a)
      (k.dEval j g z v dz a) 0 :=
  follow_axis hx dx ((d.exec h c).eval zeroTilt ha).contDiffAt <| by
    simp only [hg]
    exact axis (test_eval h ha) hv (Z := fun t => Z (t • u))
      (by simp [c.at_zero]) hd

variable [GaugeAPI]

lemma through_repetition (r : Pairing k j U g z p m k' z') :
    k.Transition j U g z k' (j.repeatP m) z' ((m : ℝ)^2) where
  detune hv _ hn := r.d_detune hv hn
  red hv := r.d_red hv
  eval hs v hv hd dz := by
    obtain ⟨G,d,hg,x,hx,dx,hq⟩ := exact_kernel r.fst hs hv hd
    let Z (y : Outer j) := z + y none • dz
    have c : Curve z Z :=
      ⟨by simp [Z], fun _ => contDiffAt_const.add
        ((contDiffAt_pi.mp (contDiffAt_id (x := (0 : Outer j))) none).smul contDiffAt_const)⟩
    obtain ⟨T,c',ho,h⟩ := r.sync d c
    let dz' a := fderiv ℝ (fun y => T y a) 0 (lead j)
    have d' a : HasDerivAt (fun t : ℝ => T (t • lead j) a) (dz' a) 0 :=
      on_axis (c'.cd a) _
    have d₀ a : HasDerivAt (fun t : ℝ => Z (t • lead j) a) (dz a) 0 := by
      simp [Z,lead]
      exact (ContinuousLinearMap.toSpanSingleton ℝ (dz a)).hasFDerivAt
    refine ⟨dz', fun a ha => ?_, fun a ha => ?_⟩
    · exact ((d₀ a).sub_const (z a)).unique
        (((d' a).sub_const (z' a)).congr_of_eventuallyEq (.of_forall fun _ => ho _ a ha))
    · refine (track r.snd.base (d.repeatP m) c' hx dx (hv.repeatP m) hg d' ha).unique
        ((track r.fst.base d c hx dx hv hg d₀ ha).congr_of_eventuallyEq ?_)
      have tx : Tendsto x (𝓝 0) (𝓝 0) := hx ▸ dx.continuousAt.tendsto
      exact ((tx.eventually h).and hq).mono fun _ h => (h.1 h.2 a ha).symm

lemma repeatP {j : Job} {k k' : MarkKit} {U g z z' p} {n : ℕ}
    (hn : 0 < n)
    (hw : k.Works j 1) (hw' : k'.Works (j.repeatP n) 1)
    (h : k.Mounted j U g z p)
    (h' : k'.Mounted (j.repeatP n) U g z' p)
    (hg : MetricOn (1 + j.loss) (interior U) g) :
    k.Transition j U g z k' (j.repeatP n) z' ((n : ℝ) ^ 2) :=
  through_repetition ⟨⟨⟨hw,h.accepts,hg⟩,h⟩, ⟨⟨hw',h'.accepts,hg⟩,h'⟩, hn⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Mark.D
