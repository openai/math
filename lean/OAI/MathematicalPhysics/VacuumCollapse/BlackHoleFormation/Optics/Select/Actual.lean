module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge.Quad
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Patterns
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Regular

/-!
# From actual runs to motion of tapes

We apply quad principles at the level of observables,
before defining thresholds. For example we want both the gap (arc gap,
as distinct from projected slope gap) and its angular derivative to
converge through one derivative in all variables jointly. This is output
as `Arc.Fine`. Similarly at winners we want the sky-label jets to converge.
Coupled with non-parametric stability results, this gives us `Tape.Motion`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## The panel for edge shape estimates
-/

section

variable {N : ℕ}

/-- Steering disk (or ball in template parameter space). -/
abbrev disk (r : ℝ) := Metric.ball (0 : V N) r

variable {r s : ℝ} {y : V N}

lemma disk_zero (hr : 0 < r) : (0 : V N) ∈ disk r := Metric.mem_ball_self hr

lemma disk_norm (hy : y ∈ disk r) : ‖y‖ < r := by
  rwa [disk, Metric.mem_ball, dist_zero_right] at hy

lemma disk_mono (le : r ≤ s) : (disk r : Set (V N)) ⊆ disk s := Metric.ball_subset_ball le

lemma amp_nhds {b} (hb : b ∈ spanB) : Icc (-2) 2 ∈ 𝓝 b :=
  Icc_mem_nhds (lt_of_lt_of_le (by norm_num) hb.1) (lt_of_le_of_lt hb.2 (by norm_num))

lemma spanB_inner {b} (hb : b ∈ spanB) : b ∈ Icc (-2) 2 :=
  mem_of_mem_nhds (amp_nhds hb)

lemma box_nhds {b} (hb : b ∈ spanB) (hy : y ∈ disk 1) : box N ∈ 𝓝 (b, y) :=
  prod_mem_nhds (amp_nhds hb) (Metric.closedBall_mem_nhds_of_mem hy)

lemma box_mem {b} (hb : b ∈ spanB) (hy : y ∈ disk 1) : (b, y) ∈ box N :=
  mem_of_mem_nhds (box_nhds hb hy)

lemma box_origin : (0 : ℝ × V N) ∈ box N :=
  box_mem (Ioo_subset_Icc_self center_mem) (disk_zero zero_lt_one)

lemma layer_nhds {n} (hn : rad n = 1) : layer ∈ 𝓝 n := by
  apply continuous_rad.continuousAt.preimage_mem_nhds
  rw [hn]
  exact Icc_mem_nhds (by norm_num) (by norm_num)

lemma layer_mem {n} (hn : rad n = 1) : n ∈ layer :=
  mem_of_mem_nhds (layer_nhds hn)

lemma panel_nhds {b} (hb : b ∈ spanB) (hy : y ∈ disk 1) {n} (hn : rad n = 1) :
    panel N ∈ 𝓝 ((b, y), n) :=
  prod_mem_nhds (box_nhds hb hy) (layer_nhds hn)

variable {F G : Patterns N} {δ : ℝ} (c : F.Close G δ) (hf : F.Reg) (hg : G.Reg)
include c hf hg

lemma close_f : ∀ z ∈ panel N, JSmall 8 δ (F.f - G.f) z :=
  fun _ hz => ⟨(hf.f_cd _ hz).sub (hg.f_cd _ hz), c.f_est _ hz⟩

lemma close_A : ∀ z ∈ panel N, JSmall 1 δ (F.A - G.A) z :=
  fun _ hz => ⟨(hf.A_cd _ hz).sub (hg.A_cd _ hz), c.A_est _ hz⟩

end

/-!
## Comparing runs
-/

section

open Kerr

variable {N : ℕ} {P : Prototype N} {u : Tilt N}
variable {k : ℕ} {R : Run} {δ δ' : ℝ}

lemma close_self (e : 0 ≤ δ) : R.CloseTo k R δ where
  shape := by constructor <;> intro _ _ <;> simpa only [sub_self, jnorm_zero_fun]
  slab _ _ := in_refl e

lemma near_raise (n : R.Near k P u δ) (le : δ ≤ δ') : R.Near k P u δ' where
  reg := n.reg
  input := n.input
  shape := n.shape.raise le
  slab _ hw _ hz := (n.slab _ hw _ hz).trans le
  slow _ hw _ hw' _ hz := (n.slow _ hw _ hw' _ hz).trans
    (mul_le_mul_of_nonneg_right le dist_nonneg)

/-- Tilted prototype, itself regarded as a run. -/
def model (P : Prototype N) (u : Tilt N) : Run where
  toPatterns := P.tilt u
  g _ := P.g

lemma near_model (preg : P.Reg) (pin : Input k P.p P.g P.η)
    (us : u.Small) : (model P u).Near k P u 0 where
  reg := preg.afterTilt us
  input _ _ := pin
  shape := (close_self (k := k) le_rfl).shape
  slab _ _ := in_refl le_rfl
  slow _ _ _ _ := in_refl (mul_nonneg le_rfl dist_nonneg)

lemma close_model (n : R.Near k P u δ) : R.CloseTo k (model P u) δ := ⟨n.shape, n.slab⟩

lemma close_rate {ι : Type} {l : Filter ι} {Rs : ι → Run}
    (h : ∀ ε > 0, ∀ᶠ i in l, (Rs i).CloseTo k R ε) :
    ∃ r : ι → ℝ, Tendsto r l (𝓝 0) ∧ ∀ᶠ i in l, (Rs i).CloseTo k R (r i) := by
  let S i := {ε : ℝ | 0 ≤ ε ∧ (Rs i).CloseTo k R ε}
  have bd i : BddBelow (S i) := ⟨0, fun _ hi => hi.1⟩
  have mem (ε) (he : 0 < ε) : ∀ᶠ i in l, ε ∈ S i := (h ε he).mono fun _ hi => ⟨he.le, hi⟩
  have ev : ∀ᶠ i in l, (S i).Nonempty := (mem 1 zero_lt_one).mono fun _ hi => ⟨_, hi⟩
  refine ⟨fun i => sInf (S i), tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · exact fun _ lt => ev.mono fun _ ne => lt_of_lt_of_le lt (le_csInf ne fun _ hi => hi.1)
  · intro a lt
    obtain ⟨b, hb, ba⟩ := exists_between lt
    exact (mem b hb).mono fun i hi => lt_of_le_of_lt (csInf_le (bd i) hi) ba
  · exact ev.mono fun _ ne =>
      ⟨⟨fun _ hz => le_csInf ne fun _ hi => hi.2.shape.f_est _ hz,
        fun _ hz => le_csInf ne fun _ hi => hi.2.shape.A_est _ hz⟩,
        fun _ hw _ hz => le_csInf ne fun _ hi => hi.2.slab _ hw _ hz⟩

end

/-!
## Tapes of runs
-/

section

open Kerr

variable {N : ℕ} (h : House) (P : Prototype N) (R : Run)

/-- Backdrop assigned to a run. -/
def late (w : ℝ × V 3) := h.E P.p P.η (R.g w)

/-- The tape of the run at steering parameter y. -/
def tape (y : V 3) : Tape where
  d b := late h P R (b, y)
  f z := R.f ((z.1, y), z.2)
  addr z := R.A ((z.1, y), z.2)

variable {h P R} {δ : ℝ} {u : Tilt N}
variable (r : h.Ready P.p P.η) (n : R.Near h.k P u δ)
  {w : ℝ × V 3} {y : V 3}
include r n

lemma delivered (hw : w ∈ box 3) :
    Delivered h.OK h.C P.p P.η (R.g w) (late h P R w) :=
  h.deliver r (n.input _ hw)

lemma late_ok (hw : w ∈ box 3) : h.OK (late h P R w) :=
  (delivered r n hw).success

/-- Coarse approximation of a run. We use this on its own for the
zeroth-order estimates (especially cylinder convergence), and later
upgrade to a `Reel` for full first-order convergence. -/
structure View (h : House) (P : Prototype N) (u : Tilt N) (δ : ℝ)
    {ι : Type} (l : Filter ι) (Rs : ι → Run) (R : Run) : Prop where
  ready : h.Ready P.p P.η
  base : R.Near h.k P u δ
  approx : ∀ᶠ i in l, (Rs i).Near h.k P u δ
  close : ∀ ε > 0, ∀ᶠ i in l, (Rs i).CloseTo h.k R ε

variable {ι : Type} {l : Filter ι}

lemma View.const : View h P u δ l (fun _ => R) R :=
  ⟨r, n, .of_forall fun _ => n, fun _ pos => .of_forall fun _ => close_self pos.le⟩

namespace View

omit r n
variable {Rs : ι → Run} (a : View h P u δ l Rs R)
include a

lemma reindex {ι' : Type} {l' : Filter ι'} {q : ι' → ι} (hq : Tendsto q l' l) :
    View h P u δ l' (fun i => Rs (q i)) R :=
  ⟨a.ready, a.base, hq.eventually a.approx, fun _ pos => hq.eventually (a.close _ pos)⟩

lemma slab_tends (hw : box 3 ∈ 𝓝 w) {ws : ι → ℝ × V 3} (tw : Tendsto ws l (𝓝 w)) :
    ∃ d : ι → ℝ, Tendsto d l (𝓝 0) ∧
      ∀ᶠ i in l, InClose h.k ((Rs i).g (ws i)) (R.g w) (d i) := by
  obtain ⟨e, te, cl⟩ := close_rate a.close
  have t : Tendsto (fun i => e i + δ * dist (ws i) w) l (𝓝 0) := by
    simpa only [dist_self, mul_zero, zero_add] using
      te.add ((tw.dist (tendsto_const_nhds (x := w))).const_mul δ)
  refine ⟨_, t, ?_⟩
  have mem := mem_of_mem_nhds hw
  filter_upwards [a.approx, tw.eventually hw, cl] with i v hw c
  exact in_trans (v.input _ hw) (a.base.input _ hw) (a.base.input _ mem)
    (c.slab _ hw) (a.base.slow _ hw _ mem)

lemma late_tends (hw : box 3 ∈ 𝓝 w) {ws : ι → ℝ × V 3} (tw : Tendsto ws l (𝓝 w)) :
    Cyl.Tends 6 100 l (fun i => (late h P (Rs i) (ws i)).cyl) (late h P R w).cyl := by
  have mem := mem_of_mem_nhds hw
  obtain ⟨_, t, c⟩ := a.slab_tends hw tw
  refine h.stable ?_ (late_ok a.ready a.base mem) (zero_times h.C t) ?_
  · filter_upwards [a.approx, tw.eventually hw] with i v hw
    exact late_ok a.ready v hw
  · filter_upwards [a.approx, tw.eventually hw, c] with i v hw c
    exact h.lip a.ready (v.input _ hw) (a.base.input _ mem) c

lemma graph_tends {p} (hp : panel 3 ∈ 𝓝 p) :
    TendsCAt 8 l (fun i => (Rs i).f) R.f p := by
  obtain ⟨_, te, cl⟩ := close_rate a.close
  exact JSmall.tends_sub (a.base.reg.f_cd _ (mem_of_mem_nhds hp)).tendsCAt hp te
    ((a.approx.and cl).mono fun _ ⟨w, c⟩ => close_f c.shape w.reg a.base.reg)

lemma addr_tends {p} (hp : panel 3 ∈ 𝓝 p) :
    TendsCAt 1 l (fun i => (Rs i).A) R.A p := by
  obtain ⟨_, te, cl⟩ := close_rate a.close
  exact JSmall.tends_sub (a.base.reg.A_cd _ (mem_of_mem_nhds hp)).tendsCAt hp te
    ((a.approx.and cl).mono fun _ ⟨w, c⟩ => close_A c.shape w.reg a.base.reg)

end View

lemma tape_stock (hy : y ∈ disk 1) : Tape.Stock h (tape h P R y) where
  ok _ hb := late_ok r n (box_mem hb hy)
  addr _ hb := n.reg.A_unit _ (box_mem hb hy)
  cd z hz := by
    have v := n.reg.f_cd ((z.1, y), z.2) ⟨box_mem hz.1 hy, layer_mem hz.2⟩
    exact (v.of_le (by decide : (6:ℕ∞ω) ≤ 8)).comp (f := fun z => ((z.1, y), z.2)) z
      ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
  cyl hb := (View.const r n).late_tends (box_nhds hb hy) (tendsto_id.prodMk_nhds tendsto_const_nhds)

end

/-!
## Secant pairs of runs

Take a pair of secants: on each, evaluate a single run at two
parameter points, so that the four parameters are a smooth quadruple.
Apply the quad principles to follow this through the late Kerr solver,
the horizon and infinity, and through the lens. In particular we get
smooth quadruples out of the following observables:

* The gap and its angular derivative.
* The first two source derivatives of the sky label. For this one we need
  a local success condition on the observation, which we carry as well.
-/

section
open scoped VacuumCollapse.Extensions.Matrix

open Kerr SmoothBranching.Ultra
open scoped _root_.Matrix Matrix.Norms.Elementwise
sb_fix_matrix

variable {N : ℕ} {h : House} {P : Prototype N} {u : Tilt N}
  {δ : ℝ} {R : Run} {Rs : Hy (Bool → Run)}

/-- Two run approximations taken together, with a compatibility request
on the two-run secants. For any given such secant (`Play`) we will
get compatible secants in observables. -/
structure Pair (h : House) (P : Prototype N) (u : Tilt N) (δ : ℝ)
    (R : Run) (Rs : Hy (Bool → Run)) : Prop where
  view (i) : View h P u δ uf (fun j => @Rs j i) R
  shift : SmoothRun Rs

/-- Quadruple of evaluations. -/
structure Play (h : House) (P : Prototype N) (u : Tilt N) (δ : ℝ)
    (R : Run) (Rs : Hy (Bool → Run)) (θ : Quad) (ws : Hy (Four → ℝ × V 3)) (w : ℝ × V 3) :
    Prop extends Pair h P u δ R Rs where
  near (a) : Near (𝓝 w) (ws a)
  smooth : θ.Smooth ws
  domain : box 3 ∈ 𝓝 w

namespace Play

variable {θ : Quad} {ws : Hy (Four → ℝ × V 3)} {w : ℝ × V 3}
variable (p : Play h P u δ R Rs θ ws w)
local notation "G" => (fun a : Four => Run.g (Rs (Prod.fst a)) (ws a))
local notation "D" => (fun a : Four => late h P (Rs (Prod.fst a)) (ws a))
local notation "d₀" => late h P R w
include p

lemma ready : h.Ready P.p P.η := (p.view true).ready

lemma approx (i) : Ev ((Rs i).Near h.k P u δ) := (p.view i).approx

lemma mem (a) : Ev (ws a ∈ box 3) := (p.near a).mem p.domain

lemma input₀ : Input h.k P.p (R.g w) P.η :=
  (p.view true).base.input _ (mem_of_mem_nhds p.domain)

lemma input : Ev (∀ a, Input h.k P.p (G a) P.η) :=
  eventually_all.mpr fun a => ((p.approx a.1).and (p.mem a)).mono fun v => v.1.input _ v.2

lemma close (a) : ∃ e : Hy ℝ, e ≺ 1 ∧ Ev (InClose h.k (G a) (R.g w) e) := by
  obtain ⟨_, t, v⟩ := (p.view a.1).slab_tends p.domain (p.near a)
  exact ⟨_, near_zero_iff.mp t, v⟩

/-- Two levels of comparison (tending to zero between runs,
controlled by step size on each run). This is where we use the
slowness bound on how the slab varies. -/
lemma tame : θ.Tame (InClose h.k) G := by
  intro a b
  suffices ∃ d : Hy ℝ, d ≺ 1 ∧ (a.1 = b.1 → d ≲ θ.ε) ∧
      Ev (InClose h.k (G a) (G b) d) by
    obtain ⟨d, small, rate, v⟩ := this
    refine ⟨|d| + θ.ε, ⟨θ.pos.mono (add_pos_of_nonneg_of_pos (abs_nonneg _)),
      (Bound.rfl.abs.trans_strict small).add θ.small, fun eq => (rate eq).abs.add .rfl⟩, ?_⟩
    filter_upwards [v, θ.pos] with _ h pos z hz
    exact (h z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right pos.le))
  by_cases same : a.1 = b.1
  · have rate : dist (ws a) (ws b) ≲ θ.ε := by
      rcases a with ⟨i,x⟩
      rcases b with ⟨j,y⟩
      obtain rfl : i = j := same
      have r := p.smooth.rate i
      cases x <;> cases y
      · simpa only [dist_self] using (Bound.zero (y := θ.ε))
      · simpa only [← dist_eq_norm, dist_comm] using r
      · simpa only [dist_eq_norm] using r
      · simpa only [dist_self] using (Bound.zero (y := θ.ε))
    refine ⟨_, (rate.const_mul δ).trans_strict θ.small, fun _ => rate.const_mul δ, ?_⟩
    filter_upwards [p.approx b.1, p.mem a, p.mem b] with _ v ma mb
    rw [same]
    exact v.slow _ ma _ mb
  · obtain ⟨_, sa, va⟩ := p.close a
    obtain ⟨_, sb, vb⟩ := p.close b
    refine ⟨_, sa.add sb, fun e => (same e).elim, ?_⟩
    filter_upwards [p.input, va, vb] with _ i va vb
    refine in_trans (i a) p.input₀ (i b) va fun z hz => ?_
    rw [bnorm2_sub_comm]
    exact vb z hz

lemma tame_late : θ.Tame (OutClose 40) (fun a => (D a).g) :=
  p.tame.map h.Cp (p.input.mono fun v a b _ _ => h.lip p.ready (v a) (v b))

lemma calm : θ.Calm Cylinder (fun a => (D a).g) :=
  h.calm p.ready p.input p.tame (p.shift _ _ p.smooth p.mem)

lemma ok₀ : h.OK d₀ := (h.deliver p.ready p.input₀).success

lemma ok : Ev (∀ a, h.OK (D a)) :=
  p.input.mono fun v a => (h.deliver p.ready (v a)).success

lemma close_late (a) : ∃ e : Hy ℝ, e ≺ 1 ∧ Ev (OutClose 40 (D a).g (d₀).g e) := by
  obtain ⟨_, s, v⟩ := p.close a
  exact ⟨_, (Bound.const_mul h.C .rfl).trans_strict s,
    (p.input.and v).mono fun t => h.lip p.ready (t.1 a) p.input₀ t.2⟩

local notation "Edges" => (fun a : Four => Run.edge (Rs (Prod.fst a)) (ws a))

lemma edges (n) (hn : layer ∈ 𝓝 n) :
    θ.SmoothAt 5 Edges (R.edge w) n := by
  obtain rfl : Quad.limit ws = w := Quad.limit_eq_of_near (p.near _)
  have t : θ.SmoothAt 8 (fun a => (Rs a.1).f) R.f (Quad.limit ws, n) := by
    refine Quad.HasDefectAt.of_secant (fun _ _ => 0) ?_ (.of_forall fun _ => sub_self _)
    have mem := prod_mem_nhds p.domain hn
    filter_upwards [eventually_eventually_nhds.mpr mem] with y hy i
    exact .diagonal θ.step ((p.view i).graph_tends hy)
  have v := Quad.SmoothAt.const (k := 5) (x := n) p.smooth
  exact (v.prodMk (.fixed contDiffAt_id)).andThen t (by decide)

lemma gap {n} (hn : layer ∈ 𝓝 n) :
    θ.SmoothAt 2 (fun a y => level (D a) (dir y) - Edges a y)
      (fun y => level d₀ (dir y) - R.edge w y) n := by
  have nn := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) (mem_of_mem_nhds hn).1)
  have v := h.horizonQ θ _ p.ok₀.horizonQ _ (p.ok.mono fun o a => (o a).horizonQ)
    p.tame_late p.calm p.close_late _ nn
  exact (v.prodMk ((p.edges n hn).of_le (by decide))).post
    (contDiffAt_fst.sub contDiffAt_snd) le_rfl

lemma cyl (a) : Cyl.Tends 6 100 uf (fun _ => (D a).cyl) (d₀).cyl :=
  (p.view a.1).late_tends p.domain (p.near a)

lemma jets [Bridge.QuadAPI] {s t} {x : Hy (Four → V 2)} (sx : θ.Smooth x)
    (see : Bridge.Sight (d₀).cyl (R.edge w) s t (Quad.limit x)) :
    (∀ a, Ev (Bridge.Sight (D a).cyl (Edges a) s t (x a))) ∧
    θ.Smooth (fun a => ((D a).cyl.lens (Edges a)).J s t (x a)) := by
  refine Bridge.QuadAPI.observe p.ok₀.out p.cyl ?_
    (fun _ hn => p.edges _ (layer_nhds hn)) sx see
  refine h.scriQ p.ok₀.scriQ (p.ok.mono fun o a => (o a).scriQ) ?_ p.calm ?_
  · intro a b
    obtain ⟨_, u, c⟩ := p.tame_late a b
    exact ⟨_, u, c.mono fun r => out_lower r (by decide)⟩
  · intro a
    obtain ⟨_, u, c⟩ := p.close_late a
    exact ⟨_, u, c.mono fun r => out_lower r (by decide)⟩

end Play
end

/-!
## Quad tests to smooth convergence

We will use a filter of runs, with one member as center. For a local
observation we check a preservation rule: on pair tests, if in range at
center, we stay in range and preserve smooth quadruples. Then

* at a center in range, the quad regularity criterion applies;
* nearby we stay in range, so for each run individually (`Solo`) we can use
  the same criterion. Hence we get actual C¹ convergence.
-/

open SmoothBranching.Ultra

section

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {i₀ : ι}
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {f : ι → X → Y} {x : X}

private lemma regular (center : pure i₀ ≤ l)
    (h : Quad.Regular l f x)
    (each : ∀ᶠ p in l ×ˢ 𝓝 x, Quad.Regular (pure ()) (fun _ => f p.1) p.2) :
    TendsCAt 1 l f (f i₀) x := by
  have d := each.mono fun _ g => (g.hasStrict le_rfl).hasFDerivAt.differentiableAt
  have c : ∀ᶠ p in l ×ˢ 𝓝 x, ContinuousAt (fderiv ℝ (f p.1)) p.2 := by
    filter_upwards [each, d.eventually_snd] with p g d
    exact (g.tendsto_fderiv le_rfl (tendsto_snd.eventually d)).comp
      (tendsto_const_pure.prodMk tendsto_id)
  have t : Tendsto (fun y => (i₀, y)) (𝓝 x) (l ×ˢ 𝓝 x) :=
    (tendsto_const_pure.mono_right center).prodMk tendsto_id
  exact TendsCAt.succ (N := 0) (h.tendsto center) d (t.eventually d)
    (.zero (h.tendsto_fderiv center d) c (t.eventually c))

end

variable {N : ℕ} {ι : Type}

/-- Full run convergence to the center, with common tolerance δ. -/
structure Reel (h : House) (P : Prototype N) (u : Tilt N) (δ : ℝ)
    (l : Filter ι) (R : ι → Run) (i₀ : ι) : Prop where
  ready : h.Ready P.p P.η
  center : pure i₀ ≤ l
  runs : ∀ᶠ i in l, (R i).Near h.k P u δ ∧ (R i).Solo
  reg : RegularRun h.k l R (R i₀)

namespace Reel

variable {h : House} {P : Prototype N} {u : Tilt N} {δ : ℝ}
  {l : Filter ι} {R : ι → Run} {i₀ : ι} (g : Reel h P u δ l R i₀)
include g

lemma view : View h P u δ l R (R i₀) :=
  let ev := g.runs.mono fun _ => And.left
  ⟨g.ready, g.center ev, ev, g.reg.close⟩

lemma pair (s : Hy (Bool → ι)) (hs : ∀ i, Near l (s i)) :
    Pair h P u δ (R i₀) (fun i => R (s i)) :=
  ⟨fun i => g.view.reindex (hs i), g.reg.smooth s hs⟩

variable [l.IsCountablyGenerated]

private lemma observe
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (p : Run → X → Prop) (f : Run → X → Y)
    {x : X} (here : p (R i₀) x)
    (keep : ∀ {S Ss}, Pair h P u δ S Ss → ∀ θ : Quad, ∀ q : Hy (Four → X),
      θ.Smooth q → p S (Quad.limit q) →
      (∀ a, Ev (p (Ss a.1) (q a))) ∧ θ.Smooth (fun a => f (Ss a.1) (q a))) :
    TendsCAt 1 l (fun i => f (R i)) (f (R i₀)) x := by
  apply regular g.center
  · exact fun θ q sq e s hs => (keep (g.pair s hs) θ q sq (e ▸ here)).2
  · have ev : ∀ᶠ i in l ×ˢ 𝓝 x, p (R i.1) i.2 := by
      obtain ⟨e, he⟩ := exists_near (𝓝[>] (0 : ℝ))
      let θ : Quad := ⟨e, he.mem_of_within, near_zero_iff.mp he.of_within⟩
      refine eventually_iff_near.mpr fun z hz => ?_
      have w : Near (𝓝 x) z.2 := hz.tendsto.snd
      have eq : Quad.limit (fun _ => z.2) = x := Quad.limit_eq_of_near w
      exact (keep (g.pair (fun _ => z.1) (fun _ => hz.tendsto.fst)) θ (fun _ => z.2)
        (.of_trivial (fun _ => w) (fun _ => .of_forall rfl))
        (eq ▸ here)).1 (false, false)
    filter_upwards [ev, tendsto_fst.eventually g.runs] with z here runs θ q sq e s _
    have pair' : Pair h P u δ (R z.1) (fun _ => R z.1) :=
      ⟨fun _ => View.const g.ready runs.1, runs.2⟩
    exact (keep pair' θ q sq (e ▸ here)).2

variable {y : V 3} (hy : y ∈ disk 1)

local notation "Γ" r:arg => Arc.gapField (Tape.arc ∘ tape h P r)

include hy

lemma fine : Arc.Fine l (fun i => Γ (R i)) (Γ (R i₀)) y := by
  let read (r : Run) (z : Panel 3) := ((Γ r) z, Arc.grad (Γ r) z)
  suffices t : PanelTends 1 l (fun i => read (R i)) (read (R i₀)) y from
    ⟨fun b hb n hn => (t b hb n hn).fst, fun b hb n hn => (t b hb n hn).snd⟩
  intro b hb n hn
  refine g.observe (fun _ (z : Panel 3) => box 3 ∈ 𝓝 z.1 ∧ layer ∈ 𝓝 z.2) read
    ⟨box_nhds hb hy, layer_nhds hn⟩ ?_
  intro S Ss pair θ q sq here
  have p : Play h P u δ S Ss θ (fun a => (q a).1) (Quad.limit q).1 :=
    ⟨pair, fun a => (sq.near a).fst, sq.fst, here.1⟩
  have e : Quad.limit (fun a => (q a).2) = (Quad.limit q).2 := Quad.limit_eq_of_near (sq.near _).snd
  have hv := p.gap (e ▸ here.2)
  exact ⟨fun a => ((sq.near a).fst.ev (eventually_eventually_nhds.mpr here.1)).and
      ((sq.near a).snd.ev (eventually_eventually_nhds.mpr here.2)),
    (hv.eval (by decide) sq.snd).prod ((hv.fderiv_right le_rfl).eval le_rfl sq.snd)⟩

theorem motion [Bridge.QuadAPI] [Cyl.API] (good : Tape.Good h (tape h P (R i₀) y)) :
    Tape.Motion h l (fun i => tape h P (R i)) i₀ y where
  center := g.center
  good := good
  stock := by
    filter_upwards [tendsto_fst.eventually g.view.approx,
      tendsto_snd.eventually (Metric.isOpen_ball.mem_nhds hy)] with z n hy
    exact tape_stock g.ready n hy
  shape _ hb _ hn := (g.view.graph_tends (panel_nhds hb hy hn)).of_le (by decide)
  addr _ hb _ hn := g.view.addr_tends (panel_nhds hb hy hn)
  gaps := g.fine hy
  cyl _ hb := (g.view.reindex (tendsto_fst.comp tendsto_fst)).late_tends
    (box_nhds (Ioo_subset_Icc_self hb) hy) (tendsto_snd.prodMk_nhds (tendsto_snd.comp tendsto_fst))
  jets b hb lt s t x win := by
    have mem := Ioo_subset_Icc_self hb
    let see r w := Bridge.Sight (late h P r w).cyl (r.edge w) s t
    refine g.observe (fun r (z : (ℝ × V 3) × V 2) => box 3 ∈ 𝓝 z.1 ∧ see r z.1 z.2)
      (fun r => Tape.jac (tape h P r) s t)
      ⟨box_nhds mem hy, Bridge.QuadAPI.see (good.has mem lt) win⟩ ?_
    intro S Ss pair θ q sq here
    have p : Play h P u δ S Ss θ (fun a => (q a).1) (Quad.limit q).1 :=
      ⟨pair, fun a => (sq.near a).fst, sq.fst, here.1⟩
    have e : Quad.limit (fun a => (q a).2) = (Quad.limit q).2 := Quad.limit_eq_of_near (sq.near _).snd
    obtain ⟨sight, v⟩ := p.jets (s := s) (t := t) sq.snd (e ▸ here.2)
    exact ⟨fun a => ((sq.near a).fst.ev (eventually_eventually_nhds.mpr here.1)).and (sight a), v⟩

end Reel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Select
