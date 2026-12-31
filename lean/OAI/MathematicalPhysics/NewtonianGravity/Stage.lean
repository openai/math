module

public import OAI.MathematicalPhysics.NewtonianGravity.One.WorkSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Digital
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Backstage
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Seating.DigitalStage
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.One.Train.Speed
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half.Stamp
import OAI.MathematicalPhysics.NewtonianGravity.One.Base
import OAI.MathematicalPhysics.NewtonianGravity.NC.VolCoord
import OAI.MathematicalPhysics.NewtonianGravity.One.Weight
import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge.ChartAPI
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Heard
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Window
import OAI.MathematicalPhysics.NewtonianGravity.One.Guard
import OAI.MathematicalPhysics.NewtonianGravity.One.Jac
import OAI.MathematicalPhysics.NewtonianGravity.One.Tools
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Units
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.Special
import OAI.MathematicalPhysics.NewtonianGravity.CoreNC

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Seating

open Filter Set Three
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord FastVolume

set_option maxSynthPendingDepth 3

attribute [local irreducible] makeY readGr readXi Y.angular Y.kinetic
  Spinor.J Spinor.mul Spinor.cayley

/-- Background assumptions to obtain the right geometry. -/
structure SetUp (P : Problem) : Prop where
  layout : P.Layouts
  installed : P.Installed
  backstage : P.Backstage

variable {P : Problem}

lemma sign_abs (q : P.Query) : |q.sign| = 1 := by
  rcases sign_alts q with h|h
  · rw [h, abs_one]
  · rw [h, abs_neg, abs_one]

lemma installed_spin {k} (h : P.InstalledAt k) (s) : 0 < (P.install k s).j :=
  let ⟨_, _, _, _, _, v⟩ := (h.spec s).valid
  (v.params _ (interior_subset v.center)).1

/-- Unit of action in the zero-field case, used for the reference spin. -/
def unit (P : Problem) (s : Option P.D.Ext)
    (x : Mass P.D.Body × P.D.Stick) : ℝ :=
  (P.t.units x.1 s x.2 0).action

open NC in
lemma unit_good {s y} (h : (P.t.units P.m s y 0).Pos) :
    NCAt (unit P s) (P.m, y) ∧ 0 < unit P s (P.m, y) := by
  have he : 0 < Y.kinetic (Y.joined P.sep s) y :=
    sub_pos.mp (pos_of_mul_pos_right
      ((div_pos_iff_of_pos_right h.1).mp (Real.sqrt_pos.mp h.2)) zero_le_two)
  exact ⟨Train.ncAt_action
    (P.t.ncAt_units NCAt.id.fst NCAt.id.snd NCAt.zero P.m_pos he) h, h.action⟩

lemma compact_I {d} {s : Set ℝ} (hs : IsCompact s) :
    IsCompact {w : Spinor d | w.I ∈ s} := by
  have cont : Continuous (Spinor.I (d := d)) :=
    continuous_iff_continuousAt.mpr fun w => (Spinor.analyticAt_I w).continuousAt
  obtain ⟨b, hb⟩ := hs.bddAbove
  refine (isCompact_closedBall 0 (Real.sqrt (b * 4))).of_isClosed_subset
    (hs.isClosed.preimage cont) ?_
  intro w hw
  have h := (div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mp (hb hw)
  rw [Spinor.dot_self] at h
  exact mem_closedBall_zero_iff.mpr (max_le
    (Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans h))
    (Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans h)))

lemma compact_spinor {α Ω : Type} {l : Filter α} {o : α → Ω} {d} {j : α → ℝ}
    (h : InCompact l o j (Ioi 0)) {w : α → Spinor d}
    (hw : ∀ᶠ i in l, (w i).I = j i) :
    InCompact l o w {v | v ≠ 0} := by
  obtain ⟨s, hs, hj⟩ := h
  refine ⟨fun k => {v | v.I ∈ s k}, fun k => ⟨compact_I (hs k).1, ?_⟩,
    (hj.and hw).mono fun i hi => show (w i).I ∈ _ from hi.2.symm ▸ hi.1⟩
  rintro v hv rfl
  exact ((hs k).2 hv).ne' Spinor.I_zero

section
variable (q : P.Query) (p : Panel P.D) (g : Gr P.D.d)

/-- Actual inputs. -/
def actual (e : ℝ) (a : Biv P.D.d) (c : Seat P.D.p P.D.d) : P.D.Inputs × P.D.Base :=
  (P.D.physical q.n q.setup.w e, (q.enc p).base a c)

def rotor := (q.enc p).w (Seat.center P.D.p g)

/-- Nearby comparison inputs, with normalized spin as installed. -/
def nominal : P.D.Inputs × P.D.Base :=
  (P.simple q.site 0, q.sign • g.act q.y, rotor q p g)

def ratio (P : Problem) (s : Option P.D.Ext) (x : P.D.Inputs × P.D.Base) :=
  x.1.j (P.setup s).idx x.2

def locus (P : Problem) (s : Option P.D.Ext) : Set (P.D.Inputs × P.D.Base) :=
  {x | x.1.Good (P.setup s).idx x.2}

variable {q p g}

lemma rotor_I (h : (q.enc p).w₀.I = q.spin) (hg : 0 < g.sigma) :
    (rotor q p g).I = q.spin / g.sigma := by
  rw [rotor, Enc.w, Spinor.I_smul, Spinor.I_mul P.D.hd, Spinor.dot_cayley P.D.hd]
  change (Real.sqrt g.sigma)⁻¹ ^ 2 * (1 * Spinor.I ((q.enc p).w₀ + 0)) = _
  rw [add_zero, h, one_mul, inv_pow, Real.sq_sqrt hg.le, div_eq_inv_mul]

lemma sc (q : P.Query) (hg : 0 < g.sigma) :
    (P.simple q.site 0).sc q.setup.idx (q.sign • g.act q.y)
      = unit P q.site (P.m, q.y) / g.sigma := by
  have m := Half.units_act_scale (P := P) q.site P.m (g.isRot_Q P.D.hd).isOrth
    g.lengthFactor hg q.y 0
  rw [mul_zero, ← Gr.act_apply] at m
  change ((P.simple q.site 0).units (P.setup q.site).idx _).action = _
  rw [P.simple_units _ _ (sign_abs q), m]
  simp only [Triple.Scale.action, Triple.Scale.mass, Triple.Scale.speed, unit]
  rw [div_div, mul_comm]

lemma ratio_nominal (h : (q.enc p).w₀.I = q.spin) (hp : 0 < q.spin)
    (hg : 0 < g.sigma) :
    ratio P q.site (nominal q p g) = q.inst.j := by
  have hu : unit P q.site (P.m, q.y) ≠ 0 :=
    right_ne_zero_of_mul ((q.spin_eq ▸ hp).ne')
  change (rotor q p g).I / ((P.simple q.site 0).sc q.setup.idx (q.sign • g.act q.y)) = _
  rw [rotor_I h hg, sc q hg, div_div_div_cancel_right₀ hg.ne', q.spin_eq]
  exact mul_div_cancel_right₀ _ hu

end

/-! ### Spin setting -/

namespace SetUp

variable {α : Type} {l : Filter α} {q : α → P.Query} {p : α → Panel P.D}
  {g : α → Gr P.D.d} {e : α → ℝ} {a : α → Biv P.D.d} {c : α → Seat P.D.p P.D.d}

local notation "o" => fun i => Query.o (q i)
local notation "A" => fun i => Query.a (q i)

variable (h : SetUp P)
include h

lemma perform (b : Batch l q p g) : ∀ᶠ i in l, (q i).Performs (p i) :=
  ((b.query.eventually h.backstage.perform).and b.panel).mono fun _ hi => hi.1 _ hi.2

open NC in
lemma anchored (t : Tendsto q l P.queries) :
    ∀ᶠ z in fibers l o, ∃ s y,
      (∀ᶠ i in z.2, (q i).site = s) ∧
      Tendsto (fun i => (P.m, (q i).y)) z.2 (𝓝 (P.m, y)) ∧
      NCAt (unit P s) (P.m, y) ∧ 0 < unit P s (P.m, y) := by
  refine (h.layout.limit_box t (.of_forall fun _ => Gr.gb_mem_box _)).mono ?_
  rintro z ⟨s, y, hd, hs, hy⟩
  simp only [Gr.gb_act] at hy
  exact ⟨s, y, hs, tendsto_const_nhds.prodMk_nhds hy,
    unit_good (hd.pos (P.layoutCap_pos _))⟩

lemma installed_fiber (t : Tendsto q l P.queries) :
    ∀ᶠ z in fibers l o, P.InstalledAt z.1.k :=
  ((transfer_design (P := fun x : P.Outer => fun _ : α => P.InstalledAt x.k) («o» := o)).mpr
    (t.eventually (P.query_k.eventually h.installed))).mono fun _ hz => hz.exists.choose_spec

lemma compact_spin (t : Tendsto q l P.queries) :
    InCompact l o (fun i => (q i).spin) (Ioi 0) := by
  apply OuterCompact.of_lim
  filter_upwards [h.installed_fiber t, h.anchored t, fibers_self l o] with z hk hy ho
  obtain ⟨s, y, hs, hy, nc, pos⟩ := hy
  have u := nc.analyticAt.continuousAt.tendsto.comp hy
  refine ⟨_, (tendsto_const_nhds.mul u).congr' ?_,
    Ioi_mem_nhds (mul_pos (installed_spin hk s) pos)⟩
  filter_upwards [ho, hs] with i ho hs
  rw [← ho, ← hs]
  exact (q i).spin_eq.symm

lemma mark (b : Batch l q p g) :
    ∀ᶠ i in l, ((q i).enc (p i)).w₀.I = (q i).spin := by
  filter_upwards [(h.compact_spin b.query).mem, h.perform b] with i hi hz
  exact Half.Ink.Ok.I
    (x := (((q i).spin, ((p i).tip .past).level), ((p i).tip .past).pole))
    ⟨hi, (hz.hit .past).unit, (hz.hit .past).pole⟩ P.D.hd

lemma rooted : Rooted P :=
  ⟨h.layout, fun _ _ _ _ _ b => compact_spinor (h.compact_spin b.query) (h.mark b)⟩

/-! ### Nominal and actual data -/

lemma rotor_compact (b : Batch l q p g) :
    InCompact l o (fun i => rotor (q i) (p i) (g i)) {w | w ≠ 0} := by
  have sig : InCompact l o (fun i => (g i).sigma) (Ioi 0) :=
    ⟨fun _ => Icc (1/2) 2, fun _ => ⟨isCompact_Icc, fun _ hx =>
      lt_of_lt_of_le (by norm_num) hx.1⟩, b.box.mono fun _ hz => hz.2.1⟩
  apply compact_spinor (j := fun i => (q i).spin / (g i).sigma)
  · exact ((h.compact_spin b.query).prod sig).map (fun _ x => x.1 / x.2)
      (fun _ => continuousOn_fst.div continuousOn_snd (fun _ hx => ne_of_gt hx.2))
      (fun _ z hx => div_pos (show 0 < z.1 from hx.1) (show 0 < z.2 from hx.2))
  · exact ((h.mark b).and sig.mem).mono fun _ hx => rotor_I hx.1 hx.2

local notation "refPt" => fun i => nominal (q i) (p i) (g i)
local notation "actPt" => fun i => actual (q i) (p i) (e i) (a i) (c i)

lemma tiny (v : Visit l q p g e a c) :
    Tiny l A (fun i => actPt i - refPt i) := by
  have w := (h.rooted.neat_spin v.toBatch.center).tame.tiny v.seat
  have y := moderate_sign.smul_tiny (h.rooted.tiny_y v)
  simp only [smul_sub] at y
  simp only [actual, nominal, Dim.physical, Dim.phys, simple, Prod.mk_sub_mk,
    Query.setup, sub_self, sub_zero]
  have wfld := v.lam.smul (Moderate.const (1 : V P.D.d →L[ℝ] V P.D.d))
  have fld := v.lam.prod (wfld.prod v.lam)
  exact (fld.prod ((Tiny.zero (E := P.D.Weights)).prod v.energy)).prod (y.prod w)

/-- Design-wise limits are in the geometry locus by the zero-field
docking limits of the layouts. We use this both to compare normalized
spin and to find a single compact environment. -/
lemma limit_nominal (b : Batch l q p g) :
    ∀ᶠ z in fibers l o, ∃ s x, x ∈ locus P s ∧ (∀ᶠ i in z.2, (q i).site = s) ∧
      Tendsto refPt z.2 (𝓝 x) := by
  filter_upwards [h.layout.limit_box b.query b.box, (h.rotor_compact b).fibers] with z hy hw
  obtain ⟨s, y, dock, hs, hy⟩ := hy
  obtain ⟨w, hne, hw⟩ := hw
  obtain ⟨sg, hab, hsg⟩ : ∃ sg : ℝ, |sg| = 1 ∧ ∀ᶠ i in z.2, (q i).sign = sg := by
    rcases Ultrafilter.eventually_or (f := z.2) |>.mp (.of_forall fun i => sign_alts (q i))
      with hr|hr
    · exact ⟨1, abs_one, hr⟩
    · exact ⟨-1, (abs_neg _).trans abs_one, hr⟩
  refine ⟨s, (P.simple s 0, sg • y, w), dock.good (P.layoutCap_pos _) hab hne, hs, ?_⟩
  refine (tendsto_const_nhds.prodMk_nhds ((hy.const_smul sg).prodMk_nhds hw)).congr' ?_
  filter_upwards [hs, hsg] with i hs hg
  rw [← hs, ← hg]
  rfl

lemma reserve (v : Visit l q p g e a c) (s) (hs : ∀ᶠ i in l, (q i).site = s) :
    InCompact l o actPt (locus P s) := by
  apply OuterCompact.of_lim
  filter_upwards [h.limit_nominal v.toBatch, (h.tiny v).fibers v.above, fibers_eventually o hs]
    with z hy ht hs
  obtain ⟨s', x, hx, hs', hy⟩ := hy
  obtain ⟨i, hi, hi'⟩ := (hs.and hs').exists
  obtain rfl := hi.symm.trans hi'
  exact ⟨x, tendsto_of_sub_tendsto ht hy,
    (Dim.Inputs.isOpen_good (P.setup _).idx).mem_nhds hx⟩

lemma tame_ratio (b : Batch l q p g) :
    Tame 1 l A refPt (fun i => ratio P (q i).site) := by
  refine Tame.of_lim b.center.above ?_
  filter_upwards [h.limit_nominal b] with z hz
  obtain ⟨s, x, hx, hs, hy⟩ := hz
  exact ⟨x, ratio P s, hy, (Dim.Inputs.Good.ncAt_j hx).analyticAt.contDiffAt,
    hs.mono fun _ hz => congrArg _ hz⟩

lemma ratio_error (v : Visit l q p g e a c) :
    Tiny l A (fun i => ratio P (q i).site (actPt i) - (q i).inst.j) := by
  refine ((h.tame_ratio v.toBatch).tiny (h.tiny v)).congr ?_
  filter_upwards [h.mark v.toBatch, (h.compact_spin v.query).mem, v.box] with i hm hp hb
  exact congrArg (_ - ·) (ratio_nominal hm hp (Gr.positive_of_mem_box hb).sigma)

omit h in
lemma rpow_scale (q : P.Query) (x : ℝ) :
    scaleL q.n ^ (x * q.k.A) = q.a ^ x := by
  rw [mul_comm]
  exact Real.rpow_mul q.L_pos.le _ _

lemma spin_bound (v : Visit l q p g e a c) :
    ∀ᶠ i in l, ‖ratio P (q i).site (actPt i) - (q i).inst.j‖ ≤
      scaleL (q i).n ^ (-6.99 * (q i).k.A) := by
  simp only [rpow_scale]
  growth [h.ratio_error v, fun i => (q i).one_le_a]

end SetUp

/-- A single choice of compact environment covering visits,
with accuracy for terminal and chart use. -/
structure Covered (P : Problem)
    (K : P.Outer → Option P.D.Ext → P.D.Env) : Prop where
  bounded (o s) : Dim.Bounded (P.setup s).idx (K o s)
  near ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃q : α → P.Query⦄ ⦃p g e a c⦄ :
    Visit l q p g e a c →
    ∀ᶠ i in l,
      (q i).setup.Near (q i).inst.j (K (q i).o (q i).site)
        (q i).n (scaleL (q i).n ^ (-6.99 * (q i).k.A)) (q i).setup.w
        (e i) (((q i).enc (p i)).base (a i) (c i))

lemma Visit.zoom {α : Type} {l : Filter α} {q : α → P.Query} {p g e a c}
    (v : Visit l q p g e a c) :
    Visit (micro l (fun i => (q i).a) (fun i => (e i, a i, c i)))
      (fun z => q z.1) (fun z => p z.1) (fun z => g z.1)
      (fun z => z.2.1) (fun z => z.2.2.1) (fun z => z.2.2.2) :=
  have d := tiny_micro (l := l) (a := fun i => (q i).a) (f := fun i => (e i, a i, c i))
  (v.reindex micro_fst).move d.fst d.snd.fst d.snd.snd

namespace Universal

/-! To make the compact sets independent of visits, obtain them
at a universal visit. -/

structure Scene (P : Problem) where
  q : P.Query
  p : Panel P.D
  g : Gr P.D.d

def scenes (P : Problem) : Filter (Scene P) :=
  comap Scene.q P.queries ⊓ 𝓟 {u | u.p ∈ range u.q.panel ∧ u.g ∈ Gr.box P.D.d}

abbrev Point (P : Problem) :=
  Scene P × ℝ × Biv P.D.d × Seat P.D.p P.D.d

def points (P : Problem) : Filter (Point P) :=
  micro (scenes P) (fun u => u.q.a) (fun u => (0, 0, Seat.center P.D.p u.g))

lemma scenes_batch : Batch (scenes P) Scene.q Scene.p Scene.g := by
  have t := (tendsto_inf.mp (show Tendsto id (scenes P) (scenes P) from tendsto_id))
  have e := tendsto_principal.mp t.2
  exact ⟨tendsto_comap_iff.mp t.1, e.mono fun _ => And.left, e.mono fun _ => And.right⟩

lemma arrive {α : Type} {l : Filter α} {q : α → P.Query} {p g e a c}
    (v : Visit l q p g e a c) :
    Tendsto (fun i => ((⟨q i, p i, g i⟩ : Scene P), e i, a i, c i)) l (points P) := by
  refine tendsto_micro.mpr ⟨tendsto_inf.mpr ⟨tendsto_comap_iff.mpr v.query,
    tendsto_principal.mpr (v.panel.and v.box)⟩, ?_⟩
  simp only [Prod.mk_sub_mk, sub_zero]
  exact v.energy.prod (v.angular.prod v.seat)

abbrev entry (z : Point P) := actual z.1.q z.1.p z.2.1 z.2.2.1 z.2.2.2

lemma reserve (h : SetUp P) (s) :
    ∃ K : P.Outer → P.D.Env, (∀ o, Dim.Bounded (P.setup s).idx (K o)) ∧
      ∀ᶠ z in points P, z.1.q.site = s → entry z ∈ K z.1.q.o := by
  let l := points P ⊓ 𝓟 {z | z.1.q.site = s}
  have i : Tendsto id l (points P) := tendsto_id.mono_left inf_le_left
  have hp : ∀ᶠ z in l, z.1.q.site = s :=
    eventually_inf_principal.mpr (.of_forall fun _ => id)
  have v := (scenes_batch (P := P)).center.zoom.reindex i
  obtain ⟨K, hk, hm⟩ := h.reserve v s hp
  have hn := eventually_inf_principal.mp hm
  exact ⟨K, fun o => ⟨(hk o).1, fun _ hx => (hk o).2 hx⟩, hn⟩

end Universal

theorem SetUp.covered (h : SetUp P) : ∃ K, Covered P K := by
  choose K hk hm using Universal.reserve h
  refine ⟨fun o s => K s o, fun o s => hk s o, ?_⟩
  intro α l q p g e a c v
  filter_upwards [(Universal.arrive v).eventually (eventually_all.mpr hm),
    h.spin_bound v] with i hi hspin
  exact ⟨hi _ rfl, (dist_self _).trans_le (Real.rpow_nonneg (q i).L_pos.le _),
    (dist_eq_norm ..).trans_le hspin⟩

/-! ### Applying the installed sections -/

section
variable {D : Dim}

/-- Action and its reciprocal with uniform control. -/
def Control (k : Knobs) (n : ℕ) (ch : D.Charts) (x : D.ActPt) : Prop :=
  ABound (scaleL n ^ (-8 * k.A)) ch.act x (scaleL n ^ (5 * k.A)) ∧
  ABound (scaleL n ^ (-8 * k.A)) (fun y => (ch.act y)⁻¹) x (scaleL n ^ (5 * k.A))

structure Serving (S : Setup D) (j : ℝ) (k : Knobs) (n : ℕ) (ch : D.Charts) (K : D.Env) :
    Prop where
  spec : ch.SpecOn (fun w => w.mass S.idx) (scaleL n)⁻¹
    {x | S.Near j K n (k.chartWidth n) x.1.1 x.1.2 x.2.1 ∧ ‖x.2.2‖ ≤ 2}
  act ⦃w e b⦄ : S.Near j K n (k.chartWidth n) w e b → Control k n ch ((w, e), b)

lemma serving {S : Setup D} {k : Knobs} {j μ ch} (h : ChartsSpec S k j μ ch)
    {K} (hb : Dim.Bounded S.idx K) :
    ∀ᶠ n in atTop, ∀ s : Setting D, s.Ready S k μ n → Serving S j k n (ch n s) K :=
  ((h.specOn K hb 2).and (h.act K hb)).mono fun _ hn s hs => ⟨hn.1 s hs, hn.2 s hs⟩

end

attribute [local irreducible] Enc.w Enc.y Enc.unbase Y.H

section
variable (q : P.Query) (p : Panel P.D) (e : ℝ) (a : Biv P.D.d)
  (c : Seat P.D.p P.D.d)

local notation "b" => Enc.base (Query.enc q p) a c

def actionPt : P.D.ActPt :=
  ((q.setup.w, e), b)

def NearWide (K : P.D.Env) :=
  q.setup.Near q.inst.j K q.n (q.k.chartWidth q.n) q.setup.w e b

structure Landed (K : P.D.Env) : Prop where
  near : NearWide q p e a c K
  serving : Serving q.setup q.inst.j q.k q.n (q.charts p) K
  chart : BiAnalyticAt (Function.uncurry (q.enc p).base) (q.enc p).unbase (a, c)

namespace Landed
variable {q p e a c} {K : P.D.Env} (h : Landed q p e a c K)
include h

lemma control : Control q.k q.n (q.charts p) (actionPt q p e a c) :=
  h.serving.act h.near

lemma atSeat (side) (z : P.D.Z) (hz : ‖z‖ ≤ 2) :
    Dim.ChartAt (q.enc p).L⁻¹ P.m e ((q.enc p).S e) ((q.charts p).emb side q.setup.w e) (b, z) := by
  rw [q.action_eq]
  have t := h.serving.spec.chartAt (.hatch side) (x := (b, z)) ⟨h.near, hz⟩
  have hm : q.setup.w.mass q.setup.idx = P.m := P.setup_m q.site
  rw [hm] at t
  exact t

omit h in
lemma atZero : ‖(0 : P.D.Z)‖ ≤ 2 := (norm_zero.trans_le zero_le_two)

lemma regular : (q.enc p).RegularAt e a c :=
  let t := h.atSeat false 0 atZero
  ⟨h.chart, t.pos, t.analytic_S⟩

lemma sectionOk (geo : Geometry) (side) (z : P.D.Z) (hz : ‖z‖ ≤ 2) :
    StateOK (q.enc p) P.m e ((q.enc p).state side e) ((a, c), z) := by
  have t := StateOK.of_chart geo (r := q.enc p) q.V_pos q.L_pos (sign_alts q)
    (x := ((a, c), z)) h.chart (h.atSeat side z hz)
  unfold Enc.state
  rw [q.embed_eq]
  exact t

lemma reset
    (hg : 0 < c.gr.sigma)
    (hr : Landed q p (c.gr.resetEnergy e) (c.gr.resetAng a) c.rep K) :
    (q.enc p).S (c.gr.resetEnergy e) (c.gr.resetBase b) =
      c.gr.sigma * (q.enc p).S e b := by
  obtain ⟨F, hd, ha, -, he, hb⟩ := Gr.symmetry P.D hg
  rw [q.action_eq, ← ha, ← hb, ← he]
  refine (h.serving.spec.equivariant F hd (.hatch false) (x := (b, 0)) ⟨h.near, atZero⟩ ?_).2
  have key : F.vbox (b, 0) = ((q.enc p).base (c.gr.resetAng a) c.rep, 0) := by
    rw [← Gr.resetSeat_rep P.D.hd _ hg,
      (q.enc p).reset_base (Gr.Ready.refl P.D.hd hg), ← hb]
    rfl
  rw [key, he]
  exact ⟨hr.near, atZero⟩

lemma warm (geo : Geometry) (hg : 0 < c.gr.sigma)
    (hr : Landed q p (c.gr.resetEnergy e) (c.gr.resetAng a) c.rep K) :
    (q.enc p).Warm e a c P.m where
  positive := mul_pos (jac_pos.mpr h.chart.bijective_fderiv) (pow_pos h.regular.pos _)
  rep := (q.enc p).rho_rep e a c hg h.chart.analytic.differentiableAt
    hr.chart.analytic.differentiableAt (h.reset hg hr)
  sectionOk := h.sectionOk geo

end Landed

lemma widen {K : P.D.Env}
    (h : q.setup.Near q.inst.j K q.n
      (scaleL q.n ^ (-6.99 * q.k.A)) q.setup.w e b) :
    NearWide q p e a c K := by
  have hx : scaleL q.n ^ (-6.99 * q.k.A) ≤ q.k.chartWidth q.n := by
    rw [Knobs.chartWidth, SetUp.rpow_scale, SetUp.rpow_scale]
    exact Real.rpow_le_rpow_of_exponent_le q.one_le_a (by norm_num)
  exact ⟨h.mem, h.mass.trans hx, h.spin.trans hx⟩

end

namespace Covered

variable {K : P.Outer → Option P.D.Ext → P.D.Env} (B : Covered P K)
include B

lemma servingQuery (h : SetUp P) :
    ∀ᶠ q in P.queries, ∀ s : Setting P.D, s.Ready q.setup q.k q.inst.microcode q.n →
      Serving q.setup q.inst.j q.k q.n (q.inst.charts q.n s) (K q.o q.site) := by
  have t : ∀ᶠ o in P.outer, ∀ᶠ n in atTop, ∀ i (s : Setting P.D),
      s.Ready (P.setup i) o.k (P.install o.k i).microcode n →
        Serving (P.setup i) (P.install o.k i).j o.k n
          ((P.install o.k i).charts n s) (K o i) :=
    (P.outer_k.eventually h.installed).mono fun o ho =>
      eventually_all.mpr fun i => serving (ho.spec i).charts (B.bounded o i)
  exact (P.at_n t).mono fun _ hz => hz _

variable {α : Type} {l : Filter α} {q : α → P.Query} {p : α → Panel P.D}
  {g : α → Gr P.D.d} {e : α → ℝ} {a : α → Biv P.D.d} {c : α → Seat P.D.p P.D.d}

lemma nearWide (v : Visit l q p g e a c) :
    ∀ᶠ i in l, NearWide (q i) (p i) (e i) (a i) (c i) (K (q i).o (q i).site) :=
  (B.near v).mono fun _ => widen _ _ _ _ _

variable (h : SetUp P)
include h

lemma landed (v : Visit l q p g e a c) :
    ∀ᶠ i in l, Landed (q i) (p i) (e i) (a i) (c i) (K (q i).o (q i).site) := by
  filter_upwards [B.nearWide v, v.query.eventually (B.servingQuery h),
    h.perform v.toBatch, h.rooted.regular v] with i n svc hp chart
  exact ⟨n, svc _ hp.config, chart⟩

lemma control (v : Visit l q p g e a c) :
    ∀ᶠ i in l, Control (q i).k (q i).n ((q i).charts (p i))
      (actionPt (q i) (p i) (e i) (a i) (c i)) :=
  (B.landed h v).mono fun _ hi => hi.control

lemma ready : P.ReadyDigital where
  regular _ _ _ _ _ _ _ _ v := (B.landed h v).mono fun _ hi => hi.regular
  shift _ _ _ _ _ _ _ _ _ v t := h.rooted.shift v t

variable (geo : Geometry)
include geo

lemma warm (v : Visit l q p g e a c) :
    ∀ᶠ i in l, ((q i).enc (p i)).Warm (e i) (a i) (c i) P.m := by
  filter_upwards [B.landed h v, v.sigma_pos, B.landed h v.rep] with i hi hg hr
  exact hi.warm geo hg hr

lemma primed (v : Visit l q p g e a c) :
    ∀ᶠ i in l, (q i).Primed (p i) (K (q i).o (q i).site) (e i) (a i) (c i) := by
  filter_upwards [B.near v, h.perform v.toBatch, B.landed h v, h.rooted.authentic v,
    B.warm h geo v] with i n hp hi ha hw
  exact ⟨n, hp.config, hi.chart.analytic, ha, hw⟩

lemma loaded : P.Loaded where
  env := by
    refine ⟨K, B.bounded, ?_⟩
    intro _ _ _ _ _ _ _ _ v
    have nz := eventually_micro_nhds (B.primed h geo v.zoom)
    have t := tendsto_micro_self.eventually nz
    exact t
  stint q _ _ _ _ := Stint.of_pass q.V_pos (sign_alts q)
  transfer _ _ _ _ _ := StateOK.transfer geo P.m_pos

/-! ### Moderate density -/

omit geo

local notation "A" => fun i => Query.a (q i)

omit B h in
lemma unit_mul_pow {x y : α → ℝ} (hx : ModUnit l A x) (hy : ModUnit l A y) (n : ℕ) :
    ModUnit l A (fun i => x i * y i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, mul_one]
  | succ n ih =>
    simp only [pow_succ, ← mul_assoc]
    growth [ih, hy]

omit B h in
lemma controlled {E : Type} [FastBox E] {x : α → E} {f : α → E → ℝ}
    (u : ∀ᶠ i in l,
      ABound (scaleL (q i).n ^ (-8 * (q i).k.A)) (f i) (x i)
        (scaleL (q i).n ^ (5 * (q i).k.A))) :
    Tame 1 l A x f := by
  simp only [SetUp.rpow_scale] at u
  refine Tame.of_abound
    (.of_forall fun _ => Real.rpow_pos_of_pos (Query.a_pos _) _) ?_ ?_ u <;>
    growth [fun i => (q i).one_le_a]

omit B h in
lemma rho_eq (Q : P.Query) (s : Panel P.D) (E : ℝ) (a : Biv P.D.d)
    (c : Seat P.D.p P.D.d) :
    (Q.enc s).rho E a c =
      jac (fderiv ℝ (Function.uncurry (Q.enc s).base) (a, c)) *
        (Q.charts s).act (actionPt Q s E a c) ^ P.D.d := by
  rw [Enc.rho, Q.action_eq]
  rfl

local notation "pt" => fun i => actionPt (q i) (p i) (e i) (a i) (c i)
local notation "act" => fun i => Dim.Charts.act (Query.charts (q i) (p i))

lemma tame_act (v : Visit l q p g e a c) : Tame 1 l A pt act :=
  controlled ((B.control h v).mono fun _ hz => hz.1)

omit B h in
lemma unit_of_inv {x : α → ℝ} (u : Moderate l A x) (w : Moderate l A (fun i => (x i)⁻¹))
    (t : ∀ᶠ i in l, 0 < x i) :
    ModUnit l A x := by growth [u, w, t]

lemma unit_act (v : Visit l q p g e a c) :
    ModUnit l A (fun i => act i (pt i)) :=
  have t : Tame 1 l A pt (fun i x => (act i x)⁻¹) :=
    controlled ((B.control h v).mono fun _ hz => hz.2)
  unit_of_inv (B.tame_act h v).moderate t.moderate ((B.landed h v).mono fun i hz => by
    have z := hz.regular.pos
    rw [(q i).action_eq] at z
    exact z)

omit B h in
lemma weights : Moderate l A (fun i => (q i).setup.w) :=
  let ⟨t, ht⟩ := (finite_range (fun s => ‖(P.setup s).w‖)).bddAbove
  .of_bounded t (.of_forall fun i => ht ⟨(q i).site, rfl⟩)

lemma tame_rho (v : Visit l q p g e a c) :
    Tame 1 l A (fun i => (e i, a i, c i))
      (fun i x => ((q i).enc (p i)).rho x.1 x.2.1 x.2.2) := by
  have I := h.rooted.iso v
  have t := Tame.id (k := 1) (v.energy.moderate.prod I.source)
  have z := ((Tame.const weights).prod t.fst).prod (t.snd.trans (I.tame.of_le (by decide)))
  have u := z.trans (B.tame_act h v)
  have J := t.snd.trans ((I.tame.of_le (by decide)).fderiv.jac I.regular)
  simp only [rho_eq]
  exact J.mul (u.pow _)

lemma unit_rho (v : Visit l q p g e a c) :
    ModUnit l A (fun i => ((q i).enc (p i)).rho (e i) (a i) (c i)) := by
  simp only [rho_eq]
  exact unit_mul_pow (h.rooted.iso v).regular.jac (B.unit_act h v) _

/-- The seat estimates of §J.2. -/
lemma tame (b : Batch l q p g) : TameSeats l q p g where
  spin := h.compact_spin b.query
  I := h.mark b
  w₀ := h.rooted.mark b
  w := (h.rooted.neat_spin b.center).tame
  y := (h.rooted.neat_y b.center).tame
  y_err := h.rooted.err b
  rho := B.tame_rho h b.center
  unit := B.unit_rho h b.center

end Covered
end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Seating

end

/-!
## Seat readings

Prediction of encounter bases and flux densities. Use the Late
(power-precision cheap) calculus on known visits with predictable
panel settings (`Aware`).

* Given schedule data, masses etc. and panel, we can predict spin
  and meridian marking, hence all the reference data.
* Given also energy, angular momentum, and seat, we can predict
  the explicit base. This suffices to also compute the Jacobian,
  by differences in a power neighborhood.
* Use the processor supplier's predictor for the action units.
  Hence also predict the density (§J.2).
-/

noncomputable section
open Filter Set

namespace OAI.MathematicalPhysics.NewtonianGravity

open MeasureTheory
open scoped FastNormed FastBox FastBoxCLM FastCoord FastVolume Topology

set_option maxSynthPendingDepth 3

/-! ### Computing absolute determinants -/

namespace NC

variable {α Ω E F : Type} {S : Late Ω α}
  [FastBox E] [FastVolume E] [Coord E] [VolCoord E]
  [FastBox F] [FastVolume F] [Coord F] [VolCoord F]

lemma align_mp (h : Coord.d E = Coord.d F) : MeasurePreserving (Coord.align E F h) :=
  ((VolCoord.mp (E := F)).symm (Coord.e F).toHomeomorph.toMeasurableEquiv).comp
    ((reorder_mp (finCongr h)).comp (VolCoord.mp (E := E)))

lemma Cheap.volumeJac {A : α → E →L[ℝ] F} (h : Cheap S A) :
    Cheap S (fun i => OAI.MathematicalPhysics.NewtonianGravity.jac (A i)) := by
  by_cases he : Module.finrank ℝ E = Module.finrank ℝ F
  · have hd : Coord.d F = Coord.d E := by rw [← Coord.finrank_eq, ← Coord.finrank_eq, he]
    have hu : OAI.MathematicalPhysics.NewtonianGravity.jac (Coord.align F E hd).toContinuousLinearMap
      = 1 :=
      jac_eq_one_of_map_volume (Coord.align F E hd).bijective (align_mp hd).map_eq
    refine ((Cheap.align hd).clm_comp h).det.abs.congr (.of_forall fun i => ?_)
    dsimp only
    rw [← jac_eq_abs_det, jac_comp he, hu, one_mul]
  · simp only [jac_of_finrank_ne he]
    exact .zero

end NC

namespace One.Problem.Seating

open NC Three

attribute [local irreducible] makeY readGr readXi Y.angular Y.kinetic
  Spinor.J Spinor.mul Spinor.cayley Spinor.meridian

variable {P : Problem} {α : Type} {S : Late P.Outer α}
  {q : α → P.Query} {p : α → Panel P.D}

local notation "o" => fun i => Query.o (q i)
local notation "r" => fun i => Query.enc (q i) (p i)

/-! ### From the explicit installation and panel choices -/

lemma weights (H : Heard S q) (R : Readable S q) :
    Cheap S (fun i => (q i).setup.w) :=
  have all : Cheap S (fun _ s => (P.setup s).w) :=
    .pi fun s => (Dim.Weights.ncAt_ofMass (P.t.dock s) P.m_pos).cheap H.mass tendsto_const_nhds
  all.apply' R.site

lemma sign (h : SetUp P) (H : Heard S q) : Cheap S (fun i => (q i).sign) :=
  have all : Cheap S (fun _ => Match.parity) :=
    .pi fun s => by cases s; exact .one; exact Cheap.one.neg
  all.apply' (h.backstage.flip H)

lemma protocol (h : SetUp P) (H : Heard S q) (R : Readable S q) :
    Cheap S (fun i => (q i).inst.j) := by
  have all : Cheap S (fun i s => (P.install (S.proj i).k s).j) := by
    refine .pi fun s => .proj (v := fun t : P.Outer => (P.install t.k s).j) ?_
    filter_upwards [(P.outer_k.mono_left H.outer).eventually h.installed] with t ht
    obtain ⟨j, hj⟩ := (ht.spec s).spin
    rw [hj]
    exact fun _ _ => .ratCast j
  exact (all.apply' R.site).congr (H.proj.mono fun i hi => by dsimp only; rw [hi]; rfl)

lemma spin (h : SetUp P) (H : Heard S q) (R : Readable S q) :
    Cheap S (fun i => (q i).spin) :=
  have guard : NCGuard S.l o (fun i => (q i).site) (fun i => (P.m, (q i).y)) (unit P) :=
    (h.anchored H.query).mono fun _ ⟨_, _, hs, hy, nc, _⟩ => ⟨_, _, hs, hy, nc⟩
  ((protocol h H R).mul (guard.cheap H.proj R.site (H.mass.pair R.y))).congr
    (.of_forall fun i => (q i).spin_eq.symm)

section
variable {κ : Type} {T : Late κ α}

lemma yaw (d : ℕ) {u} (hu : Cheap T u) : Cheap T (fun i => @Spinor.yaw d (u i)) := by
  unfold Spinor.yaw
  nc
  exact .const (by intro _ _; nc)
end

lemma marker (h : SetUp P) (A : Aware S q p)
    (hp : ∀ᶠ i in S.l, p i ∈ range (q i).panel)
    (hs : Cheap S (fun i => (q i).spin)) :
    Cheap S (fun i => (r i).w₀) := by
  let t i := (p i).tip .past
  have cap : InCompact S.l o (fun i => (t i).pole)
      (Metric.closedBall (Match.poleSeed _) 0.01 ∩ {x | ‖x‖ = 1}) := by
    refine ⟨_, fun _ => ⟨(isCompact_closedBall ..).inter_right
      (isClosed_eq continuous_norm continuous_const), subset_rfl⟩, ?_⟩
    filter_upwards [A.query.eventually h.backstage.perform, hp] with i hi hp
    have u := (hi _ hp).hit .past
    exact ⟨(dist_eq_norm ..).trans_le u.pole, u.unit⟩
  have guard : NCFixed S.l o (fun i => (((q i).spin, 0), (t i).pole)) Half.Ink.w := by
    filter_upwards [(h.compact_spin A.query).fibers, cap.fibers] with z hm hp
    obtain ⟨s, hs, hm⟩ := hm
    obtain ⟨x, ⟨hd, hx⟩, hp⟩ := hp
    exact ⟨_, (hm.prodMk_nhds tendsto_const_nhds).prodMk_nhds hp,
      Half.Ink.Ok.nc_w ⟨hs, hx, (dist_eq_norm ..).symm.trans_le hd⟩ P.D.hd⟩
  have ht := (A.tip .past).snd
  have hw := guard.cheap A.proj ((hs.pair .zero).pair ht.fst)
  refine ((yaw _ ht.snd.snd).clm_apply hw).congr (.of_forall fun i => ?_)
  simp only [Half.Ink.w, Spinor.yaw_zero, map_smul]
  rfl

/-! ### Explicit seat and base -/

/-- Apply the spinor lift to the deviated mark; also predict its J. -/
def rotorPair {d} (x : Gr d × Spinor d) : Spinor d × Biv d :=
  let w := (Real.sqrt x.1.sigma)⁻¹ • Spinor.mul (Spinor.cayley x.1.rot) x.2
  (w, w.J)

lemma ncRotor {d} (hd : d = 2 ∨ d = 3) {x : Gr d × Spinor d} (hx : 0 < x.1.sigma) :
    NCAt rotorPair x := by
  have hm : NCConst (@Spinor.mul d) := fun _ _ => RunsR.spinor_mul
  have h := NCAt.id (x := x)
  have m := ((NCAt.const hm).clm_apply h.fst.fst.Spinor_cayley).clm_apply h.snd
  have w := ((h.fst.snd.fst.sqrt hx.ne').inv (Real.sqrt_pos.mpr hx).ne').smul m
  exact w.pair (w.Spinor_J hd)

variable {g : α → Gr P.D.d} {e : α → ℝ} {a : α → Biv P.D.d}
  {c : α → Seat P.D.p P.D.d}

variable (h : SetUp P) (A : Aware S q p) (R : Readable S q) (v : Visit S.l q p g e a c)
include h A R v

lemma rotorRead (hc : Cheap S c) : Cheap S (fun i => let w := (r i).w (c i); (w, w.J)) := by
  have guard : NCFixed S.l o (fun i => ((c i).gr, (r i).w₀ + (c i).beta)) rotorPair := by
    have box : InCompact S.l o g (Gr.box P.D.d) :=
      ⟨_, fun _ => ⟨Gr.isCompact_box _, subset_rfl⟩, v.box⟩
    filter_upwards [box.fibers, (h.rooted.mark v.toBatch).fibers, v.group.fibers v.above,
      v.tiny_beta.fibers v.above] with z hg hm hgr hb
    obtain ⟨_, hg₀, hg⟩ := hg
    obtain ⟨_, _, hm⟩ := hm
    exact ⟨_, (tendsto_of_sub_tendsto hgr hg).prodMk_nhds (hm.add hb),
      ncRotor P.D.hd (Gr.positive_of_mem_box hg₀).1⟩
  have hm := marker h A v.panel (spin h A.toHeard R)
  exact guard.cheap A.proj (hc.fst.fst.pair (hm.add hc.snd))

lemma seatRead (ha : Cheap S a) (hc : Cheap S c) :
    Cheap S (fun i => (r i).w (c i)) ∧
    Cheap S (fun i => (r i).y (a i) (c i)) ∧
    Cheap S (fun i => (r i).base (a i) (c i)) := by
  have hw := rotorRead h A R v hc
  have hl := A.cheap_L.inv ⟨0, .of_forall fun i => by
    rw [Real.rpow_zero]; exact (q i).one_le_L.trans (le_abs_self _)⟩
  have key : Cheap S (fun i => (r i).key (a i, c i)) :=
    (ha.sub (hl.smul hw.snd)).pair hc.fst
  have hy := (h.rooted.fit v).cheap_encode v.box A.window_w.subscale R.y key
    (h.rooted.tiny_key v)
  exact ⟨hw.fst, hy, ((sign h A.toHeard).smul hy).pair hw.fst⟩

/-- Jacobian by numerical differentiation on a power window. -/
lemma densityFactor (ha : Cheap S a) (hc : Cheap S c) :
    Cheap S (fun i => jac (fderiv ℝ (Function.uncurry (r i).base) (a i, c i))) := by
  apply Cheap.volumeJac
  refine (h.rooted.iso v).tame.cheap_fderiv A.window_w (ha.pair hc) ?_
  intro z hz hd
  have d := A.window_w.tiny.of_modLe hd
  exact (seatRead h A R (v.move (v.energy.sub v.energy) d.fst d.snd) hz.fst hz.snd).2.2

/-! ### Calling the action predictor -/

attribute [local irreducible] Enc.y Enc.w

section

local notation "pt" => fun i => actionPt (q i) (p i) (e i) (a i) (c i)
local notation "act" => fun i => Dim.Charts.act (Query.charts (q i) (p i))

variable {K : P.Outer → Option P.D.Ext → P.D.Env} (B : Covered P K)
include B

lemma actionRead (hx : Cheap S pt) :
    Cheap S (fun i => act i (pt i)) := by
  suffices Cheap S (fun i => (act i (pt i), fderiv ℝ (act i) (pt i))) from this.fst
  refine A.feed (fun t s n u (x : P.D.ActPt) z =>
    let inst := P.install t.k s
    let f := (inst.charts n u).act
    u.Ready (P.setup s) t.k inst.microcode n ∧
    (P.setup s).Near inst.j (K t s) n (t.k.chartWidth n) x.1.1 x.1.2 x.2 ∧
    z = (f x, fderiv ℝ f x))
    (i := 22000) (by decide) A.free_n R.site
    (.of_forall fun _ => ⟨_, finite_univ, .of_forall fun _ => trivial⟩) A.setting hx ?_
  filter_upwards [(P.query_k.comp A.query).eventually h.installed, h.perform v.toBatch,
    B.nearWide v] with i hi hp hn
  exact ⟨(hi.spec _).charts.predict _ (B.bounded _ _), hp.config, hn, rfl⟩

lemma readings (he : Cheap S e) (ha : Cheap S a) (hc : Cheap S c) :
    Readings q p e a c S := by
  obtain ⟨hw, hy, hb⟩ := seatRead h A R v ha hc
  have hx : Cheap S pt := ((weights A.toHeard R).pair he).pair hb
  have hs := actionRead h A R v B hx
  refine ⟨hw, hy, ?_⟩
  simp only [Covered.rho_eq]
  exact (densityFactor h A R v ha hc).mul (hs.pow _)

omit A R v

/-- Conclusion of the seat estimates. -/
theorem goodInput (geo : Geometry) (read : P.Legible) : P.GoodInput where
  tame _ _ _ _ _ := B.tame h
  warm _ _ _ _ _ _ _ _ := B.warm h geo
  refs _ _ _ _ H hp :=
    have hs := spin h H.toHeard (read H.toSeen)
    ⟨hs, marker h H hp hs⟩
  cheap _ _ _ _ _ _ _ _ H v := readings h H (read H.toSeen) v B

end
end One.Problem.Seating
end OAI.MathematicalPhysics.NewtonianGravity

end

/-! ## Assembly -/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Seating

/-- Base geometry, densities, digital interface, and inputs to terminal estimates. -/
public theorem stageSpec (geo : Three.Geometry) (P : Problem)
    (inst : P.Installed) (layout : P.Layouts) (read : P.Legible)
    (screen : P.ScreenOK) (backstage : P.Backstage) :
    P.GoodInput ∧ P.GoodDigital ∧ P.Loaded := by
  have h : SetUp P := ⟨layout, inst, backstage⟩
  obtain ⟨K, B⟩ := h.covered
  have input := goodInput h B geo read
  have loaded := B.loaded h geo
  exact ⟨input, digitalStage P inst layout read screen backstage input loaded (B.ready h), loaded⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Seating
