module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Digital
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Backstage
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Ready
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Seating.Digi.Sensing
import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge
import OAI.MathematicalPhysics.NewtonianGravity.Carries
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Scales
import OAI.MathematicalPhysics.NewtonianGravity.TameGrowth
import OAI.MathematicalPhysics.NewtonianGravity.Three.CLSpec
import OAI.MathematicalPhysics.NewtonianGravity.Wide
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Seating.Digi.Shop

open Three Filter Set NC
open scoped FastNormed FastBox FastBoxCLM

variable {P : Problem} {α : Type}

section

variable (M : Shop P) (q : P.Query) (p : Panel P.D) (x : Tile P.D)

/-- Processor specification to be met by `proc`, including
which circuit it should realize. -/
def goal : Digital.Goal P.D :=
  q.inst.goal q.setup q.k (P.virtual q.k) (M.K q.o q.site) (M.C q.o)
    q.setup.w q.n p.setting

def proc : Processor P.D :=
  q.inst.proc q.setup.w (M.K q.o q.site) (M.C q.o) q.n p.setting

/-- Chart to processor coordinates, at our joint energy and
angular momentum. -/
def submit := (q.enc p).pack q.ang x

def domain := (M.proc q p).domain q.grid q.e

def pass := (M.proc q p).passage q.e

/-- Input to the processor, re-expressed in cell coordinates. -/
def cell : P.D.Box := (M.proc q (label q x)).cell q.grid q.e (submit q (label q x) x)

def out := M.pass q (label q x) (submit q (label q x) x)

/-- Use the ordinary-coordinate passage, but the cell operand. -/
def engine : P.Engine where
  cpu := P.virtual
  success q := {x | x ∈ q.eligible ∧ submit q (label q x) x ∈ M.domain q (label q x)}
  bus q x := (M.goal q (label q x)).bus q.e (M.cell q x).1
  exec q x := (q.enc (label q x)).unpack (M.out q x)

/-- The seat at which bus bits reflect sensor measurements.
On success, this seat packs onto the exact cell base. Use the request's panel. -/
def probe : Seat P.D.p P.D.d := ((q.enc (label q x)).unpack (M.cell q x)).1

structure Running (l : Filter α) (t : α → P.Query) (y : α → Tile P.D) : Prop where
  qry : Tendsto t l P.queries
  success : ∀ᶠ i in l, y i ∈ M.engine.success (t i)

/-- Request qualifies, even without success. -/
structure Entry : Prop where
  regular : (q.enc p).RegularAt q.e q.ang x.1
  region : submit q p x ∈ (M.goal q p).region q.e ×ˢ q.grid.box

/-- Record on success, at selected panel `p`. -/
structure Exit : Prop where
  exec : M.engine.Executed q x
  regular : (q.enc p).RegularAt q.e q.ang (M.engine.exec q x).1
  agree : submit q p (M.engine.exec q x) = M.pass q p (submit q p x)

end

/-! ## Fitting an installation -/

/- Operand word length accounting (including our coding overhead).
The header is polylogarithmic, the remaining settings fields
at most linear. Even charging quadratic per field suffices. -/

namespace Length

theorem pair {β : Type} [Encode α] [Encode β] {x : α} {y : β} {s}
    (hx : (code x).size ≤ s) (hy : (code y).size ≤ s) :
    (code (x, y)).size ≤ 2 * s :=
  (size_code_pair _ _).trans (Nat.mul_le_mul_left _ (max_le hx hy))

theorem header (D : Dim) :
    ∀ᶠ n in atTop, ∀ h : Header D, h.Fits n → (code h).size ≤ n := by
  have hf : ∀ᶠ x in wide atTop (fun n => {h : Header D | h.Fits n}), x.2.Fits x.1 :=
    wide_mem
  refine (eventually_wide (P := fun x => (code x.2).size ≤ x.1)).mp ?_
  refine ((Header.poly hf).rate.eventually_lt_mul wide_fst zero_lt_one).mono fun _ hx => ?_
  rw [one_mul, Nat.cast_lt] at hx
  exact hx.le

theorem fits (D : Dim) :
    ∀ᶠ n in atTop, ∀ k, ∀ s : Setting D, s.Fits k n →
      ∀ bus : ℕ, bus.size ≤ n ^ 2 → (code (s, bus)).size ≤ n ^ 4 := by
  filter_upwards [header D, eventually_ge_atTop 4] with n hd hn k s h bus hb
  have aux (a : ℝ) (ha : a ≤ 2) : ⌈a * n⌉₊ ≤ n ^ 2 := by
    apply Nat.ceil_le.mpr
    rw [sq, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right
      (ha.trans (by exact_mod_cast (by omega : 2 ≤ n))) (Nat.cast_nonneg _)
  have m : k.massBits n ≤ n ^ 2 := aux _ ((mul_le_of_le_one_right
    (by norm_num) (k.lo_le_one _)).trans (by norm_num))
  have y : k.yawBits n ≤ n ^ 2 := aux _ ((k.lo_le_one _).trans one_le_two)
  have n2 : n ≤ n ^ 2 := Nat.le_pow (by decide)
  have len : (code s).size ≤ 2 * (2 * (2 * n ^ 2)) :=
    pair ((hd _ h.head).trans (by omega))
      (pair ((h.m0.trans m).trans (by omega)) (pair (h.m1.trans m) (h.yaw.trans y)))
  refine (pair len (hb.trans (by omega))).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2)).trans (pow_add n 2 2).ge

end Length

variable (M : Shop P)

/-- Work under asymptotic guarantees of the installation.
Only need the size guarantee for buses in the processor range. -/
structure Works (q : P.Query) (p : Panel P.D) : Prop where
  digital : Digital (M.goal q p) (M.proc q p)
  operand (b : P.D.Base) :
    q.setup.Near q.inst.j (M.K q.o q.site) q.n (q.k.decodeWidth q.n)
      q.setup.w q.e b →
    (code (p.setting, (M.goal q p).bus q.e b)).size ≤ q.n ^ 4

theorem works : ∀ᶠ q in P.queries, ∀ p ∈ range q.panel, M.Works q p := by
  have uni : ∀ᶠ o in P.outer, ∀ᶠ n in atTop, ∀ i, ∀ q : P.Query,
      q.o = o → q.n = n → q.site = i → ∀ p, q.Performs p → M.Works q p := by
    filter_upwards [P.outer_k.eventually M.installed] with o ho
    refine eventually_all.mpr fun i => ?_
    have hs := ho.spec i
    filter_upwards [hs.digital _ (M.bounded o i) _ (M.high o),
      hs.decode.size _ (M.bounded o i), Length.fits P.D] with n hd hb hn
    rintro q rfl rfl rfl p hp
    exact ⟨hd _ hp.config _, fun b hr =>
      hn _ _ hp.config.fits _ (hb _ hp.config _ _ _ hr)⟩
  filter_upwards [P.at_n uni, M.backstage.perform] with q h perf
  exact fun p hp => h _ q rfl rfl rfl _ (perf p hp)

/-! ## Mesh and related scales -/

section Estimates

variable (P)

lemma tiny_e : Tiny P.queries Query.a Query.e :=
  (P.tiny_neg P.margin.δpos).of_le (P.query_valid.mono fun q => q.e_le')

lemma tiny_ang : Tiny P.queries Query.a Query.ang :=
  (P.tiny_neg P.margin.δpos).of_le (P.query_valid.mono fun q => q.ang_le')

lemma tiny_hi (i : ℕ) : Tiny P.queries Query.L (fun q => q.L ^ (-q.k.hi i)) := by
  refine tiny_iff.mpr fun n => ?_
  filter_upwards [P.tendsto_L.eventually (eventually_ge_atTop 2),
    P.query_k.eventually ((tendsto_knob_hi i).eventually (eventually_ge_atTop (n : ℝ)))] with q h hk
  rw [Real.norm_of_nonneg (Real.rpow_nonneg q.L_pos.le _), Real.rpow_neg q.L_pos.le,
    scaleBar, abs_of_pos q.L_pos, max_eq_left h]
  exact inv_anti₀ (pow_pos q.L_pos n) ((Real.rpow_natCast ..).ge.trans
    (Real.rpow_le_rpow_of_exponent_le q.one_le_L hk))

lemma tiny_mesh : Tiny P.queries Query.L (fun q => q.grid.mesh) := by
  refine (tiny_hi P 7000).of_le (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg q.grid.mesh_pos.le]
  exact q.k.mesh_le (d := P.D.d) 0 q.n

lemma loss_budget :
    ∀ᶠ q in P.queries, ((q.n : ℝ) ^ 2 + 1) * q.L ^ (-q.k.PM) ≤ q.L⁻¹ := by
  unfold Knobs.PM
  growth [tiny_hi P 5000, (P.sep_n_u.trans P.sep_u_a).trans P.sep_a_L, P.tendsto_L]

lemma labor_budget :
    ∀ᶠ q in P.queries, 10 * q.L ^ (1000 * q.k.A) ≤ q.labor := by
  filter_upwards [P.tendsto_a.eventually (eventually_ge_atTop 10)] with q h
  rw [Query.labor, pow_succ' _ 1000]
  refine mul_le_mul h ?_ (Real.rpow_nonneg q.L_pos.le _) q.a_pos.le
  rw [mul_comm, Query.a, ← Real.rpow_mul_natCast q.L_pos.le]
  exact le_rfl

variable {P}

/-- Error allowed in the conversion between cell and ordinary coordinates. -/
def gap (q : P.Query) := q.grid.mesh / q.L⁻¹ ^ 10

lemma tiny_gap : Tiny P.queries Query.L gap := by
  refine ((tiny_mesh P).mul (Moderate.self.pow 10)).congr (Eventually.of_forall fun q => ?_)
  rw [gap, inv_pow, div_inv_eq_mul]

lemma input_box {q : P.Query} {x} (h : x ∈ q.eligible) : x.2 ∈ q.grid.box := by
  intro i
  rw [Query.grid, Knobs.board_zero, Grid.side_unit]
  have hi := (norm_le_pi_norm x.2 i).trans h.2.2.2.1
  exact ⟨(by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 4)).trans (abs_le.mp hi).1,
    lt_of_le_of_lt (abs_le.mp hi).2 (by norm_num)⟩

end Estimates

/-! ## Qualification

We defined engine success as processor success on the submitted input
(at a guarded request). To have good control on losses we must submit
from the designated region. In fact every guarded request is in our
seat range, giving this by the sensing results.
-/

-- Save some speculative unfolding.
attribute [local irreducible] Enc.base Enc.unseat

section Families

variable {l : Filter α} {q : α → P.Query} {x : α → Tile P.D}

lemma travel_input (hq : Tendsto q l P.queries)
    (hx : ∀ᶠ i in l, x i ∈ (q i).eligible) :
    Travel l (fun i => atSeat (q i) (x i) (x i).1) := by
  refine ⟨⟨hq, Eventually.of_forall (fun _ => mem_range_self _),
      hx.mono (fun _ h => h.1)⟩,
    (tiny_e P).comp_tendsto hq, (tiny_ang P).comp_tendsto hq, ?_⟩
  have sw : Tiny P.queries Query.a (fun t => Real.sqrt t.w) := by growth [P.tiny_w]
  refine (sw.comp_tendsto hq).of_le (hx.mono fun i h => ?_)
  let c := (x i).1
  change max (max ‖c.gr - c.gr‖ ‖c.xi - 0‖) ‖c.beta - 0‖ ≤ Real.sqrt _
  rw [sub_self, norm_zero, sub_zero, sub_zero]
  exact max_le (max_le (Real.sqrt_nonneg _) h.2.1) h.2.2.1

theorem entry :
    ∀ᶠ t in P.queries, ∀ y ∈ t.eligible, M.Entry t (label t y) y := by
  have h := travel_input (l := wide P.queries Query.eligible) wide_fst wide_mem
  refine (eventually_wide (P := fun z => M.Entry z.1 (label z.1 z.2) z.2)).mp ?_
  filter_upwards [wide_mem, M.regular h, M.near h, M.geom h] with z hz hr hn hg
  exact ⟨hr, ⟨hn, z.1.order, hg⟩, input_box hz⟩

/-! ## Movement estimates on ordinary passage

On processor success both the *cell* and *output* points have
base close to the input base. This follows readily by composing
errors; for the second, go to cell coordinates, execute the action
there, then return to ordinary coordinates.
-/

section ordinary

variable {D : Dim} {t : Digital.Goal D} {f : Processor D} {e : ℝ} {y : D.Box}
    (d : Digital t f) (hy : y ∈ f.domain t.grid e)

include d hy

lemma cell_move : ‖(f.cell t.grid e y).1 - y.1‖ ≤ t.gap := by
  rw [← dist_eq_norm]
  exact (le_max_left _ _).trans (d.cell.close e y (d.domain_subset e hy))

lemma pass_move : ‖(f.passage e y).1 - y.1‖ ≤ (t.gap + t.tolerance) + t.gap := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [← dist_eq_norm, d.conjugacy e hz]
  have hi := t.cylinder_subset e (d.success_in e hz)
  have ho := d.action_in e hz
  let z' := f.action t.grid e z
  refine (dist_triangle _ z.1 _).trans (add_le_add ?_ ?_)
  · exact (dist_triangle _ z'.1 _).trans (add_le_add
      ((le_max_left _ _).trans (d.ordinary.close e z' ho))
      ((le_max_left _ _).trans (d.close e _ hz)))
  · rw [dist_comm]
    exact (le_max_left _ _).trans (d.ordinary.close e z hi)

lemma destination :
    t.grid.index (f.passage e y).2 =
    t.grid.perm t.circuit (t.bus e (f.cell t.grid e y).1) (t.grid.index y.2) := by
  obtain ⟨z, hz, rfl⟩ := hy
  have hi := t.cylinder_subset e (d.success_in e hz)
  rw [d.ordinary.inverse e hi]
  exact d.destination e z hz

end ordinary

/-! ## Seats at probe and output -/

namespace Running

variable {M} (h : M.Running l q x)
include h

local notation "L" => (fun i => Query.L (q i))
local notation "p" => (fun i => label (q i) (x i))
local notation "inp" => (fun i => Prod.fst (x i))
local notation "subm" => (fun i => submit (q i) (p i))
local notation "upk" => (fun i => Enc.unpack (Query.enc (q i) (p i)))

lemma eligible : ∀ᶠ i in l, x i ∈ (q i).eligible :=
  h.success.mono fun _ hi => hi.1

lemma travel : Travel l (fun i => atSeat (q i) (x i) (inp i)) :=
  travel_input h.qry h.eligible

lemma travel' {c : α → Seat P.D.p P.D.d} (hc : Tiny l L (fun i => c i - inp i)) :
    Travel l (fun i => atSeat (q i) (x i) (c i)) :=
  ⟨h.travel.toBatch, h.travel.energy, h.travel.angular,
    (hc.scale (P.sep_a_L.comp_tendsto h.qry).subscale).trans h.travel.seat⟩

/-- Unpacking after tiny base recoil keeps us on seats.
Indeed, the angular coordinate in `unbase` is *exact*. -/
lemma recoil {y : α → P.D.Box}
    (move : Tiny l L (fun i => (y i).1 - (subm i (x i)).1))
    (ang : ∀ᶠ i in l, P.D.J (L i)⁻¹ (y i).1 = P.D.J (L i)⁻¹ (subm i (x i)).1) :
    Tiny l L (fun i => (upk i (y i)).1 - inp i) ∧
    ∀ᶠ i in l, subm i (upk i (y i)) = y i := by
  obtain ⟨d, hs⟩ := M.ready.shift h.travel move
  refine ⟨d.snd, ?_⟩
  filter_upwards [hs, M.angular h.travel, ang] with i hi hj ha
  let r := (q i).enc (p i)
  have clean : (r.unbase (y i).1).1 = (q i).ang :=
    (congrArg ((L i)⁻¹ • ·) (ha.trans hj)).trans
      (inv_smul_smul₀ (q i).L_pos.ne' (q i).ang)
  change r.base (r.unbase (y i).1).1 (upk i (y i)).1 = _ at hi
  rw [clean] at hi
  exact Prod.ext hi rfl

lemma work : ∀ᶠ i in l, M.Works (q i) (p i) :=
  (h.qry.eventually M.works).mono fun _ hi => hi _ (mem_range_self _)

-- Here and below, when applying generic processor lemmas,
-- block expected-type propagation with `(: _)` for performance.
lemma probe_aux :
    Tiny l L (fun i => M.probe (q i) (x i) - inp i) ∧
    ∀ᶠ i in l, let y := M.cell (q i) (x i); subm i (upk i y) = y := by
  refine h.recoil (y := fun i => M.cell (q i) (x i)) ?_ ?_
  · refine (tiny_gap.comp_tendsto h.qry).of_le ?_
    filter_upwards [h.work, h.success] with i d s
    exact (cell_move d.digital s.2 : _)
  · filter_upwards [h.work, h.success] with i d s
    exact d.digital.cell.angular _ _ (d.digital.domain_subset _ s.2)

lemma exec_aux :
    Tiny l L (fun i => (M.engine.exec (q i) (x i)).1 - inp i) ∧
    ∀ᶠ i in l, subm i (M.engine.exec (q i) (x i)) = M.out (q i) (x i) := by
  refine h.recoil (y := fun i => M.out (q i) (x i)) ?_ ?_
  · refine (((tiny_gap.add (tiny_hi P 8000)).add tiny_gap).comp_tendsto h.qry).of_le ?_
    filter_upwards [h.work, h.success] with i d s
    exact (pass_move d.digital s.2 : _)
  · filter_upwards [h.work, h.success] with i d s
    exact d.digital.angular _ _ s.2

lemma probe_drift : Tiny l L (fun i => M.probe (q i) (x i) - inp i) :=
  h.probe_aux.1

lemma drift : Tiny l L (fun i => (M.engine.exec (q i) (x i)).1 - inp i) :=
  h.exec_aux.1

/-- Fundamental link to the observer: the actual bus is reading
a legitimate seat (the probe). -/
lemma probed :
    ∀ᶠ i in l,
      signal (atSeat (q i) (x i) (M.probe (q i) (x i))) = M.engine.bus (q i) (x i) :=
  h.probe_aux.2.mono fun i hi =>
    congrArg ((M.goal (q i) (p i)).bus (q i).e) (congrArg Prod.fst hi)

lemma operand :
    ∀ᶠ i in l, (code ((q i).setting (x i), M.engine.bus (q i) (x i))).size ≤ (q i).n ^ 4 := by
  filter_upwards [h.work, h.probed, M.near (h.travel' h.probe_drift)] with i d hp hn
  rw [← hp]
  exact d.operand _ hn.decode

/-- Dither drift doesn't change the panel, by the cut guard. -/
lemma same_panel :
    ∀ᶠ i in l, label (q i) (M.engine.exec (q i) (x i)) = p i := by
  let ζ (t : Tile P.D) := t.1.gr.zeta
  let diff (i : α) := ζ (M.engine.exec (q i) (x i)) - ζ (x i)
  have hd : Tiny l L diff := h.drift.fst.fst.snd.snd
  have step : ∀ᶠ i in l, |diff i| < (L i)⁻¹ := by
    growth [hd, show Tendsto L l atTop from P.tendsto_L.comp h.qry]
  filter_upwards [step, h.qry.eventually M.screen.cuts, h.eligible] with i hi c he
  exact (c.panel (he.2.2.2.2.cell_eq ((abs_sub_comm ..).trans_lt hi))).symm

end Running

/-! ## Execution -/

lemma raw_state {t : P.Query} {p} {u} (side : Bool) (hu : label t u = p) :
    t.state side u = toPhysical t.V t.sign
      ((t.charts p).emb side t.setup.w t.e (submit t p u)) := by
  rw [t.state_of_panel side hu, Enc.state, t.embed_eq]
  rfl

lemma stint {t : P.Query} {p} {u v : Tile P.D} (hu : label t u = p) (hv : label t v = p)
    (lab : 10 * t.L ^ (1000 * t.k.A) ≤ t.labor)
    (hp : (M.goal t p).passes t.e (submit t p u) (submit t p v)) :
    Stint P.m t.V t.labor true (t.state false u) (t.state true v) := by
  rw [raw_state false hu, raw_state true hv]
  refine (M.loaded.stint t ?_).mono t.V_pos lab
  rw [← P.setup_m t.site]
  exact hp

lemma Running.record {M : Shop P} (h : M.Running l q x) :
    ∀ᶠ i in l, M.Exit (q i) (label (q i) (x i)) (x i) := by
  filter_upwards [h.work, h.success, h.exec_aux.2, h.same_panel,
    M.regular (h.travel' h.drift), h.operand,
    h.qry.eventually (labor_budget P), h.qry.eventually M.backstage.perform]
    with i w hs agree panel reg operand lab perf
  have d := w.digital
  exact {
    regular := reg
    agree := agree
    exec := {
      eligible := hs.1
      panel := panel
      stint := M.stint rfl panel lab (by rw [agree]; exact d.passed _ _ hs.2)
      operand := operand
      program := (perf _ (mem_range_self _)).prog
      input := input_box hs.1
      output := (d.passage_in _ hs.2).2
      destination := (destination d hs.2 : _)
    }
  }

theorem exit :
    ∀ᶠ t in P.queries, ∀ y ∈ M.engine.success t, M.Exit t (label t y) y := by
  have h : M.Running (wide P.queries M.engine.success) Prod.fst Prod.snd :=
    ⟨wide_fst, wide_mem⟩
  exact eventually_wide.mp h.record

theorem digital :
    ∀ᶠ t in P.queries, ∀ p ∈ range t.panel, Digital (M.goal t p) (M.proc t p) :=
  M.works.mono fun _ h p hp => (h p hp).digital

end Families

/-! ## Step flux

Here we fix a query. Use a panel label as a two-way tag for the
flux transport. On such a patch we chart to processor coordinates,
carry by the installation, then chart back; and the label has been
preserved. The tag runs over a small finite list, easily cheap
enough when paying for flux losses.
-/

open MeasureTheory
open scoped ENNReal Topology FastVolume

lemma bi_near {E F : Type} [FastBox E] [FastBox F]
    {f : E → F} {g} {x} (h : BiAnalyticAt f g x) :
    ∀ᶠ y in 𝓝 x, BiAnalyticAt f g y := by
  have hc := h.analytic.continuousAt
  filter_upwards [h.analytic.eventually_analyticAt,
    hc.eventually h.analytic_inv.eventually_analyticAt,
    h.left.eventuallyEq_nhds, hc.eventually h.right.eventuallyEq_nhds]
  exact fun _ => BiAnalyticAt.mk

lemma open_regular {D : Dim} (r : Enc D) (e a) :
    IsOpen {c | r.RegularAt e a c} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro c (hc : r.RegularAt e a c)
  have t := (tendsto_const_nhds (x := a) (f := 𝓝 c)).prodMk_nhds tendsto_id
  have b := hc.base.analytic.continuousAt.tendsto.comp t
  filter_upwards [t.eventually (bi_near hc.base),
    b.eventually (hc.analytic.continuousAt.eventually (lt_mem_nhds hc.pos)),
    b.eventually hc.analytic.eventually_analyticAt]
  exact fun _ => Enc.RegularAt.mk

variable (q : P.Query) (p : Panel P.D)

lemma eligible_ms : MeasurableSet q.eligible :=
  (((Gr.isCompact_box _).measurableSet.preimage measurable_fst.fst.fst).inter
    ((measurableSet_le measurable_fst.fst.snd.norm measurable_const).inter
      ((measurableSet_le measurable_fst.snd.norm measurable_const).inter
        ((measurableSet_le measurable_snd.norm measurable_const).inter
          ((Predict.isClosed_clear _ _).measurableSet.preimage measurable_fst.fst.fst.snd.snd)))))

def listed (i : ℕ) := q.panel (Function.invFun (Predict.cell q.cuts) i)

lemma select_panel (c : CutOK q) (ζ) :
    listed q (Predict.cell q.cuts ζ) = q.panel ζ :=
  c.panel (Function.invFun_eq ⟨_, rfl⟩)

lemma cover (c : CutOK q) (x) :
    ∃ i : Fin (q.n ^ 2 + 1), label q x = listed q i :=
  ⟨⟨_, Nat.lt_succ_of_le ((Predict.cell_le ..).trans c.card)⟩, (select_panel q c _).symm⟩

lemma panel_ms (c : CutOK q) : MeasurableSet {ζ | q.panel ζ = p} := by
  simp only [← select_panel q c]
  exact (show MeasurableSet {i | listed q i = p} from .of_discrete).preimage
    (Predict.measurable_cell _)

def sheet : Set (Seat P.D.p P.D.d) :=
  {c | q.panel c.gr.zeta = p ∧ (q.enc p).RegularAt q.e q.ang c}

def patch : Set (Tile P.D) := sheet q p ×ˢ univ

def charge := ENNReal.ofReal (q.enc p).rate

lemma charge_le_one : charge q p ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (Enc.rate_le_one q.one_le_V)

/-- Processor flux at this joint, modulated by conversion to physical units. -/
def fiber := charge q p • (M.goal q p).flux q.e (some (q.L • q.ang))

lemma fiber_eq : M.fiber q p = charge q p • (q.enc p).rawFlux q.e q.ang := by
  rw [Enc.rawFlux, q.action_eq]
  rfl

lemma carries_submit (c : CutOK q) :
    Carries q.flux (M.fiber q p) (submit q p) (patch q p) := by
  rw [fiber_eq]
  have ms : MeasurableSet (sheet q p) :=
    ((panel_ms q p c).preimage measurable_fst.fst.snd.snd).inter
      (open_regular _ _ _).measurableSet
  have h := Enc.carries_pack (r := q.enc p) q.L_pos q.V_pos.le ms fun _ h => h.2
  exact h.congr_measure (q.flux_of_panel h.measurableSet fun _ h => h.1.1).symm rfl

lemma chart_back : LeftInvOn (q.enc p).unpack (submit q p) (patch q p) :=
  fun x h => h.1.2.unpack_pack x.2

def slice := q.eligible ∩ {x | label q x = p}

def piece := slice q p ∩ submit q p ⁻¹' M.domain q p

lemma slice_ms (c : CutOK q) : MeasurableSet (slice q p) :=
  (eligible_ms q).inter ((panel_ms q p c).preimage measurable_fst.fst.fst.snd.snd)

lemma piece_iff {x} :
    x ∈ M.piece q p ↔ x ∈ M.engine.success q ∧ label q x = p := by
  constructor
  · rintro ⟨⟨he, hp : label q x = p⟩, hm⟩
    subst p
    exact ⟨⟨he, hm⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨h.1, rfl⟩, h.2⟩

structure SiteOK : Prop where
  cut : CutOK q
  digital : ∀ p ∈ range q.panel, Digital (M.goal q p) (M.proc q p)
  entry (x) : x ∈ q.eligible → M.Entry q (label q x) x
  exit (x) : x ∈ M.engine.success q → M.Exit q (label q x) x

namespace SiteOK

variable {M q p} (h : M.SiteOK q)
include h

lemma slice_entry {x} (hx : x ∈ slice q p) : M.Entry q p x :=
  (show label q x = p from hx.2) ▸ h.entry x hx.1

lemma carries_slice :
    Carries q.flux (M.fiber q p) (submit q p) (slice q p) :=
  (M.carries_submit q p h.cut).mono (slice_ms q p h.cut) fun _ hx =>
    ⟨⟨hx.2, (h.slice_entry hx).regular⟩, trivial⟩

/-- The output can go through the same panel chart.
This uses both preservation of the label and recovery of the
packed passage output by the forward chart. -/
lemma through :
    MapsTo (M.pass q p ∘ submit q p) (M.piece q p) (submit q p '' patch q p) := by
  intro x hx
  obtain ⟨hs, rfl⟩ := (M.piece_iff q p).mp hx
  have z := h.exit x hs
  exact ⟨_, ⟨⟨z.exec.panel, z.regular⟩, trivial⟩, z.agree⟩

/-- On the success set with fixed panel, `engine.exec`
is just chart, processor passage on its success domain, and chart back.
Therefore it carries flux as desired. -/
lemma carries_piece (hp : p ∈ range q.panel) :
    Carries q.flux q.flux (M.engine.exec q) (M.piece q p) := by
  have pc : Carries (M.fiber q p) (M.fiber q p) (M.pass q p) (M.domain q p) :=
    ((h.digital p hp).passage_carries _ _).smul _
  have inv := (M.carries_submit q p h.cut).symm (chart_back q p)
  refine (inv.comp (pc.comp_inter h.carries_slice) h.through).congr ?_
  intro x hx
  obtain rfl : label q x = p := hx.1.2
  rfl

lemma injective : InjOn (M.engine.exec q) (M.engine.success q) := by
  intro x hx y hy e
  have lab : label q y = label q x :=
    ((h.exit y hy).exec.panel.symm.trans (congrArg (label q) e.symm)).trans
      (h.exit x hx).exec.panel
  exact (h.carries_piece (p := label q x) (mem_range_self _)).injOn
    ((M.piece_iff ..).mpr ⟨hx, rfl⟩) ((M.piece_iff ..).mpr ⟨hy, lab⟩) e

lemma success :
    M.engine.success q = ⋃ i : Fin (q.n ^ 2 + 1), M.piece q (listed q i) := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun _ _ hx =>
    ((M.piece_iff ..).mp hx).1)
  obtain ⟨i, hi⟩ := cover q h.cut x
  exact mem_iUnion.mpr ⟨i, (M.piece_iff ..).mpr ⟨hx, hi⟩⟩

lemma carries : Carries q.flux q.flux (M.engine.exec q) (M.engine.success q) := by
  rw [h.success]
  refine Carries.iUnion (fun i => h.carries_piece (mem_range_self _)) ?_
  rw [← h.success]
  exact h.injective

/-- Loss among requests in this panel. -/
lemma slice_loss (hp : p ∈ range q.panel) :
    q.flux (slice q p \ M.piece q p) ≤ ENNReal.ofReal (q.L ^ (-q.k.PM)) := by
  rw [← h.carries_slice.measure_image_of_subset sdiff_subset,
    fiber, Measure.smul_apply, smul_eq_mul]
  refine (mul_le_of_le_one_left' (charge_le_one q p)).trans ?_
  refine (measure_mono ?_).trans ((h.digital p hp).omitted_domain _ _)
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  exact ⟨(h.slice_entry hx).region, fun hb => hx' ⟨hx, hb⟩⟩

lemma loss (ok : ((q.n : ℝ) ^ 2 + 1) * q.L ^ (-q.k.PM) ≤ q.L⁻¹) :
    q.flux (q.eligible \ M.engine.success q) ≤ ENNReal.ofReal q.L⁻¹ := by
  have cover_bad : q.eligible \ M.engine.success q ⊆ ⋃ i : Fin (q.n ^ 2 + 1),
      slice q (listed q i) \ M.piece q (listed q i) := by
    intro x hx
    obtain ⟨i, hi⟩ := cover q h.cut x
    exact mem_iUnion.mpr ⟨i, ⟨hx.1, hi⟩, fun hb => hx.2 ((M.piece_iff ..).mp hb).1⟩
  refine ((measure_mono cover_bad).trans (measure_iUnion_fintype_le _ _)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ (fun _ _ => h.slice_loss (mem_range_self _))).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  exact ENNReal.ofReal_le_ofReal ok

end SiteOK

theorem step : ∀ᶠ t in P.queries, M.engine.Step t := by
  filter_upwards [M.screen.cuts, M.digital, M.entry, M.exit, loss_budget P]
    with t cut d en ex budget
  have h : M.SiteOK t := ⟨cut, d, en, ex⟩
  exact ⟨h.carries, h.loss budget, fun x hx => (ex x hx).exec⟩

/-! ## Assembly -/

theorem valid : M.engine.Valid where
  virtual := M.installed.mono fun _ hk => hk.virtual
  step := M.step
  drift _ _ _ _ h s := Running.drift ⟨h, s⟩
  read := by
    intro α S t x listen here hn success can setting bus
    have run : M.Running S.l t x := ⟨here.query, success⟩
    have reads := M.observe here hn (run.travel' run.probe_drift) setting
      (bus.congr (run.probed.mono fun _ e => e.symm)) run.probe_drift run.eligible listen can
    refine ⟨reads _ ?_, reads _ run.drift⟩
    simp only [sub_self]
    exact Tiny.zero

end Digi.Shop

/-- Digital processor passages and observations at the encounters. -/
public theorem digitalStage (P : Problem) (inst : P.Installed)
    (layouts : P.Layouts) (legible : P.Legible) (screen : P.ScreenOK)
    (backstage : P.Backstage) (input : P.GoodInput) (loaded : P.Loaded)
    (ready : P.ReadyDigital) :
    P.GoodDigital := by
  obtain ⟨V⟩ := Digi.nonempty_venue inst layouts legible screen backstage input loaded ready
  obtain ⟨M⟩ := V.shop
  unfold GoodDigital
  rw [engine]
  exact select_spec ⟨_, M.valid⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Seating
