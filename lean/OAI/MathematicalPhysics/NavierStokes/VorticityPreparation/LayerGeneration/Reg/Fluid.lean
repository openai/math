module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RegAPI
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Reg.Symbol
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import OAI.Analysis.VectorCalculus.Identities


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Reg

open VortexLayer Phys
open Set Filter Metric
open scoped FastVector Topology ContDiff

/-! ## Core packet estimates in one fluid -/

section

/-! ### Data at the frozen time -/

variable {g : Grid}

/-- A pool and plot (physical and graph fields) to read on the grid,
with course specifying nominal costs. -/
structure Fluid (g : Grid) where
  pool : Pool
  plot : Plot
  c : Course

namespace Fluid

variable (f : Fluid g)

abbrev m (u : ℝ) := f.pool.m u g.t
abbrev w (u : ℝ) := f.pool.w u g.t
abbrev ℓ (u : ℝ) := f.plot.ℓ u g.t
abbrev gs (u : ℝ) := f.plot.gs u g.t
abbrev dm (u : ℝ) := dParam f.pool.m u g.t
abbrev dw (u : ℝ) := dParam f.pool.w u g.t
abbrev dℓ (u : ℝ) := dParam f.plot.ℓ u g.t

def data (u : ℝ) (y : R3) : State := (f.gs u y, dParam f.plot.gs u g.t y)
/-- Scaled graph state and its variation; the argument to core symbols. -/
def state (u : ℝ) (y : R3) := g.c⁻¹ • f.data u y

def eval {E : Type} (σ : R3 → State → E) (u : ℝ) (y : R3) := σ y (f.state u y)

/-- Core registration packet on labels. -/
def leaf (u : ℝ) := f.eval g.sym u
/-- Core packet in physical reference space. -/
def core (u : ℝ) := g.chart.push g.period g.t (f.leaf u)

/-- Hypotheses to assemble the packet. Flexible `A` for crude or endpoint jet costs.
Local kinematic hypotheses, budgets for data estimates, ambient chart/grid. -/
structure Wet (u : ℝ) (n : ℕ) (A : ℝ) : Prop where
  grid : g.Good
  high : 10 ≤ n
  jet_order : n ≤ f.c.k
  capital : g.cash 178000 ≤ A

  turn : f.c.turns u
  interior : |u| < f.c.r
  read {v} : f.c.hits v → f.plot.Reads g.q f.pool v g.t g.lit
  state_per {v} : f.c.hits v → ZPer g.per (f.gs v)

  mShot : Shot f.c f.pool.m g.t univ
  wShot : Shot f.c f.pool.w g.t univ
  ℓShot : Shot f.c f.plot.ℓ g.t univ
  stateShot : Shot f.c f.plot.gs g.t g.lit

  m_per : IsPer g.period (f.m u)
  w_per : IsPer g.period (f.w u)
  dm_per : IsPer g.period (f.dm u)
  dw_per : IsPer g.period (f.dw u)
  curl_eq : curl (f.m u) = f.w u
  dcurl_eq : curl (f.dm u) = f.dw u

  base {v} : f.c.hits v → ∀ y ∈ g.lit, ‖(f.state v y).1‖ ≤ (g.cash 130000)⁻¹
  paid : ∀ y ∈ g.warm, ‖f.data u y‖ ≤ g.cash 178000
  jet : DJetOn n g.δ (f.data u) g.warm (A ^ 2)

/-! ### Constructing the hypotheses -/

lemma wet
    {u n A I J H}
    (grid : g.Good) (high : 10 ≤ n) (order : n ≤ f.c.k)
    (capital : g.cash 178000 ≤ A) (turn : f.c.turns u) (inside : |u| < f.c.r)
    (hi : g.t ∈ I) (hj : g.t ∈ J)
    (flows : f.pool.Flows f.c g.period I)
    (works : f.plot.Works g.q f.pool f.c g.period H J g.lit)
    {C : ℝ} (small : f.plot.Small f.c J g.lit C)
    (cost : C ≤ g.c / g.cash 130000)
    (paid : ∀ y ∈ g.warm, ‖f.data u y‖ ≤ g.cash 178000)
    (jet : DJetOn n g.δ (f.data u) g.warm (A ^ 2)) :
    f.Wet u n A :=
  ⟨grid, high, order, capital, turn, inside,
    fun hv => works.reads _ hj _ hv, fun hv => works.periodic _ hj _ hv,
    flows.impulse.shot _ hi, flows.vort.shot _ hi, works.lon.shot _ hj, works.gs _ hj,
    (flows.impulse.reg _ turn.1).per _ hi, (flows.vort.reg _ turn.1).per _ hi,
    (flows.impulse.tan _ turn).per _ hi, (flows.vort.tan _ turn).per _ hi,
    flows.curl_m _ turn.1 _ hi, flows.curl_var _ turn _ hi, by
      intro v hv y hy
      change ‖g.c⁻¹ • f.plot.gs v g.t y‖ ≤ _
      rw [norm_smul]
      payfund [small _ hv _ hj _ hy, cost, grid.deep],
    paid, jet⟩

end Fluid

/-- Checkpoint, chart U. -/
def warmUp (d : Rigging) (k : ℕ) (v : Tape) : Fluid (early d) :=
  ⟨v.toPool, v.slowU, head d.p k⟩

/-- Deep comparison, chart T, viscous side. -/
def visc (d : Rigging) (k : ℕ) (v : Tape) (t : ℝ) : Fluid (late d t) :=
  ⟨v.toPool, v.slowT, complete d.p k⟩

/-- Deep comparison, Euler side. -/
def ideal (d : Rigging) (k : ℕ) (e : Rival) (t : ℝ) : Fluid (late d t) :=
  ⟨e.toPool, e.plot, euler d.p k⟩

structure Setup (d : Rigging) : Prop where
  ok : d.OK
  fee : Allow d.p

namespace Setup

variable {d : Rigging} {k : ℕ} {v : Tape} {e : Rival} {s : Scan} {t u : ℝ} (h : Setup d)
include h

/-- At the checkpoint: `Paid` values and *crude* jet inputs. -/
lemma warm_wet {a} (hv : v.Early d s k a) (hp : Paid d v.slowU) (hu : |u| ≤ 0.80) :
    (warmUp d k v).Wet u (crudeOrder k) (d.p.tierBudget 269000) := by
  have hi : d.b ∈ Icc release d.b := ⟨h.ok.rb, le_rfl⟩
  have hj : d.b ∈ Icc d.g d.b := ⟨h.ok.gb, le_rfl⟩
  have hu' : |u| < 0.85 := hu.trans_lt (by norm_num)
  have ht : (head d.p k).turns u := ⟨hu'.le, by simp [head]⟩
  have grid := early_good h.ok h.fee

  refine Fluid.wet _ grid (by unfold crudeOrder; omega) le_rfl ?_ ht hu' hi hj
    hv.flows hv.slowU.works hv.slowU.size ?_ ?_ ?_
  · change d.p.tierBudget 178000 ≤ _
    payfund []
  · change _ ≤ (d.R d.b) ^ (0.05 : ℝ) / d.p.tierBudget 130000
    payfund [h.ok.r_at_b.1]
  · intro y hy
    exact (hp u hu y hy).1.trans (show _ ≤ d.p.tierBudget 178000 by payfund [])
  · intro y hy
    let m := vertScale (early d).δ
    have hm : ‖m‖ * 1 ≤ 1 := by
      rw [mul_one]
      exact (norm_vertScale_le _).trans (by payfund [grid.deep])
    have j := hv.slowU.works.gs _ hj
    have jy := Grid.lit_of_warm hy
    have jj := ((j.base _ ht.1 y jy).prodMk (j.tan _ ht y jy))
    rw [show y = y + m 0 by simp] at jj
    exact (jj.pull m hm).weaken (show d.p.tierBudget 269000 + d.p.tierBudget 269000 ≤ _ by payfund [])

private lemma wet_of_bound (f : Fluid (late d t)) (ht : t ∈ d.plan.deep)
    (hb : Bounds d k f.plot u t) (hk : f.c.k = crudeOrder k)
    (hu : f.c.turns u) (hint : |u| < f.c.r)
    {I J} (hi : t ∈ I) (hj : t ∈ J)
    (flows : f.pool.Flows f.c d.L I)
    (works : f.plot.Works d.slowT f.pool f.c d.L d.H J d.litT)
    (small : f.plot.Small f.c J d.litT (d.p.tierBudget 176000)) :
    f.Wet u (order k) (d.p.tierBudget 178000) := by
  have grid := late_good h.ok h.fee ht
  refine f.wet grid (by unfold order; omega)
    (by rw [hk]; unfold order crudeOrder; omega) le_rfl hu hint hi hj flows works small ?_ ?_ ?_
  · change (late d t).cash 176000 ≤ _
    payfund [grid.deep]
  · exact fun y hy => max_le (hb.base y hy).norm_le (hb.tan y hy).norm_le
  · exact fun y hy => ((hb.base y hy).prodMk (hb.tan y hy)).weaken (by payfund [])

/-- Deep comparison, using thin jet prices. -/
lemma visc_wet (hv : v.Late d s k) (ht : t ∈ d.plan.deep)
    (hu : |u| ≤ 0.7) (hb : Bounds d k v.slowT u t) :
    (visc d k v t).Wet u (order k) (d.p.tierBudget 178000) :=
  have hi : |u| < 0.75 := hu.trans_lt (by norm_num)
  h.wet_of_bound (I := Icc release d.f) (J := Icc d.b d.f) (visc d k v t) ht hb rfl
    ⟨hi.le, by simp [visc, complete]⟩ hi ⟨h.ok.rs.trans ht.1, ht.2⟩
    ⟨h.ok.b_s.trans ht.1, ht.2⟩ hv.flows hv.works hv.size

/-- Deep comparison, using thin jet prices. -/
lemma ideal_wet {q} (he : e.Good q d s k) (ht : t ∈ d.plan.deep)
    (hb : Bounds d k e.plot 0 t) :
    (ideal d k e t).Wet 0 (order k) (d.p.tierBudget 178000) :=
  have hi : |(0 : ℝ)| < 1 := by norm_num
  h.wet_of_bound (ideal d k e t) ht hb rfl ⟨hi.le, fun _ => rfl⟩ hi ht ht
    he.flows he.works he.size

end Setup

/-! ### Transfer label jets -/

namespace Grid

def shrink (g : Grid) := vertScale (g.δ / g.v)

lemma Good.shrink_norm (h : g.Good) : ‖g.shrink‖ ≤ 1 :=
  (norm_vertScale_le _).trans (by payfund [h.deep, h.high])

lemma Good.shrink_eq (h : g.Good) (y z : R3) :
    g.atZ y (g.shrink z) = y + vertScale g.δ z := by
  rw [atZ, S, shrink, vertScale_comp_apply, mul_div_cancel₀ _ h.vpos.ne']

lemma Good.label (h : g.Good) {x : R3} (hx : 0.81 ≤ g.fire x) :
    ∃ y, g.chart.LabelAt g.period g.t x y ∧ g.fire x = g.b.hot y ∧ 0.81 ≤ g.b.hot y := by
  obtain ⟨y, hy⟩ := h.deck.fire_label ((show (0 : ℝ) < 0.81 by norm_num).trans_le hx)
  have he := h.deck.fire_eq h.time hy
  exact ⟨y, hy, he, hx.trans he.le⟩

lemma warm_of {y : R3} (h : 0.81 ≤ g.b.hot y) : y ∈ g.warm :=
  (show (0.80 : ℝ) ≤ 0.81 by norm_num).trans h

/-- Working radius. -/
def scale (g : Grid) (A : ℝ) := (g.V * A ^ 6)⁻¹

attribute [trop_rule] scale.eq_1

end Grid

namespace Fluid.Wet

variable {f : Fluid g} {u : ℝ} {n : ℕ} {A : ℝ} (h : f.Wet u n A)
include h

lemma small {y} (hy : y ∈ g.warm) : ‖f.state u y‖ ≤ (g.cash 130000)⁻¹ := by
  rw [state, norm_smul]
  payfund [h.paid y hy, h.grid.deep]

lemma near : ∀ᶠ v in 𝓝 u, f.c.hits v :=
  (continuous_abs.continuousAt.eventually (gt_mem_nhds h.interior)).mono fun _ hv =>
    le_of_lt hv

lemma periodic : ZPer g.per (f.state u) := by
  intro y
  have he : (fun v => f.gs v (y + g.per • ez)) =ᶠ[𝓝 u] fun v => f.gs v y :=
    h.near.mono fun _ hv => h.state_per hv y
  unfold state data
  rw [h.state_per h.turn.1 y]
  exact congrArg (fun a => g.c⁻¹ • (f.gs u y, a)) he.deriv_eq

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ : R3 → State → E}

lemma eval_per (hs : g.Symbol σ) : ZPer g.per (f.eval σ u) := by
  intro y
  rw [eval, eval, hs.per y, h.periodic y]

/-- Jets in thin label units δ. -/
lemma eval_jet (hs : g.Symbol σ) (y : R3) :
    JetBoundAt n 2 (A ^ 4)⁻¹ (fun z => f.eval σ u (y + vertScale g.δ z)) 0 (g.cash 130000) := by
  by_cases hy : g.b.hot y < 0.805
  · have he : Tendsto (fun z => y + vertScale g.δ z) (𝓝 0) (𝓝 y) := by
      simpa using! ((continuous_const (y := y)).add (vertScale g.δ).continuous).tendsto 0
    refine (JetBoundAt.zero.weaken (by payfund [])).congr ?_
    filter_upwards [he.eventually (h.grid.isCold hy)] with z hz using hs.cold hz _
  · -- Stamp after thin-label inner map `m` (balanced input, normalized state pair).
    have hy' := mem_of_mem_nhds (h.grid.isWarm (le_of_not_gt hy))
    let m (z : R3) := (g.shrink z, f.state u (y + vertScale g.δ z))
    have jm : JetBoundAt n 2 1 m 0 (2 * A ^ 2) :=
      ((JetBoundAt.clm _).prodMk
        (((h.jet y hy').const_smul _).mono le_rfl (by norm_num) le_rfl)).weaken
        (by rw [map_zero, norm_zero]; payfund [h.capital, h.grid.deep, h.grid.shrink_norm])
    have jo := hs.stamp y _ (h.small hy') n
    rw [← show m 0 = (0, f.state u y) by simp [m]] at jo
    refine (jo.comp' jm.smooth
      ((jm.taper (by payfund [h.capital]) (by payfund [h.capital])).trans
        (by payfund [h.capital]))).congr ?_
    exact Eventually.of_forall fun z => by simp [m, eval, Grid.tile, h.grid.shrink_eq]

/-! ### Push to physical space -/

lemma leaf_per : ZPer g.per (f.leaf u) := h.eval_per h.grid.symbol

lemma core_per : IsPer g.period (f.core u) :=
  h.grid.deck.fits.per_push h.grid.time h.leaf_per.descends

variable {x y : R3}

lemma core_label (hx : g.chart.LabelAt g.period g.t x y) :
    f.core u x = f.leaf u y :=
  h.grid.deck.fits.push_labelAt h.grid.time h.leaf_per.descends hx

lemma core_F (hy : y ∈ g.chart.dom) :
    f.core u (g.F y) = f.leaf u y :=
  h.core_label (Chart.labelAt_self _ _ hy)

lemma cold (hx : g.fire x < 0.81) : f.core u x = 0 := by
  by_cases he : ∃ y, g.chart.LabelAt g.period g.t x y
  · obtain ⟨y, hy⟩ := he
    rw [h.core_label hy]
    apply h.grid.sym_cold
    exact (h.grid.deck.fire_eq h.grid.time hy).ge.trans_lt hx
  · exact dite_eq_right he

lemma cold_germ (hx : g.fire x < 0.81) : f.core u =ᶠ[𝓝 x] 0 :=
  (h.grid.fire_cont.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ => h.cold

/-- Jets globally in (1/cheap) × 1/V physical units (or cruder, depending on `A`). -/
lemma core_jet (x : R3) :
    JetBoundAt n 2 (g.scale A) (f.core u) x (g.cash 130000) := by
  by_cases cold : g.fire x < 0.81
  · exact (JetBoundAt.zero.weaken (by payfund [])).congr (h.cold_germ cold)
  obtain ⟨y, hy, -⟩ := h.grid.label (le_of_not_gt cold)
  let m := g.R • vertScale (g.v / g.δ)
  have hm : ‖m‖ ≤ g.V := by
    rw [show ‖m‖ = ‖g.R‖ * ‖vertScale (g.v / g.δ)‖ from norm_smul ..]
    payfund [h.grid.deep, h.grid.high, norm_vertScale_le (g.v / g.δ)]
  have j : JetBoundAt n 2 (g.V * A ^ 5)⁻¹ (fun z => f.leaf u (y + g.chart.ax g.t z)) 0
      (g.cash 130000) := by
    have jl := h.eval_jet h.grid.symbol y
    rw [← m.map_zero] at jl
    refine (jl.precomp m (by payfund [hm, h.capital])).congr ?_
    exact Eventually.of_forall fun z => by
      dsimp only [m]
      rw [smul_apply, map_smul, vertScale_comp_apply,
        mul_div_cancel₀ _ h.grid.δpos.ne']
      rfl
  refine (h.grid.deck.fits.jet_push h.grid.deck.chart h.grid.time
    h.leaf_per.descends hy le_rfl ?_ ?_ j).shrink ?_
  all_goals payfund [h.capital]

lemma core_contDiff : ContDiff ℝ n (f.core u) :=
  contDiff_iff_contDiffAt.mpr fun x => (h.core_jet x).smooth

/-- Pointwise budget from vanishing symbol at zero. Useful e.g. for reset
(special prices off the target). -/
lemma leaf_cost {y : R3} (hy : y ∈ g.warm) :
    ‖f.leaf u y‖ ≤ g.cash 131000 * ‖f.data u y‖ / g.c := by
  have l := h.grid.sym_stamp.lip (by payfund []) y (h.small hy)
    (b := 0) (by rw [norm_zero]; payfund [])
  rw [h.grid.sym_zero, sub_zero, sub_zero] at l
  apply l.trans
  rw [state, norm_smul]
  payfund [h.grid.deep]

lemma cost (x : R3) : ‖f.core u x‖ ≤ g.cash 178100 / g.c := by
  by_cases hx : g.fire x < 0.81
  · rw [h.cold hx, norm_zero]; payfund [h.grid.deep]
  obtain ⟨y, hy, _, hot⟩ := h.grid.label (le_of_not_gt hx)
  rw [h.core_label hy]
  have hw := Grid.warm_of hot
  exact (h.leaf_cost hw).trans (by payfund [h.grid.deep, h.paid y hw])

lemma tiny (x : R3) : ‖f.core u x‖ ≤ (g.cash 179900)⁻¹ :=
  (h.cost x).trans (by payfund [h.grid.deep])

/-- Sup-level comparison. Also the sharper rate for the base part,
since it depends only on the graph state (not its variation). -/
lemma compare {f' : Fluid g} (h' : f'.Wet u n A) {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (pair : ∀ y ∈ g.warm,
      ‖f.data u y - f'.data u y‖ ≤ D ∧ ‖(f.data u y).1 - (f'.data u y).1‖ ≤ B)
    (x : R3) :
    ‖f.core u x - f'.core u x‖ ≤ g.cash 131000 * D / g.c ∧
      ‖Pack.base (f.core u x) - Pack.base (f'.core u x)‖ ≤ g.cash 131000 * B / g.c := by
  by_cases hx : g.fire x < 0.81
  · rw [h.cold hx, h'.cold hx, sub_self, sub_self, norm_zero, norm_zero]
    constructor <;> payfund [h.grid.deep, hD, hB]
  obtain ⟨y, hy, _, hot⟩ := h.grid.label (le_of_not_gt hx)
  rw [h.core_label hy, h'.core_label hy]
  have hw := Grid.warm_of hot
  constructor
  · refine (h.grid.sym_stamp.lip (by payfund []) y (h.small hw) (h'.small hw)).trans ?_
    rw [state, state, ← smul_sub, norm_smul]
    payfund [h.grid.deep, (pair y hw).1]
  · unfold leaf eval
    rw [g.base_fst y (f.state u y), g.base_fst y (f'.state u y), ← map_sub]
    have hh (f : Fluid g) (h : f.Wet u n A) :
        ‖((f.state u y).1, (0 : GS))‖ ≤ (g.cash 130000)⁻¹ := by
      simp
      exact (le_max_left ..).trans (h.small hw)
    refine (Pack.base.le _).trans
      ((h.grid.sym_stamp.lip (by payfund []) y (hh _ h) (hh _ h')).trans ?_)
    rw [Prod.mk_sub_mk, sub_zero, Prod.norm_mk]
    change _ * max ‖g.c⁻¹ • _ - g.c⁻¹ • _‖ _ ≤ _
    rw [← smul_sub, norm_smul, norm_zero]
    payfund [h.grid.deep, (pair y hw).2]

end Fluid.Wet

/-! ### Crude units and joint jets -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma norm_prodMap_le {m : E →L[ℝ] E} {n : F →L[ℝ] F} {A : ℝ}
    (hm : ‖m‖ ≤ A) (hn : ‖n‖ ≤ A) : ‖m.prodMap n‖ ≤ A := by
  have h : 0 ≤ A := (norm_nonneg _).trans hm
  refine ContinuousLinearMap.opNorm_le_bound _ h fun x => max_le
    ((m.le_opNorm _).trans (mul_le_mul hm (le_max_left ..) (norm_nonneg _) h))
    ((n.le_opNorm _).trans (mul_le_mul hn (le_max_right ..) (norm_nonneg _) h))

/-- Read the stamp in ordinary unshifted label coordinates at a power cost. -/
lemma Grid.Stamp.plain {C : ℝ} {f : R3 → E → F} (h : g.Stamp f C)
    (hg : g.Good) (hc : 0 < C) (k : ℕ) (y : R3) {a : E} (ha : ‖a‖ ≤ C⁻¹) :
    JetBoundAt k 2 (g.V ^ 3 * C)⁻¹ (Function.uncurry f) (y, a) C := by
  let m := (vertScale g.v⁻¹).prodMap (.id ℝ E)
  have hm : ‖m‖ ≤ g.V ^ 3 :=
    norm_prodMap_le ((norm_vertScale_le _).trans (by payfund [hg.deep, hg.high]))
      ((ContinuousLinearMap.norm_id_le).trans (by payfund []))
  have j := h y a ha k
  rw [show ((0 : R3), a) = (-(vertScale g.v⁻¹ y), 0) + m (y, a) by simp [m]] at j

  refine (j.pull m (by payfund [hc, hm])).congr ?_
  exact Eventually.of_forall fun ⟨z, b⟩ => by
    simp [Grid.tile, Grid.atZ, Grid.S, m, vertScale_cancel_inv hg.vpos.ne']

lemma joint_tan {k : ℕ} {f : Fam E} {u t A : ℝ} {y : R3}
    (j : JetBoundAt (k + 1) 1 1 (fun z : ℝ × R3 => f z.1 t z.2) (u, y) A) :
    JetBoundAt k 1 (1 / 2) (fun z : ℝ × R3 => dParam f z.1 t z.2) (u, y) (A * 2) := by
  let q : ℝ × R3 := (1, 0)
  have jd := (j.fderiv_half zero_lt_one le_rfl).clm_apply (JetBoundAt.const q)
  rw [show ‖q‖ = 1 by simp [q], Real.rpow_one, mul_one,
    show A / (1 / 2) = A * 2 by ring] at jd
  refine jd.congr ?_
  filter_upwards [j.smooth.eventually (by simp)] with ⟨v, x⟩ hj
  exact ((hj.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v
    ((hasDerivAt_id' v).prodMk (hasDerivAt_const v x))).deriv

/-- In viscous case include parameter derivatives (crude units). -/
lemma Fluid.Wet.joint {f : Fluid g} {u : ℝ} {n : ℕ} {A : ℝ}
    (h : f.Wet u n A) (hv : f.c.vis = true) (hc : f.c.A = g.cash 269000)
    {k : ℕ} (hk : k + 1 ≤ f.c.k) (y : R3) :
    JetBoundAt k 2 (g.cash 269020)⁻¹ (Function.uncurry f.leaf) (u, y) (g.cash 130000) := by
  by_cases hy : g.b.hot y < 0.805
  · refine (JetBoundAt.zero.weaken (by payfund [])).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (h.grid.isCold hy)] with z hz
    exact h.grid.sym_cold hz _
  have hy' := mem_of_mem_nhds (h.grid.isWarm (le_of_not_gt hy))
  have j := (h.stateShot.joint u hv h.turn.1 _ (Grid.lit_of_warm hy')).order hk
  rw [hc] at j
  -- Like eval_jet: stamp after inner map. Here feed both parameter and label,
  -- and read label in ordinary units (allowed to pay a power of V).
  let m (z : ℝ × R3) := (vertScale g.v⁻¹ (-y + z.2), f.state z.1 z.2)
  have idj : JetBoundAt k 2 (1 / 2) (fun z : ℝ × R3 => -(u, y) + z) (u, y) 1 :=
    JetBoundAt.id.shift.weaken (by simp; norm_num)
  have j₀ := j.mono (Nat.le_succ _) le_rfl (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  have pair := (j₀.prodMk (joint_tan j)).const_smul g.c⁻¹
  have jm : JetBoundAt k 2 (1 / 2) m (u, y) (g.cash 269010) :=
    ((idj.snd.map _).prodMk (pair.mono le_rfl (by norm_num) le_rfl)).weaken
      (by payfund [h.grid.deep, h.grid.high, norm_vertScale_le g.v⁻¹])
  have jo := h.grid.sym_stamp y _ (h.small hy') k
  rw [← show m (u, y) = (0, f.state u y) by simp [m]] at jo
  refine (jo.comp' jm.smooth
    ((jm.taper (by payfund []) (by payfund [])).trans (by payfund []))).congr ?_
  exact Eventually.of_forall fun z => by
    change g.sym _ _ = g.sym (y + vertScale g.v (vertScale g.v⁻¹ (-y + z.2))) _
    rw [vertScale_cancel_inv h.grid.vpos.ne', add_neg_cancel_left]

end

/-! ## Kinematics on labels -/

section

/-! ### Parameter slope at a moving label

Also used in the Euler case where we don't have joint C² regularity.
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev approach (u : ℝ) (x : R3) := 𝓝[≠] u ×ˢ 𝓝 x

abbrev quotient (f : ℝ → R3 → E) (u v : ℝ) (x : R3) :=
  (v - u)⁻¹ • (f v x - f u x)

/-- Parameter difference quotient converges even as the label moves nearby. -/
structure Track (u : ℝ) (x : R3) (f : ℝ → R3 → E) (a : E) : Prop where
  cont : ContinuousAt (f u) x
  lim : Tendsto (Function.uncurry (quotient f u)) (approach u x) (𝓝 a)

namespace Track
variable {u : ℝ} {x : R3} {f : ℝ → R3 → E} {a : E} (h : Track u x f a)

lemma step : Tendsto (fun z => z.1 - u) (approach u x) (𝓝 0) :=
  sub_self u ▸ (tendsto_fst.mono_right nhdsWithin_le_nhds).sub_const u

lemma ne : ∀ᶠ z in approach u x, z.1 ≠ u := tendsto_fst.eventually self_mem_nhdsWithin

include h

lemma near : Tendsto (Function.uncurry f) (approach u x) (𝓝 (f u x)) := by
  have ht := (step.smul h.lim).add (h.cont.tendsto.comp tendsto_snd)
  rw [zero_smul, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [ne] with z hz
  simp [Function.uncurry, quotient, smul_inv_smul₀ (sub_ne_zero.mpr hz)]

open Asymptotics in
lemma map {g : E → F} {L : E →L[ℝ] F} (hg : HasStrictFDerivAt g L (f u x)) :
    Track u x (fun v y => g (f v y)) (L a) := by
  refine ⟨hg.continuousAt.comp h.cont, ?_⟩
  let q := Function.uncurry (quotient f u)
  let r := Function.uncurry (quotient (fun v y => g (f v y)) u)
  -- Rescaled little-o (as in HasFDerivWithinAt.lim).
  have harg := h.near.prodMk_nhds (h.cont.tendsto.comp tendsto_snd)
  have ho : (fun z => r z - L (q z)) =o[ℝ; approach u x] q := by
    simpa [q, r, Function.uncurry, quotient, ← smul_sub] using!
      ((HasFDerivAtFilter.isLittleOTVS hg).comp_tendsto harg).smul_left (fun z => (z.1 - u)⁻¹)
  have ht := isLittleOTVS_one.mp (ho.trans_isBigOTVS (h.lim.isBigOTVS_one ℝ))
  simpa [q, r] using ht.add ((L.continuous.tendsto _).comp h.lim)

lemma linear (L : E →L[ℝ] F) : Track u x (fun v y => L (f v y)) (L a) :=
  h.map L.hasStrictFDerivAt

lemma lift : Track u x (fun v y => (y, f v y)) (0, a) := by
  refine ⟨continuousAt_id.prodMk_nhds h.cont, (tendsto_const_nhds.prodMk_nhds h.lim).congr ?_⟩
  intro z
  simp [Function.uncurry, quotient]

lemma deriv : HasDerivAt (fun v => f v x) a u := by
  rw [hasDerivAt_iff_tendsto_slope]
  have t : Tendsto (fun v => (v, x)) (𝓝[≠] u) (approach u x) :=
    tendsto_id.prodMk tendsto_const_nhds
  exact (h.lim.comp t).congr fun v => (slope_def_module ..).symm

omit h in
lemma moving {y : ℝ → R3} {b : R3} (h : Track u (y u) f a)
    (hy : HasDerivAt y b u) (hd : DifferentiableAt ℝ (f u) (y u)) :
    HasDerivAt (fun v => f v (y v)) (a + fderiv ℝ (f u) (y u) b) u := by
  have hy' : Tendsto y (𝓝[≠] u) (𝓝 (y u)) :=
    hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((h.lim.comp (tendsto_id.prodMk hy')).add
    (hd.hasFDerivAt.comp_hasDerivAt u hy).tendsto_slope).congr ?_
  intro v
  simp [quotient, slope_def_module, ← smul_add]

end Track

/-- `Track` from uniform Taylor residue bound in `Shot`. -/
lemma track {c : Course} {f : Fam E} {u t} {S} {x}
    (s : Shot c f t S) (hu : c.turns u) (hi : ∀ᶠ v in 𝓝 u, c.hits v) (hs : S ∈ 𝓝 x) :
    Track u x (fun v => f v t) (dParam f u t x) := by
  have hx := mem_of_mem_nhds hs
  refine ⟨(s.base _ hu.1 x hx).smooth.continuousAt, ?_⟩
  let a := dParam f u t
  let q := Function.uncurry (quotient (fun v => f v t) u)
  have hd : Tendsto (fun z => q z - a z.2) (approach u x) (𝓝 0) := by
    have ht : Tendsto (fun z => c.A * ‖z.1 - u‖) (approach u x) (𝓝 0) := by
      simpa using (Track.step (x := x) (u := u)).norm.const_mul c.A
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [tendsto_snd.eventually hs,
      (tendsto_fst.mono_right nhdsWithin_le_nhds).eventually hi, Track.ne]
      with ⟨v, y⟩ hy hv hn
    have hn' : v - u ≠ 0 := sub_ne_zero.mpr hn
    change ‖(v - u)⁻¹ • (f v t y - f u t y) - a y‖ ≤ c.A * ‖v - u‖
    rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr hn'), ← norm_smul, smul_sub,
      smul_inv_smul₀ hn', mul_left_comm _ c.A, ← sq, Real.norm_eq_abs, sq_abs]
    exact (s.error _ _ hu hv y hy).norm_le
  have ha : ContinuousAt a x := (s.tan _ hu x hx).smooth.continuousAt
  simpa using hd.add (ha.tendsto.comp tendsto_snd)

/-- Commute parameter variation with spatial derivative, the latter
written in a prescribed frame. -/
lemma exchange {u : ℝ} {x : R3} {f : ℝ → R3 → R3} {k : ℝ → R3 → M3}
    {L : R3 → M3} {Y : R3 → R3} {t : M3}
    (Lcont : ContinuousAt L x)
    (spatial : ∀ᶠ p : ℝ × R3 in 𝓝 u ×ˢ 𝓝 x,
      HasFDerivAt (f p.1) (k p.1 p.2 * L p.2) p.2)
    (base : ∀ᶠ y in 𝓝 x, HasDerivAt (fun v => f v y) (Y y) u)
    (h : Track u x k t) :
    HasFDerivAt Y (t * L x) x := by
  refine hasFDerivAt_of_tendstoUniformlyOnFilter
    (l := 𝓝[≠] u) (f := quotient f u)
    (f' := fun v y => quotient k u v y * L y)
    (g' := fun _ => t * L x) ?_ ?_ ?_
  · rw [Metric.tendstoUniformlyOnFilter_iff]
    intro ε he
    filter_upwards [(h.lim.mul (Lcont.tendsto.comp tendsto_snd)).eventually
      (ball_mem_nhds _ he)] with z hz
    rw [dist_comm]
    exact hz
  · filter_upwards
      [((tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk tendsto_snd).eventually spatial,
      (tendsto_const_nhds.prodMk tendsto_snd).eventually spatial] with z hv hu
    rw [quotient, smul_mul_assoc, sub_mul]
    exact (hv.sub hu).const_smul (z.1 - u)⁻¹
  · exact base.mono fun _ hb => hb.tendsto_slope

end

/-! ### Actual state and flat label -/

variable {g : Grid}

namespace Fluid
variable (f : Fluid g)

/-- Normalized graph state `a`. -/
def a (v : ℝ) (y : R3) := (f.state v y).1
def da (v : ℝ) (y : R3) := (f.state v y).2
/-- Flat label corresponding to a graph label. -/
def z (v : ℝ) (y : R3) := g.back y (f.a v y)
/-- Corresponding physical point. -/
def point (v : ℝ) (y : R3) := g.F (f.z v y)
/-- Raw core packet, before the final coating. -/
def raw (v : ℝ) (y : R3) := g.raw y (f.a v y)
/-- Raw variation at fixed graph label. -/
def tan (v : ℝ) (y : R3) := g.tan y (f.state v y)

lemma leaf_coat (v y) : f.leaf v y =
    coat (g.brush 83 y) (f.raw v y) (f.tan v y) g.S (g.frame y).inverse := rfl

lemma z_back (v : ℝ) : f.z v = f.plot.back g.q v g.t := by
  funext y
  change y + vertScale g.v (-(GS.s (g.c⁻¹ • f.gs v y) • ez)) =
    y - (g.v / g.c * GS.s (f.gs v y)) • ez
  rw [map_neg, map_smul, map_smul, vertScale_ez, smul_smul, smul_eq_mul,
    mul_comm _ g.v, ← mul_assoc, ← div_eq_mul_inv, sub_eq_add_neg]

namespace Wet

variable {f} {u v : ℝ} {n : ℕ} {A : ℝ} (h : f.Wet u n A) {y : R3}
include h

lemma lit_near (hy : y ∈ g.warm) : g.lit ∈ 𝓝 y :=
  mem_of_superset (Grid.Good.box_nhds ..) fun _ => h.grid.nearLit hy

lemma positive : (f.c.k : ℕ∞ω) ≠ 0 := by
  exact_mod_cast ((show 0 < 10 by decide).trans_le (h.high.trans h.jet_order)).ne'

lemma track_a (hy : y ∈ g.warm) : Track u y f.a (f.da u y) :=
  (track h.stateShot h.turn h.near (h.lit_near hy)).linear
    (g.c⁻¹ • ContinuousLinearMap.id ℝ GS)

/-- Pass the two-limit parameter differentiation property of graph data through
the raw symbol, by strict differentiability. -/
lemma track_raw (hy : y ∈ g.warm) : Track u y f.raw (f.tan u y) := by
  let p := Function.uncurry g.raw
  have ha : ‖f.a u y‖ ≤ (g.cash 120000)⁻¹ :=
    (h.base h.turn.1 y (Grid.lit_of_warm hy)).trans (by payfund [])
  have hp := (h.grid.raw_stamp.plain h.grid (by payfund []) 1 y ha).smooth
  change Track _ _ _ (fderiv ℝ (fun a => p (y, a)) (f.a u y) (f.da u y))
  rw [partial_snd (f := p) (hp.differentiableAt (by simp))]
  exact (h.track_a hy).lift.map (g := p) (hp.hasStrictFDerivAt (by simp))

lemma z_lit (hv : f.c.hits v) (hy : y ∈ g.warm) : f.z v y ∈ g.lit := by
  apply h.grid.atZ_lit hy
  rw [jump, norm_neg, norm_smul, norm_ez, mul_one]
  have ha : ‖f.a v y‖ ≤ _ := h.base hv y (Grid.lit_of_warm hy)
  exact (GS.s.le_opNorm _).trans (by payfund [ha, GS.norm_s_le])

lemma z_diff (hv : f.c.hits v) (hy : y ∈ g.warm) : DifferentiableAt ℝ (f.z v) y := by
  have hd := (h.stateShot.base v hv y (Grid.lit_of_warm hy)).smooth.differentiableAt h.positive
  have ha : DifferentiableAt ℝ (f.a v) y := hd.const_smul g.c⁻¹
  exact differentiableAt_id.add (g.S.differentiableAt.comp y
    (((GS.s.differentiableAt.comp y ha).smul (differentiableAt_const ez)).neg))

lemma z_deriv (hy : y ∈ g.warm) :
    HasDerivAt (fun v => f.z v y) (g.S (jump (f.da u y))) u :=
  (g.S.hasFDerivAt.comp_hasDerivAt u (((GS.s.hasFDerivAt.comp_hasDerivAt u
    (h.track_a hy).deriv).smul_const ez).neg)).const_add y

lemma point_deriv (hy : y ∈ g.warm) :
    HasDerivAt (fun v => f.point v y)
      (fderiv ℝ g.F (f.z u y) (g.S (jump (f.da u y)))) u :=
  (h.grid.chart.diff h.grid.time (h.grid.dom (h.z_lit h.turn.1 hy))).hasFDerivAt.comp_hasDerivAt
    _ (h.z_deriv hy)

lemma pull (hv : f.c.hits v) (hy : y ∈ g.warm) :
    f.a v y = g.c⁻¹ • g.q.state g.t (f.z v y) (f.m v (f.point v y))
      (f.w v (f.point v y)) (f.ℓ v (f.point v y)) (grad (f.ℓ v) (f.point v y)) := by
  unfold point
  rw [f.z_back]
  exact congrArg (g.c⁻¹ • ·) ((h.read hv).pull _ (Grid.lit_of_warm hy))

/-- Shift `s(z)=y`. -/
lemma forward (hv : f.c.hits v) (hy : y ∈ g.lit) :
    f.z v y + f.ℓ v (f.point v y) • ez = y := by
  unfold point
  rw [f.z_back]
  exact (h.read hv).right hy

end Wet
end Fluid

/-! ### The balanced Jacobian -/

lemma invertible_small {k : M3} (hk : ‖k‖ < 1) : (1 + k).IsInvertible :=
  ⟨ContinuousLinearEquiv.ofUnit (Units.add 1 k (by simpa)), rfl⟩

lemma Grid.Good.invS (h : g.Good) : g.S.IsInvertible :=
  mat_isInvertible.mpr (by rw [Grid.S, det_vertScale]; exact h.vpos.ne')

lemma Grid.DF (g : Grid) (y r) : g.R • fderiv ℝ g.F y (g.S r) = g.L y r :=
  (map_smul (fderiv ℝ g.F y) _ _).symm

namespace Fluid.Wet

variable {f : Fluid g} {u v : ℝ} {n : ℕ} {A : ℝ} (h : f.Wet u n A) {y : R3}
include h

lemma tilt_inv (hv : f.c.hits v) (hy : y ∈ g.warm) :
    (1 + tilt (f.a v y)).IsInvertible := by
  apply invertible_small
  apply lt_of_le_of_lt (norm_outer_le ..)
  rw [norm_ez, one_mul]
  have ha : ‖f.a v y‖ ≤ _ := h.base hv y (Grid.lit_of_warm hy)
  exact (GS.j.le_opNorm _).trans_lt (by payfund [ha, GS.norm_j_le])

/-- `1 + tilt`: balanced Jacobian of the forward shift (at `z`). -/
lemma tilt_eq (hv : f.c.hits v) (hy : y ∈ g.warm) (r) :
    g.S ((1 + tilt (f.a v y)) r) =
      g.S r + fderiv ℝ (f.ℓ v) (f.point v y)
        (fderiv ℝ g.F (f.z v y) (g.S r)) • ez := by
  rw [h.pull hv hy, Frame.state, tilt, add_apply, outer_apply,
    map_smul, GS.j_pack, dot_smul_left, dot_smul_left, dot_transp, dot_grad_real,
    map_add, map_smul]

  have he (a : ℝ) : (g.c⁻¹ * (g.c / g.v * a)) * g.v = a := by
    field_simp [h.grid.cpos.ne', h.grid.vpos.ne']
  rw [show g.q.c g.t = g.c from rfl, show g.q.k g.t = g.v from rfl,
    Grid.S, vertScale_ez, smul_smul, he]
  rfl

lemma point_diff (hv : f.c.hits v) (hy : y ∈ g.warm) :
    HasFDerivAt (f.point v)
      (fderiv ℝ g.F (f.z v y) * fderiv ℝ (f.z v) y) y :=
  (h.grid.chart.diff h.grid.time (h.grid.dom (h.z_lit hv hy))).hasFDerivAt.comp y
    (h.z_diff hv hy).hasFDerivAt

/-- Jacobian of the back shift, from local inverse identities. -/
lemma dz (hv : f.c.hits v) (hy : y ∈ g.warm) (r) :
    fderiv ℝ (f.z v) y (g.S r) = g.S (invert (tilt (f.a v y)) r) := by
  have dell := (h.ℓShot.base v hv (f.point v y) trivial).smooth.differentiableAt h.positive
  have dh := (h.z_diff hv hy).hasFDerivAt.add
    ((dell.hasFDerivAt.comp y (h.point_diff hv hy)).smul_const ez)
  have eq := dh.unique ((hasFDerivAt_id y).congr_of_eventuallyEq
    (eventually_of_mem (h.lit_near hy) fun _ => h.forward hv))
  have de := DFunLike.congr_fun eq (g.S r)
  obtain ⟨s, he⟩ := h.grid.invS.surjective (fderiv ℝ (f.z v) y (g.S r))

  have ee : (1 + tilt (f.a v y)) s = r := by
    apply h.grid.invS.injective
    rw [h.tilt_eq hv hy, he]
    exact de
  rw [invert, (h.tilt_inv hv hy).inverse_apply_eq.mpr ee.symm, he]

omit h in
private lemma raw_eq_aux (v : ℝ) (hy : y ∈ g.chart.dom) (hz : f.z v y ∈ g.chart.dom) :
    f.raw v y =
      starter (g.mask 81 (g.F y), g.edge 81 (g.F y)) (g.R • (f.point v y - g.F y))
        (g.L y).inverse (g.L (f.z v y)) (g.L (f.z v y)).inverse (f.a v y) := by
  unfold Fluid.raw Grid.raw
  rw [Grid.brush_in _ hy]
  dsimp only [Grid.focus, Grid.point, Grid.frame]
  unfold z at hz
  rw [Grid.clip_eq _ hy, Grid.clip_eq _ hz, Grid.clip_eq _ hy, Grid.clip_eq _ hz]
  rfl

lemma raw_eq (hv : f.c.hits v) (hy : y ∈ g.warm) :
    f.raw v y =
      starter (g.mask 81 (g.F y), g.edge 81 (g.F y)) (g.R • (f.point v y - g.F y))
        (g.L y).inverse (g.L (f.z v y)) (g.L (f.z v y)).inverse (f.a v y) :=
  raw_eq_aux _ (h.grid.dom (Grid.lit_of_warm hy)) (h.grid.dom (h.z_lit hv hy))

/-- Label Jacobian of masked position displacement. -/
lemma dp (hv : f.c.hits v) (hy : y ∈ g.warm) :
    HasFDerivAt (fun x => Cell.p (f.raw v x))
      (Cell.k (f.raw v y) * (g.R • fderiv ℝ g.F y)) y := by
  have hd := h.grid.dom (Grid.lit_of_warm hy)
  have hz := h.grid.dom (h.z_lit hv hy)
  have df := (h.grid.chart.diff h.grid.time hd).hasFDerivAt
  have dc := (h.grid.mask_jet Grid.χ (g.F y) 1).smooth.differentiableAt (by simp)
  have d := (dc.hasFDerivAt.comp y df).smul (((h.point_diff hv hy).sub df).const_smul g.R)
  refine (d.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [h.grid.chart.dom_open.mem_nhds hd,
      (h.z_diff hv hy).continuousAt.eventually (h.grid.chart.dom_open.mem_nhds hz)]
      with x hx hxz
    rw [raw_eq_aux _ hx hxz]
    rfl
  rw [h.raw_eq hv hy, starter, Cell.k_cell]
  apply DFunLike.ext; intro s
  obtain ⟨r, rfl⟩ := h.grid.invS.surjective s
  simp only [mul_apply_eq_comp, add_apply, sub_apply, smul_apply, outer_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    Pi.smul_apply, Pi.sub_apply]

  have inv : (g.L y).inverse (g.L y r) = r :=
    (h.grid.chart.inv_L h.grid.time hd).inverse_apply_eq.mpr rfl
  rw [Grid.edge, dot_smul_left, dot_smul_right, dot_grad_real,
    inv_mul_cancel_left₀ h.grid.rpos.ne', h.dz hv hy, smul_sub g.R,
    g.DF, g.DF y, inv]
  rfl

/-- The parameter derivative of the same identity. -/
lemma dp_tan (hy : 0.81 ≤ g.b.hot y) :
    HasFDerivAt (fun x => Cell.p (f.tan u x))
      (Cell.k (f.tan u y) * (g.R • fderiv ℝ g.F y)) y := by
  have hw := Grid.warm_of hy
  have he := h.grid.isWarm ((show (0.805 : ℝ) ≤ 0.81 by norm_num).trans hy)
  refine exchange (f := fun v x => Cell.p (f.raw v x)) (L := fun x => g.R • fderiv ℝ g.F x)
    ?_ ?_ ?_ ((h.track_raw hw).linear Cell.k.read)
  · exact (h.grid.chart.cx_fderiv.smooth
      ⟨h.grid.time, h.grid.dom (Grid.lit_of_warm hw)⟩).continuousAt.const_smul g.R
  · filter_upwards [tendsto_fst.eventually h.near, tendsto_snd.eventually he] with z hz hz'
    exact h.dp hz hz'
  · filter_upwards [he] with x hx
    exact ((h.track_raw hx).linear Cell.p.read).deriv

end Fluid.Wet

/-! ### Raw fields read actual fields where the cutoff is full -/

def Grid.μ (g : Grid) := g.R ^ 2 / g.c
def Grid.ν (g : Grid) := g.R / g.c

attribute [trop_rule] Grid.μ.eq_1 Grid.ν.eq_1

lemma Grid.full {y : R3} (hy : 0.82 < g.b.hot y) : y ∈ g.warm :=
  (show (0.80 : ℝ) ≤ 0.82 by norm_num).trans hy.le

namespace Fluid.Wet

variable {f : Fluid g} {u v : ℝ} {n : ℕ} {A : ℝ}
  (h : f.Wet u n A) {y : R3}
include h

lemma mask (hy : 0.82 < g.b.hot y) : g.mask 81 (g.F y) = 1 :=
  (h.grid.hot (by
    rw [h.grid.fire_in (Grid.lit_of_warm (Grid.full hy))]
    linarith only [hy])).1

/-- Reader identities where χ is 1 start here. `Cell.p` reads the
true displacement. -/
lemma pos (hv : f.c.hits v) (hy : 0.82 < g.b.hot y) :
    Cell.p (f.raw v y) = g.R • (f.point v y - g.F y) := by
  rw [h.raw_eq hv (Grid.full hy), h.mask hy, starter, Cell.p_cell]
  exact one_smul ℝ _

/-- Impulse entry reads the physical field in packet units:
`M=L^{-T} m₀` giving the scaled physical impulse after reversing frames. -/
lemma impulse (hv : f.c.hits v) (hy : 0.82 < g.b.hot y) :
    Cell.m (f.raw v y) = g.μ • f.m v (f.point v y) := by
  have hy' := Grid.full hy
  rw [h.raw_eq hv hy', h.mask hy, starter, Cell.m_cell]
  dsimp only
  rw [one_smul, h.pull hv hy', Frame.state, map_smul, GS.m_pack, Frame.pullM,
    g.q.col_graph rfl h.grid.rpos.ne']
  have hinv : g.q.L g.t (f.z v y) * (g.L (f.z v y)).inverse = 1 :=
    (h.grid.chart.inv_L h.grid.time (h.grid.dom (h.z_lit hv hy'))).self_comp_inverse
  have he : g.c⁻¹ * (g.v⁻¹ * g.R⁻¹) = g.μ := by
    rw [Grid.v, Grid.μ]
    field_simp [h.grid.cpos.ne', h.grid.rpos.ne']
  have ts (c : ℝ) (M : M3) : transp (c • M) = c • transp M := (transpCLM ℝ).map_smul _ _
  rw [ts, smul_apply, smul_smul (g.q.m g.t)⁻¹, smul_smul, map_smul, ← mul_apply_eq_comp,
    ← transp_mul, hinv, transp_one, ← he]
  rfl

lemma vortex (hv : f.c.hits v) (hy : 0.82 < g.b.hot y) :
    Cell.w (f.raw v y) = g.ν • f.w v (f.point v y) := by
  have hy' := Grid.full hy
  rw [h.raw_eq hv hy', h.mask hy, starter, Cell.w_cell]
  dsimp only
  have hinv : g.L (f.z v y) * (g.q.L g.t (f.z v y)).inverse = 1 :=
    (h.grid.chart.inv_L h.grid.time (h.grid.dom (h.z_lit hv hy'))).self_comp_inverse
  have hk : g.q.k g.t / g.q.m g.t = 1 := div_self h.grid.vpos.ne'
  have he : g.c⁻¹ * g.q.R g.t = g.ν := inv_mul_eq_div _ _
  rw [one_smul, h.pull hv hy', Frame.state, map_smul, GS.w_pack, Frame.pullW,
    g.q.inverse_col_graph rfl h.grid.rpos.ne', hk, one_smul, smul_apply, smul_smul, map_smul,
    ← mul_apply_eq_comp, hinv, he]
  rfl

/-- Vary the registration (`Z` in the full alignment region). -/
lemma point_tan (hy : 0.82 < g.b.hot y) :
    HasDerivAt (fun v => f.point v y)
      (g.R⁻¹ • Cell.p (f.tan u y)) u := by
  refine ((((h.track_raw (Grid.full hy)).linear Cell.p.read).deriv.const_smul
    g.R⁻¹).add_const (g.F y)).congr_of_eventuallyEq ?_
  filter_upwards [h.near] with v hv
  simp only [Pi.smul_apply]
  rw [h.pos hv hy, inv_smul_smul₀ h.grid.rpos.ne', sub_add_cancel]

/-- Interpret the tangent of an entry by differentiating the value identity
(in the parameter at fixed label). -/
lemma read_tan (hy : 0.82 < g.b.hot y) (p : Pick Cell R3) (c : ℝ) {q : Fam R3}
    (shot : Shot f.c q g.t univ)
    (he : ∀ v, f.c.hits v → p (f.raw v y) = c • q v g.t (f.point v y)) :
    p (f.tan u y) =
      c • (dParam q u g.t (f.point u y) +
        fderiv ℝ (q u g.t) (f.point u y) (g.R⁻¹ • Cell.p (f.tan u y))) := by
  have hd := (shot.base u h.turn.1 (f.point u y) trivial).smooth.differentiableAt h.positive
  have mov := (track shot h.turn h.near univ_mem).moving (h.point_tan hy) hd
  exact ((h.track_raw (Grid.full hy)).linear p.read).deriv.unique
    ((mov.const_smul c).congr_of_eventuallyEq (h.near.mono he))

end Fluid.Wet

end

end VorticityPreparation.LayerGeneration.Reg

end

end OAI.MathematicalPhysics.NavierStokes
