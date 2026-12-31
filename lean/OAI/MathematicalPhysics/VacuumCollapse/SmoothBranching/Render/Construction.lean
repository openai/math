module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Paste
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Station upgrade and reductions for retraction and pacing

* `draft`: set up joint data and a small right-hand side, with residual
  represented via a fake argument. This prepares the nonlinear construction.
* Canonical setup at regular stations.
* `Garden`: compact families through a range of orders, without two technical
  requirements of the retraction construction (spare loss; single order
  when gas). Tracks in a garden produce tracks near canonical joint data.
* `Awaken`: linear-solver input for upgrading to regularity.
* Standing theorem: exact seeds which track are regular at every allowed
  period. This implies local stability on periodic solutions, and also
  applies during the retraction and pacing constructions.
* Providers of the upgrade and station contracts.

Cf. Ma2, V.C, Zb.

For Ma2.2–4 (retraction, restoration and fake arguments),
Zb7 and Xf1.4 (pacing), V:C3.1 (including the CSS averaging option).
Here pacing is done at the vacuum level for both finite transitions and
long periods; instead of explicitly parameterizing a path we allow
an arbitrary slowly switching sequence throughout, which can in
particular consist of samples from a path.

* `Weave`: the projection works near an entire compact set through a
  range of regularities, also near tracks of that set.
* `retract`: specialize at periodic arguments in a classical neighborhood.
* `pace`: paste an approximate solution then apply projection.

Both unrestricted (DSS) and CSS-preserving projection are possible, in vacuum and
gas modes. In the CSS-preserving version the map is defined and smooth on unrestricted
neighborhoods, but the equation itself is only solved at CSS inputs. We restrict such a
smooth map in deriving the gas retraction result.
This file also prepares the Reynolds operator (`process` below) used for
implementing the construction with the CSS option.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Finalize

open Cyl Damping Filter Ultra Set
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut SystemCache

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {α : ℝ} {k N : ℕ}

lemma extend_zero_cut (ha : IsCut α) {f : V 4 → H} {n : ℕ∞ω} (hf : IsCd n f)
    (hc : Cap α f) : extend α N f = 0 := by
  rcases ha with ha|ha
  · exact (extend_zero_iff ha hf).mpr hc
  · rw [hc.eq_zero_full ha hf.at_zero, map_zero]

lemma extend_boundOp_cut (ha : IsCut α) (hk : k ≤ N) :
    BoundOp (cdGauge k) (cdGauge k) (extend (E := H) α N) := by
  rcases ha with ha|ha
  · exact extend_boundOp ha hk
  · exact .of_ball (cdGauge_valid _) (cdGauge_valid _) _ fun _ _ h => by rwa [extend_full _ ha]

lemma toCap_boundOp_cut (ha : IsCut α) (hk : k ≤ N) :
    BoundOp (cdGauge k) (capG α (cdGauge k)) (toCap (E := H) α N) := by
  rcases ha with ha|ha
  · exact toCap_boundOp ha hk
  · refine .of_ball (cdGauge_valid _) (capG_valid (cdGauge_valid _)) _ fun _ _ h => ?_
    rw [toCap_apply, extend_full _ ha, sub_self]
    exact (capG_valid (cdGauge_valid _)).zero_of_nonneg ((cdGauge_valid _).nonneg h)

end

@[expose] public section

variable {c : Mode} {D n m M N k p q : ℕ} {α a : ℝ}

/-! ## Preparing the joint data -/

def draft (α : ℝ) (N : ℕ) (y : Seed) : Data :=
  (y, toCap α N (stressOp y), canonical y.1)

def urge (α : ℝ) (N : ℕ) (y : Seed) (R : Tensor) : Force :=
  (extend α N R, -toCap α N (divert y.1 (extend α N R)))

def demand (α : ℝ) (N : ℕ) (y : Seed) : Force :=
  urge α N y (stressOp y)

section

variable {y : Seed}

theorem draft_dilate (h : Harmony c y) (ha : 0 < a) :
    draft α N (dilate a y) = dilate a (draft α N y) := by
  simp only [draft, h.stressOp_dilate ha, toCap_dilate ha, dilate_fst, canonical_dilate ha,
    dilate_prod_mk]

theorem urge_dilate (ha : 0 < a) (R : Tensor) :
    urge α N (dilate a y) (dilate a R) = dilate a (urge α N y R) := by
  simp only [urge, extend_dilate _ ha, dilate_fst, divert_dilate ha, toCap_dilate ha,
    dilate_prod_mk, map_neg]

theorem demand_dilate (h : Harmony c y) (ha : 0 < a) :
    demand α N (dilate a y) = dilate a (demand α N y) := by
  rw [demand, h.stressOp_dilate ha, urge_dilate ha]; rfl

theorem draft_scroll (h : Harmony c y) (i : ℤ) :
    draft α N (scroll i y) = scroll i (draft α N y) :=
  draft_dilate h (zpow_pos (by norm_num) i)

theorem demand_scroll (h : Harmony c y) (i : ℤ) :
    demand α N (scroll i y) = scroll i (demand α N y) :=
  demand_dilate h (zpow_pos (by norm_num) i)

theorem urge_scroll (i : ℤ) (R : Tensor) :
    urge α N (scroll i y) (scroll i R) = scroll i (urge α N y R) :=
  urge_dilate (zpow_pos (by norm_num) i) _

theorem draft_loops (h : Harmony c y) (hl : Loops q y) :
    Loops q (draft α N y) := by
  rw [Loops, ← draft_scroll h, hl.eq]

theorem draft_eq (ha : IsCut α) (h : Harmony c y) (he : ExactSeed α y) :
    draft α N y = stationed y := by
  rw [draft, stationed, toCap_apply, extend_zero_cut ha h.stressOp_cd he, sub_zero]

theorem urge_zero (y : Seed) : urge α N y 0 = 0 := by
  rw [urge, map_zero, (divert_linear _).zero, map_zero, neg_zero, Prod.mk_zero_zero]

theorem demand_eq (ha : IsCut α) (h : Harmony c y)
    {R : Tensor} (hR : IsCd 0 R) (he : Cap α (stressOp y - R)) :
    demand α N y = urge α N y R := by
  have he := extend_zero_cut (N := N) ha ((h.stressOp_cd.of_le zero_le_one).sub hR) he
  rw [map_sub, sub_eq_zero] at he
  rw [demand, urge, he]; rfl

theorem demand_zero (ha : IsCut α) (h : Harmony c y) (he : ExactSeed α y) :
    demand α N y = 0 := by
  rw [demand_eq ha h .zero (by rw [sub_zero]; exact he), urge_zero]

/-- Conservation makes the second residual also depend (given metric)
only on the off-cap part of `stressOp`. -/
theorem residual_draft [Gravity.API] [Gas.Conservation]
    (ha : IsCut α) (hN : 1 ≤ N) (h : Harmony c y) :
    residual (draft α N y) = demand α N y := by
  rcases ha with ha|ha
  swap
  · simp only [residual, draft, demand, urge, toCap_apply, extend_full _ ha, sub_self, sub_zero,
      (divert_linear y.1).zero, neg_zero]
  have hc := h.stressOp_cd
  let w := extend α N (stressOp y)
  have hw : IsCd 1 w := isCd_extend ha hN hc
  have he : divert y.1 (toCap α N (stressOp y)) = -divert y.1 w := by
    rw [toCap_apply, (divert_linear _).sub hc hw, h.bianchi, zero_sub]
  have hd := (toCap_cap (N := N) ha.2 (stressOp y)).divergence y.1
  rw [he] at hd
  have hv : IsCd 0 (divert y.1 w) := by
    apply divert_isCd h.good
    · exact cd_metric h.mem (by norm_num)
    · rwa [zero_add]
  simp only [residual, draft, demand, urge, Prod.mk.injEq]
  constructor
  · rw [toCap_apply, sub_sub_cancel]
  · rw [he, ← map_neg, hd.toCap_eq ha hv.neg]

end

/-! ## Estimates -/

section
variable [SystemAPI] {x y : Hy Seed}

theorem draft_couples (ha : IsCut c.α) (hn : 20 + m + D ≤ n) (hN : m ≤ N)
    (hx : Climate c n x.1) (hy : Climate c n y.1) :
    Couples D (seedC c n) (dataC c m) (draft c.α N) x y := by
  have h := Couples.id (D := D) (x := x) (y := y) (seedC_solid (c := c) (k := n)).valid
  refine (h.drop (seedC_drop (by omega))).pair (.pair ?_ ?_)
  · exact Couples.comp (.linear (toCap_boundOp_cut ha hN) continuous_toCap.continuousAt)
      (SystemAPI.stressOp_couples (by omega) hx hy)
  · exact Couples.comp (SystemAPI.canonical_couples (by omega) hx.base hy.base)
      (h.fst (cdGauge_valid _))

theorem urge_couples {l : ℕ} {w z : Hy (Seed × Tensor)}
    (ha : IsCut c.α) (hn : m + 4 ≤ n) (hl : m + 4 ≤ l) (hN : m + 4 ≤ N)
    (hw : Modeled Base w.1.1) (hz : Modeled Base z.1.1) :
    Couples D ((seedC c n).prod (cdGauge l)) (forceC c m)
      (fun t => urge c.α N t.1 t.2) w z := by
  have h := Couples.id (D := D) (x := w) (y := z) ((seedC_solid (c := c) (k := n)).valid.prod
    (cdGauge_valid l))
  have h₁ := ((h.fst seedC_solid.valid).fst (cdGauge_valid _)).drop (cdGauge_drop hn)
  have h₂ := Couples.comp (x := w) (y := z)
    (.linear (extend_boundOp_cut ha hN) extend_continuous.continuousAt)
    ((h.snd (cdGauge_valid _)).drop (cdGauge_drop hl))
  refine (h₂.drop (cdGauge_drop (by omega))).pair (.neg ?_)
  exact Couples.comp (.linear (toCap_boundOp_cut ha (by omega)) continuous_toCap.continuousAt)
    ((SystemAPI.divert_couples le_rfl hw hz).comp (h₁.pair h₂))

theorem demand_couples (ha : IsCut c.α) (hn : 20 + m + D ≤ n) (hN : m + 4 ≤ N)
    (hx : Climate c n x.1) (hy : Climate c n y.1) :
    Couples D (seedC c n) (forceC c m) (demand c.α N) x y := by
  exact Couples.comp (f := fun z => (z, stressOp z))
    (urge_couples (n := n) ha (by omega) le_rfl hN hx.base hy.base)
    ((Couples.id seedC_solid.valid).pair
      (SystemAPI.stressOp_couples (m := m + 4) (D := D) (by omega) hx hy))

end

/-! ## Station setup -/

theorem core_room : 10000 + 4 * baseLevel ≤ coreLevel := by
  rw [coreLevel_eq]
  have := large_base
  omega

variable {K : Set Seed}

section
variable [TransferAPI] [SystemAPI] [Gas.StabilityAPI]

theorem prepare_baseline {y : Seed} (ha : IsCut c.α) (hp : 0 < p)
    (hl : Loops p y) (hm : (seedC c coreLevel).mem y) (hd : Damped coreLevel y.1)
    (hg : c.gas = true → Gentle (gasBudget coreLevel) y.1) (he : ExactSeed c.α y) :
    Baseline c p (stationed y) := by
  have := core_room
  have hc : Climate c coreLevel y.1 :=
    (Climate.echo ((cdGauge_drop (by omega)).mem (mem_seedC.mp hm).1)
      hp hl.fst.echo hd.ma.base hg).drop (le_gasBudget _)
  have hh : Harmony c y := ev_const.mp
    (hc.harmony (by omega) (.of_forall ((seedC_drop (by omega)).mem hm)))
  let n := 4 * baseLevel
  have hm' := ev_const.mp
    ((draft_couples (D := 0) (x := y) (y := y) (m := n) ha (by omega) le_rfl hc hc).smooth
      (.of_forall hm))
  refine ⟨ha, hp, ?_, ?_, rfl, hd, hg, canonical_pos _⟩
  · rw [← draft_eq (N := n) ha hh he]
    exact draft_loops hh hl
  · rw [← draft_eq (N := n) ha hh he]
    exact hm'.apply_mem

theorem makeStationAPI : StationAPI where
  baseline_plot h :=
    ⟨prepare_baseline h.hα h.hp h.loops h.mem h.damped h.gentle h.exactSeed, canonical_adapted _⟩
  high_plot {c p m n K} hm hc h hg := by
    have hcl (y) (hy : y ∈ K) : Climate c m y.1 :=
      (Climate.echo ((cdGauge_drop (by omega)).mem (mem_seedC.mp (hc.mem hy)).1)
        (h _ hy).hp (h _ hy).echo (h _ hy).base (hg _ hy)).drop (le_gasBudget _)
    have he : EqOn (draft c.α n) stationed K := by
      intro y hy
      exact draft_eq (h _ hy).hα (ev_const.mp ((hcl y hy).harmony (by omega)
        (.of_forall ((seedC_drop (by omega)).mem (hc.mem hy))))) (h _ hy).exactSeed
    obtain ⟨hc', C, hC, hl⟩ := compact_smooth seedC_solid.valid dataC_solid.valid hc le_rfl
      (fun y hy => ev_const.mp
        ((draft_couples (D := 1) (x := y) (y := y) (m := n) (h _ hy).hα (by omega)
          le_rfl (hcl y hy) (hcl y hy)).smooth (.of_forall (hc.mem hy))))
    rw [he.image_eq] at hc'
    refine ⟨hc', C, hC, fun y hy z hz r hr => ?_⟩
    rw [← he hy, ← he hz]
    exact hl hy hz hr

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Finalize.makeStationAPI

end

/-! ## Uniform gauge removal -/

theorem reference {d : Data} (h : Baseline c p d)
    (ha : d.2.2.Adapted d.1.1) : Cap.Reference c.α p d.1.1 d.2.2 := by
  have hn : (50 : ℕ∞ω) ≤ ((4 * baseLevel : ℕ) : ℕ∞ω) := by
    exact_mod_cast show 50 ≤ 4 * baseLevel by have := large_base; omega
  obtain ⟨hm, -, hb⟩ := mem_dataC.mp h.mem
  exact ⟨h.loops.fst.fst, h.loops.snd.snd, cd_metric hm hn, cd_of_mem hb hn,
    h.damped.ma.base.good, h.pos, ha,
    .inr (h.damped.of_le (by rw [coreLevel_eq]; have := large_base; omega))⟩

private theorem point_tiny {E : Type*} [NormedAddCommGroup E]
    {f : Hy (V 4 → E)} {a : V 4 → E} (h : Near (𝓝 a) f) (x : V 4) :
    ‖f x - a x‖ ≺ 1 := by
  rw [← little_one_iff, little_iff_isLittleO, Asymptotics.isLittleO_one_iff]
  simpa using ((tendsto_pi_nhds.mp h.tendsto x).sub_const (a x)).norm

theorem tracks_triker [Cap.DZAPI] {S : Set Data} {d : Hy Data} {v : Hy Tensor}
    (hp : 0 < p) (hr : ∀ a ∈ S, Cap.Reference c.α p a.1.1 a.2.2)
    (hd : Tracks p (dataC c 2) S d) (hv : v ≺₀g[cdGauge 2] 1) :
    Ev (Triker (d.1.1 + v) d.2.2) := by
  apply Cap.DZAPI.near (α := c.α) hp ((cdGauge_valid _).evValid.add hd.fst.fst.bound hv.bound)
    hd.snd.snd.bound
  intro i
  obtain ⟨a, ha, ha'⟩ := hd.shadow i
  refine ⟨_, _, hr a ha, point_tiny ?_, point_tiny
    (ha'.map continuous_snd.snd.continuousAt)⟩
  simp only [map_add]
  have hh := cdGauge_solid.near_zero (cdGauge_solid.gbound_scroll hv (i * p))
  simpa only [add_zero] using! (ha'.map continuous_fst.fst.continuousAt).tendsto.add hh.tendsto

theorem baseline_triker [Cap.DZAPI] {d : Data} (h : Baseline c p d)
    (hr : Cap.Reference c.α p d.1.1 d.2.2) :
    Triker d.1.1 d.2.2 := by
  have hm := (dataC_drop (show 2 ≤ 4 * baseLevel by have := large_base; omega)).mem h.mem
  have ht : Tracks p (dataC c 2) {d} d := .of_near dataC_solid rfl hm h.loops
    (by simp only [sub_self]; exact dataC_solid.valid.evValid.zero)
  simpa using ev_const.mp
    (tracks_triker h.hp (by rintro _ rfl; exact hr) ht (cdGauge_valid _).evValid.zero)

/-! ## Garden -/

structure Garden (c : Mode) (p m M : ℕ) (K : Set Seed) : Prop where
  ha : IsCut c.α
  hp : 0 < p
  low : coreLevel ≤ m
  high : m ≤ M
  compact : (seedC c m).Compact K
  reg ⦃y⦄ : y ∈ K → Plot c p y
  damped ⦃y⦄ : y ∈ K → Damped M y.1
  gentle ⦃y⦄ : y ∈ K → c.gas = true → Gentle (gasBudget M) y.1

namespace Garden
variable (h : Garden c p m M K)
include h

theorem ample : 10000 + 4 * baseLevel ≤ m :=
  core_room.trans h.low

theorem thin (hl : coreLevel ≤ n) (hu : n ≤ m) : Garden c p n M K where
  ha := h.ha
  hp := h.hp
  low := hl
  high := hu.trans h.high
  compact := (seedC_drop hu).compact h.compact
  reg := h.reg
  damped := h.damped
  gentle := h.gentle

omit h in
theorem singleton {a : Seed} (hr : Plot c p a) (hm : coreLevel ≤ m)
    (hc : (seedC c m).mem a) (hd : Damped m a.1)
    (hg : c.gas = true → Gentle (gasBudget m) a.1) :
    Garden c p m m {a} where
  ha := hr.hα
  hp := hr.hp
  low := hm
  high := le_rfl
  compact := seedC_solid.valid.compact_singleton hc
  reg := by rintro _ rfl; exact hr
  damped := by rintro _ rfl; exact hd
  gentle := by rintro _ rfl; exact hg

theorem tracks_mem {a : Seed} (ha : a ∈ K) : Tracks p (seedC c m) K a :=
  .of_mem seedC_solid h.compact (fun _ hx => (h.reg hx).loops) (.of_forall ha)

theorem setup [StationAPI] [BridgeAPI] (hk : 100 + densityLevel ≤ k)
    (hm : 1000 + baseReg c k ≤ m) (hM : k + 5 ≤ M) :
    Setup c p k (stationed '' K) :=
  setup_stationed_plot h.ha h.hp hk hm h.compact (fun _ ha => h.reg ha)
    (fun _ ha => (h.damped ha).of_le hM)
    (fun _ ha hc => (h.gentle ha hc).of_le (gasBudget_mono h.high))

theorem reference_station [StationAPI] (d) (hd : d ∈ stationed '' K) :
    Cap.Reference c.α p d.1.1 d.2.2 := by
  obtain ⟨y, hy, rfl⟩ := hd
  obtain ⟨hb, ha⟩ := StationAPI.baseline_plot (h.reg hy)
  exact reference hb ha

variable [TransferAPI] {y : Hy Seed}

theorem modeled (hy : Tracks p (seedC c m) K y)
    {P : Tensor → Prop} (hs : StableRecenter P) (hP : ∀ a ∈ K, P a.1) :
    Modeled P y.1 :=
  hy.fst.modeled (by have := h.ample; omega) h.hp
    (by rintro _ ⟨_, ha, rfl⟩; exact (h.reg ha).echo) hs
    (by rintro _ ⟨_, ha, rfl⟩; exact hP _ ha)

theorem ev_damped (hy : Tracks p (seedC c m) K y) : Ev (Damped M y.1) :=
  (h.modeled hy stableDamped (fun _ ha => h.damped ha)).ev_damped

theorem climate_budget (hy : Tracks p (seedC c m) K y) :
    Climate c (gasBudget M) y.1 :=
  ⟨h.modeled hy stableBase (fun _ ha => (h.reg ha).base),
   fun hc => h.modeled hy stableGentle (fun _ ha => h.gentle ha hc)⟩

theorem climate (hy : Tracks p (seedC c m) K y) :
    Climate c m y.1 :=
  (h.climate_budget hy).drop (h.high.trans (le_gasBudget _))

theorem ev_gentle (hy : Tracks p (seedC c m) K y) :
    Ev (c.gas = true → Gentle (gasBudget M) y.1) :=
  ev_imp.mpr fun hc => ((h.climate_budget hy).gentle (ev_const.mp hc)).ev_gentle

theorem ev_witness [Witness.API] (hy : Tracks p (seedC c m) K y) :
    Ev (CapTest c.α y.1) := by
  by_cases he : 1 < c.α
  · exact .of_forall (.inr he)
  obtain ⟨_, ⟨a, ha, rfl⟩, na⟩ := hy.fst.here
  have hm := h.ample
  have ht := cd_ascoli_ultra hy.fst.bound na (show 1 < m by omega)
  have hc := cd_metric (h.compact.mem ha)
    (show (50 : ℕ∞ω) ≤ m by exact_mod_cast (show 50 ≤ m by omega))
  have hw := Witness.eventually (Or.resolve_right (h.reg ha).witness he) (h.reg ha).good
    (fun _ => hc.contDiffAt) tendsto_const_nhds ht
  filter_upwards [hw, (h.climate hy).ev_good, hy.bound.mem] with _ h1 h2 h3
  left
  exact h1 h2 fun _ => (cd_metric h3 (by exact_mod_cast show 2 ≤ m by omega)).contDiffAt

variable [Gas.StabilityAPI]

theorem harmony (hy : Tracks p (seedC c m) K y) : Ev (Harmony c y) :=
  have hm : 8 ≤ m := by have := h.ample; omega
  (h.climate hy).harmony hm ((seedC_drop hm).gbound hy.bound).mem

theorem harmony_mem {a : Seed} (ha : a ∈ K) : Harmony c a :=
  ev_const.mp (h.harmony (h.tracks_mem ha))

end Garden

namespace Garden

variable (h : Garden c p m M K) {y : Hy Seed}
include h

variable [TransferAPI]

theorem map_tracks {F : Type*} [AddCommGroup F] [Module ℝ F] [Dilate F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] {v : Gauge F} {f : Seed → F}
    (hy : Tracks p (seedC c m) K y)
    (hf : ∀ x z : Hy Seed, Climate c m x.1 → Climate c m z.1 →
      Couples 0 (seedC c m) v f x z)
    (he : Ev (∀ i : ℤ, f (scroll i y) = scroll i (f y))) :
    Tracks p v (f '' K) (f y) := by
  apply hy.transfer f ((hf _ _ (h.climate hy) (h.climate hy)).bound hy.bound)
  intro i a ha na
  have t := hy.shift seedC_solid i
  have ma := Matched.of_near seedC_solid.valid t.bound (h.compact.mem ha) na
  have n := ((hf _ _ (h.climate t) (h.climate (h.tracks_mem ha))).matched ma).constant
  exact n.tendsto.congr' (he.mono fun hi => hi _)

variable [SystemAPI] [Gas.StabilityAPI]

theorem tracks_draft (hy : Tracks p (seedC c m) K y) (hn : 20 + n ≤ m) (hN : n ≤ N) :
    Tracks p (dataC c n) (stationed '' K) (draft c.α N y) := by
  refine (h.map_tracks hy (fun _ _ => draft_couples h.ha hn hN)
    ((h.harmony hy).mono fun hh => draft_scroll hh)).of_subset ?_
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, ha, (draft_eq h.ha (h.harmony_mem ha) (h.reg ha).exactSeed).symm⟩

theorem near_draft (hy : Tracks p (seedC c m) K y)
    (hm : 1000 + baseReg c k ≤ m) (hN : m ≤ N) :
    NearData c p k (stationed '' K) (draft c.α N y) :=
  h.tracks_draft hy (by omega) (by omega)

theorem triker [StationAPI] [Cap.DZAPI] (hy : Tracks p (seedC c m) K y)
    {v : Hy Tensor} (hv : v ≺₀g[cdGauge 2] 1) :
    Ev (Triker (y.1 + v) (canonical y.1)) :=
  tracks_triker h.hp h.reference_station
    (h.tracks_draft hy (by have := h.ample; omega) le_rfl) hv

theorem triker_self [StationAPI] [Cap.DZAPI] (hy : Tracks p (seedC c m) K y) :
    Ev (Triker y.1 (canonical y.1)) := by
  simpa using h.triker hy (cdGauge_valid _).evValid.zero

theorem tiny_demand (hy : Tracks p (seedC c m) K y) (hn : 30 + n ≤ m) (hN : m ≤ N) :
    demand c.α N y ≺₀g[forceC c n] 1 := by
  have t := h.map_tracks hy (fun _ _ =>
    demand_couples (m := n + 1) (N := N) h.ha (by omega) (by omega))
    ((h.harmony hy).mono fun hh => demand_scroll hh)
  refine (forceC_localPair (by omega)).vanish_mul forceC_solid t.bound h.hp ?_
  intro i
  obtain ⟨_, ⟨a, ha, rfl⟩, na⟩ := t.shadow i
  rwa [demand_zero h.ha (h.harmony_mem ha) (h.reg ha).exactSeed] at na

omit [Gas.StabilityAPI] in
theorem tiny_urge (hy : Tracks p (seedC c m) K y)
    {R : Hy Tensor} (hR : R ≺₀g[cdGauge (m - 2)] 1) (hn : 30 + n ≤ m) (hN : m ≤ N) :
    urge c.α N y R ≺₀g[forceC c n] 1 := by
  have aux (w : Hy Seed) (tw : Tracks p (seedC c m) K w) (r : Hy Tensor)
      (hr : r ≺₀g[cdGauge (m - 2)] 1) :
      Matched (forceC c (n + 1)) (urge c.α N w r) 0 := by
    have mr := Matched.of_near (cdGauge_valid _) hr.bound (cdGauge_valid _).zero_mem
      (cdGauge_solid.near_zero hr)
    have ma := (Matched.refl tw.bound).prod mr seedC_solid.valid (cdGauge_valid _)
    have cl := (h.climate tw).base
    have mu := (urge_couples (w := (w, r)) (z := (w, 0)) (m := n + 1) (D := 0) (N := N) h.ha
      (by omega) (by omega) (by omega) cl cl).matched ma
    simpa only [urge_zero] using mu
  refine (forceC_localPair (by omega)).vanish_mul forceC_solid (aux _ hy _ hR).left h.hp ?_
  intro i
  simpa only [urge_scroll] using
    (aux _ (hy.shift seedC_solid i) _ (cdGauge_solid.gbound_scroll hR (i * p))).constant

end Garden

/-! ## From joint range to intrinsic range -/

/-- Twist right-surjectivity at order s with room for embeddings. -/
def Range (c : Mode) (q s : ℕ) (d : Data) : Prop :=
  ∀ (z : Circle) (f : Fin 2 → Force), LoopTwist q z f → (∀ i, (forceC c s).mem (f i)) →
    ∃ x : Fin 2 → Ctrl, LoopTwist q z x ∧ (∀ i, (ctrlC c (s - 10)).mem (x i)) ∧
      ∀ i, linOp d (x i) = f i

/-- Input from linear solver near setup data. -/
class Awaken : Prop where
  range {c : Mode} {p k s : ℕ} {S : Set Data} {d : Hy Data} (h : Setup c p k S)
    (hd : NearData c p k S d) (hs : 20 + baseLevel ≤ s) (hk : s ≤ k)
    (hb : d ≲g[dataC c (500 + s)] 1) :
    Ev (∀ q : ℕ, p ∣ q → Loops q d → Range c q s d)

variable {s : ℕ}

theorem divert_linOn (g : Tensor) (hs : 1 ≤ s) :
    LinOn (cdGauge s) (divert g) := by
  have hc : (1 : ℕ∞ω) ≤ s := by exact_mod_cast hs
  exact ⟨cdGauge_valid _,
    fun _ _ hx hy => (divert_linear g).add (cd_of_mem hx hc) (cd_of_mem hy hc),
    fun a x _ => (divert_linear g).smul a x⟩

variable [SystemAPI] [Gravity.API] [Gas.Conservation]

theorem Range.intrinsic {d : Data} (hr : Range c q s d)
    (h : Tune c d) (hq : 0 < q) (hs : 20 ≤ s)
    (hg : IsCd ((s : ℕ∞ω) + 1) d.1.1) (he : ExactData d)
    (hl : Loops q d.1.1) (ht : Triker d.1.1 d.2.2)
    {z : Circle} {R : Fin 2 → Tensor} (htw : LoopTwist q z R)
    (hc : ∀ i, IsCd ((s : ℕ∞ω) + 1) (R i))
    (hd : ∀ i, Cap c.α (divert d.1.1 (R i))) :
    ∃ x : Fin 2 → Seed, LoopTwist q z x ∧ (∀ i, (seedC c (s - 10)).mem (x i)) ∧
      ∀ i, Cap c.α (stressLin d.1 (x i) - R i) := by
  have hm := Twists.cd_mem (k := s) htw hq fun i => (hc i).of_le (le_self_add)
  let v i := -divert d.1.1 (R i)
  have hv : LoopTwist q z v := by
    refine ((divert_linOn _ (by omega)).twist hm htw ?_).neg
    intro i
    have eqn : divert (scroll q d.1.1) (scroll q (R i)) = scroll q (divert d.1.1 (R i)) :=
      divert_dilate (zpow_pos (by norm_num) _) _ _
    rwa [hl.eq] at eqn
  have mv := Twists.cd_mem hv hq fun i => (divert_isCd h.harmony.good hg (hc i)).neg
  obtain ⟨x, tx, mx, lx⟩ := hr z _ (htw.prod hv) fun i =>
    mem_forceC.mpr ⟨hm i, mem_capG.mpr ⟨(hd i).neg, mv i⟩⟩
  exact ⟨_, tx.fst, fun i => (mem_ctrlC.mp (mx i)).1, fun i =>
    h.cap_of_lin he ht ((ctrlC_drop (by omega)).mem (mx i))
      ((hc i).of_le le_add_self) (lx i)⟩

variable [Awaken] [TransferAPI] [Gas.StabilityAPI]

theorem intrinsic_near {S : Set Data} {d : Hy Data} (h : Setup c p k S)
    (hd : NearData c p k S d) :
    Ev (ExactData d → Triker d.1.1 d.2.2 →
      ∀ q : ℕ, 0 < q → p ∣ q → Loops q d → IntrinsicSeed c q d.1) := by
  let s := densityLevel + 10
  have hk := h.hk
  have hb := h.le_baseReg
  have e := densityLevel_eq'
  have hr := Awaken.range (s := s) h hd (by omega) (by omega)
    ((dataC_drop (by omega)).gbound hd.bound)
  filter_upwards [hr, h.tune_near hd, hd.bound.mem] with _ hr hu hm he ht q hq hp hl z R htw hc hdv
  have hg := cd_metric (j := (s : ℕ∞ω) + 1) (mem_dataC.mp hm).1
    (by exact_mod_cast show s + 1 ≤ baseReg c k by omega)
  have hi := (hr q hp hl).intrinsic hu hq (by omega) hg he hl.fst.fst ht htw
    (fun i => (hc i).of_le (by exact_mod_cast show s + 1 ≤ densityLevel + 20 by omega))
    (fun i => by rw [hdv]; exact .zero)
  rwa [show s - 10 = densityLevel by omega] at hi

theorem intrinsic_baseline {d : Data} (h : Baseline c p d)
    (hd : JointDense c p d) (ht : Triker d.1.1 d.2.2) :
    IntrinsicSeed c p d.1 := by
  let k := 100 + densityLevel
  have h₁ := core_room
  have h₂ := densityLevel_eq'
  have h₃ := large_base
  have hr : baseReg c k ≤ 4 * baseLevel := by unfold baseReg; split <;> omega
  have hs : Setup c p k {d} :=
    { hα := h.hα
      hp := h.hp
      hk := le_rfl
      compact := dataC_solid.valid.compact_singleton ((dataC_drop hr).mem h.mem)
      loops := by rintro _ rfl; exact h.loops
      pos := by rintro _ rfl; exact h.pos
      damped := by rintro _ rfl; exact h.damped.of_le (by omega)
      gentle := by rintro _ rfl hc; exact (h.gentle hc).of_le (gasBudget_mono (by omega))
      dense := by rintro _ rfl; exact hd }
  exact (ev_const.mp (intrinsic_near hs (hs.near (.of_forall (mem_singleton _)))))
    h.exactData ht p h.hp dvd_rfl h.loops

variable [BridgeAPI] [StationAPI] [Cap.DZAPI]

/-- Every exact solution tracking such a family is regular if looping,
even for arbitrarily long periods. -/
theorem Garden.standing [Witness.API] (h : Garden c p m M K)
    {y : Hy Seed} (hy : Tracks p (seedC c m) K y) :
    Ev (ExactSeed c.α y → ∀ q : ℕ, 0 < q → p ∣ q → Loops q y → Plot c q y) := by
  let k := 100 + densityLevel
  have h₁ := h.ample
  have h₂ := densityLevel_eq'
  have h₃ := h.high
  have hm : 1000 + baseReg c k ≤ m := by unfold baseReg; split <;> omega
  have hM := h.low.trans h.high
  have hi := intrinsic_near (h.setup le_rfl hm (by omega)) (h.near_draft hy hm le_rfl)
  filter_upwards [hi, h.triker_self hy, h.harmony hy, h.ev_damped hy,
    h.ev_gentle hy, h.ev_witness hy, hy.bound.mem]
    with _ hi ht hh hd hg hw hc he q hq hp hl
  refine ⟨h.ha, hq, hl, (seedC_drop h.low).mem hc, hd.of_le hM,
    fun hgas => (hg hgas).of_le (gasBudget_mono hM), he, hw, ?_⟩
  exact hi (by rw [draft_eq h.ha hh he]; exact rfl) ht q hq hp (draft_loops hh hl)

theorem Garden.intrinsic_high (h : Garden c p m M K)
    (hk : 100 + densityLevel ≤ k) (hb : 1000 + baseReg c k ≤ m)
    (hm : 2000 + k ≤ m)
    {y : Seed} (hy : y ∈ K) {z : Circle} {R : Fin 2 → Tensor} (ht : LoopTwist p z R)
    (hc : ∀ i, IsCd m (R i)) (hdiv : ∀ i, Cap c.α (divert y.1 (R i))) :
    ∃ x : Fin 2 → Seed, LoopTwist p z x ∧ (∀ i, (seedC c (k - 10)).mem (x i)) ∧
      ∀ i, Cap c.α (stressLin y (x i) - R i) := by
  have hs := h.setup hk hb ((show k + 5 ≤ m by omega).trans h.high)
  let d := stationed y
  have hd : d ∈ stationed '' K := ⟨_, hy, rfl⟩
  have hm' : (dataC c (500 + k)).mem d :=
    (StationAPI.high_plot (by omega) h.compact (fun _ ha => h.reg ha)
      (fun _ ha hg => (h.gentle ha hg).of_le (gasBudget_mono h.high))).1.mem hd
  have := densityLevel_eq'
  have hr := (ev_const.mp (Awaken.range hs (hs.near (.of_forall hd))
    (by omega) le_rfl (dataC_solid.valid.bound_const hm'))) p dvd_rfl (hs.loops hd)
  have ht' := ev_const.mp (h.triker_self (h.tracks_mem hy))
  have hk' : (k : ℕ∞ω) + 1 ≤ m := by exact_mod_cast show k + 1 ≤ m by omega
  exact hr.intrinsic (hs.tune_station hd) h.hp (by omega)
    (cd_metric (h.compact.mem hy) hk') rfl (h.reg hy).loops.fst ht' ht
    (fun i => (hc i).of_le hk') hdiv

theorem makeUpgradeAPI [Witness.API] : UpgradeAPI where
  intrinsic h := intrinsic_baseline h
  intrinsic_of_physical ha hp hl hm hd hg he hw h := by
    have hb := prepare_baseline ha hp hl hm hd hg he
    have hj := BridgeAPI.jointDense hb hw (canonical_adapted _) h
    exact intrinsic_baseline hb hj (baseline_triker hb (reference hb (canonical_adapted _)))
  stable_seed {c p y} h := by
    have hs := Garden.singleton h le_rfl h.mem h.damped h.gentle
    have ht : ∀ᶠ z in (seedC c coreLevel).around y,
        ExactSeed c.α z → ∀ q : ℕ, 0 < q → p ∣ q → Loops q z → Plot c q z :=
      seedC_solid.valid.around_uf_iff.mpr fun _ hz =>
        hs.standing (.of_near seedC_solid rfl h.mem h.loops hz)
    obtain ⟨ε, hε, he⟩ := seedC_solid.valid.around_iff.mp ht
    exact ⟨ε, hε, fun q hq hp z hl hz hex => he z hz hex q hq hp hl⟩
  high_vac {α p m n g} h hm hn hc hd z R ht hr hdiv := by
    have hs := Garden.singleton h.toSeed hm (mem_seedC_vac.mpr (h.echo.cd_mem h.hp hc))
      hd (by intro he; cases he)
    let k := m - 2000
    have h₁ := hs.ample
    have h₂ := densityLevel_eq'
    have hb : 1000 + baseReg (vacMode α) k ≤ m := by
      change 1000 + (3000 + baseLevel) ≤ _
      omega
    obtain ⟨x, tx, mx, cx⟩ := hs.intrinsic_high (by omega) hb (by omega) rfl ht hr hdiv
    refine ⟨_, tx.fst, fun i => cd_metric (mx i) (Nat.cast_le.mpr (by omega)), fun i => ?_⟩
    simpa only [stressLin_vac] using! cx i

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Finalize.makeUpgradeAPI

end

@[expose] public section

/-- Compact family, through a range of regularities (single level in gas case). -/
structure Cloud (c : Mode) (p d m M : ℕ) (K : Set Seed) : Prop
    extends Garden c p m M K where
  hd : 1 ≤ d
  hm : coreLevel + loss d ≤ m
  flat : c.gas = true → m = M

structure Solved (c : Mode) (p M : ℕ) (z : Seed) : Prop where
  exactSeed : ExactSeed c.α z
  damped : Damped M z.1
  reg ⦃q⦄ : 0 < q → p ∣ q → Loops q z → Plot c q z

/-- Projection properties at a single input. Setting "steady" chooses
CSS-preserving projection; clearing it gives unrestricted projection.
It defaults to c.gas to match the retraction API. -/
structure Works (c : Mode) (p d k M : ℕ)
    (P : Seed → Seed) (F : Seed × Tensor → Seed) (y : Seed) (steady : Bool := c.gas) : Prop where
  smooth : (seedC c k).SmoothNear (seedC c (k - loss d)) d P y
  shift (i : ℤ) : P (scroll (i * p) y) = scroll (i * p) (P y)
  css : steady = true → IsCSS y → IsCSS (P y)
  solved : (steady = true → IsCSS y) → Solved c p M (P y)
  fake_zero : F (y, 0) = 0
  fake_eq ⦃R : Tensor⦄ :
    IsCd 0 R → Cap c.α (stressOp y - R) → P y = y + F (y, R)
  fake_smooth : ((seedC c k).prod (cdGauge (k - 2))).SmoothNear
    (seedC c (k - loss d)) d F (y, 0)

/-- The same projection works over all tracks. Regularity can be restored irrespective
of the size of higher derivatives; the track condition is only at the bottom level.
The correction is globally small through the indicated lower order. -/
structure Weave (c : Mode) (p d m M : ℕ) (K : Set Seed)
    (P : Seed → Seed) (F : Seed × Tensor → Seed) (steady : Bool := c.gas) : Prop where
  small {y : Hy Seed} : Tracks p (seedC c m) K y → P y - y ≺₀g[seedC c (m - loss d)] 1
  works {k : ℕ} : k ∈ Icc m M → ∀ {y : Hy Seed}, Tracks p (seedC c m) K y →
    Ev ((seedC c k).mem y) → Ev (Works c p d k M P F y steady)
  fake_loops {y : Hy Seed} {R : Hy Tensor} : Tracks p (seedC c m) K y →
    R ≺₀g[cdGauge (m - 2)] 1 → Ev (Loops p y) → Ev (Loops p R) →
    Ev (Loops p (F (y, R)) ∧ (steady = true → IsCSS (F (y, R))))

class WeaveAPI : Prop where
  make {c : Mode} {p d m M : ℕ} {K : Set Seed} (h : Cloud c p d m M K) (steady : Bool) :
    ∃ P F, Weave c p d m M K P F steady

def Construction : Prop :=
  ∀ {c : Mode} {p d m M : ℕ} {K : Set Seed}, Cloud c p d m M K →
    ∃ P F, Weave c p d m M K P F

end

variable {c : Mode} {p d k m M : ℕ} {K : Set Seed}
variable {P : Seed → Seed} {F : Seed × Tensor → Seed} {α : ℝ}
variable {steady : Bool}

/-! ## A neighborhood of K -/

lemma Works.loops {y : Seed} (h : Works c p d k M P F y steady)
    (hl : Loops p y) : Loops p (P y) := by
  simpa only [Loops, one_mul, hl.eq] using (h.shift 1).symm

/-- For specialization to classical neighborhoods. -/
@[expose] public def close (c : Mode) (m : ℕ) (K : Set Seed) (ε : ℝ) (y : Seed) : Prop :=
  ∃ z ∈ K, seedC c m (y - z) ε

public structure Area (c : Mode) (p d m M : ℕ) (K : Set Seed)
    (P : Seed → Seed) (F : Seed × Tensor → Seed) (ε : ℝ) (steady : Bool := c.gas) : Prop where
  pos : 0 < ε
  works ⦃k' : ℕ⦄ : k' ∈ Icc m M → ∀ ⦃y⦄, close c m K ε y →
    (seedC c k').mem y → Works c p d k' M P F y steady
  fake ⦃y⦄ : close c m K ε y → Loops p y →
    ∀ ⦃R : Tensor⦄, cdGauge (m - 2) R ε → Loops p R →
      Loops p (F (y, R)) ∧ (steady = true → IsCSS (F (y, R)))

public lemma Weave.area (h : Weave c p d m M K P F steady) (hc : Cloud c p d m M K) :
    ∃ ε, Area c p d m M K P F ε steady := by
  obtain ⟨ε, he, he'⟩ := Budget.base.exists_eps
  have ht (y : Hy Seed) (hy : Ev (close c m K ε y)) : Tracks p (seedC c m) K y := by
    obtain ⟨z, hz⟩ := ev_exists.mp hy
    have ht := Tracks.of_mem seedC_solid hc.compact (fun _ hx => (hc.reg hx).loops)
      (hz.mono And.left)
    exact ht.perturb seedC_solid ⟨ε, hz.mono And.right, he.little⟩
  have hw : Ev (∀ k ∈ Icc m M, ∀ y, close c m K ε y → (seedC c k).mem y →
      Works c p d k M P F y steady) :=
    (finite_Icc m M).eventually_all.mpr fun _ hk => ev_forall.mpr fun y =>
      ev_imp.mpr fun hy => ev_imp.mpr (h.works hk (ht y hy))
  have hf : Ev (∀ y, close c m K ε y → Loops p y →
      ∀ R : Tensor, cdGauge (m - 2) R ε → Loops p R →
        Loops p (F (y, R)) ∧ (steady = true → IsCSS (F (y, R)))) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hl =>
      ev_forall.mpr fun _ => ev_imp.mpr fun hR =>
        ev_imp.mpr (h.fake_loops (ht y hy) ⟨ε, hR, he.little⟩ hl)
  obtain ⟨i, hi, hw, hf⟩ := (he'.and (hw.and hf)).exists
  exact ⟨@ε i, hi, hw, hf⟩

variable {ε : ℝ} {y : Seed}

lemma enlarge (he : 0 < ε) (hy : close c m K (ε / 2) y) :
    ∀ᶠ z in (seedC c m).around y, close c m K ε z := by
  obtain ⟨x, hx, hy⟩ := hy
  filter_upwards [seedC_solid.valid.around_ball (half_pos he)] with z hz
  exact ⟨x, hx, by simpa only [sub_add_sub_cancel, add_halves] using seedC_solid.valid.add hz hy⟩

lemma Area.halo (h : Area c p d m M K P F ε steady) (hk : k ∈ Icc m M)
    (hy : close c m K (ε / 2) y) (hm : (seedC c k).mem y) :
    ∀ᶠ z in (seedC c k).around y, Works c p d k M P F z steady := by
  filter_upwards [(enlarge h.pos hy).filter_mono (seedC_drop hk.1).around,
    seedC_solid.valid.around_mem hm] with z hz hz' using h.works hk hz hz'

lemma Area.disk (h : Area c p d m M K P F ε steady) (hk : m ≤ k)
    (hy : close c m K (ε / 2) y) :
    ∀ᶠ z in ((seedC c k).prod (cdGauge (k - 2))).around (y, (0 : Tensor)),
      Loops p z.1 → Loops p z.2 → Loops p (F z) ∧ (steady = true → IsCSS (F z)) := by
  have hd := (seedC_drop (c := c) hk).prod
    (cdGauge_drop (n := 4) (E := EAlg.Ten ℝ) (Nat.sub_le_sub_right hk 2))
  refine Eventually.filter_mono hd.around ?_
  rw [Gauge.around_prod]
  filter_upwards [(enlarge h.pos hy).prod_mk ((cdGauge_valid _).around_ball h.pos)]
    with z hz hl
  exact h.fake hz.1 hl (by simpa only [sub_zero] using hz.2)

section
variable {E G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
  {q q' : Gauge E} {r : Gauge G} {x : E} {f : E → G}

lemma loops_drop [Dilate E] (hq : q.Valid) : Drop (loopsG p q) q :=
  .of_ball (loopsG_valid hq) hq (fun _ _ h => h.2)

lemma css_drop [Dilate E] (hq : q.Valid) : Drop (cssG q) q :=
  .of_ball (cssG_valid hq) hq (fun _ _ h => h.2)

lemma restrict_smooth (hf : q.SmoothNear r d f x) (hd : Drop q' q)
    (hx : q'.mem x) {s : G → Prop} (hv : (r.pullOn s id).Valid)
    (hs : ∀ᶠ z in q.around x, q'.mem z → s (f z)) :
    q'.SmoothNear (r.pullOn s id) d f x :=
  (hf.change_src hd.src hx hd.op).pullOn hv
    ((hd.src.around_mem hx).mp (hs.filter_mono hd.around))

end

lemma gas_retract
    (h : Area (gasMode α) p d m M K P F ε) (hp : 0 < p) (hk : k ∈ Icc m M)
    (hy : close (gasMode α) m K (ε / 2) y) (hm : (seedC (gasMode α) k).mem y) (hc : IsCSS y) :
    GasRetracts α p d k P F y := by
  have ha := h.halo hk hy hm
  have hw := seedC_solid.valid.around_self ha
  have hm' := mem_cssG.mpr ⟨hc, hm⟩
  exact {
    reg := (hw.solved (fun _ => hc)).reg hp dvd_rfl ((hw.css rfl hc).loops p)
    smooth := restrict_smooth hw.smooth (css_drop seedC_solid.valid) hm'
      (cssG_valid seedC_solid.valid)
      (ha.mono fun _ hz hz' => hz.css rfl (mem_cssG.mp hz').1)
    fake_zero := hw.fake_zero
    fake_eq := hw.fake_eq
    fake_smooth := by
      have h₁ := css_drop hw.smooth.src
      have h₂ := css_drop (cdGauge_valid (E := EAlg.Ten ℝ) (n := 4) (k - 2))
      apply restrict_smooth hw.fake_smooth (h₁.prod h₂)
        ((mem_prod h₁.src h₂.src).mpr ⟨hm', h₂.src.zero_mem⟩)
        (cssG_valid seedC_solid.valid)
      filter_upwards [h.disk hk.1 hy] with z hz hz'
      obtain ⟨_, hz'⟩ := hz'
      exact (hz (hz'.1.1.loops p) (hz'.2.1.loops p)).2 rfl }

/-! ## Returning to vacuum notation -/

@[expose] public def inc : Tensor →ₗ[ℝ] Seed := LinearMap.inl ℝ _ _

lemma op_inc : BoundOp (cdGauge k) (seedC c k) inc :=
  .of_ball (cdGauge_valid _) seedC_solid.valid _ (fun _ _ h => seedC_vac.mpr h)

@[expose] public def vacP (P : Seed → Seed) (g : Tensor) := (P (inc g)).1

def vacF (F : Seed × Tensor → Seed) (x : Tensor × Tensor) := (F (inc x.1, x.2)).1

variable {g : Tensor}

namespace Works
variable (h : Works (vacMode α) p d k M P F (inc g))
include h

lemma input : (cdGauge k).mem g :=
  mem_seedC_vac.mp h.smooth.mem

public lemma vac_smooth : (cdGauge k).SmoothNear (cdGauge (k - loss d)) d (vacP P) g :=
  (h.smooth.pre inc (cdGauge_valid _) h.input op_inc.op).fst (cdGauge_valid _)

lemma vac_fake_smooth : ((cdGauge k).prod (cdGauge (k - 2))).SmoothNear
    (cdGauge (k - loss d)) d (vacF F) (g, 0) := by
  have h₂ := Drop.refl (cdGauge_valid (E := EAlg.Ten ℝ) (n := 4) (k - 2))
  have hi := (op_inc (c := vacMode α) (k := k)).prod (BoundOp.of_drop h₂)
  exact (h.fake_smooth.pre (z := (g, 0)) (inc.prodMap LinearMap.id) hi.src
    ((mem_prod (cdGauge_valid _) h₂.src).mpr ⟨h.input, h₂.src.zero_mem⟩) hi.op).fst
      (cdGauge_valid _)

lemma out : P (inc g) = inc (vacP P g) := by
  obtain ⟨_, hz⟩ := h.smooth.apply_mem
  exact Prod.ext rfl (hz.2.1 rfl)

public lemma vac_solved : Solved (vacMode α) p M (inc (vacP P g)) :=
  h.out ▸ h.solved (by intro h; cases h)

lemma vac_shift (i : ℤ) :
    vacP P (scroll (i * p) g) = scroll (i * p) (vacP P g) := by
  have he : inc (scroll (i * p) g) = scroll (i * p) (inc g) :=
    rfl
  rw [vacP, he, h.shift]
  rfl

public lemma vac_loops (hl : Loops p g) : Loops p (vacP P g) :=
  (h.loops (hl.prod .zero)).fst

public lemma vac_fixed (hv : Vac α g) : vacP P g = g := by
  rw [vacP, h.fake_eq (R := 0) .zero (by rw [sub_zero]; exact exactSeed_vac.mpr hv),
    h.fake_zero, add_zero]
  rfl

end Works

lemma vac_retract
    (h : Area (vacMode α) p d m M K P F ε) (hp : 0 < p)
    (hk : k ∈ Icc m M) (hy : close (vacMode α) m K (ε / 2) (inc g))
    (hg : (cdGauge k).mem g) (hl : Loops p g) :
    Retracts α p d k (vacP P) (vacF F) g := by
  have ha := h.halo hk hy (mem_seedC_vac.mpr hg)
  have hw := seedC_solid.valid.around_self ha
  have hg' := mem_loopsG.mpr ⟨hl, hg⟩
  exact {
    reg := plot_vac.mp (hw.vac_solved.reg hp dvd_rfl ((hw.vac_loops hl).prod .zero))
    smooth := restrict_smooth hw.vac_smooth (loops_drop (cdGauge_valid _))
      hg' (loopsG_valid (cdGauge_valid _))
      (((op_inc.around hg).eventually ha).mono fun _ hz hz' => hz.vac_loops (mem_loopsG.mp hz').1)
    fake_zero := congrArg Prod.fst hw.fake_zero
    fake_eq := by
      intro R hR hc
      have hstress : stressOp (inc g) = grav g := stressOp_vac g
      exact congrArg Prod.fst (hw.fake_eq hR (by rwa [hstress]))
    fake_smooth := by
      have h₁ := loops_drop (p := p) hw.vac_smooth.src
      have h₂ := loops_drop (p := p) (cdGauge_valid (E := EAlg.Ten ℝ) (n := 4) (k - 2))
      apply restrict_smooth hw.vac_fake_smooth (h₁.prod h₂)
        ((mem_prod h₁.src h₂.src).mpr ⟨hg', h₂.src.zero_mem⟩)
        (loopsG_valid (cdGauge_valid _))
      have ht := ((op_inc (c := vacMode α)).prod (BoundOp.of_drop (Drop.refl h₂.tgt))).around
        hw.vac_fake_smooth.mem
      filter_upwards [ht.eventually (h.disk hk.1 hy)] with z hz hz'
      obtain ⟨_, hz'⟩ := hz'
      exact (hz (hz'.1.1.prod .zero) hz'.2.1).1.fst }

public lemma vac_cloud {L : Set Tensor}
    (ha : IsCut α) (hp : 0 < p) (hd : 1 ≤ d)
    (hm : coreLevel + loss d ≤ m) (hM : m ≤ M)
    (hc : (cdGauge m).Compact L) (hr : ∀ g ∈ L, Plot (vacMode α) p (inc g))
    (hD : ∀ g ∈ L, Damped M g) :
    Cloud (vacMode α) p d m M (inc '' L) where
  ha := ha
  hp := hp
  hd := hd
  hm := hm
  high := hM
  low := by omega
  flat h := by cases h
  compact := compact_image_around hc (fun _ h => op_inc.mem (hc.mem h))
    (fun _ h => op_inc.around (hc.mem h))
  reg := by
    rintro _ ⟨g, hg, rfl⟩
    exact hr g hg
  damped := by
    rintro _ ⟨g, hg, rfl⟩
    exact hD g hg
  gentle _ _ h := by cases h

public theorem retract (H : Construction) : RetractAPI where
  vac ha hp hd hm hM hc hr hD := by
    have h := vac_cloud ha hp hd hm hM hc (fun _ hg => (hr _ hg).toSeed) hD
    obtain ⟨P, F, hw⟩ := H h
    obtain ⟨ε, he⟩ := hw.area h
    refine ⟨ε / 2, half_pos he.pos, vacP P, vacF F, ?_⟩
    rintro k hk g hl hg ⟨g₀, h₀, hg'⟩
    refine vac_retract he hp hk ⟨inc g₀, ⟨g₀, h₀, rfl⟩, ?_⟩ (hl.cd_mem hp hg)
      ((loops_field _).mpr hl)
    rw [← map_sub]
    exact seedC_vac.mpr hg'
  gas {α p d k K} ha hp hd hk hc _ hr hg := by
    have h : Cloud (gasMode α) p d k k K :=
      ⟨⟨ha, hp, by omega, le_rfl, hc, fun _ hy => hr _ hy,
        fun _ hy => (hg _ hy).damped.of_le (le_gasBudget _),
        fun _ hy _ => hg _ hy⟩, hd, hk, fun _ => rfl⟩
    obtain ⟨P, F, hw⟩ := H h
    obtain ⟨ε, he⟩ := hw.area h
    refine ⟨ε / 2, half_pos he.pos, P, F, fun y hy hc' =>
      gas_retract he hp ⟨le_rfl, le_rfl⟩ hc' ?_ hy⟩
    obtain ⟨y₀, h₀, hh⟩ := hc'
    simpa only [sub_add_cancel] using seedC_solid.valid.add_mem ⟨_, hh⟩ (hc.mem h₀)

/-! ## Plain pacing -/

open Paste
variable {f : ℤ → Tensor} {L : Set Tensor} {δ : ℝ}

/-- The compact family of phases, not necessarily vacua. -/
structure Parade (p m : ℕ) (L : Set Tensor) : Prop where
  hp : 0 < p
  compact : (cdGauge m).Compact L
  loops ⦃g : Tensor⦄ : g ∈ L → Loops p g

namespace Parade
variable (h : Parade p m L)
include h

lemma shift (hf : Slow m L δ f) (j : ℤ) :
    paste p (fun i => f (i + j)) = scroll (j * p) (paste p f) :=
  paste_shift h.hp (fun i => h.loops (hf.mem i))
    (fun i => (h.compact.mem (hf.mem i)).choose_spec.1.at_zero) j

lemma uniform :
    ∃ B, ∀ ⦃δ : ℝ⦄ ⦃f⦄, Slow m L δ f → cdGauge m (paste p f) B := by
  obtain ⟨C, hC⟩ := paste_bound 4 h.hp m
  obtain ⟨M, hM⟩ := h.compact.bound (cdGauge_valid _)
  exact ⟨_, fun _ _ hf => hC.bound (fun i => hM _ (hf.mem i))⟩

lemma shadow (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ ⦃δ : ℝ⦄ ⦃f⦄, Slow m L δ f → ∀ j : ℤ, ∀ x ∈ band (-R) R,
      cnorm m (scroll (j * p) (paste p f) - f j) x ≤ B * δ := by
  obtain ⟨C, hC⟩ := paste_bound 4 h.hp m
  let A := |R| / Cyl.shift p
  have hA : 0 ≤ A := div_nonneg (abs_nonneg _) (step_pos h.hp).le
  refine ⟨C * (A + 1), mul_pos hC.pos (by positivity), ?_⟩
  intro δ f hf j x hx
  exact hC.shadow h.hp (fun i => h.loops (hf.mem i))
    (fun i => (h.compact.mem (hf.mem i)).choose_spec.1.at_zero) hf.step j hx

lemma plain : Pace p m m L 1 (paste p) where
  pos := one_pos
  mem _ hf := let ⟨B, hB⟩ := h.uniform; ⟨B, hB hf⟩
  fixed _ _ := paste_const ..
  shift _ := h.shift
  continuous _ _ ε hε := by
    obtain ⟨C, hC⟩ := paste_bound 4 h.hp m
    refine ⟨ε / C, div_pos hε hC.pos, fun _ hd => ?_⟩
    simpa only [mul_div_cancel₀ _ hC.pos.ne'] using hC.delta hd
  shadow R ε hε := by
    obtain ⟨B, hB, hb⟩ := h.shadow R
    refine ⟨min (ε / B) 1, ⟨lt_min (div_pos hε hB) one_pos, min_le_right ..⟩, ?_⟩
    exact fun f hf i x hx =>
      (hb hf i x hx).trans ((le_div_iff₀' hB).mp (min_le_left ..))

/-- Pasting slowly-switching phases gives a track of the compact family. -/
lemma tracks {δ : Hy ℝ} (hd : Near (𝓝 0) δ) {f : Hy (ℤ → Tensor)}
    (hf : Ev (Slow m L δ f)) :
    Tracks p (cdGauge m) L (paste p f) := by
  obtain ⟨D, hD⟩ := h.uniform
  have hg : Ev (cdGauge m (paste p f) D) := hf.mono fun h => hD h
  refine ⟨⟨D, hg, Budget.base.of_bound (.const _)⟩, ?_⟩
  intro i
  have hm : Ev (f i ∈ L) := hf.mono fun h => h.mem i
  obtain ⟨a, ha, hh⟩ := compact_shadow h.compact (cdGauge_valid _) hm
  have ht : Near (𝓝 0) (scroll (i * p) (paste p f) - f i) := by
    apply tendsto_pi_nhds.mpr
    intro x
    by_cases hx : x = 0
    · apply tendsto_const_nhds.congr'
      filter_upwards [hg, hm] with n hg hm
      have hz := (h.compact.mem hm).choose_spec.1.at_zero
      rw [hx, Pi.sub_apply, scroll_apply, (dy_eq_zero _).mpr rfl, hg.1.at_zero, hz, sub_self]
      rfl
    obtain ⟨B, _, hb⟩ := h.shadow |ell x|
    have hxd : x ∈ band (-|ell x|) |ell x| := ⟨hx, neg_abs_le _, le_abs_self _⟩
    have hbδ : Near (𝓝 0) (B * δ) := by simpa only [mul_zero, Near] using hd.tendsto.const_mul B
    exact squeeze_zero_norm' (hf.mono fun h =>
      (norm_le_cnorm m _ x).trans (hb h i x hxd)) hbδ.tendsto
  refine ⟨a, ha, ?_⟩
  simpa only [sub_add_cancel, zero_add, Near] using ht.tendsto.add (cdGauge_solid.near hh).tendsto

end Parade

/-! ## Pacing vacuum -/

lemma Weave.usable (h : Weave (vacMode α) p d m m (inc '' L) P F)
    (hl : Parade p m L) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ f, Slow m L δ f →
      Works (vacMode α) p d m m P F (inc (paste p f)) ∧
      cdGauge (m - loss d) (vacP P (paste p f) - paste p f) ε := by
  let δ : Hy ℝ := 1 / ((UIdx.index : ℝ) + 1)
  have hd : Near (𝓝 0) δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop.2 ev_index)
  have ht : Ev (∀ f, Slow m L δ f →
      Works (vacMode α) p d m m P F (inc (paste p f)) ∧
      cdGauge (m - loss d) (vacP P (paste p f) - paste p f) ε) := by
    refine ev_forall.mpr fun f => ev_imp.mpr fun hf => ?_
    have ht := hl.tracks hd hf
    have hy : Tracks p (seedC (vacMode α) m) (inc '' L) (inc (paste p f)) :=
      ht.transfer _ (op_inc.gbound ht.bound) fun _ _ _ ha =>
        ha.map (continuous_id.prodMk continuous_const).continuousAt
    have hw := h.works ⟨le_rfl, le_rfl⟩ hy hy.bound.mem
    have hs := seedC_solid.valid.evValid.little_one.mp (h.small hy) ε he
    exact hw.and (hs.mono fun h => h.1)
  obtain ⟨i, hi⟩ := ht.exists
  exact ⟨@δ i, by unfold δ; positivity, hi⟩

lemma Weave.finish (h : Weave (vacMode α) p d m m (inc '' L) P F)
    (hl : Parade p m L) (hd : 1 ≤ d) (hv : ∀ g ∈ L, Vac α g) :
    ∃ δ, VacPace α p m (m - loss d) L δ (vacP P ∘ paste p) := by
  obtain ⟨δ, hd', hu⟩ := h.usable hl 1 one_pos
  have hs {f} (hf : Slow m L δ f) (j : ℤ) :
      (vacP P ∘ paste p) (fun i => f (i + j)) = scroll (j * p) (vacP P (paste p f)) := by
    rw [Function.comp_apply, hl.shift hf, (hu f hf).1.vac_shift]
  refine ⟨δ, {
    pos := hd'
    mem f hf := (hu f hf).1.vac_smooth.apply_mem
    fixed := ?_
    shift _ := hs
    continuous := ?_
    shadow := ?_
    vac f hf := exactSeed_vac.mp (hu f hf).1.vac_solved.exactSeed
    damped f hf := (hu f hf).1.vac_solved.damped
    reg := ?_
  }⟩
  · intro g hg
    have hw := (hu _ (Slow.const hg hd'.le)).1
    rw [paste_const] at hw
    rw [Function.comp_apply, paste_const, hw.vac_fixed (hv _ hg)]
  · intro f hf ε he
    obtain ⟨C, hC⟩ := paste_bound 4 hl.hp m
    obtain ⟨a, ha, ha'⟩ := (cdGauge_valid _).around_iff.mp
      (((hu _ hf).1.vac_smooth.around hd).eventually ((cdGauge_valid _).around_ball he))
    refine ⟨a / C, div_pos ha hC.pos, fun f' hf' => ha' _ ?_⟩
    simpa only [mul_div_cancel₀ _ hC.pos.ne'] using hC.delta hf'
  · intro R ε he
    obtain ⟨a, ha, ha'⟩ := hl.plain.shadow R (ε / 2) (half_pos he)
    obtain ⟨b, hb, hb'⟩ := h.usable hl (ε / 2) (half_pos he)
    refine ⟨min a (min b δ), ⟨lt_min ha.1 (lt_min hb hd'), by simp⟩, ?_⟩
    intro f hf i x hx
    have hf' := hf.mono (min_le_left ..)
    have hlower : ((m - loss d : ℕ) : WithTop ℕ∞) ≤ m := Nat.cast_le.mpr (Nat.sub_le ..)
    have hg := (hl.plain.cd (hf'.mono ha.2)).of_le hlower
    have hfi := (hl.compact.mem (hf.mem i)).choose_spec.1.of_le hlower
    have hz := CdBall.recenter (hb' f (hf.mono (by simp))).2 (i * p)
    have hn := (cnorm_add hz.isCd ((hg.recenter (i * p)).sub hfi) hx.1).trans
      (add_le_add (hz.bound hx.1)
        ((cnorm_mono (Nat.sub_le ..)).trans (ha' _ hf' i x hx)))
    rwa [map_sub, sub_add_sub_cancel, add_halves] at hn
  · intro f hf q hq hper
    have hh := hs hf q
    rw [show (fun i => f (i + q)) = f from funext hper] at hh
    have hlo : Loops (q * p) (vacP P (paste p f)) := by
      rw [Loops, Nat.cast_mul]
      exact hh.symm
    exact plot_vac.mp ((hu f hf).1.vac_solved.reg (mul_pos hq hl.hp)
      (dvd_mul_left ..) (hlo.prod .zero))

public theorem pace (H : Construction) : PaceAPI where
  plain hp hc he :=
    ⟨_, _, Parade.plain ⟨hp, hc, fun _ hx => (loops_field _).mpr (he _ hx)⟩⟩
  vac ha hp hm hc hr hD := by
    obtain ⟨_, _, h⟩ := H (vac_cloud ha hp le_rfl hm le_rfl hc
      (fun _ hg => (hr _ hg).toSeed) hD)
    obtain ⟨_, hh⟩ := h.finish ⟨hp, hc, fun _ hx => (hr _ hx).loops⟩ le_rfl
      (fun _ hx => (hr _ hx).vac)
    exact ⟨_, _, hh⟩

end Finalize
end

/-!
# Projecting the Picard iterate

At CSS stations (needed in the gas construction) our solution should
commute with **all** dilations, even if using operators only designed
for the periodic problem. Postprocess the control slot of the iterate
by averaging dilations over one period.

* The average must be bounded on all fields under consideration (also
  nonperiodic and regardless of the data), so the same smooth map
  can be used for nearby arguments.
* At periodic arguments the average is CSS. At CSS data, the linear
  equation with invariant right hand side solved by the preprocessed
  control is thus still solved after averaging (at a fixed point).
* For this last argument we can use mere C spaces. The finite averages
  converge to the processed control with one step down in regularity.

Also encode a switch between this procedure and no processing.
-/

open Cyl Filter Set
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut SystemCache

namespace Reynolds

variable {p : ℕ}

def factor (p : ℕ) (t : ℝ) := (2 : ℝ) ^ (p * t)

lemma factor_pos (p : ℕ) (t : ℝ) : 0 < factor p t := by unfold factor; positivity

lemma factor_add (s t : ℝ) : factor p (s + t) = factor p s * factor p t := by
  unfold factor
  rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

lemma factor_one : factor p 1 = 2 ^ (p : ℤ) := by simp [factor]

lemma factor_cd (p : ℕ) (k : ℕ) : ContDiff ℝ k (factor p) := by
  unfold factor
  simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  fun_prop

lemma factor_surj (hp : 0 < p) {a : ℝ} (ha : 0 < a) : ∃ t, factor p t = a := by
  refine ⟨Real.log a / Real.log 2 / p, ?_⟩
  rw [factor, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ (by positivity : (p : ℝ) ≠ 0),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', Real.exp_log ha]

section Riemann

open MeasureTheory intervalIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}

lemma riemann (hf : Continuous f) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (i / (n : ℝ))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hc (ε / 2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop δ⁻¹)] with n hn hnδ
  have hn' : 0 < (n : ℝ) := by positivity
  have hnδ' : (n : ℝ)⁻¹ < δ := by simpa using one_div_lt_one_div_of_lt (inv_pos.mpr hδ) hnδ
  let a (i : ℕ) := i / (n : ℝ)
  have hs := sum_integral_adjacent_intervals (n := n) (a := a) (μ := volume)
    (fun _ _ => hf.intervalIntegrable _ _)
  rw [show a 0 = 0 by simp [a], show a n = 1 from div_self hn'.ne'] at hs
  rw [dist_eq_norm, ← hs, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum
    (g := fun _ => ε / 2 * (n : ℝ)⁻¹) ?_)) ?_
  · intro i hi
    have hi' : a (i + 1) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.mem_range.mp hi)) hn'.le
    have ha : a (i + 1) - a i = (n : ℝ)⁻¹ := by dsimp [a]; push_cast; ring
    have hm : a i ≤ a (i + 1) := sub_nonneg.mp (ha.symm ▸ inv_nonneg.mpr hn'.le)
    have hi'' : 0 ≤ a i := by unfold a; positivity
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a i) (b := a (i + 1)) (f := fun t => f (a i) - f t) (C := ε / 2) (by
        rw [uIoc_of_le hm]
        intro t ht
        rw [← dist_eq_norm]
        refine (hd _ ⟨hi'', hm.trans hi'⟩ _ ⟨hi''.trans ht.1.le, ht.2.trans hi'⟩ ?_).le
        rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        exact (sub_le_sub ht.2 (le_refl (a i))).trans_lt (ha.symm ▸ hnδ'))
    rwa [intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
      intervalIntegral.integral_const, abs_of_nonneg (sub_nonneg.mpr hm), ha] at hbound
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (ε / 2),
      mul_inv_cancel_left₀ hn'.ne']
    exact half_lt_self hε

omit [CompleteSpace E] in
/-- We want a linear processor defined on all inputs for convenient
bookkeeping (its behavior on ill-behaved fields does not matter). -/
lemma integral_exists : ∃ L : (ℝ → E) →ₗ[ℝ] E,
    ∀ f, Continuous f → L f = ∫ t in (0 : ℝ)..1, f t := by
  let P : Submodule ℝ (ℝ → E) := {
    carrier := {f | Continuous f}
    add_mem' := Continuous.add
    zero_mem' := continuous_const
    smul_mem' := fun a _ hf => Continuous.const_smul hf a }
  let L : P →ₗ[ℝ] E := {
    toFun f := ∫ t in (0 : ℝ)..1, f.val t
    map_add' f g := intervalIntegral.integral_add
      (Continuous.intervalIntegrable f.property _ _)
      (Continuous.intervalIntegrable g.property _ _)
    map_smul' a f := intervalIntegral.integral_smul a f.val }
  obtain ⟨L', he⟩ := L.exists_extend
  exact ⟨L', fun f hf => LinearMap.congr_fun he (⟨f, hf⟩ : P)⟩

def integ : (ℝ → E) →ₗ[ℝ] E := integral_exists.choose

omit [CompleteSpace E] in
lemma integ_eq (hf : Continuous f) : integ f = ∫ t in (0 : ℝ)..1, f t :=
  integral_exists.choose_spec _ hf

end Riemann

/-! ## Tile averages -/

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [Dilate E]
    [AddCommGroup F] [Module ℝ F] [Dilate F]

def tile (p n : ℕ) (x : E) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, dilate (factor p (i / (n : ℝ))) x

variable {n : ℕ} {x : E} {q : Gauge E}

lemma map_tile (L : E →ₗ[ℝ] F)
    (h : ∀ a, 0 < a → L (dilate a x) = dilate a (L x)) :
    L (tile p n x) = tile p n (L x) := by
  rw [tile, tile, map_smul, map_sum]
  simp_rw [h _ (factor_pos ..)]

lemma loops_tile (h : Loops p x) : Loops p (tile p n x) := by
  rw [Loops, map_tile (scroll p) (fun _ _ => dilate_comm ..), h.eq]

lemma tile_ball (hq : q.Valid) {r : ℝ}
    (hx : ∀ a, 0 < a → q (dilate a x) r) : q (tile p n x) r := by
  rcases n.eq_zero_or_pos with hn | hn
  · simp only [tile, hn, Nat.cast_zero, inv_zero, zero_smul]
    exact hq.zero_of_nonneg (hq.nonneg (hx _ one_pos))
  have hn' : 0 < (n : ℝ) := by positivity
  have hs := hq.smul (n : ℝ)⁻¹
    (hq.sum (t := Finset.range n) (fun i _ => hx _ (factor_pos p (i / (n : ℝ)))))
  simpa only [tile, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    abs_of_pos (inv_pos.mpr hn'), inv_mul_cancel_left₀ hn'.ne'] using hs

omit [Dilate F] in
lemma tile_eq (hn : 0 < n) {f : E → F} {y : F} (hf : LinOn q f)
    (hx : ∀ a, 0 < a → q.mem (dilate a x))
    (he : ∀ a, 0 < a → f (dilate a x) = y) :
    f (tile p n x) = y := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd : ∀ i ∈ Finset.range n, q.mem (dilate (factor p (i / (n : ℝ))) x) :=
    fun _ _ => hx _ (factor_pos ..)
  rw [tile, hf.smul _ (hf.src.dom.sum_mem hd), hf.sum hd]
  simp_rw [he _ (factor_pos ..)]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ hn']

variable [TopologicalSpace E] [TopologicalSpace F]
variable {R : E →ₗ[ℝ] E}

/-- Properties of an averager on a given gauge. Convergence here means just
raw convergence (typically pointwise). -/
structure Law (p : ℕ) (R : E →ₗ[ℝ] E) (q : Gauge E) : Prop where
  op : BoundOp q q R
  comm (i : ℤ) (x : E) : R (scroll i x) = scroll i (R x)
  tendsto {x : E} : q.mem x → Tendsto (fun n => tile p n x) atTop (𝓝 (R x))
  css {x : E} : q.mem x → Loops p x → IsCSS (R x)

namespace Law
variable (h : Law p R q)
include h

lemma prod {q' : Gauge F} {S : F →ₗ[ℝ] F} (h' : Law p S q') :
    Law p (R.prodMap S) (q.prod q') where
  op := h.op.prod h'.op
  comm i x := Prod.ext (h.comm i x.1) (h'.comm i x.2)
  tendsto {x} hx := by
    obtain ⟨_, hx⟩ := hx
    refine ((h.tendsto ⟨_, hx.1⟩).prodMk_nhds (h'.tendsto ⟨_, hx.2⟩)).congr fun n => ?_
    exact Prod.ext (map_tile (p := p) (n := n) (x := x) (LinearMap.fst ℝ E F) (fun _ _ => rfl)).symm
      (map_tile (p := p) (n := n) (x := x) (LinearMap.snd ℝ E F) (fun _ _ => rfl)).symm
  css hx hl := by
    obtain ⟨_, hx⟩ := hx
    exact (h.css ⟨_, hx.1⟩ hl.fst).prod (h'.css ⟨_, hx.2⟩ hl.snd)

lemma restrict {s : E → Prop} (hv : (q.pullOn s id).Valid)
    (hm : ∀ x, s x → s (R x)) :
    Law p R (q.pullOn s id) where
  op := h.op.restrict hv hv (fun x _ => hm x)
  comm := h.comm
  tendsto hx := h.tendsto (mem_restrict.mp hx).2
  css hx := h.css (mem_restrict.mp hx).2

open Ultra

omit [Dilate F] [TopologicalSpace F] in
lemma equation [ContinuousSub E] (hp : 0 < p) (hq : Solid q) (hs : Scales q)
    {q' : Gauge E} (hd : Drop q q') (hl : LocalPair q q')
    {f : E → F} {r : Gauge F} (hf : BoundOp q' r f) (hr : r.Separated)
    (hx : q.mem x) (hx' : Loops p x) {y : F}
    (he : ∀ a, 0 < a → f (dilate a x) = y) :
    f (R x) = y := by
  let u : Hy E := tile p UIdx.index x
  have ht : q'.Tendsto @u uf (R x) := by
    apply hl.tendsto_loops hq hp (h.op.mem hx) ((h.css hx hx').loops _)
    · obtain ⟨a, ha⟩ := hx
      exact ⟨a, .of_forall (tile_ball hd.src (fun _ hd => hs hd ha)),
        Budget.base.of_bound (.const _)⟩
    · exact .of_forall (loops_tile hx')
    · exact (h.tendsto hx).comp (tendsto_atTop.2 ev_index)
  apply sub_eq_zero.mp
  apply hr
  apply hf.tgt.tendsto_unique (hf.tendsto (hd.mem (h.op.mem hx)) ht)
  intro ε hε
  filter_upwards [ev_index 1] with i hi
  change r (f (tile p _ x) - y) ε
  rw [tile_eq hi hf.toLinOn (fun _ ha => hd.mem (hs.mem ha hx)) he, sub_self]
  exact hf.tgt.zero_of_nonneg hε.le

end Law
end

/-! ## Average on fields -/

section

variable {n k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def field (p : ℕ) : (V n → E) →ₗ[ℝ] V n → E where
  toFun f x := integ (fun t => f (factor p t • x))
  map_add' f g := funext fun x =>
    integ.map_add (fun t => f (factor p t • x)) (fun t => g (factor p t • x))
  map_smul' c f := funext fun x => integ.map_smul c (fun t => f (factor p t • x))

variable {f : V n → E} {x : V n}

lemma field_comm (i : ℤ) : field p (scroll i f) = scroll i (field p f) := by
  funext x
  exact congrArg integ (funext fun t => congrArg f (smul_comm _ _ x))

lemma field_zero (h : ∀ a : ℝ, 0 < a → f (a • x) = 0) : field p f x = 0 := by
  change integ _ = 0
  exact (congrArg integ (show (fun t => f (factor p t • x)) = 0 from
    funext fun t => h _ (factor_pos ..))).trans (map_zero integ)

lemma continuous_orbit (hf : IsCd k f) (x : V n) :
    Continuous (fun t => f (factor p t • x)) := by
  by_cases hx : x = 0
  · simp only [hx, smul_zero]; exact continuous_const
  exact continuous_iff_continuousAt.mpr (fun t =>
    (hf.continuousAt (smul_ne_zero (factor_pos p t).ne' hx)).comp (f := fun t => factor p t • x)
      ((factor_cd p 0).continuous.continuousAt.smul continuousAt_const))

lemma field_eq (hf : IsCd k f) (x : V n) :
    field p f x = ∫ t in (0 : ℝ)..1, f (factor p t • x) :=
  integ_eq (continuous_orbit hf x)

lemma field_tendsto [CompleteSpace E] (hf : IsCd k f) :
    Tendsto (fun j => tile p j f) atTop (𝓝 (field p f)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  rw [field_eq hf x]
  simp only [tile, Pi.smul_apply, Finset.sum_apply, dilate_apply]
  exact riemann (f := fun t => f (factor p t • x)) (continuous_orbit hf x)

lemma field_css (hp : 0 < p) (hf : IsCd k f) (hl : Loops p f) :
    IsCSS (field p f) := by
  intro a ha
  obtain ⟨s, rfl⟩ := factor_surj hp ha
  funext x
  rw [dilate_apply, field_eq hf, field_eq hf]
  let g (t : ℝ) := f (factor p t • x)
  have hg : Function.Periodic g 1 := by
    intro t
    unfold g
    rw [add_comm, factor_add, factor_one, mul_smul]
    exact hl.echo _
  have he : (fun t => f (factor p t • factor p s • x)) = fun t => g (s + t) :=
    funext fun t => by unfold g; rw [add_comm, factor_add, mul_smul]
  rw [he, intervalIntegral.integral_comp_add_left, add_zero, hg.intervalIntegral_add_eq _ 0,
      zero_add]

open MeasureTheory

lemma field_eq' (hf : IsCd k f) :
    field p f = fun x => ∫ t in Icc (0 : ℝ) 1, f (factor p t • x) := by
  funext x
  rw [field_eq hf x, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

lemma field_cd (hf : IsCd k f) (hx : x ≠ 0) (t : ℝ) :
    ContDiffAt ℝ k (fun z : V n × ℝ => f (factor p z.2 • z.1)) (x, t) :=
  (hf.contDiffAt (smul_ne_zero (factor_pos p t).ne' hx)).comp
    (f := fun z : V n × ℝ => factor p z.2 • z.1) (x, t)
    (((factor_cd _ _).comp contDiff_snd).smul contDiff_fst).contDiffAt

lemma field_bound {r : ℝ} (h : CdBall k f r) : CdBall k (field p f) r where
  isCd := by
    refine ⟨field_zero (fun _ _ => by rw [smul_zero, h.isCd.at_zero]), fun hx => ?_⟩
    rw [field_eq' h.isCd]
    exact contDiffAt_setIntegral_compact isCompact_Icc (fun t _ => field_cd h.isCd hx t)
      (by simp)
  nonneg := h.nonneg
  bound {x} hx := by
    rw [cnorm, field_eq' h.isCd]
    refine (jnorm_setIntegral_compact
      (f := fun y t => f (factor p t • rad x • y)) (C := r)
      isCompact_Icc ?_ ?_).trans (by simp [measureReal_def])
    · intro t _
      have hx' : rad x • dir x ≠ 0 := by rwa [rad_smul_dir]
      exact (field_cd (p := p) h.isCd hx' t).comp
        (f := fun z : V n × ℝ => (rad x • z.1, z.2)) (dir x, t) ((contDiff_fst.const_smul _).prodMk
        contDiff_snd).contDiffAt
    · exact fun t _ => (cdBall_dilate (factor_pos p t) h).bound hx

lemma field_law [CompleteSpace E] (hp : 0 < p) :
    Law p (field (E := E) (n := n) p) (cdGauge k) where
  op := .of_ball (cdGauge_valid _) (cdGauge_valid _) _ (fun _ _ => field_bound)
  comm i _ := field_comm i
  tendsto hf := field_tendsto hf.choose_spec.1
  css hf := field_css hp hf.choose_spec.1

end

lemma Law.cap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : Gauge (V 4 → E)}
    (h : Law p (field p) q) (α : ℝ) :
    Law p (field p) (capG α q) :=
  h.restrict (capG_valid h.op.src) fun _ hc _ hx =>
    field_zero fun _ ha => hc _ ((smul_mem_region ha).mpr hx)

/-! ## Launch field by unpacking -/

open Gas

def launch (p : ℕ) : Launch →ₗ[ℝ] Launch :=
  (unpack 1).comp ((field p).comp pack)

variable {l k : ℕ} {c : Mode}

lemma law_phase (hp : 0 < p) :
    Law p (launch p) (phaseGauge 1 l) := by
  have h := field_law (n := 3 + 3) (E := ℝ) (k := l) hp
  have hb := pack_boundOp (n := 3) (k := l) one_ne_zero
  exact {
    op := (unpack_boundOp one_ne_zero).comp (h.op.comp hb)
    comm i x := by
      change unpack 1 (field p (pack (scroll i x))) = scroll i (unpack 1 (field p (pack x)))
      rw [pack_scroll, h.comm, unpack_scroll]
    tendsto {x} hx := by
      refine (continuous_unpack.continuousAt.tendsto.comp (h.tendsto (hb.mem hx))).congr ?_
      intro n
      change unpack 1 (tile p n (pack x)) = _
      rw [map_tile _ (fun _ ha => unpack_dilate ha), unpack_pack_of_mem hx]
    css {x} hx hl a ha := by
      have hl' : Loops p (pack x) := by rw [Loops, ← pack_scroll, hl.eq]
      change dilate a (unpack 1 (field p (pack x))) = unpack 1 (field p (pack x))
      rw [← unpack_dilate ha, h.css (hb.mem hx) hl' a ha] }

lemma law_launch (hp : 0 < p) :
    Law p (launch p) (launchC c l) :=
  (law_phase hp).restrict launchC_valid fun _ hx hc => by rw [hx hc, map_zero]

def ctrl (p : ℕ) : Ctrl →ₗ[ℝ] Ctrl :=
  ((field p).prodMap (launch p)).prodMap ((field p).prodMap (field p))

lemma law_ctrl (hp : 0 < p) :
    Law p (ctrl p) (ctrlC c k) :=
  ((field_law hp).prod (law_launch hp)).prod (((field_law hp).cap _).prod (field_law hp))

end Reynolds

/-- Cylinder estimates for averaging. -/
public structure StableLoc : Prop where
  bound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℝ} (hs : 4 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : V 4 → E⦄ ⦃r⦄, hLoc s f r → ∀ a, 0 < a → hLoc s (dilate a f) (C * r)
  closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : ℝ} (hs : 4 ≤ s) {f : ℕ → V 4 → E} {g : V 4 → E} {r : ℝ} :
    Tendsto f atTop (𝓝 g) → (∀ n, hLoc s (f n) r) → hLoc s g r

variable {p k l : ℕ} {c : Mode} {s : ℝ}

namespace Reynolds

variable [SpaceHAPI]

lemma field_law_loc (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : StableLoc) (hs : 4 ≤ s) (hp : 0 < p) :
    Law p (field (n := 4) (E := E) p) (hLoc s) := by
  have hc := field_law (n := 4) (E := E) (k := 0) hp
  have hd : Drop (hLoc s) (cdGauge (n := 4) (E := E) 0) :=
    drop_hLoc_cd (by simpa only [Nat.cast_zero, zero_add])
  obtain ⟨C, hC, hb⟩ := h.bound E hs
  exact {
    op := .linear hd.src hd.src _ ⟨C, hC, fun _ _ hf =>
      h.closed hs (hc.tendsto (hd.mem ⟨_, hf⟩))
        (fun _ => tile_ball hd.src (hb hf))⟩
    comm := hc.comm
    tendsto hf := hc.tendsto (hd.mem hf)
    css hf := hc.css (hd.mem hf) }

lemma law_ctrlH (h : StableLoc) (hp : 0 < p) (hs : 4 ≤ s) :
    Law p (ctrl p) (ctrlH c l s) :=
  let hs' := hs.trans (le_add_of_nonneg_right zero_le_one)
  ((field_law_loc _ h hs' hp).prod (law_launch hp)).prod
    (((field_law_loc _ h hs hp).cap _).prod (field_law_loc _ h hs' hp))

end Reynolds

open Reynolds

/-- Postprocessor: `true` to request CSS output on CSS arguments. This
option yields smoothness also for nearby arguments, but is used for
solving equations only on the CSS locus. -/
public def process (css : Bool) (p : ℕ) : Ctrl →ₗ[ℝ] Ctrl :=
  if css then ctrl p else LinearMap.id

public section

theorem process_false : process false p = LinearMap.id := by unfold process; rfl

variable {css : Bool}

theorem process_scroll (hp : 0 < p) (i : ℤ) (x : Ctrl) :
    process css p (scroll i x) = scroll i (process css p x) := by
  cases css
  · rfl
  · exact (law_ctrl (k := 0) (c := vacMode 0) hp).comm i x

theorem process_ctrlC (hp : 0 < p) :
    BoundOp (ctrlC c k) (ctrlC c k) (process css p) := by
  cases css
  · exact .of_drop (.refl ctrlC_solid.valid)
  · exact (law_ctrl hp).op

theorem process_ctrlH [SpaceHAPI] (h : StableLoc) (hp : 0 < p) (hs : 4 ≤ s) :
    BoundOp (ctrlH c l s) (ctrlH c l s) (process css p) := by
  cases css
  · exact .of_drop (.refl (ctrlH_solid hs).valid)
  · exact (law_ctrlH h hp hs).op

theorem process_css (hp : 0 < p) {x : Ctrl}
    (hx : (ctrlC c k).mem x) (hl : Loops p x) : IsCSS (process true p x) :=
  (law_ctrl hp).css hx hl

/-- Preserve a linear equation if it holds also for the dilates. -/
theorem process_eq (hp : 0 < p) {x : Ctrl} {f : Ctrl → Force} {y : Force}
    (hf : BoundOp (ctrlC c k) (forceC c l) f)
    (hx : (ctrlC c (k + 1)).mem x) (hl : Loops p x)
    (he : ∀ a, 0 < a → f (dilate a x) = y) :
    f (process true p x) = y :=
  (law_ctrl hp).equation hp ctrlC_solid ctrlC_scales
    (ctrlC_drop (Nat.le_succ k)) (ctrlC_localPair (Nat.lt_succ_self k)) hf
    forceC_solid.separated hx hl he

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
