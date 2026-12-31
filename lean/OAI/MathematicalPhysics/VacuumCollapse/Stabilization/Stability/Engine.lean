module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Voltage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabAlmanacBenchLAS
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Micro.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability.Edge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Evolutions on finite slabs

Picard graph argument adapted from Reactor.Ignition. We work on the same
compactum (`arena`) of global fields with controlled wave regularity and
higher time derivatives. Frozen solution on a finite interval returns to
the arena via extension in time.

Observe the extension causes no equation error: each frozen problem
is a linear machine operating on an aligned interval. In the frozen
coefficients the input field is genuinely global; in the output field,
only values during the interval can affect the operator there. At a
fixed point the equation is exactly the desired increment of residuals
on globally defined fields. Thus in this proof we never need uniqueness
or comparison of nonlinear solutions on overlapping intervals. (The
global attraction conclusion drawn later will use uniqueness.)
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology

/-!
## Strong continuity in the wave norm

A machine solution from RunAPI already has wave regularity up to the needed
order (supremum bound with weak continuity). For our full-torus solution we
get strong time continuity too. For this, work in Fourier phase space; fix a
time t, and approximate its data by a finitely supported vector. Subtract
the trajectory constant in time with that value; it has bounded source term.
On a short interval the source costs little, so the forward and backward
wave estimates starting at t show closeness to the same vector.

We use this for the machine at a nonlinear fixed point.
-/

section Continuity

variable {I : Type} {a b t C : ℝ}

/-- Strong continuity from the two-sided estimate and a dense domain. -/
theorem traj_continuous
    {G : ℝ → Op I I} {w v : Wt I} {x : Arr I} {f y : Traj I}
    (hw : BiWP (wg w) a b G C)
    (hc : EntryContinuousOn (Icc a b) G)
    (hm : MapsOn (Icc a b) v w G)
    (hy : TrajSol (fixedQ w) a b (instant G) x f y)
    (hf : (wpg (Icc a b) w).mem f)
    (ht : t ∈ Icc a b) :
    (wg w).Tendsto y (𝓝[Icc a b] t) (y t) := by
  intro ε hε
  -- Accuracy needed at t
  obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, 0 < r ∧ C * r + r < ε := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin.and (((h.const_mul C).add h).eventually
      (gt_mem_nhds (by simpa using hε)))).exists
  -- Finite approximant z
  obtain ⟨z, hz, hnear⟩ : ∃ z, FinSupp z ∧ Ball w (y t - z) r := by
    have fit : Fits w (y t) := pg_eval hy.mem ht
    obtain ⟨J,hJ⟩ := (fit.tendsto_proj r hr).exists
    refine ⟨_, FinSupp.proj_finset J (y t), ?_⟩
    rw [← neg_sub]
    exact hJ.neg
  let Z : Traj I := fun _ => z
  have hZ : TrajSol (fixedQ w) a b (instant G) z (- instant G Z) Z := by
    refine ⟨(FitsOn.const (hz.fits _)).wpg_mem continuousOn_const, rfl, ?_⟩
    rw [add_neg_cancel]
    exact .const _ _
  have he := hy.sub (hw.forward.wp (ht.1.trans ht.2) .rfl).good hZ
  have hGZ : (wpg (Icc a b) w).mem (instant G Z) :=
    (hm.ap (.const (hz.fits _))).wpg_mem (hc.apFin hz)
  obtain ⟨M,hM⟩ := (wpg_valid ..).sub_mem hf ((wpg_valid ..).neg_mem hGZ)
  -- Short intervals
  have h : Tendsto (fun s => s) (𝓝[Icc a b] t) (𝓝 t) := nhdsWithin_le_nhds
  have hlen := ((tendsto_const_nhds (x := t)).max h).sub
    ((tendsto_const_nhds (x := t)).min h)
  have hcost := (((tendsto_const_nhds (x := r)).add (hlen.mul_const M)).const_mul C).add
    (tendsto_const_nhds (x := r))
  filter_upwards [eventually_mem_nhdsWithin,
    hcost.eventually (gt_mem_nhds (by simpa using hr'))] with s hs cost
  have hs₁ := le_min ht.1 hs.1
  have hs₂ := max_le ht.2 hs.2
  have sub := Icc_subset_Icc hs₁ hs₂
  have hw' : BiWP (wg w) (min t s) (max t s) G C :=
    ⟨hw.forward.restrict sub, hw.backward.restrict
      (Icc_subset_Icc (neg_le_neg hs₂) (neg_le_neg hs₁))⟩
  have hz' : Ball w (y s - z) (C * (r + (max t s - min t s) * M)) :=
    (hw'.bound (t := t) ⟨min_le_left .., le_max_left ..⟩
      (he.restrict sub) hnear (hM.mono sub)).bound s ⟨min_le_right .., le_max_right ..⟩
  rw [← sub_sub_sub_cancel_right (y s) (y t) z]
  exact (hz'.sub hnear).mono (le_of_lt cost)

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable [Fintype I] [WaveGenAPI] {r s M : ℝ}

/-- At the top regularity, the usual `Guard` condition estimates `s → s-1`,
but we can also do `s+1 → s`. Immediate from the para comparison. -/
theorem wave_maps (st : Stencil 3)
    {T : Set ℝ} {w : ℝ → WC 3 I} (hw : WC.WaveReg T r M w)
    (hs : (WaveChoice.actual (n := 3)).Allows r s) :
    MapsOn T (waveWt (s+1)) (waveWt s) (fun t => (w t).trueGen) := by
  let p : ParaCfg 3 := ⟨st, 0, true⟩
  let c := WaveChoice.para p p
  have hp : MapsOn T (waveWt (s+1)) (waveWt s) (fun t => c.gen (w t)) := by
    simpa only [add_sub_cancel_right] using
      (hw.gen_maps (by decide) (c := c) (s := s+1) WaveChoice.para_allows)
  have hd : MapsOn T (waveWt (s-1)) (waveWt s)
      ((fun t => (w t).trueGen) - (fun t => c.gen (w t))) :=
    let ⟨_, _, h⟩ := WaveGenAPI.compare (by decide) I c.stencils
      ((by norm_num : (100:ℝ) ≤ _).trans hw.threshold) hs.guard
    ⟨_, fun t ht => h (c := c) rfl rfl (hw.tor t ht)⟩
  rw [← sub_add_cancel (fun t => (w t).trueGen) (fun t => c.gen (w t))]
  exact (hd.wmono (waveWt_mono (by linarith only)) le_rfl).add hp

open SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.WJ Stabilization.Branching.WJ

variable [PhaseAPI] [BasicTorAPI] [WaveWPAPI]

theorem tor_continuous (st : Stencil 3) (hab : a < b)
    {l : Ground (LC I ℝ)} (hl : WC.WaveReg (Icc a b) r M (lcWave l))
    (hs : 1 ≤ s) (hs' : s ≤ r+1)
    {f u : Ground (I → ℝ)} (hu : TorSol (Icc a b) l f u)
    (hw : (Wave s (Icc a b)).mem u)
    (hf : (WS (s-1) 0 (Icc a b)).mem f)
    (ht : t ∈ Icc a b) :
    (Phase.gauge s).Tendsto u.pair (𝓝[Icc a b] t) (u.pair t) := by
  obtain ⟨K, hK⟩ := PhaseAPI.props I ℝ
  have hs₀ : -(r/2) ≤ s := by linarith only [hs, hl.threshold]
  obtain ⟨_, _, wp⟩ := true_biWP_uniform I hs₀ hs' M (b-a)
  have hy := hu.traj hab hl hs hs' ht (Wave_pair_mem hw ht) hf
  obtain ⟨_, hf⟩ := hf
  have hy' := traj_continuous (wp le_rfl hl)
    (hl.gen_cont (by decide) .actual)
    (wave_maps st hl (WaveChoice.actual_allows.mpr ⟨hs₀,hs'⟩)) hy
    (hK.path_force (pg_cont (hu.facts hab hl).force) hf).mem ht
  intro ε hε
  filter_upwards [eventually_mem_nhdsWithin, hy' (K⁻¹*ε) (mul_pos (inv_pos.mpr hK.pos) hε)]
    with z hzᵢ hz
  rw [← mul_inv_cancel_left₀ hK.pos.ne' ε]
  exact hK.of_analyze (phaseCP_of_mem (Phase.gauge_valid.sub_mem
    (Wave_pair_mem hw hzᵢ) (Wave_pair_mem hw ht))) (by rw [map_sub]; exact hz)

open SmoothBranching.Ha Stabilization.Branching.Ha

theorem machine_continuous [DelayAPI] (hab : a < b)
    {l : Machine I} {c : Shop} {u : Ground (I → ℝ)}
    (ho : c.out = univ) (hc : l.choice = .actual) (hk : l.k = 0)
    (hl : l.Ready c r (Icc a b)) (ha : l.Aligned a)
    (hs : 1 ≤ s) (hs' : s ≤ r+1)
    (hu : l.Sol c s (Icc a b) 0 u) (ht : t ∈ Icc a b) :
    (Phase.gauge s).Tendsto u.pair (𝓝[Icc a b] t) (u.pair t) := by
  obtain ⟨_,hl⟩ := hl
  obtain ⟨_,hf⟩ := Shop.force_valid.neg_mem (hl.delay.force_mem (Delay.window_Icc ha)
    (Wave_mem_of_le hu.wave hs) hs')
  have tor : TorSol (Icc a b) l.lc (-l.delay.actL u) u := by
    refine ⟨hu.smooth, fun z hz => ?_, fun z hz x => ?_⟩
    · exact (phaseCP_of_mem (Wave_pair_mem hu.wave hz)).1.2
    · have e := hu.eqn z hz (x := x) (by rw [ho]; exact mem_univ _)
      rw [Machine.op_def, LinearMap.add_apply, Pi.add_apply, l.now_apply hu.smooth hz,
        hk, He.Damp.op_off, Pi.zero_apply, add_zero, Pi.add_apply, hc, WaveChoice.op_actual] at e
      exact eq_neg_of_add_eq_zero_left e
  exact tor_continuous c.st hab (machine_waveReg hl) hs hs' tor hu.wave
    ⟨_,(Shop.forceBall hf).ws⟩ ht

end Continuity

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
open scoped Stabilization.Branching.FastGround

variable {γ k : ℕ} {h : Cell} {P : ℝ}

/-!
## Uniform frozen-coefficient estimates

Adapting Reactor from bi-infinite problems to Cauchy evolution.
Around a fixed periodic background, freeze at an iterate in a sufficiently small
closed ball (in the same number of derivatives as we evolve). The secant ray
between background and iterate furnishes a linear machine `sec`, including its
delays. On a bounded interval we price it by linear energy estimates, on arbitrarily
long intervals (assuming stability) by Grid, then recover high time regularity
estimates by time boot. As in Reactor, the small ball is found by absolute NSA.

No actual equation required on the background.
-/

section Frozen
open scoped SmoothBranching.FilterAll

section Homogeneous

variable {I : Type} [Fintype I]
variable {l : Machine I} {c : Shop} {s b C C' α α' A : ℝ} {u : Ground (I → ℝ)}

@[expose] public def Decays (s b : ℝ) (u : Ground (I → ℝ)) (A C α : ℝ) : Prop :=
  ∀ t ∈ Icc 0 b, Phase.gauge s (u.pair t) (C * Real.exp (-α * t) * A)

lemma Decays.wave (w : Decays s b u A C α) (cd : u.Class 1 (Icc 0 b)) (hA : 0 ≤ A)
    (hc : 0 ≤ C) (ha : 0 ≤ α) : Wave s (Icc 0 b) u (C*A) :=
  ⟨mul_nonneg hc hA, cd, fun t ht => Phase.gauge_valid.mono (w t ht)
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht.1))) hA)⟩

lemma Decays.weaken (w : Decays s b u A C α) (hA : 0 ≤ A) (hc : 0 ≤ C)
    (hc' : C ≤ C') (ha : α' ≤ α) : Decays s b u A C' α' := by
  intro t ht
  exact Phase.gauge_valid.mono (w t ht) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg hc' (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg ha) ht.1)) hc (Real.exp_pos _).le) hA)

private lemma decays_of_grid [GridAPI]
    (g : l.Grid c P s univ α C) (ha : α < 0)
    (sol : l.Sol c 20 (Icc 0 b) 0 u)
    (hx : Phase.gauge s (u.pair 0) A) :
    Decays s b u A (Machine.toll P α C) (-α) := by
  intro t ht
  rw [neg_neg, mul_assoc, ← add_zero (Real.exp _ * A)]
  have H := GridAPI.weigh_exp g (i := 0) (B := 0) (A := A) (f := 0) (u := u) (β := 0)
    (z := t) (j := ⌈t/P⌉) (subset_univ _) ?_
    ((div_le_iff₀ g.period).mp (Int.le_ceil _)) ?_ ?_ Shop.force_valid.zero_mem ha ?_
  · simpa only [Int.cast_zero, zero_mul, zero_div, sub_zero] using H
  · rw [Int.cast_zero, zero_mul]; exact ht.1
  · rw [Int.cast_zero, zero_mul]; exact sol.mono (Icc_subset_Icc_right ht.2)
  · rw [Int.cast_zero, zero_mul]; exact hx
  · intro t _
    rw [zero_mul]
    exact (torGauge_valid _).zero

private lemma decays_of_estimate (h : l.Estimate c s 0 b C) (hb : b ≤ P)
    (sol : l.Sol c 20 (Icc 0 b) 0 u) (hx : Phase.gauge s (u.pair 0) A) :
    Decays s b u A (max C 1 * Real.exp P) 1 := by
  intro t ht
  refine Phase.gauge_valid.mono ((h.hom sol hx).pair t ht)
    (mul_le_mul_of_nonneg_right ?_ (Phase.gauge_valid.nonneg hx))
  rw [neg_one_mul, mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
  exact (le_max_left C 1).trans (le_mul_of_one_le_right
    (zero_le_one.trans (le_max_right _ _)) (Real.one_le_exp_iff.mpr
      (sub_nonneg.mpr (ht.2.trans hb))))

end Homogeneous

def Frozen (γ : ℕ) (P : ℝ) (h : Cell) (k : ℕ) (δ C α : ℝ) : Prop :=
  ∀ ⦃v : U⦄, h.shop.FitsOn univ v → Tower k univ v δ →
    (sec γ h v).Ready h.shop (reg k) univ ∧
    ∀ ⦃b : ℝ⦄, 0 < b → b ≤ P ∨ Rating γ P h k →
    ∀ ⦃u : U⦄ ⦃A : ℝ⦄, (sec γ h v).Sol h.shop (pitch k) (Icc 0 b) 0 u →
    Phase.gauge (pitch k) (u.pair 0) A →
    Decays (pitch k) b u A C α ∧ Tower k (Icc 0 b) u (C*A)

variable [RegAPI] [ClipAPI] [Wiring.API] [MoserAPI] [LabelAPI]
variable [RunAPI] [GridAPI] [StabilityAPI] [BenchLAS]

private lemma decay
    {v u : Hy U} {b A : Hy ℝ} (p : Pilot γ P h k h v)
    (fit : Ev (h.shop.FitsOn univ v))
    (hb : Ev (0 < b)) (hb' : Ev (b ≤ P ∨ Rating γ P h k))
    (sol : Ev ((sec γ h v).Sol h.shop (pitch k) (Icc 0 b) 0 u))
    (hx : Ev (Phase.gauge (pitch k) (u.pair 0) A)) :
    ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), Ev (Decays (pitch k) b u A C α) := by
  have e := p.hub.lit.equipped
  have est := p.hub.established p.top
  rcases ev_or.mp hb' with short | stable
  · -- One period or less; finite-time price by regularity.
    obtain ⟨B, reg⟩ := p.similar.regular est (p.fit e fit)
    obtain ⟨_, base⟩ := p.hub.regular p.top
    obtain ⟨δ, hδ, span⟩ := base.delay.span_lb
    obtain ⟨C, price⟩ := RunAPI.price SymIx h.shop.st .actual 0 (Reactor.reg k)
      (pitch k) B P (le_trans (by norm_num) p.top.high20) hδ
    refine ⟨max C 1 * Real.exp P, by positivity, 1, zero_lt_one, ?_⟩
    filter_upwards [hb, short, reg, sol, hx, p.similar.span, p.similar.count] with
      i bpos short reg sol hx same count
    exact decays_of_estimate (price (reg.mono (subset_univ _)) bpos Machine.aligned_zero
      (.inl (reaches k)) (by simpa only [sub_zero]) (by rw [same, count]; exact span)
      rfl rfl rfl) short (sol.of_le p.top.high20) hx
  · -- Expanding slabs: invoke persistence of decay at high pitch.
    have post := est.post (p.hub.fit p.top) p.hub.period.shop
    have power := p.power (ev_const.mp stable) post
      (p.similar.upper est p.base_erased (reaches k))
    obtain ⟨β, hβ, C, g⟩ := power.brisk e fit
    refine ⟨Machine.toll P β C, by unfold Machine.toll; positivity, -β, neg_pos.mpr hβ, ?_⟩
    exact filter_all _i => decays_of_grid ¡g hβ ((¡sol).of_le p.top.high20) ¡hx

variable [ParaPhysAPI] [TorBoxAPI] [BoxAPI]

theorem frozen (hk : Reactor.Top k) (hub : Hub γ P h k) :
    ∃ δ > 0, ∃ C > 0, Frozen γ P h k δ C δ := by
  obtain ⟨δ, hδ⟩ := exists_near (𝓝[>] (0 : ℝ))
  obtain ⟨D, hD⟩ := exists_near (atTop : Filter ℝ)
  have hd := hδ.tendsto.mono_right nhdsWithin_le_nhds
  refine ev_const.mp (ev_exists.mpr ⟨δ, ev_and.mpr
    ⟨hδ.tendsto.eventually self_mem_nhdsWithin, ev_exists.mpr ⟨D, ev_and.mpr
      ⟨hD.tendsto.eventually (eventually_gt_atTop 0), ?_⟩⟩⟩⟩)
  unfold Frozen
  refine ev_forall.mpr fun v => ev_imp.mpr fun fit => ev_imp.mpr fun hv => ?_
  have p : Pilot γ P h k h v := ⟨hk, hub, hub.lit.calm, δ, hv, tiny_iff.mpr hd⟩
  refine ev_and.mpr ⟨p.full hub.lit.equipped fit, ev_forall.mpr fun b =>
    ev_imp.mpr fun hb => ev_imp.mpr fun hb' => ev_forall.mpr fun u => ev_forall.mpr fun A =>
      ev_imp.mpr fun sol => ev_imp.mpr fun hx => ?_⟩
  have hA := hx.mono fun x => Phase.gauge_valid.nonneg x
  obtain ⟨C,hC,α,hα,w⟩ := decay p fit hb hb' sol hx
  refine ev_and.mpr ⟨?_, ?_⟩
  · filter_upwards [w, hA, hD.tendsto.eventually (eventually_ge_atTop C),
      hd.eventually (ge_mem_nhds hα)] with _ w a c d
    exact w.weaken a hC.le c d
  · have wave : u ≲g[Wave (pitch k) (Icc 0 b)] A :=
      ⟨C*A, (filter_all _i => (¡w).wave (¡sol).class_one ¡hA hC.le hα.le),
        by simpa only [one_mul] using (Budget.Bound.const C).mul (.refl A)⟩
    have tower : u ≲g[Tower k (Icc 0 b)] A := by
      have warm := p.warm.mono (.of_forall fun _ => trivial) (hb.mono Span.Icc)
        (.of_forall (Delay.window_Icc Delay.aligned_zero))
      unfold Tower
      rw [← hk.time]
      exact warm.boot (sol.mono fun s => s.erase) wave Tri_evValid.zero
    obtain ⟨c, _, bd⟩ := Tri_evValid.bound_iff.mp tower
    filter_upwards [bd, hA, hD.tendsto.eventually (eventually_ge_atTop c)] with _ bd hA hD
    rw [abs_of_nonneg hA] at bd
    exact Tri_valid.mono bd (mul_le_mul_of_nonneg_right hD hA)

end Frozen

/-! ## Picard -/

variable {b A B C D δ α : ℝ} {x : Phase G} {v w : U} {R : U → U}

public lemma fits_of_safe [StateAPI] {c : Shop} (hc : c.Good) (ho : c.out = univ)
    {s t : ℝ} (hs : 20 ≤ s) (hx : (Phase.gauge s).mem x)
    (h₁ : c.Safe t x.1) (h₂ : c.Safe t x.2) :
    c.Fits t x.1 ∧ c.Fits t x.2 := by
  have h := StateAPI.cut_mem hc hs hx h₁ h₂
  obtain ⟨e, f⟩ := (StateAPI.cut_congr hc
    (Phase.gauge_mem_of_le (Shop.state_mem.mp h).2 hs)
    (Phase.gauge_mem_of_le hx hs)).mp (Shop.cutPair_of_state h)
  rw [ho] at e f
  exact ⟨⟨funext (fun _ => e trivial), h₁⟩, ⟨funext (fun _ => f trivial), h₂⟩⟩

local notation "K" c:arg k:arg B:arg => arena c (pitch k) (order k) B

lemma wave_bound [RegAPI] (hk : Reactor.Top k) (hw : Tower k univ w B) :
    Wave (pitch k) univ w B :=
  have cd := ((depth hk).cd hw).of_le (by decide : 1 ≤ (2 : ℕ))
  Wave_iff.mpr ⟨cd, Tri_ws_zero hw, Tri_ws_zero (Tri_dt (j := 0)
    (Tri_of_le hw le_rfl ((by decide : 1 ≤ 6).trans (depth hk).six)) cd Span.univ)⟩

lemma extend_mem [StateAPI] [RegAPI] {c : Shop}
    (hk : Reactor.Top k) (hc : c.Good) (ho : c.out = univ)
    (hi : ∀ t, c.inner t = c.inner 0)
    (r : Edge.Extension (order k) D b R)
    (tw : Tower k (Icc 0 b) w B)
    (fit : c.FitsOn (Icc 0 b) w) :
    R w ∈ K c k (D*B) := by
  have tr : Tower k univ (R w) (D*B) := Tri_iff.mpr fun i h =>
    r.cube (torGauge_valid _) h (Tri_iff.mp tw i h)
  refine ⟨tr, fun t _ => ?_⟩
  have safe (y : V 3) (hy : y ∈ c.inner t) (s : ℝ) : R w s y = 0 :=
    r.subspace (LinearMap.ker (LinearMap.proj y))
      (fun p hp => (fit p hp).1.2 y (by rw [hi, ← hi t]; exact hy)) s
  refine fits_of_safe hc ho hk.high20 (Wave_pair_mem ⟨_, wave_bound hk tr⟩ (mem_univ t))
    (fun y hy => safe y hy _) ?_
  intro y hy
  change deriv (fun s => R w s y) t = 0
  simp only [safe y hy, deriv_const]

/-- On the Picard graph, we use a test expressed in terms of the secant
chord for continuity. -/
def TestAt (γ : ℕ) (h : Cell) (b : ℝ) (R : U → U) (x : Phase G) (v w : U) : Prop :=
  R w = w ∧ w.pair 0 = x ∧ ∀ t ∈ Icc 0 b, ∀ y ∈ h.shop.out,
    chord γ h.scene h.u h.scene (h.u+v) w 0 t y = 0

lemma closes [ClipAPI] [RegAPI] (hk : Reactor.Top k) (hub : Hub γ P h k)
    (hR : Continuous R) :
    IsClosed {p : K h.shop k B × K h.shop k B | TestAt γ h b R x p.1 p.2} := by
  let T := K h.shop k B
  have d := depth hk
  have fst : Continuous (fun p : T × T => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have snd : Continuous (fun p : T × T => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  simp only [TestAt, ofPred_and, ofPred_forall]
  refine (isClosed_eq (hR.comp snd) snd).inter ((isClosed_eq ?_ continuous_const).inter ?_)
  · refine (((continuous_apply 0).comp snd).prodMk ?_)
    exact (d.dt 0).comp (snd.subtype_mk fun p => p.2.property.1)
  -- As for Reactor.Depth.fix
  refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun y =>
    isClosed_iInter fun _ =>
    isClosed_eq (continuous_iff_continuousAt.mpr fun p => ?_) continuous_const
  obtain ⟨_, hu⟩ := hub.iso
  have hu := Iso_of_le hu ((by decide : 4 ≤ 500100).trans hk)
  obtain ⟨_, bd⟩ := d.iso B
  have hs := Stream.const (l := 𝓝 p) hub.shape (base_ct hub.shape
    ((by decide : 1 ≤ 500100).trans hk))
  exact hs.limit_chord γ hs
    (flow_j2 (.of_forall fun _ => hu) tendsto_const_nhds)
    (flow_j2 (.of_forall fun z : T × T => Iso_valid.add hu (bd _ z.1.property.1))
      (tendsto_const_nhds.add (fst.tendsto p))).fst
    (d.flow (.of_forall fun z : T × T => z.2.property.1) (snd.tendsto p))
    tendsto_const_nhds t y

lemma is_sol [RunAPI] [RegAPI] (hk : Reactor.Top k)
    (hr : (sec γ h v).Ready h.shop (reg k) (Icc 0 b))
    (hw : w ∈ K h.shop k B)
    (test : TestAt γ h b R x v w) :
    (sec γ h v).Sol h.shop (pitch k) (Icc 0 b) 0 w := by
  have cd := ((depth hk).cd hw.1).mono (subset_univ (Icc 0 b))
  refine ⟨Wave_mem_mono ⟨_, wave_bound hk hw.1⟩ (subset_univ _),
    hw.2.mono (subset_univ _), cd, fun t ht => ?_⟩
  rw [hr.op_eq (Delay.window_Icc Delay.aligned_zero) cd ht, sec_raw]
  exact fun y => test.2.2 t ht y

lemma step [RegAPI] [StateAPI] [RunAPI] (hk : Reactor.Top k) (hc : h.shop.Good)
    (ho : h.shop.out = univ) (hi : ∀ t, h.shop.inner t = h.shop.inner 0)
    (fr : Frozen γ P h k δ C α)
    (hb : 0 < b) (hb' : b ≤ P ∨ Rating γ P h k)
    (r : Edge.Extension (order k) D b R)
    (hx : h.shop.state (pitch k) 0 x A)
    (small : D*(C*A) ≤ δ)
    (hv : v ∈ K h.shop k (D*(C*A))) :
    ∃! w, w ∈ K h.shop k (D*(C*A)) ∧ TestAt γ h b R x v w := by
  obtain ⟨rd, bd⟩ := fr hv.2 (Tri_valid.mono hv.1 small)
  have hr := rd.mono (subset_univ (Icc 0 b))
  have can := hr.can (.inl (reaches k))
  let u := (sec γ h v).solve h.shop 0 b (x,0)
  obtain ⟨sol, e⟩ : (sec γ h v).Sol h.shop (pitch k) (Icc 0 b) 0 u ∧ u.pair 0 = x :=
    can.solve hb Machine.aligned_zero hk.high20 ⟨_,hx⟩ Shop.force_valid.zero_mem
  have mem := extend_mem hk hc ho hi r
    (bd hb hb' (A := A) sol (by rw [e]; exact hx.2)).2 sol.fits
  have cd := ((depth hk).cd mem.1).mono (subset_univ (Icc 0 b))
  have sp := Span.Icc hb
  refine ⟨R u, ⟨mem, r.congr (r.agrees u), ?_, ?_⟩, ?_⟩
  · exact ((cd.of_le (by decide)).pair_congr sol.class_one sp (r.agrees u)
      (left_mem_Icc.mpr hb.le)).trans e
  · intro t ht y hy
    have window : (sec γ h v).Window (Icc 0 b) := Delay.window_Icc Delay.aligned_zero
    rw [← sec_raw, ← hr.op_eq window cd ht,
      hr.op_congr window cd sol.smooth (cd.j2_congr sol.smooth sp (r.agrees u)) ht]
    exact sol.eqn t ht hy
  · rintro w ⟨hw, test⟩
    have eq := (hr.runs hb Machine.aligned_zero).unique
      ((is_sol hk hr hw test).of_le hk.high20)
      (sol.of_le hk.high20) (test.2.1.trans e.symm)
    exact test.1.symm.trans (r.congr eq)

/-- Uniform finite-slab output for the nonlinear clipped equation in
increment form. The ISO estimate, support and torus periodicity apply
even at negative times and after the endpoint. -/
public structure Output (γ k : ℕ) (h : Cell) (b : ℝ) (x : Phase G) (A C α : ℝ)
    (w : U) : Prop where
  fits : h.shop.FitsOn univ w
  per : w.Per univ
  iso : Iso (order k) univ w (C*A)
  wave : Wave (pitch k) univ w (C*A)
  data : w.pair 0 = x
  decays : Decays (pitch k) b w A C α
  ct : ∀ t ∈ Icc 0 b, (Phase.gauge (pitch k)).Tendsto w.pair (𝓝[Icc 0 b] t) (w.pair t)
  equation : EqOn ((clip γ).eval h.scene (h.u+w)) ((clip γ).eval h.scene h.u) (Icc 0 b)

variable [RegAPI] [ClipAPI] [Wiring.API] [MoserAPI] [LabelAPI]
variable [RunAPI] [GridAPI] [StabilityAPI] [BenchLAS] [ParaPhysAPI] [TorBoxAPI] [BoxAPI]
variable [StateAPI] [ParaExtraAPI]
variable [WaveGenAPI] [PhaseAPI] [BasicTorAPI] [WaveWPAPI] [DelayAPI]

public theorem engine [Seeley.Theory] (hk : Reactor.Top k) (hub : Hub γ P h k)
    (ho : h.shop.out = univ) (hi : ∀ t, h.shop.inner t = h.shop.inner 0) :
    ∃ ε > (0 : ℝ), ∃ N > 0, ∃ α > 0, ∀ b ≥ 1, (b ≤ P ∨ Rating γ P h k) →
      ∀ {x : Phase G} {A}, A < ε → h.shop.state (pitch k) 0 x A →
        ∃ w, Output γ k h b x A N α w := by
  obtain ⟨δ, hδ, C, hC, fr⟩ := frozen hk hub
  obtain ⟨D, hD, extend⟩ := Edge.extension (E := V 3 → G) (order k)
  obtain ⟨L, _, hL⟩ := Tri_iso (E := G) (order k)
  refine ⟨δ/(D*C), div_pos hδ (mul_pos hD hC), max C (max (D*C) (L*(D*C))), lt_max_of_lt_left hC,
    δ, hδ, ?_⟩
  intro b hb₁ hb' x A hA hx
  have hb := zero_lt_one.trans_le hb₁
  have ha := Shop.state_valid.nonneg hx
  have small : D * (C * A) ≤ δ := by
    rw [← mul_assoc]
    exact ((lt_div_iff₀' (mul_pos hD hC)).mp hA).le
  obtain ⟨R, r⟩ := extend b hb₁
  have d := depth hk
  obtain ⟨w, hw, test⟩ := Reactor.fix_graph
    (arena_nonempty (mul_nonneg hD.le (mul_nonneg hC.le ha)))
    d.arena_convex (d.arena_compact (by rw [ho]; exact isOpen_univ))
    (closes hk hub r.continuous)
    (fun _ => step hk hub.equipped.good ho hi fr hb hb' r hx small)
  obtain ⟨rd, bd⟩ := fr hw.2 (Tri_valid.mono hw.1 small)
  have hr := rd.mono (subset_univ (Icc 0 b))
  have sol := is_sol hk hr hw test
  have dec := (bd hb hb' (A := A) sol (by rw [test.2.1]; exact hx.2)).1
  refine ⟨w, hw.2, Tri_per hw.1, ?_, ?_, test.2.1,
    dec.weaken ha hC.le (le_max_left ..) le_rfl, ?_, ?_⟩
  · refine Iso_valid.mono (hL (Tri_of_le hw.1 d.gap le_rfl)) ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      ((le_max_right (D*C) (L*(D*C))).trans (le_max_right C _)) ha
  · refine Wave_valid.mono (wave_bound hk hw.1) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) ha
  · intro t
    exact machine_continuous hb ho rfl rfl hr Machine.aligned_zero
      (le_trans (by norm_num) hk.high20) (reaches k) sol
  · -- Diagonal secant identity
    obtain ⟨_, m⟩ := hub.iso
    have cd : h.u.Class 2 univ := Iso_class (Iso_of_le m (le_trans (by decide) hk)) isOpen_univ
    have e := eval_change γ (shape_one hub.shape (le_trans (by decide) hk))
      cd (cd.add (d.cd hw.1)) 0
    rw [add_zero, add_sub_cancel_left] at e
    intro t ht
    apply sub_eq_zero.mp
    rw [← Pi.sub_apply, e]
    exact funext fun y => test.2.2 t ht y (by rw [ho]; trivial)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability
