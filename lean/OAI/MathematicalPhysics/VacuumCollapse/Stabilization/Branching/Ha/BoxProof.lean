module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabWorkshopBoxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.DampAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Instant
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Lag
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.BoxProof

open scoped Names

open_stabilization_methods

/-!
# Box estimates for machines

Cf. Ha and Hg. Proof of `BoxAPI`.

* First we box-bound the delayed term. This uses localization of the
  temporal gauges to patches chosen according to lag schedule, where
  the estimate reduces to bilinear bounds.
* The `rest` (lower specifically in the time variable — still second order in
  space) is thus estimated on boxes. So once we have a boxed energy
  estimate we can bootstrap higher time regularity.
* To obtain the one-step loss estimate, suppose all proper faces are
  controlled in Wave one level higher. The top mixed difference solves a
  good equation as long as corresponding force difference is controlled.
  Instead of writing commutator expansions we subtract an extension from
  the other vertices with top difference zero (`fill`). This trick works
  for any linear operators on the box: we just need their box estimates
  (or only that of their nonconstant part) to control the commutator.
-/

set_option autoImplicit false

noncomputable section

section
open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Ha

open Set Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro Branching.Ultra SmoothBranching.Ultra Machine
open scoped Matrix.Norms.Elementwise ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ### The temporal gauge is local on convex sets -/

section
open SmoothBranching.Gauge
variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E} {k : ℕ} {T : Set ℝ}
  {f : ℝ → E} {r : ℝ}

-- Localize the first difference by subdividing its segment; cost remains exact.

theorem delta_local (hp : p.Valid) (hc : Convex ℝ T)
    (hf : ∀ x ∈ T, ∃ V, IsOpen V ∧ x ∈ V ∧ p.cube (k+1) (T ∩ V) f r)
    (a h : ℝ) (hh : h ∈ Ioc (0 : ℝ) 1) (ha : ‖a‖ ≤ h) :
    ∀ x ∈ {y | y ∈ T ∧ y+a ∈ T}, ∃ V, IsOpen V ∧ x ∈ V ∧
      p.cube k ({y | y ∈ T ∧ y+a ∈ T} ∩ V) (fun y => f (y+a) - f y) (r*h) := by
  let D := {y | y ∈ T ∧ y+a ∈ T}
  have mid {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y} (hy : y ∈ D) : y + t*a ∈ T := by
    simpa using hc.add_smul_sub_mem hy.1 hy.2 ht
  choose U hU hmem hu using (fun x : T => hf x x.property)
  intro x hx
  have hseg : IsCompact ((fun t => x + t*a) '' Icc 0 1) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric hseg hU (by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_iUnion.mpr ⟨_, hmem ⟨_, mid ht hx⟩⟩)
  refine ⟨Metric.ball x (δ/2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hδ), ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (h/(δ/2))
  have hn0 : 0 < (n:ℝ) := (div_pos hh.1 (half_pos hδ)).trans hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 0 < n by exact_mod_cast hn0)
  have hb : ‖a/n‖ ≤ h/n := by
    rw [norm_div, Real.norm_of_nonneg hn0.le]
    gcongr
  have hb' := hb.trans_lt ((div_lt_iff₀ hn0).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (half_pos hδ)).mp hn) : h/n < δ/2)
  let g (i : ℕ) (y : ℝ) := f (y+i/n*a)
  have hi {i : ℕ} (hi : i ≤ n) : (i:ℝ)/n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hn0).mpr (by exact_mod_cast hi)⟩
  have hs (i) (il : i ∈ Finset.range n) :
      p.cube k (D ∩ Metric.ball x (δ/2)) (g (i+1)-g i) (r*(h/n)) := by
    have hil := Finset.mem_range.mp il
    obtain ⟨z, hz⟩ := hcov _ ⟨_, hi hil.le, rfl⟩
    have hδg := cube_delta (hu z) (div_pos hh.1 hn0)
      ((div_le_one hn0).mpr (hh.2.trans hn1)) hb
    have e (y : ℝ) : y+i/n*a+a/n = y + ((i+1:ℕ):ℝ)/n*a := by push_cast; ring
    refine cube_congr (cube_translate (a := i/n*a) hδg ?_) (fun y _ => by rw [e]; rfl)
    rintro y ⟨hy, hm⟩
    have hd : dist (y+i/n*a) (x+i/n*a) < δ/2 := by
      rwa [dist_add_right]
    exact ⟨⟨mid (hi hil.le) hy, hz (hd.trans (half_lt_self hδ))⟩,
      e y ▸ mid (hi hil) hy, hz ((dist_triangle _ (y+i/n*a) _).trans_lt (by
        rw [dist_self_add_left]
        exact (add_lt_add hb' hd).trans_eq (add_halves _)))⟩
  have sum := (hp.cube k _).sum hs
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_left_comm, mul_div_cancel₀ _ hn0.ne'] at sum
  exact cube_congr sum (fun y _ => by simp [g, hn0.ne'])

public theorem cube_local (hp : p.Valid) (hc : Convex ℝ T) (hr : 0 ≤ r)
    (hf : ∀ x ∈ T, ∃ V, IsOpen V ∧ x ∈ V ∧ p.cube k (T ∩ V) f r) :
    p.cube k T f r := by
  induction k generalizing T f r
  all_goals have h x hx := (hf x hx).elim fun _ hv => cube_apply hv.2.2 ⟨hx, hv.2.1⟩
  case zero => exact cube_zero_iff.mpr ⟨hr, h⟩
  case succ k ih =>
    exact cube_succ_iff.mpr ⟨⟨hr, h⟩, fun a h hh ha =>
      ih (hc.inter (hc.translate_preimage_left a)) (mul_nonneg hr hh.1.le)
        (delta_local hp hc hf a h hh ha)⟩
end

variable {I : Type} [Fintype I] {b : Budget} {R : Hy ℝ → Hy ℝ → Prop}
  {B : Hy Box} {c : Hy Shop} {T : Hy (Set ℝ)} {u : HC (Ground (I → ℝ))}
  {q : ℝ} {j n : ℕ} {A : Hy ℝ}

/-! ### The delayed term -/

section

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sensor (T : Set ℝ) : Gauge (Ground E) :=
  ⟨fun w r => WS 0 0 T w r ∧ ContinuousOn w.uncurry {z | z 0 ∈ T}⟩

theorem sensor_valid {T : Set ℝ} : (sensor (E := E) T).Valid where
  nonneg _ _ h := h.1.1
  mono _ _ _ h he := ⟨WS_valid.mono h.1 he, h.2⟩
  closed _ _ h := ⟨WS_valid.closed (fun _ he => (h _ he).1), (h _ (lt_add_one _)).2⟩
  zero := ⟨WS_valid.zero, continuousOn_const⟩
  add _ _ _ _ h h' := ⟨WS_valid.add h.1 h'.1, h.2.add h'.2⟩
  smul _ _ _ h := ⟨WS_valid.smul _ h.1, h.2.const_smul _⟩

theorem mk_sensor {B : Box} {T : Set ℝ} {r} {w : Cu (Ground E)}
    (hw : (WS 0 0 T).box B w r)
    (hc : B.At (ContinuousOn w.uncurry {z | z 0 ∈ T})) :
    (sensor T).box B w r :=
  fun f hf => ⟨hw f hf,
    hf.coeff_mem (fun (w : Ground E) => ContinuousOn w.uncurry {z | z 0 ∈ T})
      (fun h h' => h.sub h') (fun h _ => h.const_smul _) hc⟩
end

variable [gr : GRel R b]
include gr

theorem sum_range {E : Type} [AddCommGroup E] [Module ℝ E] {p : Hy (Gauge E)}
    (hp : EvValid p) {y : Hy (ℕ → E)} {m : Hy ℕ} (hm : ↑m ≲[b] 1)
    (hy : ∀ i : Hy ℕ, Ev (i < m) → GBound R p (y i) A) :
    GBound R p (∑ i ∈ Finset.range m, y i) A := by
  obtain ⟨C, hc, -, h⟩ := hp.uniform_const (· < m) y A hy
  refine ⟨m * C, ?_, ?_⟩
  · filter_upwards [hp, h] with _ hp h
    simpa using hp.sum (fun i hi => h i (Finset.mem_range.mp hi))
  · simpa only [one_mul] using GRel.mul_right hm hc

variable [RegAPI]

theorem pay_box {d : Hy (Delay I)} {t p : Hy ℝ} (hr : Ev (d.Runs c T))
    (hn : Ev (d.count ≠ 0)) (he : Ev (d.span = p))
    (hp : |p| ≲[b] 1) (ht : Ev (t ∈ T)) (hb : b.PowClosed B.dim)
    {w : HC (Ground (Lag.J I))} (hw : w ≲g[b, (sensor T).box B] 1)
    (hu : GBound R ((Wave 1 T).box B) u A) :
    GBound R (Gauge.ofNorm.box B) (Lag.pay p t w u) A := by
  have h : (fun (w : Ground (Lag.J I)) u => Lag.pay p t w u) ≲g[b,
      (sensor T).op ((Wave 1 T).op Gauge.ofNorm)] 1 := by
    refine ⟨Lag.fee I * |p|, ?_, .mul_left (.const _) hp⟩
    filter_upwards [hr, hn, he, ht] with _ hr hn he ht
    rw [← he]
    have h := mul_nonneg (Lag.fee_nonneg (I := I)) (abs_nonneg d.span)
    exact ⟨h, fun _ _ hw => ⟨mul_nonneg h hw.1.1, fun _ _ hu =>
      Lag.pay_bound hr hn Delay.lengths_span ht hu hw.1 hw.2⟩⟩
  simpa only [one_mul] using EvValid.box_bilinear_right (Ev.of_forall sensor_valid)
    (Ev.of_forall Wave_valid) (Ev.of_forall Gauge.ofNorm_valid) hb
    (.of_forall ⟨by intros; rw [map_add]; rfl, fun _ => map_add _⟩) h hw hu

theorem patch_box {d : HC (Delay I)}
    (hd : Delay.Sync b B d q T)
    (hs : ∀ i : Hy ℕ, Ev (B.At (i < d.count)) →
      d.sender i ≲g[b, (WS q j T).box B] 1)
    (hr : Ev (B.At (d.Runs c T)))
    (hb : b.PowClosed B.dim) (hu : GBound R ((Wave 1 T).box B) u A) :
    ∀ t : Hy ℝ, Ev (t ∈ T) → GBound R ((WS q j T).box B) (Lag.patch d t u) A := by
  obtain ⟨n, p, he, hn, hp, h⟩ := hd
  intro t ht
  let y : Hy (ℕ → Cu (Ground (I → ℝ))) :=
    fun i => Lag.pay p t (d.sensor i) u • d.sender i
  refine (sum_range (WS_evValid.box B) (y := y) hn ?_).box_congr ?_
  · intro i hi
    have hv : Ev (B.At (i < d.count)) := by
      filter_upwards [he, hi] with _ he hi _ hj
      exact lt_of_lt_of_eq hi (he hj).1.symm
    have hw : d.sensor i ≲g[b, (sensor T).box B] 1 := by
      refine (h i hi).1.map ?_
      filter_upwards [hr, hv] with _ hr hv _ hw
      exact mk_sensor hw (fun _ hj => Lag.sensor_cont (hr hj) (hv hj))
    have hz : Ev (∅ ⊆ B.axes) := .of_forall (by simp)
    have hs' := pay_box (ev_at.mp hr ∅ hz)
      ((ev_at.mp hv ∅ hz).mono fun h => (Nat.zero_le _ |>.trans_lt h).ne')
      (filter_all _ => ((¡he).vertex ¡hz).2 ((Nat.zero_le _).trans_lt ¡hi).ne')
      hp ht hb hw hu
    simpa only [mul_one] using WS_evValid.box_smul_left hb hs' (hs i hv)
  · filter_upwards [he] with _ he _ hv
    change _ = Lag.patch d t u
    unfold Lag.patch
    rw [(he hv).1]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i hi => by
      rw [(he hv).2 ((Nat.zero_le _).trans_lt (Finset.mem_range.mp hi)).ne'])

theorem delay {d : HC (Delay I)}
    (hd : Delay.Sync b B d q T)
    (hs : ∀ i : Hy ℕ, Ev (B.At (i < d.count)) →
      d.sender i ≲g[b, (WS q j T).box B] 1)
    (hr : Ev (B.At (d.Runs c T)))
    (ht : Ev (Span T)) (hn : Ev (B.dim ≤ n))
    (hu : GBound R ((Wave 1 T).box B) u A) :
    GBound R ((WS q j T).box B) (d.actL u) A := by
  obtain ⟨r, hb, hr0, hp⟩ := (WS_evValid.box _).uniform_const (· ∈ T)
    (fun t => Lag.patch d t u) A (patch_box hd hs hr (.of_le (.const n) hn) hu)
  refine ⟨r, ?_, hb⟩
  filter_upwards [hp, ht, hr0, hr, hu.mem] with _ hp ht hr0 hr hu
  obtain ⟨_, hu⟩ := hu
  intro f hf
  refine cube_local (torGauge_valid _) ht.convex hr0 (fun t ht => ?_)
  have he : {z | ∀ i ∈ B.axes.powerset, vertex i (Lag.patch d t u z = d.actL u z)} ∈ 𝓝 t :=
    (Filter.eventually_all_finset _).mpr fun _ hi =>
      have h := Finset.mem_powerset.mp hi
      (Lag.patch_eq (hr.vertex h) (Gauge.box_vertex hu h).smooth ht).symm
  obtain ⟨V, hV, ho, hm⟩ := mem_nhds_iff.mp he
  refine ⟨V, ho, hm, WS_congr (WS_mono (hp t ht f hf) inter_subset_left) ?_⟩
  apply hf.eqOn_coeff
  exact onCube_iff.mpr fun i hi z hz => hV hz.2 i (Finset.mem_powerset.mpr hi)
end

/-! ### Lower terms on classical fields -/

section

variable {l : Machine I} {c : Shop} {T : Set ℝ} {r : ℝ} {u : Ground (I → ℝ)}

public theorem rest_eq (h : l.Ready c r T) (hu : u.Class 2 T) :
    EqOn (l.rest u)
      (l.damp.op l.k u + l.delay.actL u -
        (fun t => l.choice.physAccel (l.lc t) (u.j2x t))) T := by
  obtain ⟨_, hr⟩ := h
  intro t ht
  rw [rest, Pi.sub_apply, op_def, LinearMap.add_apply, Pi.add_apply, now_apply l hu ht,
    Pi.sub_apply, Pi.add_apply]
  funext x
  have he : (l.lc t x).1 0 0 = -1 := (hr.path.hyp t ht).time x
  simp only [Pi.add_apply, Pi.sub_apply, WaveChoice.op_slice, he, hu.hess_tt ht, neg_one_smul]
  abel

theorem cont {k : ℕ} (hu : u.Class k T) : ContinuousOn u T :=
  continuousOn_pi.mpr (fun x _ ht => (hu.time ht x).continuousAt.continuousWithinAt)

theorem damp_cont [He.DampAPI] (h : l.Ready c r T) (hu : u.Class 2 T)
    (hv : (Wave 20 T).mem u) : ContinuousOn (l.damp.op l.k u) T := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, hp, hd⟩ := h.damp
  obtain ⟨_, hv⟩ := hv
  obtain ⟨-, ha, hb⟩ := Wave_iff.mp (Wave_of_le hv (show (5:ℝ) ≤ 20 by norm_num))
  norm_num at hb
  have hm := ((hd.est hp (He.Damp.real (I := I) _)).continuous l.k (cont hu) (cont hu.dt)
    (fun _ => WS_apply ha) (fun _ => WS_apply hb)).1
  exact (congrArg (fun f => ContinuousOn f T) (He.Damp.op_eq ..)).mpr hm

theorem rest_cont [RegAPI] [WaveRegAPI] [He.DampAPI] [DelayAPI]
    (h : l.Ready c r T) (hw : l.Window T) (hs : Span T)
    (hu : u.Class 2 T) (hv : (Wave 20 T).mem u) :
    ContinuousOn (l.rest u) T := by
  have hd := damp_cont h hu hv
  obtain ⟨C, h⟩ := h
  obtain ⟨_, hv⟩ := hv
  obtain ⟨_, he⟩ := h.delay.force_mem hw ⟨_, Wave_of_le hv (by norm_num)⟩ le_rfl
  obtain ⟨-, ha, hb⟩ := Wave_iff.mp (Wave_of_le hv (show (8:ℝ) ≤ 20 by norm_num))
  norm_num at hb
  rw [rest, op_def, LinearMap.add_apply]
  refine (ContinuousOn.add ?_ he.cont).sub (cont hu.dt.dt)
  refine ContinuousOn.congr ((l.choice.continuousOn_op ?_ hu ?_ ⟨_,ha⟩ ⟨_,hb⟩).add hd)
    (fun _ ht => now_apply l hu ht)
  · rw [← funext (Instant.re_w l)]
    exact continuousOn_pi.mpr (fun x =>
      (Instant.re I).continuous.comp_continuousOn (h.path.cont x))
  · obtain ⟨t, ht⟩ := hs.nonempty
    have h7 : 7 ≤ r := le_trans (by norm_num [threshold]) h.reg
    exact ⟨_, WS_zero_iff.mpr
      ⟨mul_nonneg (norm_nonneg (Instant.re I)) (h.path.tor t ht).nonneg, fun t ht => by
        rw [← Instant.re_w]; exact ((h.path.tor t ht).wmono (Phase.sob_mono h7)).clm _⟩⟩
end

variable {l : HC (Machine I)}

public theorem turns_zero (h : SyncAt b B l c q T) : Turns b B l c q 0 T := by
  rcases h with h | h
  · exact .inl ⟨h, h.lc.box_ws_of_le (by norm_num) le_rfl⟩
  refine .inr ⟨h, h.lc, fun i hi => ?_⟩
  obtain ⟨_, _, he, -, -, hs⟩ := h.delay
  exact (hs i (by
    filter_upwards [he, hi] with _ he hi
    have hz := Finset.empty_subset B.axes
    exact (hi.vertex hz).trans_eq (he.vertex hz).1)).2

section

variable [gr : GRel R b]
include gr

theorem damping [He.DampAPI] (h : InTune b B l c) (hr : Fleet B l c T)
    (hq : 4 ≤ q) (hn : Ev (B.dim ≤ n))
    (hw : GBound R ((WS (q + 2) j T).box B) u A)
    (hv : GBound R ((WS (q + 1) j T).box B) u.dt A) :
    GBound R ((WS q j T).box B) (l.damp.op l.k u) A := by
  obtain ⟨d, he⟩ := h.damp
  have hg : ∃ P > 0, d.Good P := by
    obtain ⟨_, hr, he⟩ := (hr.ready.and he).exists
    have hz := Finset.empty_subset B.axes
    obtain ⟨_, hr⟩ := hr.vertex hz
    exact (he.vertex hz) ▸ hr.damp
  obtain ⟨_, hp, hg⟩ := hg
  have he' := hg.est hp (d.real (I := I))
  rcases h.knobs with h0 | ⟨h0,h1⟩
  · obtain ⟨k, hk⟩ := ev_exists.mp h0
    apply (he'.g_ws hq k (hw.box_ws_of_le (by linarith) le_rfl)
      (hv.box_ws_of_le (by linarith) le_rfl)).box_congr
    filter_upwards [he, hk] with _ he hk _ hi
    change _ = l.damp.op l.k u
    rw [he hi, hk hi]
    exact (He.Damp.op_eq ..).symm
  · apply (he'.g_ws_two hq hn h0 h1 hw hv).box_congr
    filter_upwards [he] with _ he _ hi
    change _ = l.damp.op l.k u
    rw [he hi]
    exact (He.Damp.op_eq ..).symm

theorem accel [WaveRegAPI] [TorBoxAPI] (h : Turns b B l c q j T)
    (hq : 12 ≤ q) (hb : b.PowClosed B.dim)
    (hz : GBound R ((WS q j T).box B) u.j2x A) :
    GBound R ((WS q j T).box B) (fun t => l.choice.physAccel (l.lc t) (u.j2x t)) A := by
  rw [show (fun [UIdx] => A) = fun [UIdx] => 1*A from funext fun _ => (one_mul _).symm]
  rcases h with ⟨hs, hl⟩ | ⟨hs, hl, -⟩
  · obtain ⟨w, he, g, p, hw, hsg, hsp, hg, hp⟩ := hs.choice
    refine ((hl.box_ws_of_le (by norm_num) le_rfl).box_ws_physAccel_para (c := g) (d := p)
      hz (by linarith) ⟨hsg, hg⟩ ⟨hsp, hp⟩ hb .right).box_congr ?_
    filter_upwards [he, hw] with _ he hw _ hi
    funext t
    rw [he hi, hw]
  · have h : SobProd 3 q q q := .inl ⟨by linarith, le_rfl, le_rfl, by push_cast; linarith⟩
    refine (hl.box_ws_physAccel_actual hz h hb .right).box_congr ?_
    filter_upwards [hs.actual] with _ he _ hi
    funext t
    rw [he hi]

omit gr in
theorem tune (h : Turns b B l c q j T) : InTune b B l c :=
  h.elim (fun h => h.1.toInTune) (fun h => h.1.toInTune)

variable [RegAPI]

theorem lag_box (h : Turns b B l c q j T) (hr : Fleet B l c T) (ht : Ev (Span T))
    (hn : Ev (B.dim ≤ n))
    (hu : GBound R ((Wave 1 T).box B) u A) :
    GBound R ((WS q j T).box B) (l.delay.actL u) A := by
  have he : Ev (B.At (l.delay.Runs c T)) := by
    filter_upwards [hr.ready, hr.window] with _ hr hw _ hi
    obtain ⟨_, h⟩ := hr hi
    exact h.delay.runs (hw hi)
  rcases h with ⟨hs, -⟩ | ⟨hs, -, h⟩
  · have hz : Ev (B.At (l.delay.count = 0)) :=
      hs.para.mono fun h _ hi => (h hi).2
    refine delay (Delay.sync_empty hz) (fun i hi => ?_) he ht hn hu
    obtain ⟨_, hz, hi⟩ := (hz.and hi).exists
    have e := Finset.empty_subset B.axes
    exact ((Nat.not_lt_zero _) ((hi.vertex e).trans_eq (hz.vertex e))).elim
  · exact delay hs.delay h he ht hn hu

variable [WaveRegAPI] [TorBoxAPI] [He.DampAPI]

theorem lower (h : Turns b B l c q j T) (hr : Fleet B l c T)
    (hq : 12 ≤ q) (ht : Ev (Span T)) (hn : Ev (B.dim ≤ n))
    (hu : Ev (B.At (u.Class 2 T)))
    (hw : GBound R ((WS (q + 2) j T).box B) u A)
    (hv : GBound R ((WS (q + 1) j T).box B) u.dt A) :
    GBound R ((WS q j T).box B) (l.rest u) A := by
  have hd := damping (tune h) hr (by linarith) hn hw hv
  have hl := lag_box (u := u) h hr ht hn (GBound.box_wave
    (hw.box_ws_of_le (by linarith) (Nat.zero_le _))
    (hv.box_ws_of_le (by linarith) (Nat.zero_le _))
    (hu.mono fun h _ hi => (h hi).of_le (by decide)))
  have ha := accel h hq (.of_le (.const _) hn) (hw.box_ws_j2x hv hu)
  refine ((WS_evValid.box B).sub ((WS_evValid.box B).add hd hl) ha).box_ws_congr ?_
  exact hr.ready.and hu |>.mono fun h _ hi => (rest_eq (h.1 hi) (h.2 hi)).symm

variable {s : ℝ} {f : HC (Ground (I → ℝ))}

theorem boot [ParaPhysAPI] (ht : ∀ i ≤ j, Turns b B l c (s - i - 2) i T)
    (hr : Fleet B l c T)
    (hs : j + 20 ≤ s) (hT : Ev (Span T)) (hn : Ev (B.dim ≤ n))
    (hu : Ev (B.At (l.Sol c 20 T f u)))
    (hw : GBound R ((Wave s T).box B) u A)
    (hf : GBound R ((Tri (s - 2) j T).box B) f A) :
    GBound R ((Tri s (j + 2) T).box B) u A := by
  have h : Boot.Seed R B s j T A u :=
    ⟨by linarith, hT, hu.mono (fun h _ hi => (h hi).smooth),
      hw.box_wave_ws, hw.box_wave_dt⟩
  have hk : Boot.Kit R B s j T c.out A u := by
    obtain ⟨st, he⟩ := (tune (ht j le_rfl)).st
    refine h.canon st ?_ ?_
    · filter_upwards [he, hr.ready] with _ he hr
      rw [← he]
      exact (hr.vertex (Finset.empty_subset _)).shop.out
    · filter_upwards [he, hu] with _ he hu
      rw [← he]
      exact fun _ hi t ht => ((hu hi).fits t ht).1.1
  have hl : Boot.Charge R B s j T c.out A u (l.rest u) := by
    apply Boot.Charge.of_ws
    intro i hi hw'
    have hij : (i:ℝ) ≤ j := by exact_mod_cast hi
    exact lower (ht i hi) hr (by linarith) hT hn h.cd
      (hw'.box_tri_ws (by linarith) (Nat.le_succ i))
      ((hw'.box_tri_dt h.cd₁ hT).box_tri_ws (by linarith) le_rfl)
  refine hk.boot (((Boot.Charge.of_tri hf).sub hl).congr ?_)
  filter_upwards [hu] with _ hu _ hi t ht x hx
  change f t x - l.rest u t x = _
  rw [← (hu hi).eqn t ht hx, rest, Pi.sub_apply, Pi.sub_apply, sub_sub_cancel]
end

/-! ### Filling at the bottom vertex

To estimate a mixed commutator, replace the initial value at the
all-zero vertex by the unique one that kills the top coefficient.
This filled cube still meets all estimates on proper faces (the
change is controlled by the proper faces of the input cube alone).
-/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def spike (e : E) : Cu E := if bits = ∅ then e else 0

public def fill (B : Box) (x : Cu E) : Cu E :=
  x - spike ((-1:ℝ)^B.dim • cdif B.axes x)

variable (s : Finset ℕ) (B : Box) (x : Cu E)

theorem spike_cdif (e : E) : cdif s (spike e) = (-1:ℝ)^s.card • e := by
  rw [cdif, Finset.sum_eq_single (∅ : Finset ℕ)]
  · rw [show vertex ∅ (spike e) = e from rfl, Finset.sdiff_empty,
      ← Int.cast_smul_eq_zsmul ℝ]; norm_cast
  · exact fun t _ he => by rw [show vertex t (spike e) = 0 from ite_eq_right he, smul_zero]
  · simp

theorem fill_cdif : cdif B.axes (fill B x) = 0 := by
  unfold fill
  rw [cdif_sub, spike_cdif, smul_smul, Box.dim, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_smul, sub_self]

public theorem fill_coeff : B.coeff B.axes (fill B x) = 0 := by
  rw [Box.coeff, fill_cdif, smul_zero]

theorem fill_bound {p : Gauge E} (hp : p.Valid) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ f : Face, f.In B.axes → f.axes ⊂ B.axes → p (B.coeff f.axes (f.pull x)) r)
    (hs : s ⊆ B.axes) :
    p (B.coeff s (fill B x)) (3*r) := by
  rcases eq_or_lt_of_le (show s ≤ B.axes from hs) with rfl | hst
  · rw [fill_coeff]
    exact hp.mono hp.zero (by positivity)
  have hface {m} (hm : m ⊂ B.axes) : p (cdif m x) (r * B.step m) := by
    have h := hp.coeff_iff.mp (hx ⟨m,∅⟩ ⟨hm.1, by simp, by simp⟩ hm)
    rw [Face.cdif_pull (by rfl)] at h
    simpa only [cshift_empty] using h
  have hd : p (cdif B.axes x) (2 * (r * B.step s)) := by
    obtain ⟨i, hi, his⟩ := Finset.exists_of_ssubset hst
    have he := Finset.erase_ssubset hi
    have h := hp.coeff_iff.mp (hx ⟨_, {i}⟩
      ⟨he.1, Finset.singleton_subset_iff.mpr hi,
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ _)⟩ he)
    rw [Face.cdif_pull (by rfl)] at h
    rw [← Finset.insert_erase hi, cdif_insert (Finset.notMem_erase _ _)]
    refine hp.mono (hp.sub h (hface he)) ?_
    rw [two_mul]
    have hw := mul_le_mul_of_nonneg_left (B.step_anti (Finset.subset_erase.mpr ⟨hs,his⟩)) hr
    exact add_le_add hw hw
  unfold fill
  rw [hp.coeff_iff, cdif_sub, spike_cdif]
  refine hp.mono (hp.sub (hface hst) (hp.smul _ (hp.smul _ hd))) ?_
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact le_of_eq (by ring)

public theorem coeff_sub (x y : Cu E) :
    B.coeff s (x-y) = B.coeff s x - B.coeff s y := by
  simp only [Box.coeff, cdif_sub, smul_sub]

public theorem fill_comm {F : Type} [AddCommGroup F] [Module ℝ F]
    (L : Cu (E →ₗ[ℝ] F)) :
    vertex ∅ L (B.coeff B.axes x) = B.coeff B.axes (L x) -
      B.coeff B.axes (L (fill B x)) := by
  rw [← coeff_sub, show B.coeff B.axes x = B.coeff B.axes (x - fill B x) by
    rw [coeff_sub, fill_coeff, sub_zero], Box.map_coeff_linear]
  apply Box.coeff_congr
  rw [onCube_iff]
  intro t _
  change vertex ∅ L (vertex t x - vertex t (fill B x)) =
    vertex t L (vertex t x) - vertex t L (vertex t (fill B x))
  rw [← map_sub]
  by_cases he : t = ∅
  · rw [he]
  · have h : vertex t (fill B x) = vertex t x := by
      change vertex t x - (if t = ∅ then (-1:ℝ)^B.dim • cdif B.axes x else 0) = vertex t x
      rw [ite_eq_right he, sub_zero]
    rw [h, sub_self, map_zero, map_zero]
end

public theorem rim_fill {E : Type} [AddCommGroup E] [Module ℝ E]
    [GRel R b] {p : Hy (Gauge E)} {x : HC E} (hp : EvValid p)
    (hx : Rim R B p x A) (hb : b.PowClosed B.dim) :
    GBound R (p.box B) (fill B x) A := by
  obtain ⟨r, hr, hr0, hx⟩ := hp.uniform_const (fun f : Face => f.In B.axes ∧ f.axes ⊂ B.axes)
    (fun f => B.coeff f.axes (f.pull x)) A (fun f h => hx f h.left h.right)
  refine hp.box_of_coeff hb (fun s hs => ⟨3*r, ?_, ?_⟩)
  · filter_upwards [hp, hr0, hx, hs] with _ hp hr0 hx hs
    exact fill_bound s B x hp hr0 (fun f hf hl => hx f ⟨hf,hl⟩) hs
  · simpa only [one_mul] using GRel.mul_right (.const 3) hr

theorem fill_class {B : Box} {T : Set ℝ} {u : Cu (Ground (I → ℝ))}
    (hu : B.At (u.Class 2 T)) :
    B.At ((fill B u).Class 2 T) := by
  have h : (cdif B.axes u).Class 2 T := by
    rw [← Box.step_smul_coeff B]
    exact (coeff_class_wp hu).smul _
  intro i hi
  refine (hu hi).sub ?_
  change (if bits = ∅ then (-1:ℝ)^B.dim • cdif B.axes u else 0).Class 2 T
  split
  · exact h.smul _
  · exact .zero

/-! ### Rim estimate: freeze the operator at the bottom vertex -/

section

theorem accel_zero {B : Box} {T : Set ℝ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : Cu (Ground E)}
    (hu : B.At (u.Class 2 T)) (hz : B.coeff B.axes u = 0) :
    EqOn (B.coeff B.axes u.dt.dt) 0 T := by
  let f : Face := ⟨B.axes, ∅⟩
  have hf : f.In B.axes := ⟨by simp [f], by simp [f], by simp [f]⟩
  have h (v : Cu (Ground E)) : B.coeff f.axes (f.pull v) = B.coeff B.axes v := by
    rw [Box.coeff, Face.cdif_pull (by rfl)]
    simp only [f, cshift_empty, Box.coeff]
  have h0 : (0 : Ground E).dt = 0 := funext fun t => congrArg Prod.snd (pair_zero t)
  simpa only [h, hz, h0] using (hf.dtdt_coeff hu).symm

variable {B : Box} {T : Set ℝ} {l : Cu (Machine I)} {c : Shop} {s : ℝ}
  {f u : Cu (Ground (I → ℝ))}

theorem coeff_rest (hu : B.At (u.Class 2 T)) (hz : B.coeff B.axes u = 0) :
    EqOn (B.coeff B.axes (l.rest u)) (B.coeff B.axes (l.op u)) T := by
  intro t ht
  unfold rest
  rw [coeff_sub, Pi.sub_apply, accel_zero hu hz ht, Pi.zero_apply, sub_zero]

public theorem coeff_sol (hu : B.At (l.Sol c s T f u)) :
    (vertex ∅ l).Sol c s T
      (B.coeff B.axes f - B.coeff B.axes (l.op (fill B u))) (B.coeff B.axes u) where
  smooth := coeff_class_wp (fun _ hi => (hu hi).smooth)
  fits t ht := by
    have h : (c.state s t).mem ((B.coeff B.axes u).pair t) := by
      rw [← coeff_pair (T := T) (fun _ hi => (hu hi).class_one) ht]
      exact B.coeff_closed _ Shop.state_valid.zero_mem
        Shop.state_valid.add_mem
        (fun a => Shop.state_valid.smul_mem a) (fun _ hi => (hu hi).pair_mem ht)
    exact (Shop.state_mem.mp h).1
  wave := B.coeff_closed _ Wave_valid.zero_mem
    Wave_valid.add_mem (fun a => Wave_valid.smul_mem a) (fun _ hi => (hu hi).wave)
  eqn t ht x hx := by
    let L : Ground (I → ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.proj x ∘ₗ LinearMap.proj t
    change L (vertex ∅ l.op (B.coeff B.axes u)) =
      L (B.coeff B.axes f - B.coeff B.axes (l.op (fill B u)))
    rw [fill_comm, map_sub, map_sub, Box.map_coeff_linear, Box.map_coeff_linear (x := f)]
    exact congrArg (· - _) (B.coeff_congr (fun _ hi => (hu hi).eqn t ht hx))
end

theorem coeff_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Box} {T : Set ℝ} {x : Cu (Ground E)} (h : B.At (ContinuousOn x T)) :
    ContinuousOn (B.coeff B.axes x) T :=
  B.coeff_closed (ContinuousOn · T) continuousOn_const
    (fun h h' => h.add h') (fun r _ h => h.const_smul r) h

section
variable [RegAPI] [WaveRegAPI] [TorBoxAPI] [He.DampAPI] [DelayAPI]
  [gr : GRel R b] {s : ℝ} {f : HC (Ground (I → ℝ))}
include gr

public theorem coeff_miss
    (h : SyncAt b B l c (s - 1) T) (hr : Fleet B l c T)
    (hs : 20 ≤ s) (ht : Ev (Span T)) (hn : Ev (B.dim ≤ n))
    (hu : Ev (B.At (u.Class 2 T)))
    (hw : Rim R B (Wave (s + 1) T) u A) :
    GBound R (c.erase.force s T) (B.coeff B.axes (l.op (fill B u))) A := by
  let v : HC (Ground (I → ℝ)) := fill B u
  have hc : Ev (B.At (v.Class 2 T)) := filter_all _ => fill_class ¡hu
  have hv := rim_fill (.of_forall Wave_valid) hw (.of_le (.const _) hn)
  have hlow := lower (turns_zero h) hr (by linarith) ht hn hc
    (hv.box_wave_ws.box_ws_of_le (by linarith) le_rfl)
    (hv.box_wave_dt.box_ws_of_le (by linarith) le_rfl)
  apply (hlow.coeff (s := B.axes) .subset_fin_rfl).map
  filter_upwards [hc, hr.ready, hr.window, ht, hv.mem] with _ hc hr hb ht hv _ hws
  have he := coeff_rest (l := l) hc (fill_coeff B u)
  refine ⟨fun _ _ => Shop.safe_erase, ContinuousOn.congr ?_ he.symm, WS_congr hws he⟩
  obtain ⟨_, hv⟩ := hv
  apply coeff_cont
  exact fun _ hi => rest_cont (hr hi) (hb hi) ht (hc hi)
    ⟨_, Wave_of_le (Gauge.box_vertex hv hi) (by linarith)⟩

theorem rim
    (h : SyncAt b B l c (s - 1) T) (hr : Fleet B l c T)
    (hs : 20 ≤ s) (ht : Ev (Span T)) (hn : Ev (B.dim ≤ n))
    (hu : Ev (B.At (l.Sol c 20 T f u)))
    (hw : Rim R B (Wave (s + 1) T) u A)
    (hf : GBound R (c.erase.force s T) (B.coeff B.axes f) A) :
    ∃ g : Hy (Ground (I → ℝ)), GBound R (c.erase.force s T) g A ∧
      Ev ((vertex ∅ l).Sol c 20 T g (B.coeff B.axes u)) :=
  ⟨_, EvValid.sub (.of_forall Shop.force_valid) hf
    (coeff_miss h hr hs ht hn (filter_all _ => fun _ hi => ((¡hu) hi).smooth) hw),
    filter_all _ => coeff_sol ¡hu⟩
end

public theorem make [RegAPI] [ParaPhysAPI] [WaveRegAPI] [TorBoxAPI] [He.DampAPI] [DelayAPI] :
    BoxAPI where
  delay hd hs hr ht hn _ _ _ _ hu := delay hd hs hr ht hn hu
  rest h hr hq ht hn _ _ _ _ hu hw hv := lower h hr hq ht hn hu hw hv
  rest_cont h hw hs _ hu hv := rest_cont h hw hs hu hv
  boot ht hr hs hT hn _ _ _ _ _ hu hw hf := boot ht hr hs hT hn hu hw hf
  rim h hr hs ht hn _ _ _ _ _ hu hw hf := rim h hr hs ht hn hu hw hf

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.BoxProof.make

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.BoxProof
