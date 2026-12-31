module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.SpecOpen

/-!
# Rowing through rendered vacua

Cf. Xe3.1 and Xe3.2. Supplies `RowingAPI`.

* `Trial.ride`: see `Sphere.Rowing.Trial`.
* `Rendered.ready`: first use the criterion without actual pacing, repeating
  the period / constant loop. This gives damping. Brightness gives witnesses,
  both for the spacetime tests and after enlarging the cap to get regularity.
* `Ready.path`: at fixed accuracy apply vacuum pacing to the rendered stations
  and plain (uncorrected) pacing to the corresponding effective metrics. This
  latter pacing gives the auxiliary field. Take many steps around the loop. Any
  rescaling window then has both fields converging (ultra) in high orders, up
  to a residual zoom, to the pair at the limiting phase. Thus we get tracking
  and kernel tests (openness). We ask these on any needed bands, as specified
  at this particular accuracy.
* `diagonal`: now as accuracy improves we have rides by the criterion. This
  order of choices keeps us from needing any continuity of corrections between
  the two limit procedures.

This implementation also supports effective families that are periodic rather
than stationary. The fixed-accuracy construction `Ready.path` then tracks both
the slow beat and the effective fast phase. The diagonal to a ride works when
these families themselves near stationary ones uniformly (zoom included).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing

set_option autoImplicit false
noncomputable section

@[expose] public section

section
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar Cyl Ultra World Stat Damping Render Geometry Geometry.Kernel Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {k n : ℕ}

/-! ## Bright witnesses -/

def arch : Set (V 4) := ofI '' {u | rad (sp u) ∈ Icc 0.098 0.2035}

theorem arch_lat {z} (hz : z ∈ arch) : lat z ≤ cut 0.2035 := by
  obtain ⟨_, hu, rfl⟩ := hz
  exact (lat_ofI_le (radiusAt_half.le.trans (by norm_num))).mpr hu.2

theorem arch_shadow {z : Hy (V 4)} (hr : Ev (rad z ∈ Icc 1 2)) (hz : Ev (z ∈ arch)) :
    ∃ x ∈ X, x ∈ arch ∧ Near (𝓝 x) z := by
  obtain ⟨x, -, h⟩ := (isCompact_rad_le 2).exists_near (hr.mono fun h => h.2)
  have hx : x ∈ X := rad_pos_iff.mp (zero_lt_one.trans_le
    (((h.map_nhds continuous_rad.continuousAt).closed isClosed_Icc hr).1))
  have hl : lat x ≤ cut 0.2035 :=
    (h.map_nhds (contDiffAt_lat (k := 0) hx).continuousAt).closed isClosed_Iic
      (hz.mono fun h => arch_lat h)
  have hd := mem_domI_of_lat hx (hl.trans_lt (cut_lt_one (by norm_num)))
  refine ⟨x, hx, ⟨toI x, ?_, ofI_toI hd⟩, h⟩
  have h' : Near (𝓝 (rad (sp (toI x)))) (rad (sp (toI z))) :=
    (h.map_nhds (contDiffAt_toI hd).continuousAt).map_nhds
      (continuous_rad.comp (spCLM 3).continuous).continuousAt
  refine h'.closed isClosed_Icc (hz.mono fun h => ?_)
  obtain ⟨u, hu, he⟩ := h
  rw [← he, toI_ofI]; exact hu

structure Route (k : ℕ) (μ : Album) : Prop extends μ.Good k where
  angle : μ.α = cut 0.206

theorem Route.local_g {μ : Album} (h : Route k μ) {a : Hy Par} {b}
    (hb : b ∈ μ.K) (ha : Ev (a ∈ μ.K))
    (hab : Near (𝓝 b) a) : Local k (μ.g a) (μ.g b) :=
  of_cdGauge_tendsto (h.cd hb) fun ε he =>
    (hab.within ha).tendsto.eventually (h.g_cont hb ε he)

/-- The effective family may itself vary, provided it approaches
bright steady metrics. -/
structure Steady (k : ℕ) (μ : Hy Album) : Prop where
  high : 60 ≤ k
  core : coreLevel ≤ k
  route : Ev (Route k μ)
  lamp {a : Hy Par} : Ev (a ∈ μ.K) →
    ∃ w : Fabric, Gentle k w ∧ IsCd k w ∧ (∀ z ∈ arch, Coord.ricci (met w) z ≠ 0) ∧
      ∀ a' : Hy ℝ, Local k (zoom a' (μ.g a)) w

structure Rendered (k : ℕ) (μ : Hy Album) (M : Hy ℝ) (v : Hy Vacuum) : Prop
    extends Steady k μ where
  many : Near atTop M
  vac : Ev (v.Good k Kernel.order μ M)

namespace Rendered

variable {μ : Hy Album} {M : Hy ℝ} {v : Hy Vacuum} (h : Rendered k μ M v) {a : Hy Par}
include h

theorem scale : Ev (v.s.Good Kernel.order ∧ M < v.s.K) :=
  h.vac.mono fun hv => ⟨hv.scale, hv.large⟩

/-- Ride criterion without pacing: repeat at *any* long multiple
of the rendered period, when every zoom has the same limit. -/
theorem repeat_trial (ha : Ev (a ∈ μ.K)) {p : Hy ℕ}
    (dvd : Ev (v.q ∣ p)) (long : Near atTop (Cyl.shift p))
    {w : Fabric} (base : Base w)
    (limit : ∀ t : Hy ℝ, Local k (zoom t (μ.g a)) w) :
    Trial k v.s M p p (μ.g a) (v.h a) (fun _ => w) := by
  refine ⟨.once long, ⟨h.high, h.scale, h.many, ?_⟩, fun _ => base,
    fun _ => rfl, fun _ => limit _⟩
  filter_upwards [ha, h.vac, h.route, dvd] with i hai hv hr divides
  exact ⟨(hr.echo hai).of_dvd (hv.dvd.trans divides), (hv.echo hai).of_dvd divides,
    hr.cd hai, hv.cd hai, hv.good hai, fun _ _ hz => hv.test hai (Real.exp_pos _) hz⟩

theorem band (ha : Ev (a ∈ μ.K)) : Ev (Ward.Band M (v.h a)) := by
  obtain ⟨w, gentle, -, lit, limit⟩ := h.lamp ha
  refine ev_forall.mpr fun j => ev_forall.mpr fun z => ev_imp.mpr fun hr =>
    ev_imp.mpr fun hz => ?_
  obtain ⟨x, hx, hx', hzx⟩ := arch_shadow hr hz
  have hn : Near (𝓝 (Coord.ricci (met w) x)) (Coord.ricci (met (μ.g a) ∘ dy j) z) := by
    let L : T4 4 →ₗ[ℝ] Mat 4 4 :=
      { toFun := fun t => Matrix.of fun e c => ∑ i, t i e i c
        map_add' := by intros; ext; simp [Finset.sum_add_distrib]
        map_smul' := by intros; ext; simp [Finset.mul_sum] }
    have hm := tendsCOn_met ((limit (Cyl.shift j)).drop h.high) x hx
    simp only [zoom_shift] at hm
    have ht := hm.riemannUp (k := 0) (by norm_num) (gentle.base.good x hx).det_ne
    exact (ht.clm L.toContinuousLinearMap).near hzx
  have hM : Near (𝓝 0) (M⁻¹) := h.many.tendsto.inv_tendsto_atTop
  filter_upwards [hM.ev_lt hn.norm (norm_pos_iff.mpr (lit x hx')), hz, hr, ha, h.vac, h.route]
    with i hi hz hr ha hv h
  have reg : z ∈ region μ.α :=
    ⟨rad_pos_iff.mp (zero_lt_one.trans_le hr.1), (arch_lat hz).trans_lt (by
      rw [h.angle]; exact cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num))⟩
  rw [one_div]
  exact hv.bright ha j reg hr hi.le

end Rendered

section Wards
variable [Ward.API]

theorem wards {g : Hy Fabric} (hg : Ev (Good g ∧ IsCd 2 g))
    (hc : ∀ j : Hy ℤ, Ev (Ward.Cell (g ∘ dy j))) :
    Ev (Wards g) := by
  have hc' : Ev (∀ j, Ward.Cell (g ∘ dy j)) := ev_forall.mpr hc
  filter_upwards [hg, hc'] with i hi hc
  exact Ward.API.assemble hi.1 (fun _ hx => hi.2.contDiffAt hx) hc

theorem birth {w : Fabric} {M : Hy ℝ} (hM : Near atTop M)
    (bw : Base w) (cw : IsCd k w)
    {g : Hy Fabric} (hg : Ev (Good g ∧ IsCd 2 g))
    (hb : Ev (Ward.Band M g))
    (ht : ∀ j : Hy ℤ, TendsCOn 0 uf (fun _ => met (g ∘ dy j)) (met w) X) :
    Ev (Wards g) := by
  obtain ⟨K, hK, hKX, ε, he, M₀, b⟩ := Ward.API.birth bw fun x hx =>
    (cw.contDiffAt hx).continuousAt.continuousWithinAt
  refine wards hg fun j => ?_
  have small : Ev (∀ z ∈ K, ‖(g ∘ dy j) z - w z‖ ≤ ε) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨x, hx, hzx⟩ := hK.exists_near hz
    have u : Near (𝓝 (w x)) ((g ∘ dy j) z) := by
      simpa only [met, EAlg.ten_mat] using
        (((ht j x (hKX hx)).near hzx).map_nhds EAlg.ten.continuous.continuousAt)
    exact (u.sub (hzx.map_nhds (cw.contDiffAt (hKX hx)).continuousAt)).norm.mem
      (ge_mem_nhds (by simpa using he))
  filter_upwards [near_atTop.mp hM M₀, hg, small, hb] with i hi hg he hb
  have cg : IsCd 2 (g ∘ dy j) := zoom_shift j g ▸ zoom_cd hg.2 _
  exact b _ hi _ (zoom_shift j g ▸ zoom_good hg.1 _) (fun _ hx => cg.contDiffAt hx) he
    (hb.recenter _)

end Wards

/-! ## Before pacing -/

theorem cut_ok : cut 0.202 ∈ Ioo 0 1 := ⟨cut_pos _, cut_lt_one (by norm_num)⟩

structure Ready (k : ℕ) (μ : Album) (M : ℝ) (v : Vacuum) : Prop extends Route k μ where
  four : 4 ≤ M
  vac : v.Good k Kernel.order μ M
  stations : ∀ a ∈ μ.K,
    Render.Reg (cut 0.202) v.q (v.h a) ∧ Wards (v.h a) ∧ Damped k (v.h a)

theorem Rendered.ready [Kernel.API] [ChangeAPI] [CycleAPI] [Ward.API]
    {μ : Hy Album} {M : Hy ℝ} {v : Hy Vacuum} (h : Rendered k μ M v) :
    Ev (Ready k μ M v) := by
  suffices hs : Ev (∀ a ∈ μ.K,
      Render.Reg (cut 0.202) v.q (v.h a) ∧ Wards (v.h a) ∧ Damped k (v.h a)) by
    filter_upwards [near_atTop.mp h.many 4, h.vac, hs, h.route] with i hm hv hs hr
    exact ⟨hr, hm, hv, hs⟩
  refine ev_forall.mpr fun a => ev_imp.mpr fun ha => ?_
  obtain ⟨w, gentle, cd, -, limit⟩ := h.lamp ha
  have high := h.high
  obtain ⟨N, hN⟩ := exists_long_repeat (q := v.q) (h.vac.mono fun hv => hv.hq)
  have t := h.repeat_trial ha (.of_forall (dvd_mul_left _ N)) hN gentle.base limit
  have ride := t.ride (k := 2) (by omega)
  have hdamp := ride.damped le_rfl fun _ => gentle.damped
  have band := h.band ha
  have hw : Ev (Wards (v.h a)) := by
    refine birth h.many gentle.base cd ?_ band ?_
    · exact t.proper.mono fun hi => ⟨hi.good, hi.cd.of_le
        (by exact_mod_cast (show 2 ≤ k by omega))⟩
    · intro j
      have p := (t.attempt.stat gentle.base (limit (Cyl.shift j))).plus.metric
      simp only [zoom_shift] at p
      exact p
  obtain ⟨C, hc⟩ := Ward.API.birth_cap
  filter_upwards [near_atTop.mp h.many C, ha, h.vac, hdamp, hw, band, h.route]
    with i hi hai hv hd hw hband hr
  have cut_le : cut 0.202 ≤ μ.α := by
    rw [hr.angle]
    exact (cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num)).le
  exact ⟨⟨.inl cut_ok, hv.hq, hv.echo hai, (hv.cd hai).of_le (by exact_mod_cast h.core),
    hd.of_le h.core, (hv.vac hai).mono cut_le, .inl (hc M hi _ hband),
    (hv.intrinsic hai).mono cut_le⟩, hw, hd⟩

/-! ## Slow sampling -/

structure Loop (μ : Album) where
  f : ℝ → ℝ → Par
  cont : Continuous (Function.uncurry f)
  mem (t u) : f t u ∈ μ.K
  per (t) : Function.Periodic (f t) 1
  even (t u) : f t (-u) = f t u
  anchor (u) : f (-4) u = μ.a₀

variable {μ : Album} (l : Loop μ)

theorem Loop.arrival {t : Hy ℝ} {s} (ht : Near (𝓝 s) t) {a P : Hy ℝ} {u}
    (ha : Tick P a u) : Near (𝓝 (l.f s u)) (l.f t (a / P)) := by
  obtain ⟨j, hj⟩ := ha
  refine ((ht.prodMk hj).map_nhds l.cont.continuousAt).congr ?_
  filter_upwards with i
  simpa only [Function.uncurry, zsmul_eq_mul, mul_one] using (l.per t).sub_zsmul_eq (x := a / P) j

/-- Bundle a pacer and its input stations. -/
structure Drum (μ : Album) (k n q : ℕ) (w : Par → Fabric) where
  le : n ≤ k
  cd : ∀ a ∈ μ.K, IsCd k (w a)
  cont : ∀ a ∈ μ.K, (cdGauge k).Tendsto w (𝓝[μ.K] a) (w a)
  P : (ℤ → Fabric) → Fabric
  δ : ℝ
  pace : Pace q k n (w '' μ.K) δ P

namespace Drum
variable {q : ℕ} {w : Par → Fabric} (d : Drum μ k n q w)

/-- Sample N times around the loop. -/
def seq (_ : Drum μ k n q w) (l : Loop μ) (N : ℕ) (t : ℝ) (j : ℤ) :=
  w (l.f t (j / (N : ℝ)))

def beat (d : Drum μ k n q w) (l : Loop μ) (N : ℕ) (t : ℝ) : Fabric :=
  d.P (d.seq l N t)

theorem periodic {N : ℕ} (hN : 0 < N) (t) : Function.Periodic (d.seq l N t) N := by
  intro j
  have : (N : ℝ) ≠ 0 := by positivity
  rw [seq, seq, Int.cast_add, Int.cast_natCast, add_div, div_self this, l.per]

theorem anchor (N) : d.beat l N (-4) = w μ.a₀ := by
  have ha : μ.a₀ ∈ μ.K := l.anchor 0 ▸ l.mem (-4) 0
  rw [beat, show d.seq l N (-4) = (fun _ => w μ.a₀) by funext; rw [seq, l.anchor]]
  exact d.pace.fixed (mem_image_of_mem _ ha)

theorem continuous_at {N : ℕ} (hN : 0 < N) (t)
    (hd : Slow k (w '' μ.K) d.δ (d.seq l N t)) :
    (cdGauge n).Tendsto (d.beat l N) (𝓝 t) (d.beat l N t) := by
  intro ε he
  obtain ⟨η, hη, hh⟩ := d.pace.continuous hd ε he
  have near : ∀ᶠ s in 𝓝 t, ∀ j ∈ Icc (0 : ℤ) N,
      cdGauge k (d.seq l N s j - d.seq l N t j) η := by
    refine (eventually_all_finite (finite_Icc ..)).mpr fun j _ => ?_
    have ht (u) : Tendsto (fun s => l.f s u) (𝓝 t) (𝓝[μ.K] (l.f t u)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(l.cont.tendsto _).comp (tendsto_id.prodMk_nhds tendsto_const_nhds),
          .of_forall (fun _ => l.mem ..)⟩
    exact (ht _).eventually (d.cont _ (l.mem ..) η hη)
  filter_upwards [near] with s hs
  refine hh _ fun j => ?_
  have e (t) : d.seq l N t (j % N) = d.seq l N t j := by
    rw [Int.emod_def, mul_comm, ← smul_eq_mul]
    exact (d.periodic l hN t).sub_zsmul_eq _
  have hn : (0 : ℤ) < N := by exact_mod_cast hN
  rw [← e s, ← e t]
  exact hs _ ⟨Int.emod_nonneg _ hn.ne', (Int.emod_lt_of_pos _ hn).le⟩

variable {N : Hy ℕ} {t : Hy ℝ} {s : ℝ}

theorem sample_tends (ht : Near (𝓝 s) t) {j : Hy ℤ} {u : ℝ}
    (hj : Tick N j u) :
    (cdGauge k).Tendsto (fun _ : UIdx => d.seq l N t j) uf (w (l.f s u)) :=
  fun ε he => ((l.arrival ht hj).within (.of_forall (l.mem ..))).tendsto.eventually
    (d.cont _ (l.mem ..) ε he)

variable (hN : Near atTop N) (ht : Near (𝓝 s) t)
include hN ht

theorem slow {ε : ℝ} (he : 0 < ε) : Ev (Slow k (w '' μ.K) ε (d.seq l N t)) := by
  have h : Ev (∀ j, cdGauge k (d.seq l N t (j + 1) - d.seq l N t j) ε) := by
    refine ev_forall.mpr fun j => ?_
    obtain ⟨u, hu⟩ := exists_tick N j
    have hj : Tick N (Int.cast (j + 1)) u := by
      apply hu.shift_small
      simpa [Near, Function.comp_def, one_div] using!
        (tendsto_natCast_atTop_atTop.comp hN.tendsto).inv_tendsto_atTop (𝕜 := ℝ)
    filter_upwards [d.sample_tends l ht hu _ (half_pos he),
      d.sample_tends l ht hj _ (half_pos he)] with i hi hj
    simpa only [add_halves, sub_sub_sub_cancel_right] using (cdGauge_valid _).sub hj hi
  exact h.mono fun h => ⟨fun _ => mem_image_of_mem w (l.mem ..), h⟩

theorem locks : Ev (Slow k (w '' μ.K) d.δ (d.seq l N t)) :=
  d.slow l hN ht d.pace.pos

theorem tends {j : Hy ℤ} {u : ℝ} (hj : Tick N j u) :
    Local n (zoom (Cyl.shift (j * q)) (d.beat l N t)) (w (l.f s u)) := by
  have c (u) := d.cd _ (l.mem s u)
  have loc : Local k (d.seq l N t j) (w (l.f s u)) :=
    of_cdGauge_tendsto (c _) (d.sample_tends l ht hj)
  refine (loc.drop d.le).shadow (.of_forall
      ((d.cd _ (l.mem ..)).of_le (by exact_mod_cast d.le))) ?_ ?_
  · exact (d.locks l hN ht).mono fun hi => zoom_cd (d.pace.cd hi) _
  · intro z hz
    obtain ⟨x, hx, hz⟩ := hz
    obtain ⟨R, _, hR⟩ := (hz.map_nhds (contDiffAt_ell (m := 0) hx).continuousAt).bounded
    rw [Near, Metric.tendsto_nhds]
    intro ε he
    obtain ⟨η, hη, hh⟩ := d.pace.shadow R _ (half_pos he)
    filter_upwards [d.slow l hN ht hη.1, hR, hz.open isOpen_X hx] with i hi hr hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (cnorm_nonneg ..), zoom_shift]
    exact (hh _ hi j z ⟨hz, abs_le.mp hr.le⟩).trans_lt (half_lt_self he)

/-- Stability of the witnesses through pacing. Dyadic recenterings split into a
multiple of q and a bounded integer; cells of the old stations suffice. -/
theorem guarded [Ward.API] (high : 60 ≤ n) (hq : 0 < q)
    (gw : ∀ a ∈ μ.K, Good (w a) ∧ Wards (w a)) (good : Ev (Good (d.beat l N t))) :
    Ev (Wards (d.beat l N t)) := by
  have cd : Ev (IsCd 2 (d.beat l N t)) :=
    (d.locks l hN ht).mono fun h =>
      (d.pace.cd h).of_le (by exact_mod_cast (show 2 ≤ n by omega))
  refine wards (good.and cd) fun m => ?_
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have rem : Ev (m % q ∈ Icc (0 : ℤ) q) :=
    .of_forall ⟨Int.emod_nonneg m hq'.ne', (Int.emod_lt_of_pos m hq').le⟩
  obtain ⟨r, _, hr⟩ := isCompact_Icc.exists_near rem
  let j : Hy ℤ := m / q
  have eq : Ev (m = j * q + r) := by
    filter_upwards [hr.open (isOpen_discrete {r}) rfl] with i hi
    rw [← (show m % q = r from hi), mul_comm j]
    exact (Int.mul_ediv_add_emod m q).symm
  obtain ⟨u, hu⟩ := exists_tick N j
  obtain ⟨wg, ww⟩ := gw _ (l.mem s u)
  have loc := ((d.tends l hN ht hu).drop (show 1 ≤ n by omega)).move (Near.const (Cyl.shift r))
  simp only [zoom_shift] at loc
  have wg' : Good (w (l.f s u) ∘ dy r) := zoom_shift r _ ▸ zoom_good wg _
  have wc' : IsCd 50 (w (l.f s u) ∘ dy r) :=
    zoom_shift r _ ▸ zoom_cd ((d.cd _ (l.mem ..)).of_le (by
      exact_mod_cast (show 50 ≤ k from le_trans (by omega) d.le))) _
  have tm : Local 1 (d.beat l N t ∘ dy m) (w (l.f s u) ∘ dy r) := by
    refine loc.replace (eq.mono fun hi => ?_)
    rw [hi]
    funext; simp only [Function.comp_apply, dy_add]
  filter_upwards [good, cd, Ward.API.cell_eventually (ww.cells r) wg'
    (fun _ hx => wc'.contDiffAt hx) tm] with i hi ci hcell
  apply hcell
  · exact zoom_shift m _ ▸ zoom_good hi _
  · rw [← zoom_shift]; exact fun _ hx => (zoom_cd ci _).contDiffAt hx

end Drum

/-- Arbitrary recentering of the beat splits into a sampling index
and a bounded displacement, with the same limiting phase. -/
structure Split (q : ℕ) (N : Hy ℕ) (a : Hy ℝ) (j : Hy ℤ) (r u : ℝ) : Prop where
  small : Near (𝓝 r) (a - Cyl.shift (j * q))
  local_tick : Tick N j u
  tick : Tick (Cyl.shift (N * q : ℕ)) a u

variable {N : Hy ℕ} {q : ℕ}

theorem split (hq : 0 < q) (hN : Near atTop N) (a : Hy ℝ) :
    ∃ j : Hy ℤ, ∃ r u : ℝ, Split q N a j r u := by
  have p := shift_pos (Int.natCast_pos.mpr hq)
  have e : Ev (∃ j : ℤ, a - Cyl.shift (j * q) ∈ Icc 0 (Cyl.shift q)) := by
    filter_upwards with i
    obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico p a 0).exists
    use -n
    rw [shift_mul, Int.cast_neg, neg_mul, sub_neg_eq_add, ← zsmul_eq_mul]
    rw [zero_add] at hn
    exact Ico_subset_Icc_self hn
  obtain ⟨j, hj⟩ := ev_exists.mp e
  obtain ⟨r, _, hr⟩ := isCompact_Icc.exists_near hj
  obtain ⟨u, hu⟩ := exists_tick N j
  refine ⟨j, r, u, hr, hu, ?_⟩
  have h : Tick (Cyl.shift (N * q : ℕ)) (Cyl.shift (j * q)) u := by
    obtain ⟨m, hm⟩ := hu
    refine ⟨m, hm.congr ?_⟩
    filter_upwards with i
    rw [Nat.cast_mul, shift_mul, shift_mul, Int.cast_natCast,
      mul_div_mul_right _ _ p.ne']
  exact h.shift_small (hr.tendsto.div_atTop ((period_length q hq).comp hN.tendsto))

theorem Drum.window {w} (d : Drum μ k n q w) (hN : Near atTop N)
    {t : Hy ℝ} {s} (ht : Near (𝓝 s) t)
    {a : Hy ℝ} {j : Hy ℤ} {r u} (ha : Split q N a j r u) :
    Local n (zoom a (d.beat l N t)) (zoom r (w (l.f s u))) := by
  refine ((d.tends l hN ht ha.local_tick).move ha.small).replace ?_
  filter_upwards with i
  funext x
  simp only [zoom, Bichar.dilate, ← mul_smul, ← Real.exp_add, add_sub_cancel]

/-! ## Fixed vacuum accuracy: produce a cycle -/

def Tracks (n : ℕ) (l : Loop μ) (M : ℝ) (p : ℕ) (f : Fabric) (t : ℝ) : Prop :=
  ∀ a z, rad z ∈ Icc M⁻¹ M →
    cnorm n (zoom a f - zoom a (μ.g (l.f t (a / Cyl.shift p)))) z ≤ M⁻¹

structure Course (n : ℕ) (l : Loop μ) (M : ℝ) (v : Vacuum) (p : ℕ)
    (f g : ℝ → Fabric) (t : ℝ) : Prop extends Proper n v.s M p (f t) (g t) where
  dvd : μ.p ∣ p
  vac_dvd : v.q ∣ p
  long : M ≤ Cyl.shift p
  tracks : Tracks n l M p (f t) t
  reg : Render.Reg (cut 0.202) p (g t)
  safe : Wards (g t)
  mem : (cdGauge n).mem (g t)
  cont : (cdGauge n).Tendsto g (𝓝 t) (g t)

def Path (n : ℕ) (l : Loop μ) (M : ℝ) (v : Vacuum) (p : ℕ)
    (f g : ℝ → Fabric) : Prop :=
  g (-4) = v.h μ.a₀ ∧ ∀ t ∈ Icc (-M) M, Course n l M v p f g t

namespace Ready
variable {M : ℝ} {v : Vacuum} (h : Ready k μ M v)
include h

theorem pos : 0 < M := lt_of_lt_of_le (by norm_num) h.four

theorem footprint {x : V 4} (hx : M⁻¹ ≤ rad x) :
    Metric.closedBall x v.s.reach ⊆ X := by
  rintro y hy rfl
  have hl : ‖x‖ < M⁻¹ / 100 := by
    rw [div_eq_mul_inv, ← mul_inv_rev, ← one_div]
    exact lt_of_le_of_lt (by simpa using Metric.mem_closedBall.mp hy) h.vac.reach
  have hr := rad_le x
  rw [show Real.sqrt (4 : ℕ) = 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    (by norm_num)] at hr
  linarith only [hl, hr, hx, norm_nonneg x]

variable {s : ℝ} {t : Hy ℝ} (d : Drum μ k k v.q μ.g)
  (e : Drum μ k n v.q v.h)

/-- The tests at fixed accuracy are open. -/
theorem tests (high : 60 ≤ n) (hN : Near atTop N) (ht : Near (𝓝 s) t) :
    Ev ((∀ a z, rad z ∈ Icc M⁻¹ M →
      Test v.s (met (zoom a (d.beat l N t))) (met (zoom a (e.beat l N t))) z) ∧
      Tracks n l M (N * v.q) (d.beat l N t) t) := by
  unfold Tracks
  simp only [← forall_and]
  refine ev_forall.mpr fun a => ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  obtain ⟨x, -, hx⟩ := (isCompact_rad_le M).exists_near (hz.mono fun h => h.2)
  have hr := (hx.map_nhds continuous_rad.continuousAt).closed isClosed_Icc hz
  obtain ⟨j, r, u, hj⟩ := split h.vac.hq hN a
  have hd := (d.window l hN ht hj).drop e.le
  have he := e.window l hN ht hj
  have hb := l.mem s u
  have hp := inv_pos.mpr h.pos
  apply Ev.and
  · have start : Test v.s (met (zoom r (μ.g (l.f s u)))) (met (zoom r (v.h (l.f s u)))) x :=
      h.vac.test hb (Real.exp_pos _) hr
    have hn : 52 ≤ n := by omega
    have ball := h.footprint hr.1
    exact start.eventually h.vac.scale hx
      (fun _ hy => tendsCOn_met (hd.drop hn) _ (ball hy))
      (fun _ hy => tendsCOn_met (he.drop hn) _ (ball hy)) fun _ hy =>
        ⟨(zoom_good (h.good hb) _ _ (ball hy)).det_ne,
         (zoom_good (h.vac.good hb) _ _ (ball hy)).det_ne⟩
  · have hs := (h.local_g hb (.of_forall (l.mem ..)) (l.arrival ht hj.tick)).move hj.small
    have hs' := hs.replace (.of_forall (zoom_sub ((h.echo (l.mem ..)).of_dvd h.vac.dvd) a j))
    exact (hd.shadow_error (hs'.drop e.le) z
      ⟨x, rad_pos_iff.mp (hp.trans_le hr.1), hx⟩).mem (ge_mem_nhds hp)

theorem course [Ward.API] (high : 60 ≤ n)
    (he : VacPace (cut 0.202) v.q k n (v.h '' μ.K) e.δ e.P)
    (hN : Near atTop N) (ht : Near (𝓝 s) t) :
    Ev (Course n l M v (N * v.q) (d.beat l N) (e.beat l N) t) := by
  have lock := e.locks l hN ht
  have pos := hN.ev (eventually_gt_atTop 0)
  have rq := h.vac.hq
  have reg : Ev (Render.Reg (cut 0.202) (N * v.q) (e.beat l N t)) := by
    filter_upwards [lock, pos] with i hl hp
    exact he.reg hl _ hp (e.periodic l hp t)
  have safe := e.guarded l hN ht high rq (fun _ ha =>
    ⟨h.vac.good ha, (h.stations _ ha).2.1⟩) (reg.mono fun hr => hr.good)
  filter_upwards [pos, d.locks l hN ht, lock, reg, safe, h.tests l d e high hN ht,
    ((period_length _ rq).comp hN.tendsto).eventually (eventually_ge_atTop M)]
    with i hp hd hl hr hw test long
  exact {
    long := long
    echo_aux := d.pace.echo hd (d.periodic l hp t)
    echo := hr.echo
    aux := (d.pace.cd hd).of_le (by exact_mod_cast e.le)
    cd := e.pace.cd hl
    good := hr.good
    tests := test.1
    dvd := dvd_mul_of_dvd_right h.vac.dvd _
    vac_dvd := dvd_mul_left ..
    tracks := test.2
    reg := hr
    safe := hw
    mem := e.pace.mem hl
    cont := e.continuous_at l hp t hl
  }

theorem path [Ward.API] [PaceAPI] (hk : coreLevel + loss 1 ≤ k) (high : 60 ≤ k - loss 1) :
    ∃ p f g, Path (k - loss 1) l M v p f g := by
  obtain ⟨δ, P, hP⟩ := PaceAPI.plain h.vac.hq h.g_compact
    (forall_mem_image.mpr fun _ ha => (h.echo ha).of_dvd h.vac.dvd)
  have hc := Gauge.compact_image h.compact (fun _ ha => h.vac.mem ha) (fun _ ha => h.vac.cont ha)
  obtain ⟨ε, Q, hQ⟩ := PaceAPI.vac (.inl cut_ok) h.vac.hq hk hc
    (forall_mem_image.mpr fun _ ha => (h.stations _ ha).1)
    (forall_mem_image.mpr fun _ ha => (h.stations _ ha).2.2)
  let d : Drum μ k k v.q μ.g :=
    ⟨le_rfl, fun _ => h.cd, fun _ => h.g_cont, P, δ, hP⟩
  let e : Drum μ k (k - loss 1) v.q v.h :=
    ⟨Nat.sub_le .., fun _ => h.vac.cd, fun _ ha => h.vac.cont ha, Q, ε, hQ.toPace⟩
  obtain ⟨N, hN⟩ := exists_near (atTop (α := ℕ))
  have a : Ev (Path (k - loss 1) l M v (N * v.q) (d.beat l N) (e.beat l N)) := by
    refine Ev.and (.of_forall (e.anchor l N)) (ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_)
    obtain ⟨_, _, ht'⟩ := isCompact_Icc.exists_near ht
    exact h.course l d e high hQ hN ht'
  exact ev_const.mp (a.mono fun hi => ⟨_, _, _, hi⟩)

end Ready

/-! ## Diagonal -/

def trim (M t : ℝ) : ℝ := max (-M) (min t M)

theorem trim_mem {M : ℝ} (hM : 4 ≤ M) (t) : trim M t ∈ Icc (-M) M :=
  ⟨le_max_left .., max_le (by linarith) (min_le_right ..)⟩

theorem trim_fix {M t : ℝ} (ht : t ∈ Icc (-M) M) : trim M t = t := by
  rw [trim, min_eq_left ht.2, max_eq_right ht.1]

/-- Paths are reliable on a growing band. The trimmed reparametrization
has the global regularity guarantees and still starts at the drawn anchor. -/
theorem Path.tape {M : ℝ} {v : Vacuum} {p : ℕ} {f g : ℝ → Fabric} {L : ℕ}
    {l : Loop μ} (path : Path n l M v p f g)
    (hm : 4 ≤ M) (hl : L ≤ n) :
    let g := g ∘ trim M
    0 < p ∧ g (-4) = v.h μ.a₀ ∧ ∀ t, Render.Reg (cut 0.202) p (g t) ∧ Wards (g t) ∧
      (cdGauge L).mem (g t) ∧ (cdGauge L).Tendsto g (𝓝 t) (g t) := by
  simp only [Function.comp_apply]
  have hm4 : -4 ∈ Icc (-M) M := ⟨by linarith only [hm], by linarith only [hm]⟩
  rw [trim_fix hm4]
  refine ⟨(path.2 _ hm4).reg.hp, path.1, fun t => ?_⟩
  have ht := path.2 _ (trim_mem hm t)
  have hc : Continuous (trim M) := continuous_const.max (continuous_id.min continuous_const)
  exact ⟨ht.reg, ht.safe, (cdGauge_drop hl).mem ht.mem,
    fun ε he => (hc.tendsto t).eventually ((cdGauge_drop hl).tendsto ht.cont ε he)⟩

variable {M : Hy ℝ} {v : Hy Vacuum}
    {p : Hy ℕ} {f g : Hy (ℝ → Fabric)}

section
variable {m : Hy Album} {l : [UIdx] → Loop m}

theorem here (many : Near atTop M) (path : Ev (Path n l M v p f g))
    (t : Hy ℝ) : Ev (Course n l M v p f g (trim M t)) :=
  (path.and (near_atTop.mp many 4)).mono fun hi => hi.1.2 _ (trim_mem hi.2 _)

theorem trim_near (many : Near atTop M) {s : ℝ} {t : Hy ℝ} (ht : Near (𝓝 s) t) :
    Near (𝓝 s) (trim M t) :=
  ht.congr ((span many ht.norm).mono fun hi => (trim_fix (abs_le.mp hi)).symm)

theorem track (route : Ev (Route k m)) (many : Near atTop M) (hk : n ≤ k)
    {t : Hy ℝ} (here : Ev (Course n l M v p f g t))
    (a : Hy ℝ) {w : Fabric}
    (loc : Local k (zoom a (m.g (l.f t (a / Cyl.shift p)))) w) :
    Local n (zoom a (f t)) w := by
  refine (loc.drop hk).shadow (route.mono fun hi => zoom_cd
    ((hi.cd (l.mem ..)).of_le (by exact_mod_cast hk)) _) (here.mono fun hi => zoom_cd hi.aux a)
      fun z hz => ?_
  exact squeeze_zero' (.of_forall fun _ => cnorm_nonneg ..)
    ((here.and (on_band many hz)).mono fun hi => hi.1.tracks _ _ hi.2)
    many.tendsto.inv_tendsto_atTop

/-- A limiting slow loop seen through *all* zooms of its stations. -/
structure Imprint (k : ℕ) (l : [UIdx] → Loop m)
    (G : ℝ → ℝ → Fabric) : Prop where
  base (s u) : Base (G s u)
  even (s u) : G s (-u) = G s u
  local_g {t : Hy ℝ} {s : ℝ} : Near (𝓝 s) t →
    ∀ {a P : Hy ℝ} {u : ℝ}, Tick P a u →
      Local k (zoom a (m.g (l.f t (a / P)))) (G s u)

theorem diagonal (hk : n ≤ k) (high : 60 ≤ n) (h : Rendered k m M v)
    {G : ℝ → ℝ → Fabric} (stage : Imprint k l G)
    (path : Ev (Path n l M v p f g))
    {s : ℝ} {t : Hy ℝ} (ht : Near (𝓝 s) t) :
    Trial n v.s M p p (f (trim M t)) (g (trim M t)) (G s) := by
  have ready := here h.many path t
  refine ⟨.once (tendsto_atTop_mono' _ (ready.mono fun hi => hi.long) h.many),
    ⟨high, h.scale, h.many, ready.mono (fun hi => hi.toProper)⟩,
    stage.base s, stage.even s, ?_⟩
  intro a u tick
  exact track h.route h.many hk ready a (stage.local_g (trim_near h.many ht) tick)

end

theorem makeAPI [Kernel.API] [ChangeAPI] [CycleAPI] [Ward.API] [PaceAPI]
    [Render.UpgradeAPI] : RowingAPI where
  row L := by
    let k := coreLevel + loss 1 + L + 60
    have high : 60 ≤ k - loss 1 := by omega
    have hl : L ≤ k - loss 1 := by omega
    refine ⟨k, by omega, ?_⟩
    intro _ hk μ hg angle css w ct mem per even anchor M v hM hv
    let l : Loop μ := ⟨w, ct, mem, per, even, anchor⟩
    have route : Route k μ := ⟨hg.of_le hk, angle⟩
    have limit {a : Hy Par} {b} (hb : b ∈ μ.K) (ha : Ev (a ∈ μ.K)) (hab : Near (𝓝 b) a)
        (r : Hy ℝ) : Local k (zoom r (μ.g a)) (μ.g b) :=
      (route.local_g hb ha hab).replace (ha.mono fun hai => (zoom_fixed (css _ hai).1 _).symm)
    have h : Rendered k μ M v := by
      refine ⟨⟨by omega, by omega, .of_forall route, fun ha => ?_⟩, hM, hv⟩
      obtain ⟨b, hb, hab⟩ := route.compact.exists_near ha
      exact ⟨_, route.gentle hb, route.cd hb, (css _ hb).2, limit hb ha hab⟩
    have stage : Imprint k (m := μ) l (fun s u => μ.g (l.f s u)) :=
      ⟨fun s u => (route.gentle (l.mem s u)).base, fun s u => congrArg μ.g (l.even s u),
        fun ht _ _ _ tick => limit (l.mem _ _) (.of_forall (l.mem ..)) (l.arrival ht tick) _⟩
    have path : Ev (∃ p f g, Path (k - loss 1) l M v p f g) :=
      h.ready.mono fun hi => hi.path l (by omega) high
    obtain ⟨p, hp⟩ := ev_exists.mp path
    obtain ⟨f, hf⟩ := ev_exists.mp hp
    obtain ⟨g, path⟩ := ev_exists.mp hf
    have onPath := here hM path 0
    refine ⟨p, fun t => g (trim M t), ?_, ⟨?_, ?_⟩, ?_⟩
    · filter_upwards [path, near_atTop.mp hM 4] with i hi hm
      exact hi.tape hm hl
    · -- All stations regular for that same period
      filter_upwards [onPath, h.ready] with i pc ready a ha
      obtain ⟨reg, safe, -⟩ := ready.stations _ ha
      have vac := ready.vac.of_le (show L ≤ k by omega) le_rfl
      exact ⟨reg.of_dvd pc.reg.hp pc.vac_dvd, safe, vac.cd ha,
        of_cdGauge_tendsto (vac.cd ha) (vac.cont ha)⟩
    · intro b a hb ha hab
      have t := h.repeat_trial ha (onPath.mono fun pc => pc.vac_dvd)
        (tendsto_atTop_mono' _ (onPath.mono fun pc => pc.long) hM)
        (route.gentle hb).base (limit hb ha hab)
      exact ⟨_, _, t.ride (by omega)⟩
    · intro s t ht
      exact ⟨_, _, (diagonal (Nat.sub_le ..) high h stage path ht).ride (by omega)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Rowing.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing
