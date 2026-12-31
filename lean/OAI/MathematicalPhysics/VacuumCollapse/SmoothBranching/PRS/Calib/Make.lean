module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib.Success
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib.Link
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseReverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Pan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Calibration choices

We use the ultrapower at ordinary segment parameters to obtain
uniform choices by contradiction. First set the wind tables using
uniform chamber wave bounds, deciding target strengths for the
circuit. After linking we again use uniformity, for the geometric
warranty. This lets us set segment widths, knobs and tolerances.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Cyl Ultra Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {k n : ℕ} {a : Road} {m : Manifest}

private theorem varies {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {t : unitInterval} {t' : Hy unitInterval} {ε : Hy ℝ}
    {g : unitInterval → V 4 → E} {g' : Hy (V 4 → E)}
    (h : (cdGauge r).Tendsto g (𝓝 t) (g t))
    (ht : Near (𝓝 t) t') (hε : Near (𝓝 0) ε)
    (hg : Ev (cdGauge r (g' - g t') ε)) {q : ℕ} (le : q ≤ r) :
    (cdGauge q).Tendsto (@g') uf (g t) := by
  intro x hx
  filter_upwards [ht.tendsto.eventually (h _ (half_pos hx)), hg,
    hε.tendsto.eventually (ge_mem_nhds (half_pos hx))] with i hs h1 h2
  have E := (cdGauge_valid r).add ((cdGauge_valid r).mono h1 h2) hs
  rw [sub_add_sub_cancel, add_halves] at E
  exact CdBall.lower E le

private theorem of_member {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r q : ℕ} {G : V 4 → E} (h : (cdGauge r).mem G) (le : q ≤ r) : IsCd q G := by
  obtain ⟨_, h⟩ := h
  exact (CdBall.lower h le).isCd

/-! ## Weather: wave bounds by compactness -/

section

open EAlg Boiler
variable [Flight.ReverseAPI] {g : Fabric} {p : ℕ}

private theorem surface (c : Course n p g) (hp : 2 ≤ p) : Surface p g :=
  ⟨hp, c.echo, (c.base false).good, fun b _y hy =>
    Flight.ReverseAPI.sliced (c.base b) (hy.trans (by norm_num))⟩

private theorem reads (c : Course n p g) (d : V 4 → V 4) (b : Bool) :
    Signal.Reads (gout b g) (Pof b g d) := by
  have form (x) (hx : rad (sp x) ≤ 0.138) :
      (Pof b g d x).a = Reduced.psym (Reduced.encode (gout b g x)) :=
    aof_apply _ _ (hx.trans (by norm_num))
  refine ⟨form, ?_⟩
  intro x hx v hv hv0
  have hc := c.base b
  have hs := Flight.ReverseAPI.sliced hc (hx.trans_le (by norm_num))
  rw [form _ (hx.trans_le (by norm_num)), Reduced.psym_decode, Reduced.decode_encode_sliced hs,
    mat_inv_real_smul, inv_inv, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs.det_ne),
    smul_bil] at hv
  have hca := hs.causal_iff.mpr
    ⟨nonpos_of_mul_nonpos_right hv (neg_pos.mpr hs.inv_neg), hv0.le⟩
  have hi := Flight.ReverseAPI.inward hc
    (show rad (sp x) ∈ Set.Icc _ _ from hx.symm ▸ (by constructor <;> norm_num)) v hca
    (by rintro rfl; exact lt_irrefl _ hv0)
  rw [neg_dotProduct, neg_pos] at hi
  simpa only [dotProduct, Fin.sum_univ_succ, tx_zero, tx_succ, zero_mul, zero_add, sp_apply]
    using hi

end

/-- To get a possibly large bound it suffices to show any infinitely large
one works (and we can use its reciprocal internally as a tolerance). -/
private theorem choose_high (P : ℕ → Prop) (h : ∀ N : Hy ℕ, Near atTop N →
    Near (atTop (α := ℝ)) ↑N → Near (𝓝 0) (↑N : ℝ)⁻¹ → Ev (P N)) :
    ∃ N : ℕ, 1 ≤ N ∧ P N := by
  have hn : Near atTop UIdx.index := near_atTop.mpr ev_index
  have hn' := hn.map (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨i, hi⟩ := (ev_and.mpr ⟨ev_index 1, h _ hn hn' (hn'.map tendsto_inv_atTop_zero)⟩).exists_point
  exact ⟨_, hi⟩

section

open Boiler

private theorem clear_weather [Course.API] [Flight.ReverseAPI] [PanAPI] [Signal.API]
    (ha : a.Good k) (hm : Manifest.Edges k a m) (n j : ℕ) (hk : 5 ≤ k)
    (hj : Signal.loss j + 2 ≤ k+n) :
    ∃ tol M speed : ℝ, 0 < tol ∧ 1 ≤ M ∧ 100 ≤ speed ∧ Signal.rate j M ≤ speed ∧
      ∀ t g T, Sim k a m n t g T tol → IsCd ∞ g → IsCd ∞ T →
        ∀ b : Bool, Signal.Air j (Signal.loss j) M speed (gout b g) (Pof b g T) ∧
        ∀ x, Pof b g T (x + tx (Cyl.shift (a.pitch n)) 0) = Pof b g T x := by
  let speed (N : ℕ) := max 100 (Signal.rate j N)
  suffices h : ∃ N : ℕ, 1 ≤ N ∧
      ∀ t g T, Sim k a m n t g T (N:ℝ)⁻¹ → IsCd ∞ g → IsCd ∞ T →
      ∀ b : Bool, Signal.Air j (Signal.loss j) N (speed N) (gout b g) (Pof b g T) ∧
      ∀ x, Pof b g T (x + tx (Cyl.shift (a.pitch n)) 0) = Pof b g T x by
    obtain ⟨N, hN, h⟩ := h
    exact ⟨(N:ℝ)⁻¹, N, speed N, by positivity, by exact_mod_cast hN,
      le_max_left .., le_max_right .., h⟩
  apply choose_high
  intro N _ hn he
  refine ev_forall.mpr fun t' => ev_forall.mpr fun g => ev_forall.mpr fun T =>
    ev_imp.mpr fun hs => ev_imp.mpr fun hg => ev_imp.mpr fun hT =>
      Filter.eventually_all.mpr fun b => ?_
  obtain ⟨t, ht⟩ := exists_near_of_compactSpace t'
  have c := ha.course n t
  have hp := a.schedule.two n
  have hsm : Sample (Signal.loss j + 2) _ _ _ :=
    ⟨surface c hp, hm.d_echo n t,
     by exact_mod_cast of_member (ha.mem n t) hj, by exact_mod_cast of_member (hm.d_mem n t) hj⟩
  have cg {q : ℕ} (le : q ≤ k+n) := varies (ha.cont n t) ht he
    (hs.mono fun h => h.approx_g) le
  have cT := varies (hm.d_cont n t) ht he (hs.mono fun h => h.approx_T) hj
  obtain ⟨_, _, _, _, _, B, hB, hJ⟩ := PanAPI.tends hsm
    (hs.mono fun h => h.echo_g) (hs.mono fun h => h.echo_T) (cg hj) cT b
  obtain ⟨r, hr, hrob⟩ := c.robust
  filter_upwards [hs, hg, hT, cg (q := 5) (by omega) r hr, hJ, near_atTop.mp hn B]
    with i sim hi hi' cr bounds ge
  have ci := hrob g cr sim.echo_g
  have s : Sample ∞ _ g T :=
    ⟨surface ci hp, sim.echo_T, hi, hi'⟩
  have pn := PanAPI.pan b le_rfl s
  constructor
  · refine Signal.laws.volley ⟨pn.good, pn.pde.cd, fun t => pn.pde.per t (Set.mem_univ _)⟩
      ⟨hB.trans ge, fun x => (bounds x).1.trans ge, fun x => ?_⟩ (reads ci _ _) (le_max_right ..)
    exact (inv_anti₀ (zero_lt_one.trans_le hB) ge).trans (bounds x).2
  · intro x
    rw [← tx_sp x, ← tx_add, add_zero]
    exact congrFun (pn.pde.time _) _

end

/-! ## Choosing winds -/

private theorem rate_profile (z : ℕ → ℝ) :
    ∃ D : ℕ → unitInterval → ℝ, (∀ n, Continuous (D n)) ∧
      (∀ n, D (n+1) 0 = D n 1 / 4) ∧ (∀ n t, z n ≤ D n t) := by
  let y (n : ℕ) := max (z n) (z (n-1) / 4)
  refine ⟨fun n t => (1 - t.val) * y n + t.val * (4 * y (n+1)), ?_, ?_, ?_⟩
  · intro n; fun_prop
  · intro n; simp
  · intro n t
    have h : z n / 4 ≤ y (n+1) := by
      simp [y]
    calc
      z n = (1 - t.val) * z n + t.val * z n := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr t.property.2))
        (mul_le_mul_of_nonneg_left (by linarith only [h]) t.property.1)

/-- At most the bound on either adjacent segment. -/
private def rim (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  min (v n) (min (v (n-1)) (v (n+1)))

private lemma rim_pos {v : ℕ → ℝ} (h : ∀ n, 0 < v n) (n : ℕ) : 0 < rim v n :=
  lt_min (h _) (lt_min (h _) (h _))

private lemma rim_le (v : ℕ → ℝ) {n n' : ℕ} (hl : n ≤ n'+1) (hr : n' ≤ n+1) :
    rim v n ≤ v n' := by
  rcases show n' = n ∨ n' = n-1 ∨ n' = n+1 from by omega with rfl | rfl | rfl
  · exact min_le_left ..
  · exact (min_le_right ..).trans (min_le_left ..)
  · exact (min_le_right ..).trans (min_le_right ..)

/-- Number of derivatives we should have available. -/
private def need (j : ℕ) : ℕ := max (Signal.loss j + 2) (j + 1000)

private lemma enough_wind [Course.API] [Flight.ReverseAPI] [Boiler.PanAPI] [Signal.API]
    (ha : a.Good k) (hm : Manifest.Edges k a m) (hk : need 100 ≤ k) :
    ∃ w : Winds, w.OK k a m ∧ (∀ n, w.j n + 1000 ≤ k+n) ∧
      ∀ n t g T, Sim k a m n t g T (w.tol n) → IsCd ∞ g → IsCd ∞ T →
        ∀ b x, Boiler.Pof b g T (x + tx (Cyl.shift (a.pitch n)) 0) = Boiler.Pof b g T x := by
  have le (r) : r+1000 ≤ need r := le_max_right ..
  have lk : 1100 ≤ k := (le 100).trans hk
  let j (n) := Nat.findGreatest (fun i => need i ≤ k+n) (k+n)
  have many (n) : 100 ≤ j n := Nat.le_findGreatest (by omega) (by omega)
  have deep (n) : need (j n) ≤ k+n :=
    Nat.findGreatest_spec (P := fun i => need i ≤ k+n) (n := k+n) (m := 100)
      (by omega) (by omega)
  have high : Tendsto j atTop atTop := tendsto_atTop.mpr fun i =>
    (eventually_ge_atTop (need i)).mono fun n hn =>
      Nat.le_findGreatest (by have := le i; omega) (by omega)
  have loss (n) : Signal.loss (j n) + 2 ≤ k+n := (le_max_left ..).trans (deep n)
  choose tol M speed hp hM hs hr core using fun n => clear_weather ha hm n (j n) (by omega) (loss n)
  obtain ⟨D, Dc, Dj, Dl⟩ := rate_profile (fun n => Real.exp (100 * max (speed n) (m.toll n)))
  exact ⟨⟨j, speed, fun n => min (rim m.δ n) 0.09, M, tol, D⟩, {
    high := high
    tol_pos := hp
    δ_pos := fun n => lt_min (rim_pos hm.δ_pos n) (by norm_num)
    δ_le := fun hl hr => (min_le_left ..).trans (rim_le _ hl hr)
    δ_small := fun _ => min_le_right ..
    one_le_M := hM
    speed_hi := hs
    D_cont := Dc
    D_join := Dj
    D_large := Dl
    many := many
    deep := fun n => (Nat.le_add_right ..).trans (loss n)
    rate := hr
    air := fun h hg hT b => (core _ _ _ _ h hg hT b).1
  }, fun n => (le _).trans (deep n), fun _ _ _ _ h hg hT b => (core _ _ _ _ h hg hT b).2⟩

/-! ## Choosing apertures -/

open Stab.Port

/-- Uniform in the segment and in the aperture lower bound b. Thus a future
segment that needs a narrower aperture won't present an obstruction at a seam. -/
private lemma aperture [Flight.ReverseAPI] [Way.WarrantyAPI] [Control.Bank.TinyAPI]
    (ha : a.Good k) (hm : Manifest.Edges k a m) {f : Cards Node} (v : Cards ℝ)
    (hf : f.Match a.schedule Node.shift)
    (clear : ∀ t, Flight.Clear n (a.raw n t) (f n t)) {d : ℝ}
    (hd0 : 0 < d) (hd : d ≤ 0.09)
    (center : ∀ t {i : UnitID}, i.Active n → rad (sp (f n t i).event) < d/2)
    {j : ℕ} (hj : j+1000 ≤ k+n) :
    ∃ e : ℝ, 0 < e ∧ ∀ b ∈ Set.Ioc (0:ℝ) 1, ∃ C : ℝ, ∀ t (s : Site),
      Plain k a m n t (f n t) (v n t) e s →
      (∀ i, s.has i → s.w i ∈ Set.Icc b e) →
      Way.Warranty d C (Flight.cap (k+n)) j s.way ∧
      (IsCd ∞ s.g → IsCd ∞ s.T → s.way.TinyWarranty s.T n j) := by
  let cost (N : ℕ) (b : ℝ) := ((1+b⁻¹) * N) ^ N
  let ready (N : ℕ) : Prop :=
    ∀ b ∈ Set.Ioc (0:ℝ) 1, ∀ t (s : Site),
      Plain k a m n t (f n t) (v n t) (N:ℝ)⁻¹ s →
      (∀ i, s.has i → s.w i ∈ Set.Icc b (N:ℝ)⁻¹) →
      Way.Warranty d (cost N b) (Flight.cap (k+n)) j s.way ∧
      (IsCd ∞ s.g → IsCd ∞ s.T → s.way.TinyWarranty s.T n j)
  suffices ∃ N, 1 ≤ N ∧ ready N by
    obtain ⟨N, hN, H⟩ := this
    exact ⟨(N:ℝ)⁻¹, by positivity, fun b hb => ⟨_, H b hb⟩⟩
  apply choose_high
  intro N hn _ he
  refine ev_forall.mpr fun b => ev_imp.mpr fun hb =>
    ev_forall.mpr fun t' => ev_forall.mpr fun s =>
      ev_imp.mpr fun hs => ev_imp.mpr fun widths => ?_
  obtain ⟨t, ht⟩ := exists_near_of_compactSpace t'
  have c := ha.course n t
  have tick := a.schedule.two n
  have dep : Way.Depot j n (k+n) (k+n) (a.pitch n) (a.raw n t) (f n t) d :=
    ⟨hj, tick, c, of_member (ha.mem n t) le_rfl, clear t, fun _ hi => hf.echo n t hi,
     fun _ hi => ⟨(center t hi).trans (by linarith), (center t hi).trans (half_lt_self hd0)⟩⟩
  have cg {q : ℕ} (le : q ≤ k+n) := varies (ha.cont n t) ht he
    (hs.mono fun h => h.sim.approx_g) le
  have wsmall {i : Hy UnitID} (hi : Ev (s.has i)) : Near (𝓝 0) (s.w i) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · filter_upwards [hb, hi, widths] with _ B I W using B.1.le.trans (W _ I).1
    · filter_upwards [hi, widths] with _ I W using (W _ I).2
  have visit : Way.DepotVisit n (k+n) (a.pitch n) (a.raw n t) (f n t) b s.way :=
    { ticks := hs.mono fun h => h.ticks
      echo := hs.mono fun h => ⟨fun _ _ => Iff.rfl, h.echo.node _, h.echo.w _⟩
      drift := ⟨hs.mono fun h => h.sim.echo_g, cg le_rfl⟩
      active := hs.mono fun h _ => h.active
      nodes := by
        intro i _ hi
        have ai : i.Active n := by
          obtain ⟨_, h, h'⟩ := (ev_and.mpr ⟨hs, hi⟩).exists_point
          exact h.active h'
        have lim := ht.map_nhds ((hf.cont n ai).continuousAt (x := t))
        refine lim.tendsto.congr_dist ?_
        refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he
        filter_upwards [hi, hs] with _ h h'
        rw [dist_comm]
        exact h'.node _ h
      widths := fun _ _ => wsmall
      min_width := widths.mono fun h _ hi => (h _ hi).1
      window := hb }
  obtain ⟨B, hb₁, hw⟩ := (inferInstance : Way.WarrantyAPI).issue dep visit
  refine ev_and.mpr ⟨?_, ev_imp.mpr fun hg => ev_imp.mpr fun hT => ?_⟩
  · filter_upwards [hb, hw, near_atTop.mp hn B] with _ hb hw le
    apply (inferInstance : Way.WarrantyAPI).mono hw
    have hb₂ : (1:ℝ) ≤ 1 + b⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hb.1.le)
    have hlo := one_le_mul_of_one_le_of_one_le hb₂ (Nat.one_le_cast.mpr hb₁)
    exact (pow_le_pow_right₀ hlo le).trans
      (pow_le_pow_left₀ (zero_le_one.trans hlo)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (zero_le_one.trans hb₂)) _)
  · have surf := surface c tick
    have jk : j+3 ≤ k+n := by omega
    refine Control.Bank.TinyAPI.warranty n j (a.schedule.pos n) (of_member (ha.mem n t) jk)
      surf.good surf.slice (of_member (hm.d_mem n t) jk) (cg jk)
      (varies (hm.d_cont n t) ht he (hs.mono fun h => h.sim.approx_T) jk)
      (ev_and.mpr ⟨visit.drift.echo, hg⟩)
      (ev_and.mpr ⟨hs.mono fun h => h.sim.echo_T, hT⟩) ?_
    intro i hi
    refine ⟨?_, ?_⟩
    · filter_upwards [hw, hi] with _ h I
      exact ⟨(h.safe.near I _ (by simp)).le, h.safe.w_pos I⟩
    · exact near_zero_iff.mp (wsmall hi)

/-! ## Certificate -/

variable [Course.API] [Flight.ReverseAPI] [Boiler.PanAPI] [Signal.API] [Link.API]
  [Way.WarrantyAPI] [Control.Bank.TinyAPI]

private theorem certificate (hk : need 100 ≤ k) (ha : a.Good k) (hst : Layout.Stencil a)
    (hm : Manifest.Edges k a m) :
    ∃ c h, Success c h k a m := by
  have h5 : 5 ≤ k := by unfold need at hk; omega
  obtain ⟨w, hw, hd, echo⟩ := enough_wind ha hm hk
  obtain ⟨l, hl⟩ := Link.API.make k a m w h5 ha hw hst
  choose e pe allocate using fun n => aperture ha hm l.wage hl.match_node (hl.clear n)
    (hw.δ_pos n) (hw.δ_small n) (hl.mark n) (hd n)
  -- Final widths and duty knobs work also on adjacent segments.
  let width (n) := min (rim e n) (1 / (n+1:ℝ))
  let knob (n) := min (rim l.knobCap n) (width n ^ 4 / (n+1:ℝ))
  have wp (n) : 0 < width n := lt_min (rim_pos pe n) (by positivity)
  have kp (n) : 0 < knob n := lt_min (rim_pos hl.knobCap_pos n) (by have := wp n; positivity)
  let b (n) := min 1 (rim width n)
  have bp (n) : b n ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨lt_min zero_lt_one (rim_pos wp n), min_le_left ..⟩
  choose C use_site using fun n => allocate n (b n) (bp n)
  let c : Calib := ⟨l.nodes, l.wage, w.D, width, knob, fun n =>
    min (min (w.tol n) (l.tol n)) (e n)⟩
  have sized {n t s} (h : c.Fits k a m n t s) (i) (hi : s.has i) :
      s.w i ∈ Set.Icc (b n) (e n) ∧ s.width i ∈ Set.Ioc 0 (l.knobCap n) := by
    obtain ⟨v, hv, eqs⟩ := h.params i.sib
    rw [(eqs i hi rfl).1, (eqs i hi rfl).2]
    have left : v ≤ n+1 := by omega
    have right : n ≤ v+1 := by omega
    exact ⟨⟨(min_le_right ..).trans (rim_le width right left),
        (min_le_left ..).trans (rim_le e left right)⟩,
      kp v, (min_le_left ..).trans (rim_le l.knobCap left right)⟩
  have way {n t s} (h : c.Fits k a m n t s) := use_site n t s
    (h.toPlain.mono (min_le_right ..)) (fun i hi => (sized h i hi).1)
  have sim {n t s} (h : c.Fits k a m n t s) : Sim k a m n t s.g s.T (w.tol n) :=
    h.sim.mono ((min_le_left ..).trans (min_le_left ..))
  exact ⟨c, ⟨w.j, Signal.loss ∘ w.j, w.speed, w.δ, w.M, C, l.C⟩, {
    match_node := hl.match_node
    match_wage := hl.match_wage
    high := hw.high
    high_wave := tendsto_atTop_mono (fun n => Signal.laws.le_loss _) hw.high
    speed_hi := hw.speed_hi
    δ_pos := hw.δ_pos
    δ_le := hw.δ_le
    D_cont := hw.D_cont
    D_join := hw.D_join
    D_large := hw.D_large
    tol_pos := fun n => lt_min (lt_min (hw.tol_pos n) (hl.tol_pos n)) (pe n)
    w_pos := wp
    knob_pos := kp
    w_le := fun _ => min_le_right ..
    knob_le := fun _ => min_le_right ..
    way := fun h => (way h).1
    tiny := fun h => (way h).2
    air := fun h => hw.air (sim h)
    echo := by
      intro n t s h hg hT b x
      rw [Site.period, h.ticks]
      exact echo n t _ _ (sim h) hg hT b x
    link := fun h hg hT hz => hl.circuit _ _ _
      (h.toPlain.mono ((min_le_left ..).trans (min_le_right ..))) hg hT
      (fun i hi => ⟨hz i hi, (sized h i hi).2⟩)
  }⟩

public theorem provide [Layout.API] : API where
  choose := by
    refine ⟨need 100, fun k hk a ha => ?_⟩
    have h5 : 5 ≤ k := by unfold need at hk; omega
    obtain ⟨S, hd, hs⟩ := Layout.prepare h5 ha
    exact ⟨S, hd, fun m => certificate hk (ha.reschedule hd) hs⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Calib.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib
