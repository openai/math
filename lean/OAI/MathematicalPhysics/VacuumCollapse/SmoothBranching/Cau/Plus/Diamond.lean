module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Common
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.EmitterShootAffAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult

/-!
# Curvature in horizon diamonds (end of §3; Gf4)

We reach the peaks in future of emitter points using seam sampling and
transfer of timelike paths from the limiting red orbit. Together with
signaling outwards to every horizon point, this gives the result also for
*all* continuous extensions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus

set_option autoImplicit false

open Filter Set World Emitter Lor
open Emitter.Lift (pair pair_congr pair_convergence pair_window)
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
open SmoothBranching.Extensions

/-! ## Peaks in every window -/

lemma Test.phase_pos {f : ℂ → ℝ} (hf : Test f) {z : ℂ} (hz : z ≠ 0) :
    0 < f (phase z) ↔ 0 < f z := by
  have hn := inv_pos_of_pos (norm_pos_iff.mpr hz)
  rw [show phase z = ‖z‖⁻¹ • z by
    rw [phase, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]]
  rw [hf.smul _ _ hn, mul_pos_iff_of_pos_left hn]

lemma Test.turns {f : ℂ → ℝ} (hf : Test f) {a b : ℝ} {F : ℝ → ℂ}
    (h : Turns F a b) : ∃ t ∈ Ioo a b, 0 < f (F t) := by
  obtain ⟨z, hz⟩ := hf.pos
  have hn : z ≠ 0 := by
    rintro rfl
    have := hf.smul 2 0 (by norm_num)
    rw [smul_zero] at this
    linarith only [this, hz]
  have hph : ‖phase z‖ = 1 := by
    rw [phase, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hn)]
  obtain ⟨t, ht, eq⟩ := h.covers _ hph
  have ht' : 0 < f (F t) := by
    rwa [← hf.phase_pos (h.2.2.1 _ ht), eq, hf.phase_pos hn]
  have cl : t ∈ closure (Ioo a b) := by rwa [closure_Ioo h.1.ne]
  exact (mem_closure_iff_frequently.mp cl |>.and_eventually
    ((hf.continuous.continuousAt.tendsto.comp (h.2.1 _ ht)).eventually
      (lt_mem_nhds ht'))).exists

def density (g : MatField) (x : V 4) : ℝ := √|(g x).det|

lemma sqrt_det_smul (c : ℝ) (g : Mat 4 4) :
    √|(c • g).det| = c ^ 2 * √|g.det| := by
  rw [Matrix.det_smul, Fintype.card_fin, show c ^ 4 = (c ^ 2)^2 from (pow_mul c 2 2),
    abs_mul, abs_of_nonneg (sq_nonneg (c ^ 2)), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _)]

lemma density_window {g : MatField} {x : V 4} {a L : ℝ} :
    density (Coord.window g a L) x = density g (tx a 0 + x) / L^4 := by
  rw [density, Coord.window, sqrt_det_smul, inv_pow, ← pow_mul,
    mul_comm, density, div_eq_mul_inv]

lemma density_congr {g h : MatField} {x : V 4} (he : g =ᶠ[𝓝 x] h) :
    density g x = density h x := by rw [density, density, he.eq_of_nhds]

variable {p : Profile} {s : Station p} {gi : MatField} {f : ℂ → ℝ}

def shift (p : Profile) (n : ℕ) (x : V 4) : V 4 := tx (p.a n) 0 + x

def box (p : Profile) : Set (V 4) := {x | x 0 ∈ uIcc 0 p.P ∧ sp x ∈ p.D}

lemma tx_mem {t : ℝ} {x : V 3} :
    tx t x ∈ box p ↔ t ∈ uIcc 0 p.P ∧ x ∈ p.D := by simp [box]

lemma pos_box (h : Good p s gi) {t : ℝ} (ht : t ∈ Ioo 0 p.P) :
    box p ∈ 𝓝 (s.pos t) := by
  have hm : sp (s.pos t) ∈ interior p.D := by
    rw [Station.pos, Slope.pos, sp_tx]
    exact h.stay.mem t (Icc_subset_uIcc (Ioo_subset_Icc_self ht))
  have hc : Continuous (sp : V 4 → V 3) := (txCLE 3).symm.continuous.snd
  exact inter_mem ((continuous_apply 0).continuousAt
    (mem_of_superset (Icc_mem_nhds ht.1 ht.2) Icc_subset_uIcc))
    (hc.continuousAt (mem_interior_iff_mem_nhds.mp hm))

lemma conv_box (h : Good p s gi) {x : V 4} (hx : x ∈ box p) :
    Coord.TendsMetricAt 2 atTop (s.window gi) s.g x := by
  simpa only [tx_sp] using h.conv _ hx.1 _ hx.2

lemma peak (h : Good p s gi) (hw : s.Curvature true) (hf : Test f) :
    ∃ t ∈ Ioo 0 p.P, ∃ U ∈ 𝓝 (s.pos t), U ⊆ box p ∧
      ∃ a > 0, ∃ b > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ U,
        a < s.L n ^ 4 * f (pair gi (shift p n x)) ∧
        b * s.L n ^ 4 < density gi (shift p n x) := by
  obtain ⟨l, r, sub, turns⟩ := hw.winds rfl
  obtain ⟨t, ht, hp⟩ := hf.turns turns
  have hin : t ∈ Ioo 0 p.P := Ioo_subset_Ioo
    (sub (left_mem_Icc.mpr turns.1.le)).1 (sub (right_mem_Icc.mpr turns.1.le)).2 ht
  have hn := pos_box h hin
  have cv := conv_box h (mem_of_mem_nhds hn)
  have hd : 0 < density s.g (s.pos t) :=
    Real.sqrt_pos.mpr (abs_pos.mpr cv.metric.det_ne)
  obtain ⟨a, ha, ha'⟩ := exists_between hp
  obtain ⟨b, hb, hb'⟩ := exists_between hd
  have cd := ((continuous_id.matrix_det.tendsto _).comp cv.tends.tendsto).abs.sqrt
  obtain ⟨S, hS, U, hU, hSU⟩ := mem_prod_iff.mp (inter_mem
    ((hf.continuous.tendsto _).comp (pair_convergence cv) (lt_mem_nhds ha'))
    (cd (lt_mem_nhds hb')))
  refine ⟨t, hin, U ∩ box p, inter_mem hU hn, inter_subset_right, a, ha, b, hb, ?_⟩
  filter_upwards [hS] with n hn x hx
  obtain ⟨ha'', hb''⟩ := @hSU (n, x) ⟨hn, hx.1⟩
  change a < f (pair (Coord.window gi _ _) x) at ha''
  change b < density (Coord.window gi _ _) x at hb''
  have hn := pow_pos (h.scale n) 4
  rw [pair_window _ _ (h.scale n).ne', hf.smul _ _ hn] at ha''
  rw [density_window, lt_div_iff₀ hn] at hb''
  exact ⟨ha'', hb''⟩

/-! ## Sending through a peak -/

open scoped _root_.Matrix

lemma perturb {g : Mat 4 4} (hs : g.IsSymm) (hg : g.det ≠ 0)
    {z : Slope.Z} (hv : bil g (Slope.vec z) (Slope.vec z) = 0) :
    ∃ᶠ q in 𝓝 z, q.1 = z.1 ∧ bil g (Slope.vec q) (Slope.vec q) < 0 := by
  let v := Slope.vec z
  let a := g⁻¹ *ᵥ Pi.single 0 1
  let w := a - a 0 • v
  have hw : w 0 = 0 := sub_eq_zero.mpr (by simp [v, Slope.vec])
  have h : bil g v w = 1 := by
    rw [bil_sub_right, bil_smul_right, hv, mul_zero, sub_zero, bil,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg),
      Matrix.one_mulVec, dotProduct_single_one]
    rfl
  have t0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => (z.1, sp (v - t • w))) (𝓝[>] 0) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds (((txCLE 3).symm.continuous.snd.tendsto v).comp <|
      by simpa using (tendsto_const_nhds (x := v)).sub (t0.smul (tendsto_const_nhds (x := w))))
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, (t0.mul_const (bil g w w)).eventually
    (gt_mem_nhds (a := 2) (by simp))] with t ht ht'
  have e : Slope.vec (z.1, sp (v - t • w)) = v - t • w :=
    (by simpa [Slope.vec, v, hw] using tx_sp (v - t • w))
  rw [e, bil_sub_self hs, hv, bil_smul_smul, bil_smul_right, h]
  refine ⟨rfl, ?_⟩
  change t * _ < _ at ht'
  linarith only [mul_lt_mul_of_pos_left ht' (show 0 < t from ht)]

open Slope in
lemma ev_stays [Slope.API] {z : Z} {t : ℝ} {K : Set (V 3)} (hK : IsOpen K)
    (h : Stays gi 0 z t K) :
    ∀ᶠ z' in 𝓝 z, Stays gi 0 z' t K := by
  have ev : ∀ᶠ q in 𝓝 z ×ˢ 𝓝ˢ (uIcc 0 t), (Slope.flow gi 0 q.1 q.2).1 ∈ K := by
    apply isCompact_uIcc.mem_prod_nhdsSet_of_forall
    intro u hu
    exact ((h.lives.sub hu).contDiffAt.continuousAt.fst.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_fst.prodMk_nhds tendsto_snd)))
      (hK.mem_nhds (h.mem u hu))
  exact (h.lives.eventually_slice.and ev.curry).mono fun _ hz =>
    ⟨hz.1, fun _ ht => subset_of_mem_nhdsSet hz.2 ht⟩

/-- We can perturb the null launch at the red point to a timelike signal
within the box, so also transfer it to nearby endpoints. -/
lemma red [Slope.API] [Slope.AffAPI] [PathCalc]
    (h : Good p s gi) {t : ℝ} (ht : t ∈ Ioo 0 p.P) :
    ∃ᶠ y in 𝓝 (s.pos t),
      (Lor.ofSlice s.g).Chron (box p) (tx 0 p.x) y := by
  have hz := h.stay.sub (Icc_subset_uIcc (Ioo_subset_Icc_self ht))
  have hm := hz.lives.start
  have ev := perturb hm.eventually_isSymm.self_of_nhds hm.det_ne (neg_eq_zero.mp h.null)
  have tt : Tendsto (fun z => Slope.pos t (Slope.flow s.g 0 z t))
      (𝓝 s.z) (𝓝 (s.pos t)) :=
    ((txCLE 3).continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds hz.lives.contDiffAt_slice.continuousAt.fst.tendsto)
  apply tt.frequently
  refine (ev.and_eventually (ev_stays isOpen_interior hz)).mono ?_
  rintro z ⟨⟨he, hneg⟩, hz⟩
  have hb : 0 < Slope.b s.g 0 z := by
    rw [Slope.b, Slope.pos, he]
    exact neg_pos.mpr hneg
  have time : (Lor.ofSlice s.g).TimelikeOn
      (fun u => Slope.pos u (Slope.flow s.g 0 z u)) (Icc 0 t) := by
    apply TimelikeOn.of_deriv
    · intro u hu
      have hf := (hz.lives.sub (Icc_subset_uIcc hu)).contDiffAt.comp u
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
      exact Slope.contDiff_pos.contDiffAt.comp u (contDiffAt_id.prodMk hf)
    · intro u hu
      have hu := hz.lives.sub (Icc_subset_uIcc hu)
      have hb' : 0 < Slope.b s.g u (Slope.flow s.g 0 z u) :=
        hu.b_flow ▸ mul_pos hb (pow_pos (Slope.theta_pos ..) _)
      rw [hu.deriv_pos.deriv]
      exact ⟨neg_pos.mp hb', zero_lt_one⟩
  simpa only [Slope.flow_self, Slope.pos, he, h.pos] using time.chron ht.1
    (fun u hu => tx_mem.mpr ⟨Icc_subset_uIcc ⟨hu.1, hu.2.trans ht.2.le⟩,
      interior_subset (hz.mem u (Icc_subset_uIcc hu))⟩)

open World.Signal

lemma chordal (dom : p.D = disk) : Signal.Chordal s.g (box p) := by
  have hc : Convex ℝ (box p) := by
    rw [box, dom]
    exact convexSlab (convex_Icc ..) rim
  exact fun _ _ _ _ => ⟨univ, univ_mem, univ, univ_mem, fun _ hy _ hz _ _ _ =>
    hc.segment_subset hy.2 hz.2⟩

lemma shift_tx (n : ℕ) (t : ℝ) (x : V 3) :
    shift p n (tx t x) = tx (p.a n + t) x := by
  simpa only [shift, txCLE_apply, Prod.fst_add, Prod.snd_add, zero_add] using
    ((txCLE 3).map_add (p.a n, 0) (t, x)).symm

lemma shift_box (dom : p.D = disk) (hp : 0 < p.P) (n : ℕ) :
    MapsTo (shift p n) (box p) iCoords := by
  intro x hx
  rw [← tx_sp x, shift_tx, tx_mem_iCoords, ← dom]
  obtain ⟨ht, hd⟩ := hx
  rw [uIcc_of_le hp.le] at ht
  exact ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.le) ht.1, hd⟩

lemma shadows (h : Good p s gi) :
    Shadows atTop p.a (box p) (fun _ => gi) s.g := by
  intro x hx v hv
  have ev : ∀ᶠ r in (atTop ×ˢ 𝓝 x) ×ˢ 𝓝 v,
      bil (s.window gi r.1.1 r.1.2) r.2 r.2 < 0 :=
    (((conv_box h hx).tends.tendsto.comp tendsto_fst).bil tendsto_snd tendsto_snd).eventually
      (gt_mem_nhds hv.1)
  obtain ⟨S, hS, W, hW, hw⟩ := mem_prod_iff.mp ev
  obtain ⟨A, hA, U, hU, hu⟩ := mem_prod_iff.mp hS
  refine ⟨U, hU, _, inter_mem hW ((continuous_apply 0).continuousAt (lt_mem_nhds hv.2)), ?_⟩
  filter_upwards [hA] with i hi q hq w hw'
  have hb : bil (s.window gi i q) w w < 0 :=
    @hw ((i,q), w) ⟨hu ⟨hi, hq.1⟩, hw'.1⟩
  rw [Station.window, Coord.window, smul_bil] at hb
  exact ⟨lt_of_not_ge fun hge => hb.not_ge (mul_nonneg (by positivity) hge), hw'.2⟩

section
variable [Slope.API] [Slope.AffAPI] [PathTheory]

/-- One open set of high values per seam. Each is reachable from the seam
near the limiting emitter position. -/
lemma bank (dom : p.D = disk) (h : Good p s gi) (hw : s.Curvature true) (hf : Test f) :
    ∃ U ∈ 𝓝 p.x, ∃ B, IsOpen B ∧ B.Nonempty ∧ B ⊆ box p ∧
    ∃ a > 0, ∃ b > 0, ∀ᶠ n in atTop, ∀ x ∈ B,
      let y := shift p n x
      a < s.L n ^ 4 * f (pair gi y) ∧
      b * s.L n ^ 4 < density gi y ∧
      ∀ z ∈ U ∩ p.D, (Lor.ofSlice gi).Chron iCoords (tx (p.a n) z) y := by
  obtain ⟨t, ht, S, hS, sub, a, ha, b, hb, ev⟩ := peak h hw hf
  obtain ⟨x, hx, hxS⟩ := ((red h ht).and_eventually (eventually_eventually_nhds.mpr hS)).exists
  obtain ⟨U, hU, B, hB, lift⟩ :=
    (shadows h).lift (chordal dom) (shift_box dom h.period) hx
  have tc : Continuous (tx 0 : V 3 → V 4) :=
    (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B', hs, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hB hxS)
  have sb := hs.trans (inter_subset_right.trans sub)
  refine ⟨_, tc.continuousAt hU, B', ho, ⟨x, hx⟩, sb, a, ha, b, hb, ?_⟩
  filter_upwards [ev, lift] with n hn hn' y hy
  obtain ⟨ha', hb'⟩ := hn y (hs hy).2
  refine ⟨ha', hb', fun z hz => ?_⟩
  rw [← add_zero (p.a n), ← shift_tx]
  exact hn' _ ⟨hz.1, tx_mem.mpr ⟨left_mem_uIcc, hz.2⟩⟩ _ ⟨(hs hy).1, sb hy⟩
end

/-! ## Peaks in a workspace -/

open MeasureTheory
open scoped ENNReal

lemma find_scale {L : ℕ → ℝ} {r a : ℝ} (h : Ratio L r) (hr : r < 1)
    (ha : 0 < a) (Q : ℕ → Prop) (hq : ∀ᶠ n in atTop, Q n) :
    ∃ c > 0, ∀ᶠ t : ℝ in atTop, ∃ n, Q n ∧ t * L n ∈ Icc c a := by
  obtain ⟨b, hb, hbr⟩ := exists_between h.rate_pos
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (hq.and (h.pos.and (h.tends.eventually (lt_mem_nhds hbr))))
  refine ⟨b * a, mul_pos hb ha, ?_⟩
  filter_upwards [eventually_gt_atTop (a / L m), eventually_ge_atTop 0] with t ht ht'
  by_contra! hc
  have big : ∀ n ≥ m, a < t * L n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact (div_lt_iff₀ (hm _ le_rfl).2.1).mp ht
    | succ n hn ih =>
        obtain ⟨-, hl, hb'⟩ := hm _ hn
        apply lt_of_not_ge
        intro he
        exact hc (n+1) (hm _ (Nat.le_succ_of_le hn)).1
          ⟨(mul_le_mul_of_nonneg_left ih.le hb.le).trans (by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left ((lt_div_iff₀ hl).mp hb').le ht'), he⟩
  have hlim : Tendsto (fun n => t * L n) atTop (𝓝 0) := by
    simpa using (h.tendsto_zero hr).const_mul t
  exact ha.not_ge (ge_of_tendsto hlim
    (eventually_atTop.mpr ⟨m, fun n hn => (big n hn).le⟩))

variable {w : Workspace} {M : Set w.N} {x y : w.N}

/-- Sequence version, with weights the fourth powers of the length scales. -/
lemma flares_of_windows {L : ℕ → ℝ} {r : ℝ} (h : Ratio L r) (hr : r < 1)
    (data : ∀ f, Test f → ∃ a > 0, ∃ b > 0, ∃ d > 0,
      ∀ᶠ n in atTop, ∃ J : Set (V 4), MeasurableSet J ∧ volume J = d ∧ ∀ u ∈ J,
        u ∈ w.ic.target ∧
        b * L n < density (w.g.inChart w.ic).mat u ∧
        let p := w.ic.symm u
        p ∈ w.I ∧ w.g.Chron M x p ∧ w.g.Chron w.P p y ∧
          a < L n * f (w.g.curvaturePair w.ic p)) :
    Flares w.g M w.P w.ic w.I x y := by
  intro f hf
  obtain ⟨a, ha, b, hb, d, hd, ev⟩ := data f hf
  obtain ⟨c, hc, hit⟩ := find_scale h hr ha _ (ev.and h.pos)
  refine ⟨ENNReal.ofReal (b * c) * d, by positivity, ?_⟩
  filter_upwards [hit, eventually_ge_atTop 0] with t ht ht'
  obtain ⟨n, ⟨⟨J, hm, hv, hJ⟩, hl⟩, hlo, hi⟩ := ht
  refine ⟨J, hm, fun _ hu => (hJ _ hu).1, ?_, fun u hu => ?_⟩
  · have h₁ : ENNReal.ofReal (b * L n) * d ≤
        ∫⁻ u in J, ENNReal.ofReal (density (w.g.inChart w.ic).mat u) := by
      rw [← hv, ← setLIntegral_const]
      exact setLIntegral_mono' hm fun _ hu => ENNReal.ofReal_le_ofReal (hJ _ hu).2.1.le
    refine le_trans ?_ (mul_le_mul_right h₁ _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul ht', mul_left_comm t]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hlo hb.le)) _
  · obtain ⟨-, -, hm, hxy, hy, hv⟩ := hJ u hu
    rw [mul_comm] at hi
    exact ⟨hm, hxy, hy, lt_of_mul_lt_mul_left (hi.trans_lt hv) hl.le⟩

lemma slice (B : Set (V 4)) (hB : IsOpen B) (p : Profile) (n : ℕ) :
    ∃ J : Set (V 4), MeasurableSet J ∧ volume J = volume B ∧ J ⊆ shift p n '' B :=
  ⟨(fun u => -(tx (p.a n) 0) + u) ⁻¹' B,
    (hB.preimage (continuous_const.add continuous_id)).measurableSet,
    measure_preimage_add .., fun _ hu => ⟨_, hu, add_neg_cancel_left _ _⟩⟩

public lemma connected (hw : w.Frame) : IsConnected w.I := by
  have hc : Convex ℝ iCoords := convexSlab (convex_Ici _) _
  have ne : iCoords.Nonempty :=
    ⟨tx 0 0, tx_mem_iCoords.mpr ⟨le_rfl, mem_disk.mpr (by simpa using rim_pos.le)⟩⟩
  rw [← hw.ibox.image]
  exact (hc.isConnected ne).image _ hw.ibox.continuousOn_symm

variable {a t : ℝ} {γ : ℝ → Tangent w.N}

lemma reach (hc : w.g.CausalOn (fun t => (γ t).base) (Ioo a 0))
    (mem : ∀ t ∈ Ioo a 0, (γ t).base ∈ M) (samples : Samples p w.ic γ)
    (ht : t ∈ Ioo a 0) (hx : w.g.Causal M x (γ t).base)
    {U : Set (V 3)} (hU : U ∈ 𝓝 p.x) :
    ∀ᶠ n in atTop, ∃ z ∈ U ∩ p.D, w.g.Causal M x (w.ic.symm (tx (p.a n) z)) := by
  obtain ⟨s, z, hs, -, hz, he⟩ := samples
  filter_upwards [hs (Ioo_mem_nhdsLT ht.2), hz hU, he] with n hn hu he
  refine ⟨z n, ⟨hu, he.1⟩, ?_⟩
  rw [← he.2]
  exact hx.trans (hc.causal_of_le (fun _ => mem _) hn.1.le
    (Icc_subset_Ioo ht.1 hn.2))

variable [PathTheory] [Slope.API] [Slope.AffAPI] [PushAPI]

/-- High-curvature boxes in a diamond to a point of the workspace horizon.
Use with a causal curve approaching the red position on successive seams. -/
public lemma flares (hw : w.Frame) (hm : w.g.Regular 2 M) (hi : w.I ⊆ M)
    (matchI : BoxMatchGerm w.g w.ic iCoords gi)
    (dom : p.D = disk) (engine : EngineI p gi true)
    (hc : w.g.CausalOn (fun t => (γ t).base) (Ioo a 0))
    (mem : ∀ t ∈ Ioo a 0, (γ t).base ∈ M) (samples : Samples p w.ic γ)
    (ht : t ∈ Ioo a 0) (hx : w.g.Causal M x (γ t).base)
    (late : ∃ T, ∀ u ∈ w.I, T ≤ w.τ u → w.g.Chron w.P u y) :
    Flares w.g M w.P w.ic w.I x y := by
  obtain ⟨s, h, wind⟩ := engine
  obtain ⟨T, late⟩ := late
  refine flares_of_windows (h.ratio_L.pow 4)
    (pow_lt_one₀ p.ρ_pos.le h.ρ_lt (by decide)) ?_
  intro f hf
  obtain ⟨U, hU, B, ho, hne, hs, a, ha, b, hb, ev⟩ := bank dom h wind hf
  refine ⟨a, ha, b, hb, _, ho.measure_pos volume hne, ?_⟩
  filter_upwards [ev, reach hc mem samples ht hx hU,
    h.a_tendsto.eventually (eventually_ge_atTop T)] with n hn hz ht
  obtain ⟨z, hzu, hxz⟩ := hz
  obtain ⟨J, jm, jv, js⟩ := slice B ho p n
  refine ⟨J, jm, jv, fun u hu => ?_⟩
  obtain ⟨v, hv, rfl⟩ := js hu
  obtain ⟨hpair, hden, hit⟩ := hn v hv
  have pic := shift_box dom h.period n (hs hv)
  have eq := hw.ibox.right_inv pic
  have eqg := matchI.mat _ pic
  have hu := hw.ibox.mapsTo_symm pic
  refine ⟨hw.ibox.target pic, (density_congr eqg).symm ▸ hden, hu, ?_, late _ hu ?_, ?_⟩
  · exact (hm.of_le (by decide)).pushUp.right hxz
      ((matchI.boxMatch.chron_symm hw.ibox (hit z hzu)).mono hi)
  · rw [Workspace.τ, eq]
    have ht' := (hs hv).1
    rw [uIcc_of_le h.period.le] at ht'
    exact ht.trans (le_add_of_nonneg_right ht'.1)
  · rw [Lor.curvaturePair, eq]
    rwa [← pair_congr eqg] at hpair

/-- The diamond assertion in the A setting. -/
public theorem diamonds [CylinderAPI] [Signals] [KAPI]
    {r : ℕ} {d : Data} {ge rp : MatField} {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N}
    (hw : w.WinsA r d gi ge rp G F s p)
    (dom : p.D = disk) (engine : EngineI p gi true)
    (chat : Chatter gi ge p.P p.x G.toRadGraph)
    {a : Bool → ℝ} {γ : Bool → ℝ → Tangent w.N}
    (chip : ∀ i, w.Chip p (w.preA G s ∩ w.P) true i (a i) (γ i))
    (recogn : Recognized w.g (w.preA G s ∩ w.P) w.P) :
    Diamonds w.g (w.preA G s ∩ w.P) a γ := by
  have wg := hw.sol.toGood
  have hi := hw.pre.i_M wg
  refine recogn.diamonds wg.regular inter_subset_right (hw.pre.pastSet_physical wg)
    hw.realizes.chart (connected wg.toFrame) wg.ibox.closed
    (subset_inter wg.ibox.source hi) ?_
  intro y hy i t ht x hx
  rw [hw.sol.cyl.frontier_eq] at hy
  have e := (chip i).emitter
  exact flares wg.toFrame hw.realizes.regular hi hw.sol.i_match dom engine
    (e.geo.causalOn e.causal) e.mem (chip i).samples ht hx
    (hw.sol.shape.lateChron chat y hy)

end

/-! ## Run wrappers -/

/-- Additional boundary conclusions from workspace construction. -/
public class FaceAPI [Worlds] [Skies] : Prop where
  ok : ∀ᶠ n in atTop,
    let w := Worlds.w n
    let F := Skies.sky n
    w.Good → F.Ok w.g w.h w.P w.D →
    Collar.Strong ⟨w.g, w.h, F.Ω, w.P, w.D⟩ ∧ WaveZero w.h w.P w.D F.Ω

variable [PathTheory] [LimitAPI] [GeoAPI] [ObserverAPI]
variable [RecognitionAPI] [SkyTestAPI]

public theorem makePlusC [Run] [Chambers] [Worlds] [Skies] [FaceAPI] [HessAPI]
    [EmitterStart] [EmitterGO false] [Emitter.API] :
    PlusC where
  success := by
    filter_upwards [FaceAPI.ok, EmitterGO.engine (wind := false)]
      with n ok engine w F ready B M pre mg conclusion complete ends
    obtain ⟨_, _, _, _, _, facts, -⟩ := conclusion
    exact further ready.toGood pre mg complete ends facts.full.strong facts.sky ready.sky
      facts.exhausts (ok ready.toGood ready.sky)
      (ready.vacuum.toRicciFlat.of_le (by decide))
      rfl (engine.facts (ready.toGood.realizes pre rfl ready.i_match))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Cau.Plus.makePlusC
public theorem makePlusA [Run] [Chambers] [Closed.Passage] [Worlds] [Skies] [Strips]
    [EmitterStart] [EmitterGO true] [Closed.Chatters]
    [Slope.API] [Slope.AffAPI] [PushAPI] [CylinderAPI] [Signals] [KAPI]
    [Emitter.API] [FaceAPI] [HessAPI] : PlusA where
  success := by
    filter_upwards [FaceAPI.ok, EmitterGO.engine (wind := true), Closed.Chatters.chatter]
      with n ok engine chat w F B M hw a γ chip complete ends
    obtain ⟨_, facts, -⟩ := hw.conclusion a γ chip
    have wg : w.Good := hw.sol.toGood
    have hr : (2 : WithTop ℕ∞) ≤ Run.r := by exact_mod_cast hw.sol.hr
    have more := further wg hw.pre hw.mg complete ends facts.full.strong facts.sky hw.sol.sky
      facts.exhausts (ok wg hw.sol.sky) (facts.full.vacuum.toRicciFlat.of_le hr)
      rfl (engine.facts hw.realizes)
    have diam := diamonds hw rfl engine chat chip more.recognized
    refine ⟨more, diam, exhaustion wg hw.pre hw.mg more.recognized diam facts.emitters, ?_⟩
    intro i B'
    have em := facts.emitters i
    simpa only [one_mul] using
      (em.winds rfl).signedK_fast hw.realizes.regular (fun t ht => em.mem t ht) abs_one B'

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Cau.Plus.makePlusA

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus
