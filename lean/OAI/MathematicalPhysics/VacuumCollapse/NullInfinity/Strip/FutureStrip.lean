module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.GateJets
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip.Upgrade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Square summability to the gate

Uses the very same stability as for wide solutions, with
an enhanced weight in the tail applications. Follows
`SmoothBranching.Middle.Solve` and `SmoothBranching.Middle.GateJets`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip

set_option autoImplicit false

noncomputable section

section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Far SmoothBranching.Middle _root_.Set _root_.Filter Topology
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
sb_fix_matrix
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

open Real

variable {B : Base} {d : ℕ → Data}

private def w (A : Envelope) (i : ℕ × ℝ) := enhanced A i.2

/-! ## Enhanced stability -/

open SmoothBranching.PDE SmoothBranching.PDE.Ein
variable {g₀ : Met}

private def TrackEnv (B : Base) (u : ℕ → Met) (A : Envelope) :=
  ∀ z : V 3, z ≠ 0 →
    Tracks 600 both (w A) (distant (fun _ => B.gm)) (distant u) (tx 1 z)

private lemma middle [Ein.Evolution] [CauchyAPI] [Reduction] [CurvatureAPI] [SecondAPI]
    (hB : B.Ok 1 750) (he : B.End 1 750 g₀) (hd : Starts B 750 d)
    (hw : WideTail B 750 d) (hs : SquareTail B d) :
    ∃ u, Runs B 1 700 u ∧ Traces B u d ∧ GateTrack B 1 600 false (fun _ => 1) u ∧
      ∃ A : Envelope, (∀ x, A.f x ≤ 1) ∧ Weight both (w A) ∧ TrackEnv B u A := by
  have hc := wide_comparison (by decide) hB he hw
  obtain ⟨δ, load, -⟩ := hc.ready (k := 700) (by decide) hB he hd
  obtain ⟨run, tr, gt⟩ := load.solve (by decide) hB
  obtain ⟨A, hi, t⟩ := hs
  have hA : Weight both (w A) := by
    have t : Tendsto (w A) both atTop :=
      tendsto_atTop_mono (fun i => le_div_self (sqrt_nonneg _) (A.pos _) (hi _))
        (tendsto_sqrt_atTop.comp tendsto_snd)
    exact ⟨t.eventually (eventually_ne_atTop 0), 0, t.inv_tendsto_atTop⟩
  refine ⟨_, run, tr, .of_le (k := 700) ?_ (by decide), A, hi, hA, ?_⟩
  · rw [GateTrack, show multiple B (fun _ => 1) = (fun _ => B.gm) from
      funext fun n => by simp [multiple]]
    exact gt
  obtain ⟨r, hr, ready⟩ := load.tail
  obtain ⟨s, hs, bg⟩ := hc.tail
  have hp := lt_min hr hs
  -- Ready for the same canonical construction: only the tracked initial error
  -- needs the stronger weight (comparison is exact).
  have rd p (h : p ∈ coneSlab 1 (min r s)) :
      Ready B 1 δ 700 both Prod.snd (w A) (fun _ => B.gm) (d ∘ Prod.fst) g₀ p := by
    have old := ready p (coneSlab_mono (min_le_left ..) h)
    have b := bg p (coneSlab_mono (min_le_right ..) h)
    refine ⟨⟨(b.of_le (by decide)).approx, fun he =>
      ⟨((t _ h.2).of_le (by decide)).congr ?_ .rfl, (old.input.data he).valid⟩⟩,
      old.constrained, old.guard⟩
    have tx' : Tendsto (tx 0) (𝓝 (sp p)) (𝓝 p) := by
      conv_rhs => rw [← tx_sp p, he]
      exact (continuousAt_const.tx continuousAt_id).tendsto
    filter_upwards [(tendsto_fst.prodMk (tx'.comp tendsto_snd)).eventually b.ev,
      tendsto_fst.eventually both_pos] with i hi hr
    rw [zoom_sub, rescale, scale_data' hr hi.1]
    rfl
  intro z hz
  exact (pass_tail zero_le_one load.pos (by decide) hA both_pos hp rd (p := tx 1 z)
    ⟨period_subset (half_pos hp) ⟨zero_le_one, le_rfl⟩, hz⟩).pair.track.of_le (by decide)

/-! ## At the gate -/

private def scale (A : Envelope) {x : ℝ} (hx : 0 < x) : Envelope where
  f t := x * A.f t
  pos t := mul_pos hx (A.pos t)
  slow s t := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.slow ..) hx.le
  sums := (A.sums.mul_left (x ^ 2)).congr fun _ => (mul_pow ..).symm

private lemma coefficient {A : Envelope} (hA : ∀ t, A.f t ≤ 1)
    {α C ε : ℝ} (ha : 0 < α) (hc : 0 < C) (he : 0 < ε) :
    ∃ δ : ℝ, ∃ hd : 0 < δ, (∀ x, (scale A hd).f x ≤ α) ∧
      ∃ D : Envelope, (∀ t, C * (scale A hd).f t ≤ D.f t) ∧
        (∀ t, D.f t ≤ ε) ∧ (∑' n : ℕ, D.f (-n) ^ 2) ≤ ε ^ 2 := by
  let S := ∑' n : ℕ, A.f (-n) ^ 2
  have t : Tendsto (fun x : ℝ => (C * x) ^ 2 * S) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))).const_mul C |>.pow 2).mul_const S
  obtain ⟨δ, ⟨hd, h⟩, b⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min ha (div_pos he hc)))).and
    (t.eventually_le_const (sq_pos_of_pos he))).exists
  obtain ⟨a, c⟩ := le_min_iff.mp h
  have p := mul_pos hc hd
  refine ⟨δ, hd, fun x => (mul_le_of_le_one_right hd.le (hA x)).trans a,
    scale A p, fun _ => (mul_assoc ..).symm.le, fun x =>
      (mul_le_of_le_one_right p.le (hA x)).trans ((le_div_iff₀' hc).mp c), ?_⟩
  simp_rw [scale, mul_pow, tsum_mul_left]
  simpa only [mul_pow] using b

section
open scoped SmoothBranching.RealArith
variable {A : Envelope} {u h : ℕ → Met} {Z : ℕ → V 3 → V 3}
  {F : ℕ → Transition}
  (hB : B.Ok 1 600) (he : B.End 1 600 g₀)
  (hl : LabelsFor B 600 Z) (hr : Reaches B 400 false h)
  (hj : ∀ᶠ n in atTop, Joins B 1 400 B.low (u n) (Z n) (F n) (phys (h n)))
include hB he hl hr hj

private lemma fits {z : V 3} (hz : z ≠ 0) :
    ∀ᶠ i in both ×ˢ 𝓝 z,
      Gate.Fits 1 B.G (distant u i.1) (resized Z i.1) (cloths h i.1) i.2 := by
  obtain ⟨_, _, _, _, hev⟩ := hr
  obtain ⟨a, ha⟩ := he.mark
  obtain ⟨b, hb⟩ := hl.tail
  have t := radius_tail hz
  filter_upwards [hB.tail_lt t B.mid, tendsto_fst.eventually both_pos,
    (tendsto_fst.comp tendsto_fst).eventually (((hj.and hev).and hl.mark).and hb),
    t.eventually (eventually_gt_atTop a), t.eventually (eventually_gt_atTop b),
    (tendsto_neg_atTop_atBot.comp (tendsto_log_atTop.comp t)).eventually
      (eventually_lt_atBot B.low)] with i hmid hp he ha' hb' hlow
  dsimp only [Function.comp_apply] at he
  obtain ⟨⟨⟨join, out⟩, mark⟩, eq⟩ := he
  have ht : L (Z i.1.1 (i.1.2 • i.2)) < B.low := by
    rw [eq _ hb', ha _ ha']; exact hlow
  refine Gate.Fits.scale hp ⟨⟨_, (join _ hmid ht).2.of_le (by decide)⟩,
    (out.2.vac (tx B.G _) (mark.bij.mapsTo hmid).1 ⟨hB.pos, le_rfl⟩ ?_).dn⟩
  rw [t_eq_L]; exact ht

variable [Eikonal.API] (tv : Through B 1 600 false u) (tr : TrackEnv B u A)
  (hw : Weight both (w A)) {δ : ℝ} (hd : 0 < δ)
include tv tr hw hd

private lemma jets (b : Bool) {p : V 4} (hp : p 0 = B.G) :
    ∀ᶠ i in both ×ˢ 𝓝 p,
      Bound B 400 false (δ * A.f (-log i.1.2)) b (h i.1.1) (Middle.shift i.1.2 i.2) := by
  have hz := sp_stereo_ne_zero b p
  have c := tv.tail hB hl he hz
  -- Update the weight. We track on both metric and labels; on labels
  -- it's automatic because the labels agree in the tail.
  have c' : Gate.Close 600 both (w A) 1 B.G (distant (fun _ => B.gm)) (distant u) g₀
      (resized (fun _ => B.Z)) (resized Z) id (sp (stereo b p)) :=
    ⟨c.seed, ⟨c.metric.left, c.metric.right, tr _ hz⟩,
      (Pair.refl contDiffAt_id.tendsCAt).congr
        (((hB.fixed le_rfl).resized he hz).mono fun _ hi => hi.symm)
        ((hl.resized he hz).mono fun _ hi => hi.symm) .rfl, c.good⟩
  have ev := Gate.Close.jet (N := 600) (n := 400) c' hw (by decide)
    ((hB.seriesFit (by decide)).tail hB hz) (fits hB he hl hr hj hz)
    (far_eq b hp) (err_cont δ false).continuousAt (mul_pos hd (exp_pos _))
  filter_upwards [tendsto_fst.eventually both_pos, ev] with i hpos hi ht
  rw [shift_zero] at ht
  specialize hi ht
  rw [w, enhanced, abs_of_pos (div_pos (sqrt_pos.mpr hpos) (A.pos _)),
    div_mul_eq_mul_div, div_le_iff₀ (A.pos _), cloths, cloths,
    local_cloth hpos, local_cloth hpos] at hi
  rw [shift_wt hpos, ← mul_div_assoc,
    le_div_iff₀ (show 0 < massWeight false i.1.2 from sqrt_pos.mpr hpos),
    mul_comm, mul_right_comm δ, Middle.shift, ← jnorm_comp_add_right]
  exact hi

private lemma gate (bare : ∀ x : ℝ, 0 < x →
    ∀ᶠ n in atTop, GateInput 400 false B.h (h n) B.G B.low x) :
    ∀ᶠ n in atTop, ∀ b,
      GateBound B.G B.low (localMetric b B.h) (localMetric b (h n)) (scale A hd) := by
  refine eventually_all.mpr fun b => ?_
  have tail : ∀ᶠ i in both, ∀ p ∈ band B.G 0 0,
      Bound B 400 false (δ * A.f (-log i.2)) b (h i.1) (shift i.2 p) :=
    (band_compact ..).eventually_all fun p hp => jets hB he hl hr hj tv tr hw hd b hp.1
  obtain ⟨_, ev, _, hr, go⟩ := eventually_prod_iff.mp tail
  obtain ⟨L, hL⟩ := eventually_atTop.1 (tendsto_exp_atTop.eventually hr)
  let D := scale A hd
  filter_upwards [ev, bare _ (div_pos (D.pos (-L)) (exp_pos ((B.low + L) / 512)))]
    with n hn base p hp ht hq
  rcases le_total (-L) (p 1) with ha | ha
  · refine (base.error b p hp ht hq).trans
      (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    exact (div_le_iff₀ (exp_pos _)).mpr (D.bound (by rarith [ht]) (by rarith [ht, ha]))
  let q := shift (exp (p 1)) p
  have hq' : q ∈ band B.G 0 0 := by
    simp only [q, Middle.band, mem_ofPred, shift_zero, shift_one, shift_ang, log_exp, sub_self]
    exact ⟨hp, ⟨le_rfl, le_rfl⟩, hq.le⟩
  have t := go hn (hL (-(p 1)) (by rarith [ha])) q hq'
  have e : shift (exp (-(p 1))) q = p := by
    simp [shift, q, add_assoc, ← Pi.single_add]
  dsimp only at t
  rw [e, log_exp, neg_neg] at t
  exact t hp

end

public theorem api [Ein.Evolution] [CauchyAPI] [Reduction] [CurvatureAPI] [SecondAPI]
    [Eikonal.API] [FarAPI] [FrameAPI] [BianchiAPI] [SystemAPI] [SymAPI] : API where
  small {href Y T} hy hr := by
    filter_upwards [FarAPI.small (k := 400) (by decide) hy hr,
      upgrade hy hr] with G hf hu B e e' ht
    subst G href
    intro g₀ d hB he hd hw hs
    obtain ⟨u, r, tr, gt, A, hi, hA, track⟩ := middle hB he hd hw hs
    refine ⟨u, r, tr, fun {Z} hl => ?_⟩
    have b := hB.of_le (by decide : 600 ≤ _) (by decide)
    have en := he.of_le (by decide : 600 ≤ _)
    have r' := r.of_le (by decide : 600 ≤ _)
    obtain ⟨h, F, bare, rr, j⟩ := reach_gate (o := 400) (j := 500) (by decide) (by decide) b en
      ⟨_, ht, hf⟩ r' tendsto_const_nhds gt hl
    simp only [one_pow, one_smul] at j
    refine ⟨h, F, rr, ?_⟩
    have tv := through zero_le_one r' tendsto_const_nhds gt
    rw [show Middle.normalize (fun _ => 1) u = u from funext fun n => by simp [Middle.normalize]] at tv
    obtain ⟨α, ha, C, hc, up⟩ := hu B.low ((b.low_mid.trans b.mid_hi).le.trans ht)
    intro ε he
    obtain ⟨δ, hd, v, D, d, s, sq⟩ := coefficient hi ha hc he
    have g := gate b en hl rr j tv track hA hd bare
    obtain ⟨_, _, _, t, ev⟩ := rr
    filter_upwards [j, g, ev, t.eventually_le_const ((scale A hd).pos 0)]
      with n j g out hp
    have u := up v hp out.2 g
    exact ⟨j, u.1, D, s, sq, u.2 D d⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Assembly] attribute [instance] NullInfinity.Strip.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip
