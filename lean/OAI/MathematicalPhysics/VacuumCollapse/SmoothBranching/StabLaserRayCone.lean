module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Interpolation through the exterior

For exterior WKB estimates we often need to interpolate with uniform
constants even near hole boundaries. We verify the interpolation cone
criterion `InterpCone`: locally at each hole both slab and cylinder
faces accept one common outward direction (radial in hole coordinates),
and facing any hyperpoint near a hole we can work near a standard such
point after undoing an echo. For a core we can also work on the intersection
of this exterior and the wedge domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
noncomputable section

open scoped Ultra.Grow
open Ultra Filter Set Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Interpolation helpers -/

namespace Ultra.InterpCone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Budget} {P Q : Hy E → Prop} {x : Hy E}

/-- Only need the predicate inclusion infinitesimally. -/
theorem mono_halo (h : InterpCone b P x 1)
    (g : ∀ y : Hy E, ‖y - x‖ ≺[b] 1 → P y → Q y) : InterpCone b Q x 1 where
  mem := g x (by simp only [sub_self, norm_zero]; ugrow []) h.mem
  sub r hr hp := by
    obtain ⟨y, hy, hy'⟩ := h.sub r hr hp
    refine ⟨_, hy, fun z hz => g z ?_ (hy' z hz)⟩
    have le : Ev (‖z - x‖ ≤ ‖x - y‖ + r) := by
      filter_upwards [hp, hz] with i hp hz
      rw [← dist_eq_norm_sub, ← dist_eq_norm_sub]
      rcases hz with hz | hz
      · rw [dist_comm z x]
        exact (dist_triangle x y z).trans (add_le_add le_rfl
          ((dist_comm _ _).le.trans (le_of_lt hz)))
      · exact ((convex_closedBall x _).segment_subset (mem_closedBall'.mpr
          (le_add_of_nonneg_right hp.le)) (mem_closedBall_self (by positivity)) hz)
    ugrow [le, hy, hr]

/-- From a cone of directions with fixed positive width. -/
theorem of_inward {S : Hy (Set E)} (hx : Ev (x ∈ S)) {ε : ℝ} (hp : 0 < ε)
    {v : Hy E} (hv : ‖v‖ ≲[b] 1)
    (h : Ev (∀ w, ‖w - v‖ < ε → ∀ t ∈ Ioc 0 ε, x + t • w ∈ S)) :
    InterpCone b (fun y => Ev (y ∈ S)) x 1 where
  mem := hx
  sub r hr hpos := by
    refine ⟨x + (r / ε) • v, ?_, fun z hz => ?_⟩
    · simp only [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
      ugrow [hv]
    have hm : Ev (r / ε ≤ ε) := by ugrow [hr, hp]
    filter_upwards [h, hz, hm, hpos, hx] with i h hz hm hpos hx
    let d := r / ε
    have hd : 0 < d := div_pos hpos hp
    rcases hz with hz | hz
    · let w := v + d⁻¹ • (z - (x + d • v))
      have hw : ‖w - v‖ < ε := by
        rw [show w - v = _ from add_sub_cancel_left _ _, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hd), inv_mul_lt_iff₀ hd,
          show d * ε = r from div_mul_cancel₀ _ hp.ne']
        exact mem_ball_iff_norm.mp hz
      have e : x + d • w = z := by
        unfold w
        rw [smul_add, smul_inv_smul₀ hd.ne', ← add_assoc, add_sub_cancel]
      rw [← e]; exact h w hw d ⟨hd, hm⟩
    · rw [segment_symm, segment_eq_image'] at hz
      obtain ⟨s, hs, e⟩ := hz
      dsimp only at e
      rw [← e, add_sub_cancel_left, smul_smul]
      rcases hs.1.eq_or_lt with rfl | hs'
      · simpa
      · exact h _ (by simpa) (s * d) ⟨mul_pos hs' hd,
          (mul_le_of_le_one_left hd.le hs.2).trans hm⟩

end Ultra.InterpCone

/-! ## Hole geometry -/

namespace Stab.Laser.Ray.Fleet

section Slope
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x v : E}

private lemma tendsStep (x v : E) :
    Tendsto (fun p : E × E × ℝ => p.1 + p.2.2 • p.2.1) (𝓝 (x, v, 0)) (𝓝 x) := by
  simpa using! (continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst)).tendsto
    (x, v, (0 : ℝ))

private lemma slope {q : E → ℝ} {c : ℝ}
    (cd : ContDiffAt ℝ ∞ q x) (pos : c ≤ q x → 0 < fderiv ℝ q x v) :
    ∀ᶠ p : E × E × ℝ in 𝓝 (x, v, 0), 0 < p.2.2 → c < q p.1 →
      c < q (p.1 + p.2.2 • p.2.1) := by
  have lim : Tendsto (fun p : E × E × ℝ => p.1) (𝓝 (x, v, 0)) (𝓝 x) := continuous_fst.tendsto _
  rcases lt_or_ge (q x) c with lt | ge
  · filter_upwards [lim.eventually (cd.continuousAt (gt_mem_nhds lt))] with p lt _ ht using
      (ht.not_gt lt).elim
  let A := fderiv ℝ q x
  obtain ⟨δ, hδ, h⟩ : ∃ δ > 0, δ * ‖v‖ < A v :=
    (frequently_gt_nhds 0 |>.and_eventually
      ((continuous_id.mul continuous_const).continuousAt.eventually
        (eventually_lt_nhds (by simpa using (pos ge))))).exists
  have little := (cd.hasStrictFDerivAt (by decide)).isLittleO.bound hδ
  filter_upwards [((tendsStep x v).prodMk_nhds lim).eventually little,
    (continuous_snd.fst.tendsto (x, v, (0 : ℝ))).eventually
      ((continuous_const.mul continuous_norm).continuousAt.eventually_lt
        A.continuous.continuousAt h)]
    with ⟨y, w, t⟩ lo good ht hy
  apply hy.trans
  simp only [Real.norm_eq_abs, add_sub_cancel_left, map_smul, norm_smul,
    abs_of_pos ht, smul_eq_mul] at lo
  change δ * ‖w‖ < fderiv ℝ q x w at good
  have h' := mul_lt_mul_of_pos_left good ht
  rw [mul_left_comm] at h'
  linarith only [h', (abs_le.mp lo).1]

end Slope

variable {n : ℕ} {f : Fleet n}

namespace LocalOK
open Ultra.Extensions
variable (G : f.LocalOK) {i : Fin n} {x : V 4}
include G

private lemma dia_of {y : V 4} (ht : |y 0| ≤ f.L) (hr : rad (sp y) ≤ 2 * f.L) :
    y ∈ dia f.maxT := by
  apply lt_of_lt_of_le _ G.eight
  linarith only [ht, hr, G.L_pos]

lemma compact_hole (i) : IsCompact (f.hole i) := by
  apply IsCompact.image_of_continuousOn _
    (fun _ hz => (G.chart_cd i (G.dia_of hz.1 hz.2)).continuousAt.continuousWithinAt)
  simp only [abs_le]
  exact (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc (a := -f.L) (b := f.L) |>.prod (isCompact_rad_le (2 * f.L)))

lemma exterior_in_diamond (h : x ∈ f.diamond i f.maxT) :
    x ∈ f.exterior ↔ x ∉ f.hole i := by
  refine ⟨fun hx => by simpa using hx i 0, ?_⟩
  intro hx j k h'
  obtain ⟨rfl, rfl⟩ := G.diamond_unique (f.diamond_mono _ G.eight (G.hole_diamond _ h'))
    (u := 0) (j := i) (by simpa)
  exact hx (by simpa using h')

lemma exterior_chart (h : x ∈ f.diamond i f.maxT) :
    x ∈ f.exterior ↔ f.L ^ 2 < (f.toChart i x 0) ^ 2 ∨
      (2 * f.L) ^ 2 < rad (sp (f.toChart i x)) ^ 2 := by
  rw [G.exterior_in_diamond h, sq_lt_sq, sq_lt_sq, abs_of_pos G.L_pos,
    abs_of_pos (mul_pos (by norm_num) G.L_pos), abs_of_nonneg (rad_nonneg _)]
  constructor
  · contrapose!
    exact fun hx => ⟨_, hx, G.right_inv h⟩
  · rintro hor ⟨y, ⟨ht, hr⟩, rfl⟩
    rw [G.left_inv _ (G.dia_of ht hr)] at hor
    exact hor.elim ht.not_gt hr.not_gt

private lemma outward (hz : x ∈ dia f.maxT) :
    let v := fderiv ℝ (f.chart i) x x
    ∀ᶠ p : V 4 × V 4 × ℝ in 𝓝 (f.chart i x, v, 0), p.1 ∈ f.exterior → 0 < p.2.2 →
      p.1 + p.2.2 • p.2.1 ∈ f.exterior ∩ f.diamond i f.maxT := by
  intro v
  let A (y : V 4) := y 0 ^ 2
  let B (y : V 4) := rad (sp y) ^ 2
  have ca : ContDiff ℝ ∞ A := (contDiff_apply ℝ ℝ 0).pow _
  have cb : ContDiff ℝ ∞ B :=
    contDiff_sq_rad.comp (txCLE 3).symm.contDiff.snd
  have dy : f.chart i x ∈ f.diamond i f.maxT := ⟨x, hz, rfl⟩
  have step (q : V 4 → ℝ) (cq : ContDiff ℝ ∞ q)
      (hom : ∀ t : ℝ, q (t • x) = t ^ 2 * q x) (c : ℝ) (hc : 0 < c) :
      ∀ᶠ p : V 4 × V 4 × ℝ in 𝓝 (f.chart i x, v, 0), 0 < p.2.2 →
        c < q (f.toChart i p.1) → c < q (f.toChart i (p.1 + p.2.2 • p.2.1)) := by
    have cd := cq.contDiffAt.comp _ (G.toChart_cd _ dy)
    refine slope cd fun le => ?_
    have line : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
    have map : HasDerivAt (fun t : ℝ => f.chart i (t • x)) v 1 :=
      (((G.chart_cd i hz).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
        1 line (by simp))
    have eq : (fun t : ℝ => q (f.toChart i (f.chart i (t • x)))) =ᶠ[𝓝 1]
        fun t => t ^ 2 * q x := by
      filter_upwards [line.continuousAt ((open_dia _).mem_nhds (by simpa))] with t ht
      rw [G.left_inv _ ht, hom]
    have d := (cd.differentiableAt (by decide)).hasFDerivAt
    have val := ((hasDerivAt_pow 2 1).mul_const (q x)).congr_of_eventuallyEq eq
    rw [d.comp_hasDerivAt_of_eq 1 map (by simp) |>.unique val]
    rw [Function.comp_apply, G.left_inv _ hz] at le
    exact mul_pos (by norm_num) (hc.trans_le le)
  have nh := (G.diamond_open i le_rfl).mem_nhds dy
  have sp_smul (t : ℝ) : sp (t • x) = t • sp x := rfl
  filter_upwards [continuous_fst.continuousAt nh, tendsStep _ _ nh,
    step A ca (by simp [A, mul_pow]) _ (sq_pos_of_pos G.L_pos),
    step B cb (by simp [B, sp_smul, rad_smul, mul_pow]) ((2 * f.L) ^ 2)
      (sq_pos_of_pos (mul_pos (by norm_num) G.L_pos))]
    with p old new qa qb yp tp
  exact ⟨(G.exterior_chart new).mpr (((G.exterior_chart old).mp yp).imp (qa tp) (qb tp)), new⟩

lemma cone {x : V 4} (hx : x ∈ f.diamond i f.maxT) :
    ∃ v, ∃ ε > 0, ∀ᶠ y in 𝓝 x, y ∈ f.exterior → ∀ w : V 4, ‖w - v‖ < ε →
      ∀ t ∈ Ioc 0 ε, y + t • w ∈ f.exterior ∩ f.diamond i f.maxT := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨δ, pos, h⟩ := Metric.eventually_nhds_iff.mp (G.outward (i := i) hx)
  obtain ⟨ε, hp, lt⟩ := exists_between pos
  refine ⟨fderiv ℝ (f.chart i) x x, ε, hp, ?_⟩
  filter_upwards [ball_mem_nhds (f.chart i x) pos] with y hy he w hw t ht
  apply h (y := (y, w, t)) _ he ht.1
  exact max_lt hy (max_lt (mem_ball_iff_norm.mpr hw |>.trans lt) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_lt lt))

private lemma interp_aux {D : Set (V 4)} {b : Budget} {x : Hy (V 4)}
    (hx : Ev (x ∈ D ∩ f.exterior))
    (hd : InterpCone b (fun y => Ev (y ∈ D)) x 1)
    (diam : ∀ i z, z ∈ f.diamond i f.maxT → ∀ k, z + f.step k ∈ D) :
    InterpCone b (fun y => Ev (y ∈ D ∩ f.exterior)) x 1 := by
  by_cases away : ∀ y : Hy (V 4), ‖y - x‖ ≺[b] 1 → Ev (y ∈ f.exterior)
  · refine hd.mono_halo fun y hy hy' => ?_
    filter_upwards [away y hy, hy'] with _ a b using ⟨b, a⟩
  push Not at away
  obtain ⟨y, hy, hn⟩ := away
  obtain ⟨k, hk⟩ : ∃ k : Hy ℤ, Ev (y - f.step k ∈ ⋃ i, f.hole i) := by
    apply (ev_exists (P := fun k => y - f.step k ∈ ⋃ i, f.hole i)).mp
    filter_upwards [ev_not.mpr hn] with i hn
    change ¬ (∀ i k, y - f.step k ∉ f.hole i) at hn
    push Not at hn
    obtain ⟨_, k, h⟩ := hn
    exact ⟨k, mem_iUnion.mpr ⟨_, h⟩⟩
  obtain ⟨z, hz, hnear⟩ := (isCompact_iUnion G.compact_hole).exists_near hk
  obtain ⟨i, hz⟩ := mem_iUnion.mp hz
  obtain ⟨v, ε, pos, h⟩ := G.cone
    (f.diamond_mono _ G.eight (G.hole_diamond _ hz))
  have near : Near (𝓝 z) (x - f.step k) := by
    apply hnear.trans_dist
    simp only [dist_eq_norm_sub, sub_sub_sub_cancel_right]
    exact near_zero_iff.mpr (by ugrow [hy])
  apply InterpCone.of_inward (v := v) hx pos (by ugrow [])
  filter_upwards [near.ev h, hx] with _ h hx w hw t ht
  have he : x - f.step k ∈ f.exterior := by
    simpa [sub_eq_add_neg] using f.add_mem_exterior hx.2 (-k)
  rw [show x + t • w = (x - f.step k + t • w) + f.step k from by abel]
  obtain ⟨he, hdia⟩ := h he w hw t ht
  exact ⟨diam _ _ hdia k, f.add_mem_exterior he k⟩

end LocalOK

variable {D : Set (V 4)} {b : Budget} {x : Hy (V 4)}

theorem Geometry.interp (G : f.Geometry) (hx : Ev (x ∈ f.exterior)) :
    InterpCone b (fun y => Ev (y ∈ f.exterior)) x 1 := by
  simpa only [univ_inter] using G.interp_aux (b := b) (x := x) (D := univ)
    (by simpa only [univ_inter])
    (InterpCone.halo.mono fun _ _ => .of_forall trivial)
    (fun _ _ _ _ => trivial)

theorem BaseCore.interp (G : f.BaseCore D)
    (hx : Ev (x ∈ D ∩ f.exterior))
    (hd : InterpCone b (fun y => Ev (y ∈ D)) x 1) :
    InterpCone b (fun y => Ev (y ∈ D ∩ f.exterior)) x 1 :=
  G.interp_aux hx hd fun _ _ h => G.perD (G.diamond _ h)

end Stab.Laser.Ray.Fleet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
