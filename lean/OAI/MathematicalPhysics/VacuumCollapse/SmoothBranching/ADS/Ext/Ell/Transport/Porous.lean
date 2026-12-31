module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Box
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Clearance from porosity

A hull can see both membership and nonmembership from the raw world.
If nonmembership supplies a small definite hole nearby, then the
hull doesn't contain a disc around such a point. For supported functions
of the requisite bandwidth, continuation separates from these points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix RealLinear Ultra.Grow
open Ultra ZoomCalc Ax Filter
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

def Porous (θ : ℝ) (W : Set (V 4)) : Prop :=
  ∀ x, x ∉ W → ∀ t, 0 < t → t ≤ θ^2 / 8 →
    ∃ z, θ * dist z x ≤ t ∧ ∀ y ∈ W, t*θ ≤ dist z y

variable {h θ : ℝ} {W D : Set (V 4)}

lemma basin_porous (hb : Basin h θ W D)
    (hθ : θ ≤ 1) (hs : |Real.log h| ^ (0.1 : ℝ) ≤ θ⁻¹) :
    Porous θ W := by
  intro x hx t hp ht
  by_cases hn : ∀ y ∈ W, t*θ ≤ dist x y
  · exact ⟨x, by simp; exact hp.le, hn⟩
  push Not at hn
  obtain ⟨x', hx', hd⟩ := hn
  obtain ⟨ζ, hζ⟩ := hb.route x' hx'
  have hc := hb.clearance
  have he : t ≤ θ / 8 := ht.trans (by gcongr; nlinarith)
  have hr : t*θ ≤ θ/8 := (mul_le_of_le_one_right hp.le hθ).trans he
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.le, by linarith⟩
  have hder := (convex_Icc 0 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hζ.cd t ht).differentiableAt one_ne_zero)
    (fun _ h => (hζ.speed _ h).trans hs) (Set.left_mem_Icc.mpr zero_le_one) ht'
  rw [hζ.start, sub_zero, sub_zero, Real.norm_of_nonneg hp.le, le_inv_mul_iff₀ hc] at hder
  let z := x - ζ t
  have dz : θ * dist z x ≤ t := by simpa [z, dist_eq_norm] using hder
  have dz' : dist z x ≤ θ / 8 :=
    le_of_mul_le_mul_left (dz.trans (by rwa [mul_div_assoc', ← sq])) hc
  refine ⟨z, dz, fun y hy => ?_⟩
  by_contra! hh
  apply hx
  apply hζ.through y hy _ t ht'
  · rw [Metric.mem_closedBall]
    simpa only [dist_eq_norm, z, sub_add_eq_sub_sub_swap] using hh.le
  · refine (dist_triangle y z x').trans ?_
    rw [dist_comm y z]
    linarith [dist_triangle z x x']

/-- Universal terminal. -/
def bandAll : Set (V 4) :=
  {x | srad x ∈ Set.Icc 2.6 4 ∧ |x 3| ≤ 1 / 2}

lemma band_terminal : Terminal bandAll where
  radial _ hx := hx.1
  time t x hx := ⟨by rw [srad_shiftT]; exact hx.1, hx.2⟩
  axial z x hx := ⟨by rw [srad_rot]; exact hx.1, hx.2⟩
  rev x hx := by
    refine ⟨by rw [srad_rev]; exact hx.1, ?_⟩
    change |-(x 3)| ≤ _
    rw [abs_neg]
    exact hx.2
  low _ hx := hx.2
  filled _ hx _ hr hh := ⟨hr.symm ▸ hx.1, hh.trans hx.2⟩

lemma band_max (h : Terminal D) : D ⊆ bandAll :=
  fun _ hx => ⟨h.radial _ hx, h.low _ hx⟩

lemma srad_lip (x y : V 4) : srad x - srad y ≤ 2 * dist x y := by
  rw [dist_eq_norm]
  refine (le_abs_self _).trans ((abs_rad_sub_rad_le ..).trans ?_)
  rw [← sp_sub]
  refine (rad_le _).trans (mul_le_mul ?_ (norm_sp_le _) (norm_nonneg _) (by norm_num))
  rw [Real.sqrt_le_iff]; norm_num

lemma band_porous : Porous (1/10) bandAll := by
  intro x hx t hp ht
  norm_num at ht
  by_cases h : 5 ≤ srad x
  · exact ⟨x, by simpa using hp.le, fun y hy => by rlinear [srad_lip x y, h, ht, hy.1.2]⟩
  push Not at h
  let z (a : ℝ) := tx (x 0) (a • sp x)
  have d (a) (ha : |a - 1| = t) : 1 / 10 * dist (z a) x ≤ t := by
    have e : dist (z a) x = dist (a • sp x) (sp x) := by
      simpa [z] using dist_tx (x 0) (x 0) (a • sp x) (sp x)
    rw [e, dist_eq_norm, show a • sp x - sp x = (a-1) • sp x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, ha]
    rlinear [mul_le_mul_of_nonneg_left ((norm_le_rad _).trans h.le) hp.le, hp]
  have r (a) (ha : 0 ≤ a) : srad (z a) = a * srad x := by
    rw [srad, sp_tx, rad_smul, abs_of_nonneg ha]
  by_cases lo : srad x < 2.6
  · refine ⟨_, d (1-t) (by rlinear [hp]), fun y hy => ?_⟩
    have ha : 0 ≤ 1-t := by rlinear [ht]
    have er := srad_lip y (z (1-t))
    rw [r _ ha, dist_comm] at er
    rlinear [er, mul_le_mul_of_nonneg_left lo.le ha, hp, hy.1.1]
  refine ⟨_, d (1+t) (by rlinear [hp]), fun y hy => ?_⟩
  have ha : 0 ≤ 1+t := by positivity
  by_cases hi : 4 < srad x
  · have er := srad_lip (z (1+t)) y
    rw [r _ ha] at er
    rlinear [er, mul_le_mul_of_nonneg_left hi.le ha, hp, hy.1.2]
  have h3 : 1/2 < |x 3| := lt_of_not_ge fun hn => hx ⟨⟨le_of_not_gt lo, le_of_not_gt hi⟩, hn⟩
  have ez : |z (1+t) 3| = (1+t) * |x 3| := by
    show |(1+t) * x 3| = _
    rw [abs_mul, abs_of_nonneg ha]
  have eb := dist_le_pi_dist (z (1+t)) y 3
  rw [Real.dist_eq] at eb
  rlinear [eb, ez, hy.2, mul_le_mul_of_nonneg_left h3.le ha, hp]

/-- A definite hole in each disc through the complementary hull. -/
lemma hole [Zoom] {W : Hy (Set (V 4))} {θ : Hy ℝ}
    (hp : Ev (θ ∈ Set.Ioc 0 1 ∧ Porous θ W)) (ht : ¬Flat θ)
    {w : ℝ} (hw : 0 ≤ w) {x} (hx : x ∈ hull (fun [UIdx] => Wᶜ)) :
    ∃ z ∈ disc w x, ∀ᶠ y in nhdsZ z, y ∉ hull W := by
  obtain ⟨xr, rx, hx⟩ := hx
  let u := w+1
  let t : Hy ℝ := θ^2 / 8 * stepR u
  have e : Ev (∃ z, θ * ‖z-xr‖ ≤ t ∧ ∀ y ∈ W, t*θ ≤ ‖y-z‖) := by
    filter_upwards [hp, hx, stepR_lt (show 0 < u by unfold u; positivity)]
      with i hp hx hu
    have ht := hp.1.1
    have := stepR_pos u
    obtain ⟨z,hz,h⟩ := hp.2 xr hx t (by unfold t; positivity)
      (mul_le_of_le_one_right (by positivity) (by simpa using hu.le))
    exact ⟨_, hz, fun y hy => by rw [← dist_eq_norm, dist_comm]; exact h y hy⟩
  obtain ⟨zr, hz⟩ := ev_exists.mp e
  have ht0 := hp.mono fun h => h.1.1
  have ht1 := hp.mono fun h => h.1.2
  have hu : Ev (0 < stepR u) := .of_forall (stepR_pos _)
  have de : ‖zr-xr‖ ≲[thin] stepR u := by
    have ed : Ev (θ * ‖zr-xr‖ ≤ θ^2 / 8 * stepR u) := hz.mono fun h => h.1
    have hn : Ev (0 ≤ ‖zr-xr‖) := .of_forall (norm_nonneg _)
    ugrow [ht0, ht1, hu, hn, ed]
  obtain ⟨d, rd⟩ := (Moderate.of_thin de).exists_norm_value (A := KV 4)
  have rz : Reads (d+x) zr := by simpa using rd.add rx
  refine ⟨d+x, mem_disc.mpr ?_, ?_⟩
  · rw [add_sub_cancel_right]
    exact ⟨u, by simp [u], rd.price_norm_iff.mpr de⟩
  obtain ⟨p, hp⟩ := lo_of_not_flat ht
  refine ⟨u+p+p+p, ?_⟩
  rintro y hy ⟨yr, ry, hyr⟩
  apply (ry.sub rz).high_norm_iff.mp (mem_disc.mp hy)
  have e : Ev (θ^2 / 8 * stepR u * θ ≤ ‖yr-zr‖) :=
    (hz.and hyr).mono fun h => h.1.2 _ h.2
  have h : Ev (0 < stepR p) := .of_forall (stepR_pos _)
  simp only [stepR_add]
  ugrow [e, h, ht0, hu, hp]

lemma clear [Zoom] [ArcTheory] {W : Hy (Set (V 4))} {θ : Hy ℝ}
    (hp : Ev (θ ∈ Set.Ioc 0 1 ∧ Porous θ W)) (ht : ¬Flat θ)
    {w : ℝ} (hw : 0 ≤ w) {F : KFieldV}
    (hf : KSourceV w F) (hs : Function.support F ⊆ hull W) :
    Clear (Function.support F) W := by
  refine ⟨w, fun x hx => Set.disjoint_left.mpr fun y hy hn => ?_⟩
  obtain ⟨z, hz, h⟩ := hole hp ht hw hx
  have e : F =ᶠ[nhdsZ z] (fun _ => 0) :=
    h.mono fun _ hu => not_ne_iff.mp fun hn => hu (hs hn)
  have hd : y ∈ disc w z := mem_disc.mpr (by
    simpa using (mem_disc.mp hy).sub (mem_disc.mp hz))
  exact hn ((hf.hol z).eqOn_disc_of_eventuallyEq (.const _) e hd)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
