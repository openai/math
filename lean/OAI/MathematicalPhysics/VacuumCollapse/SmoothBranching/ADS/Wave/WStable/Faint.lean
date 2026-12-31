module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.RPrice

/-!
# Jet prices on a width

Raw-side estimate toolkit for constructing the Jacobi profiles. We keep
track of a scale (exponent r ≥ 0) on which derivatives are bounded in terms
of amplitude, allowing subpower losses. Operations here are pointwise
(smoothness also on a neighborhood).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed ContDiff Topology

variable [Zoom]
variable {E F G H : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Price p in width r for the jet of f at x. -/
structure Faint (p r : ℝ) (f : Hy (E → F)) (x : Hy E) : Prop where
  smooth : Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
  iter (n : ℕ) : RPrice (p - n * r) (iteratedFDeriv ℝ n f x)

namespace Faint
variable {f g : Hy (E → F)} {x : Hy E} {p q r s : ℝ}

theorem cd (h : Faint p r f x) : Ev (ContDiffAt ℝ ∞ f x) :=
  h.smooth.mono fun hy => hy.self_of_nhds

theorem val (h : Faint p r f x) : RPrice p (f x) := by
  simpa only [RPrice, norm_iteratedFDeriv_zero, Nat.cast_zero, zero_mul, sub_zero] using h.iter 0

theorem mono (h : Faint p r f x) (le : q ≤ p) : Faint q r f x :=
  ⟨h.smooth, fun n => (h.iter n).mono (sub_le_sub_right le _)⟩

theorem narrow (h : Faint p r f x) (le : r ≤ s) : Faint p s f x :=
  ⟨h.smooth, fun n => (h.iter n).mono
    (sub_le_sub_left (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)) _)⟩

private theorem move_mul {u : Hy ℝ} :
    (u ≲[thin] stepR (p - q)) ↔ stepR q * u ≲[thin] stepR p := by
  constructor
  · intro h
    simpa only [← stepR_add, add_sub_cancel] using
      (Budget.Bound.refl (stepR q)).mul h
  · intro h
    simpa only [← mul_assoc, ← stepR_add, neg_add_cancel, stepR_zero, one_mul, neg_add_eq_sub]
      using (Budget.Bound.refl (stepR (-q))).mul h

private theorem iter_zoom [UIdx] (n : ℕ) (h : ContDiffAt ℝ n f x) :
    ‖iteratedFDeriv ℝ n (fun z => f (x + stepR r • z)) 0‖ =
      stepR (n * r) * ‖iteratedFDeriv ℝ n f x‖ := by
  let L : E →L[ℝ] E := stepR r • .id ℝ E
  have he : iteratedFDeriv ℝ n (fun z => f (x + L z)) 0 =
      stepR r ^ n • iteratedFDeriv ℝ n f x := by
    have he : ContDiffAt ℝ n (fun z => f (x + z)) (L 0) :=
      .comp (L 0) (by simpa) (contDiffAt_const.add contDiffAt_id)
    rw [iteratedFDeriv_comp_clm L he, iteratedFDeriv_comp_add_left, map_zero, add_zero]
    ext v
    change (iteratedFDeriv ℝ n f x) (fun i => stepR r • v i) =
      stepR r ^ n • (iteratedFDeriv ℝ n f x) v
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ n f x).map_smul_univ (fun _ => stepR r) v
  change ‖iteratedFDeriv ℝ n (fun z => f (x + L z)) 0‖ = _
  rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg (stepR_pos r).le _)]
  rw [stepR_eq, stepR_eq, mul_comm (n : ℝ), Real.rpow_mul Zoom.pos.le, Real.rpow_natCast]

theorem zoom (h : Faint p r f x) :
    AllJetAt thin (stepR p) (fun z => f (x + stepR r • z)) 0 := by
  intro k
  refine JetAt.of_iter ?_ fun i hi => ?_
  · refine h.cd.mono fun h => ?_
    exact .comp 0 (by simpa using h.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
      (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id))
  · obtain ⟨n, he⟩ := std_zero_iff.mp ((Std.const k).of_le hi)
    refine (Budget.Bound.of_ev_eq ?_).trans (move_mul.mp (h.iter n))
    filter_upwards [he, h.cd] with j he hj
    rw [he]
    exact iter_zoom _ (hj.of_le (WithTop.coe_le_coe.mpr le_top))

theorem of_zoom (hs : Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y))
    (h : AllJetAt thin (stepR p) (fun z => f (x + stepR r • z)) 0) :
    Faint p r f x := by
  refine ⟨hs, fun n => move_mul.mpr ((Budget.Bound.of_ev_eq ?_).trans ((h n).iter (.of_forall le_rfl)))⟩
  exact hs.mono fun h => (iter_zoom _ (h.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top))).symm

theorem jnorm (h : Faint p r f x) (hr : 0 ≤ r) (n : ℕ) :
    RPrice (p - n * r) (SmoothBranching.jnorm n f x) := by
  have : JetAt thin n (stepR (p - n * r)) f x := by
    refine JetAt.of_iter (h.cd.mono fun hj => hj.of_le (WithTop.coe_le_coe.mpr le_top))
      fun i hi => ?_
    obtain ⟨k, he⟩ := std_zero_iff.mp ((Std.const n).of_le hi)
    have hk : k ≤ n := ev_const.mp ((hi.and he).mono fun h => h.2 ▸ h.1)
    exact (Budget.Bound.of_ev_eq (he.mono fun h => by rw [h])).trans ((h.iter k).bound.trans
      (stepR_thin_iff.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hr) _)))
  exact this.bound.abs

theorem congr (h : Faint p r f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Faint p r g x := by
  refine ⟨?_, fun n => (h.iter n).congr ?_⟩
  · filter_upwards [h.smooth, he] with i h he
    filter_upwards [h, eventually_eventually_nhds.mpr he] with y h he
    exact h.congr_of_eventuallyEq he
  · exact he.mono fun he => by rw [(he.iteratedFDeriv ℝ n).self_of_nhds]

theorem const {c : Hy F} (hc : RPrice p c) : Faint p r (fun _ => c) x :=
  of_zoom (.of_forall (.of_forall fun _ => contDiffAt_const)) (.const hc)

theorem add (hf : Faint p r f x) (hg : Faint p r g x) :
    Faint p r (fun y => f y + g y) x :=
  of_zoom ((hf.smooth.and hg.smooth).mono fun ⟨h, g⟩ => h.mp (g.mono fun _ b a => a.add b))
    (hf.zoom.add hg.zoom)

theorem sub (hf : Faint p r f x) (hg : Faint p r g x) :
    Faint p r (fun y => f y - g y) x :=
  of_zoom ((hf.smooth.and hg.smooth).mono fun ⟨h, g⟩ => h.mp (g.mono fun _ b a => a.sub b))
    (hf.zoom.sub hg.zoom)

theorem map (hf : Faint p r f x) (L : F →L[ℝ] G) :
    Faint p r (fun y => L (f y)) x :=
  of_zoom (hf.smooth.mono fun h => h.mono fun _ hf => L.contDiff.contDiffAt.comp _ hf)
    (hf.zoom.map L)

theorem pair {g : Hy (E → G)} (hf : Faint p r f x) (hg : Faint p r g x) :
    Faint p r (fun y => (f y, g y)) x :=
  of_zoom ((hf.smooth.and hg.smooth).mono fun ⟨h, g⟩ => h.mp (g.mono fun _ b a => a.prodMk b))
    (hf.zoom.prodMk hg.zoom)

theorem bilinear {g : Hy (E → G)} (hf : Faint p r f x) (hg : Faint q r g x)
    (L : F →L[ℝ] G →L[ℝ] H) :
    Faint (p + q) r (fun y => L (f y) (g y)) x := by
  refine of_zoom ?_ ?_
  · filter_upwards [hf.smooth, hg.smooth] with i hf hg
    filter_upwards [hf, hg] with y hf hg using (L.contDiff.contDiffAt.comp _ hf).clm_apply hg
  · simpa only [stepR_add] using hf.zoom.bilinear L hg.zoom

theorem smul {a : Hy (E → ℝ)} (ha : Faint p r a x) (hf : Faint q r f x) :
    Faint (p + q) r (fun y => a y • f y) x :=
  ha.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)

/-- The inner function should move on the width of the outer function. -/
theorem comp_sub {g : Hy (F → G)} (hg : Faint p r g (f x))
    (hf : Faint r s (fun y => f y - f x) x) :
    Faint p s (fun y => g (f y)) x := by
  refine of_zoom ?_ ?_
  · filter_upwards [hg.smooth, hf.smooth] with i hg hf
    have hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
      hf.mono fun _ h => by simpa only [sub_add_cancel] using h.add (contDiffAt_const (c := f x))
    filter_upwards [hf, hf.self_of_nhds.continuousAt.eventually hg] with _ hf hg using hg.comp _ hf
  · have h₁ : AllJetAt thin 1
        (fun z => stepR (-r) • (f (x + stepR s • z) - f x)) 0 := by
      simpa only [← stepR_add, neg_add_cancel, stepR_zero] using
        hf.zoom.const_smul (Budget.Bound.refl (stepR (-r)))
    simpa only [smul_smul, ← stepR_add, add_neg_cancel, stepR_zero, one_smul,
      add_sub_cancel] using h₁.comp_left
      (g := fun z => g (f x + stepR r • z))
      (by simpa only [smul_zero, add_zero, sub_self] using hg.zoom)

theorem comp {g : Hy (F → G)} (hg : Faint p r g (f x)) (hf : Faint r s f x) :
    Faint p s (fun y => g (f y)) x :=
  hg.comp_sub (hf.sub (const hf.val))

protected theorem fderiv (hf : Faint p r f x) :
    Faint (p - r) r (fderiv ℝ f) x where
  smooth := hf.smooth.mono fun h => h.mono fun _ hf => hf.fderiv_right (by simp)
  iter n := by
    simpa only [RPrice, norm_iteratedFDeriv_fderiv, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      sub_add_eq_sub_sub_swap] using hf.iter (n + 1)

theorem shift : Faint r r (fun y => y - x) x := by
  refine of_zoom (.of_forall (.of_forall fun _ => contDiffAt_id.sub contDiffAt_const)) ?_
  simp only [add_sub_cancel_left]
  have hi : AllJetAt thin 1 (fun y : E => y) 0 :=
    AllJetAt.id (by simp only [norm_zero]; exact Budget.Bound.zero)
  simpa only [mul_one] using hi.const_smul (Budget.Bound.refl (stepR r))

theorem of_near {f : E → F} {z : E} (hz : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hx : Near (𝓝 z) x) : Faint 0 0 f x := by
  refine ⟨?_, fun n => ?_⟩
  · exact hx (eventually_eventually_nhds.mpr hz)
  · simpa only [RPrice, mul_zero, sub_zero, stepR_zero] using
      (AllJetAt.of_near (b := thin) hz.self_of_nhds hx n).iter (.of_forall le_rfl)

end Faint

/-! ## Mean value estimates -/

section
variable {D : Hy (Set E)} {f : Hy (E → F)}
variable {x y : Hy E} {p q r s : ℝ}

private theorem first_bound {L : Hy (E →L[ℝ] F)}
    (hD : Ev (Convex ℝ D))
    (hf : ∀ z : Hy E, Ev (z ∈ D) → Ev (DifferentiableAt ℝ f z))
    (hb : ∀ z : Hy E, Ev (z ∈ D) → RPrice p (fderiv ℝ f z - L))
    (hx : Ev (x ∈ D)) (hy : Ev (y ∈ D)) (h : RPrice q (y - x)) :
    RPrice (p + q) (f y - f x - L (y - x)) := by
  have hd : Ev (∀ z ∈ D, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr (hf z)
  obtain ⟨C, hC, _, hB⟩ :=
    thin.uniform (fun z => z ∈ D) (fun z => ‖fderiv ℝ f z - L‖) (fun _ => stepR p) hb
  have hC : C ≲[thin] 1 := thin.bound_one.mpr hC
  have hu := (hC.mul (Budget.Bound.refl (stepR p))).mul h.bound
  simp only [one_mul, ← stepR_add] at hu
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans hu
  filter_upwards [hD, hd, hB, hx, hy] with _ hD hd hB hx hy
  simp only [abs_norm, abs_of_pos (stepR_pos _)] at hB
  exact hD.norm_image_sub_le_of_norm_fderiv_le' hd hB hx hy

theorem Faint.mvt
    (hf : ∀ z : Hy E, Ev (z ∈ D) → Faint p r f z) (hD : Ev (Convex ℝ D))
    (hx : Ev (x ∈ D)) (hy : Ev (y ∈ D)) (h : RPrice q (y - x)) :
    RPrice (p - r + q) (f y - f x) := by
  have hd z hz := (hf z hz).cd.mono fun h => h.differentiableAt (by simp)
  simpa only [zero_apply, sub_zero] using
    first_bound (p := p - r) (L := 0) hD hd (fun z hz => by
      simpa only [sub_zero] using (hf z hz).fderiv.val) hx hy h

theorem Faint.deviation
    (hf : ∀ z : Hy E, Ev (z ∈ D) → Faint p r f z) (hD : Ev (Convex ℝ D))
    (hx : Ev (x ∈ D)) (hy : Ev (y ∈ D))
    (h : ∀ z : Hy E, Ev (z ∈ D) → RPrice q (z - x)) :
    RPrice (p - r - r + q + q) (f y - f x - fderiv ℝ f x (y - x)) :=
  first_bound hD
    (fun z hz => (hf z hz).cd.mono fun h => h.differentiableAt (by simp))
    (fun z hz => Faint.mvt (fun y hy => (hf y hy).fderiv) hD hx hz (h z hz)) hx hy (h y hy)

end

/-! ## Interpolation -/

namespace Faint

variable {r s p q : ℝ} {S : Hy E → Prop} {f : Hy (E → F)} {x : Hy E}

private theorem k_step [UIdx] (r : ℝ) (k : ℕ) : stepR r ^ k = stepR (k * r) := by
  rw [stepR_eq, stepR_eq, mul_comm (k : ℝ), Real.rpow_mul Zoom.pos.le, Real.rpow_natCast]

/-- Any improvement of the amplitude applies to all jet bounds as well.
It suffices that at the point of interest we have an interpolation cone
to the given width. We interpolate on an arbitrarily slightly smaller scale. -/
theorem interpolate (hc : InterpCone thin S x (stepR r))
    (hf : ∀ z : Hy E, S z → Faint q r f z)
    (hb : ∀ z : Hy E, S z → RPrice p (f z)) :
    Faint p r f x := by
  refine ⟨(hf x hc.mem).smooth, fun n => RPrice.close fun u hu => ?_⟩
  let d := (p - n * r - u) / (n + 1)
  have hd : 0 < d := div_pos (sub_pos.mpr hu) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (max (n : ℝ) ((p - q) / d))
  have hz := (div_lt_iff₀ hd).mp (max_lt_iff.mp hk).2
  have hnk : n ≤ k := Nat.cast_le.mp (max_lt_iff.mp hk).1.le
  have hi := hc.iter (.const k) hb (B := stepR (q - k * r))
    (fun z h => ⟨(hf z h).cd.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top), (hf z h).iter k⟩)
    (stepR_thin_iff.mpr (le_add_of_nonneg_right hd.le)) (.of_forall hnk)
  have abs [UIdx] (r : ℝ) : |stepR r| = stepR r := abs_of_pos (stepR_pos _)
  simp only [abs, k_step, ← stepR_add] at hi
  have he : d * _ = _ := div_mul_cancel₀ (p - n * r - u) (show (n : ℝ) + 1 ≠ 0 from by positivity)
  clear_value d
  have hu : u ≤ p - n * (r + d) := by linarith only [hd, he]
  refine RPrice.mono ?_ hu
  rw [RPrice, move_mul]
  refine (Budget.Bound.of_ev_eq ?_).trans (hi.trans (.add .rfl (stepR_thin_iff.mpr
    (by linarith only [hz]))))
  exact .of_forall (mul_comm _ _)

end Faint

/-- Taylor bound if low derivatives vanish. -/
theorem Faint.taylor {f : Hy (ℝ → E)} {p r q : ℝ} (n : ℕ)
    (hf : ∀ x : Hy ℝ, RPrice q x → Faint p r f x)
    (hz : ∀ k < n, Ev (iteratedDeriv k f 0 = 0)) :
    ∀ x : Hy ℝ, RPrice q x → RPrice (p + n * (q-r)) (f x) := by
  induction n generalizing f p with
  | zero => simpa using fun x hx => (hf x hx).val
  | succ n ih =>
    have h (x : Hy ℝ) (hx : RPrice q x) : Faint (p-r) r (deriv f) x :=
      (hf x hx).fderiv.map (ContinuousLinearMap.apply ℝ E 1)
    have hi := ih h (fun k hk => by
      simpa only [iteratedDeriv_succ'] using hz (k+1) (Nat.succ_lt_succ hk))
    have hz : Ev (f 0 = 0) := by simpa only [iteratedDeriv_zero] using hz 0 (Nat.zero_lt_succ _)
    intro x hx
    have hb (y : Hy ℝ) (hy : Ev (y ∈ segment ℝ 0 x)) : RPrice q y := by
      refine hx.of_norm_le (hy.mono fun hy => ?_)
      simpa only [dist_zero_left] using
        mem_closedBall_zero_iff.mp (segment_subset_closedBall_left 0 x hy)
    rw [Nat.cast_add, Nat.cast_one, show p + (n+1)*(q-r) = p-r + n*(q-r) + q by ring]
    refine (first_bound (f := f) (L := 0) (.of_forall (fun [UIdx] => convex_segment ..))
      (fun y hy => (hf y (hb y hy)).cd.mono fun h => h.differentiableAt (by simp))
      (fun y hy => ?_) (.of_forall (left_mem_segment ..)) (.of_forall (right_mem_segment ..))
      (by simpa only [sub_zero] using hx)).congr
      (hz.mono fun hz => by rw [zero_apply, hz, sub_zero, sub_zero])
    simpa only [RPrice, sub_zero, norm_deriv_eq_norm_fderiv] using hi y (hb y hy)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
