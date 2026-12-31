module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import Mathlib.Analysis.Calculus.TangentCone.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Chamber rings

We use round chambers in the unit torus. The minimum radius
`torRad` over lattice translates gives simple criteria for
membership in open and closed rings; restricted to the central
cube it is just the Euclidean radius.

This module also records closure formulas and unique
differentiability in spacetime.
-/

set_option autoImplicit false

public section
noncomputable section

open scoped SmoothBranching.RealArith
open SmoothBranching

open Set Filter SmoothBranching.Micro
open scoped Topology

variable {x : V 3} {U K : Set (V 3)} {a r : ℝ}

/-! ## Central cube and translates -/

theorem mem_cube : x ∈ cube ↔ ‖x‖ ≤ 1/2 := by
  rw [cube, Metric.mem_closedBall, dist_zero_right]

theorem mem_cube_of_rad (h : rad x ≤ 1/2) : x ∈ cube :=
  mem_cube.mpr ((norm_le_rad _).trans h)

theorem exists_grid_cube (x : V 3) : ∃ k, x + grid k ∈ cube :=
  (exists_norm_add_grid_le x).imp fun _ => mem_cube.mpr

theorem subset_copies (K : Set (V 3)) : K ⊆ copies K :=
  fun _ hx => ⟨0, by rwa [grid_zero, add_zero]⟩

theorem copies_mono (h : U ⊆ K) : copies U ⊆ copies K :=
  fun _ hx => hx.imp fun _ => fun hy => h hy

theorem add_grid_mem_copies (x : V 3) (k : Λ 3) :
    x + grid k ∈ copies K ↔ x ∈ copies K := by
  constructor
  · rintro ⟨l,h⟩
    exact ⟨k+l, by rwa [grid_add, ← add_assoc]⟩
  · rintro ⟨l,h⟩
    exact ⟨-k+l, by rwa [grid_add, grid_neg, add_assoc, add_neg_cancel_left]⟩

theorem mem_copies (hK : ∀ y ∈ K, ‖y‖ < 1/2) (hx : x ∈ cube) :
    x ∈ copies K ↔ x ∈ K := by
  refine ⟨?_, fun h => subset_copies K h⟩
  rintro ⟨k, hk⟩
  obtain rfl | h := eq_or_ne k 0
  · rwa [grid_zero, add_zero] at hk
  · have := norm_sub_le (x + grid k) x
    rw [add_sub_cancel_left] at this
    exfalso
    rarith [this, one_le_norm_grid h, hK _ hk, mem_cube.mp hx]

theorem copies_eqOn {α : Type*} {f g : V 3 → α} (hf : TPer f) (hg : TPer g)
    (e : EqOn f g K) : EqOn f g (copies K) := by
  rintro x ⟨k, hk⟩
  rw [← hf x k, ← hg x k, e hk]

/-! ## Minimum radius -/

theorem torRad_min (x : V 3) (k : Λ 3) : torRad x ≤ rad (x + grid k) := by
  refine ciInf_le ⟨0, ?_⟩ k
  rintro _ ⟨_, rfl⟩
  exact rad_nonneg _

theorem torRad_le (x : V 3) : torRad x ≤ rad x := by simpa using torRad_min x 0

theorem torRad_nonneg (x : V 3) : 0 ≤ torRad x :=
  le_ciInf fun _ => rad_nonneg _

theorem torRad_eq (h : x ∈ cube) : torRad x = rad x := by
  refine le_antisymm (torRad_le x) (le_ciInf fun k => ?_)
  refine le_of_sq_le_sq ?_ (rad_nonneg _)
  rw [rad_sq, rad_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq, ← sq, sq_le_sq, Pi.add_apply, grid_apply]
  by_cases hk : k i = 0
  · simp [hk]
  have hi : |x i| ≤ 1 / 2 := (norm_le_pi_norm x i).trans (mem_cube.mp h)
  have hk' : 1 ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have e := abs_sub ((x i) + (k i : ℝ)) (x i)
  rw [add_sub_cancel_left] at e
  rarith [hi,hk',e]

theorem torRad_per : TPer torRad := by
  intro x k
  apply le_antisymm <;> refine le_ciInf fun l => ?_
  · simpa only [grid_add, grid_neg, add_assoc, add_neg_cancel_left]
      using torRad_min (x + grid k) (-k+l)
  · simpa only [grid_add, add_assoc] using torRad_min x (k+l)

theorem torRad_cube (x : V 3) :
    ∃ k, x + grid k ∈ cube ∧ torRad x = rad (x + grid k) := by
  obtain ⟨k,hk⟩ := exists_grid_cube x
  exact ⟨k, hk, (torRad_per x k).symm.trans (torRad_eq hk)⟩

theorem abs_torRad_sub_le (x y : V 3) : |torRad x - torRad y| ≤ rad (x-y) := by
  have aux (x y : V 3) : torRad x - torRad y ≤ rad (x-y) := by
    obtain ⟨k, -, e⟩ := torRad_cube y
    rw [e]
    refine le_trans (sub_le_sub_right (torRad_min x k) _) ?_
    simpa using rad_sub_rad_le (x + grid k) (y + grid k)
  exact abs_sub_le_iff.mpr ⟨aux x y, rad_sub_comm y x ▸ aux y x⟩

theorem rad_le_two (x : V 3) : rad x ≤ 2 * ‖x‖ :=
  (rad_le x).trans (mul_le_mul_of_nonneg_right
    (by norm_num; exact Real.sqrt_le_iff.mpr (by norm_num)) (norm_nonneg _))

theorem continuous_torRad : Continuous torRad :=
  (LipschitzWith.of_dist_le_mul (K := 2) (f := torRad) fun x y => by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
    exact (abs_torRad_sub_le x y).trans (rad_le_two _)).continuous

theorem eventuallyEq_torRad (h : rad x < 1/2) : torRad =ᶠ[𝓝 x] rad :=
  (continuous_rad.continuousAt.eventually_lt continuousAt_const h).mono fun _ hy =>
    torRad_eq (mem_cube_of_rad hy.le)

/-! ## Rings -/

theorem mem_ball : x ∈ ball r ↔ torRad x < r := by
  constructor
  · rintro ⟨k,hk⟩
    exact lt_of_le_of_lt (torRad_min x k) hk
  · intro h
    obtain ⟨k, -, e⟩ := torRad_cube x
    rw [e] at h
    exact ⟨k,h⟩

theorem mem_copies_rad_le : x ∈ copies {y | rad y ≤ r} ↔ torRad x ≤ r := by
  constructor
  · rintro ⟨k,hk⟩
    exact (torRad_min x k).trans hk
  · intro h
    obtain ⟨k, -, e⟩ := torRad_cube x
    rw [e] at h
    exact ⟨k,h⟩

theorem mem_outer : x ∈ outer r ↔ r < torRad x := by
  rw [outer, mem_compl_iff, mem_copies_rad_le, not_le]

theorem ball_mono (h : a ≤ r) : ball a ⊆ ball r :=
  fun _ hx => mem_ball.mpr ((mem_ball.mp hx).trans_le h)

theorem outer_anti (h : a ≤ r) : outer r ⊆ outer a :=
  fun _ hx => mem_outer.mpr (lt_of_le_of_lt h (mem_outer.mp hx))

theorem tor_ball (r) : TorOpen (ball r) :=
  ⟨by
    rw [show ball r = {x | torRad x < r} from ext fun _ => mem_ball]
    exact isOpen_lt continuous_torRad continuous_const,
   add_grid_mem_copies⟩

theorem tor_outer (r) : TorOpen (outer r) :=
  ⟨by
    rw [show outer r = {x | r < torRad x} from ext fun _ => mem_outer]
    exact isOpen_lt continuous_const continuous_torRad,
   fun x k => not_congr (add_grid_mem_copies x k)⟩

private theorem mem_closure_rad {I : Set ℝ} (h : rad x ∈ closure I)
    (hp : 0 < rad x) : x ∈ closure (rad ⁻¹' I) := by
  let f (t : ℝ) := t • dir x
  rw [mem_closure_iff] at h ⊢
  intro U ho hx
  obtain ⟨t,⟨hU,hp⟩,ht⟩ :=
    h _ ((ho.preimage (show Continuous f from continuous_id.smul continuous_const)).inter
      isOpen_Ioi) ⟨by simpa [f] using hx, hp⟩
  refine ⟨_, hU, ?_⟩
  rw [mem_preimage, show f t = _ from rfl, rad_smul,
    rad_dir (rad_pos_iff.mp ‹0 < rad x›), mul_one, abs_of_pos hp]
  exact ht

private theorem mem_closure_tor {I : Set ℝ} (h : torRad x ∈ closure I)
    (hp : 0 < torRad x) (hs : torRad x < 1/2) :
    x ∈ closure (torRad ⁻¹' I) := by
  obtain ⟨k, -, e⟩ := torRad_cube x
  rw [e] at h hp hs
  have hr := mem_closure_iff.mp (mem_closure_rad h hp)
  rw [mem_closure_iff]
  intro U ho hx
  obtain ⟨y,⟨hU,hy⟩,hr⟩ :=
    hr _ ((ho.preimage (continuous_id'.sub (continuous_const (y := grid k)))).inter
      (isOpen_lt continuous_rad continuous_const)) ⟨by simpa using hx, hs⟩
  refine ⟨y - grid k, hU, ?_⟩
  rw [mem_preimage, ← torRad_per _ k, sub_add_cancel, torRad_eq
      (mem_cube_of_rad (le_of_lt hy))]
  exact hr

theorem closure_rad_lt (h : 0 < r) :
    closure {x : V 3 | rad x < r} = {x | rad x ≤ r} := by
  refine Subset.antisymm (closure_minimal (fun x hx => show rad x ≤ r from le_of_lt hx)
    (isClosed_le continuous_rad continuous_const)) ?_
  intro x hx
  change rad x ≤ r at hx
  obtain hx | rfl := lt_or_eq_of_le hx
  · exact subset_closure hx
  · exact mem_closure_rad (I := Iio _) (by simp) h

theorem closure_rad_ring (ha : 0 < a) (h : a < r) :
    closure {x : V 3 | rad x ∈ Ioo a r} = {x | rad x ∈ Icc a r} := by
  refine Subset.antisymm (closure_minimal (fun _ hx => Ioo_subset_Icc_self hx)
    (isClosed_Icc.preimage continuous_rad)) ?_
  intro x hx
  exact mem_closure_rad (I := Ioo _ _) (by rwa [closure_Ioo h.ne])
    (lt_of_lt_of_le ha hx.1)

theorem mem_closure_ball (h : 0 < r) (hs : r < 1/2) :
    x ∈ closure (ball r) ↔ torRad x ≤ r := by
  rw [show ball r = torRad ⁻¹' Iio r from ext fun _ => mem_ball]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have := MapsTo.closure (show MapsTo torRad _ (Iio r) from fun _ => id) continuous_torRad hx
    rw [closure_Iio] at this
    exact this
  · obtain hx | rfl := lt_or_eq_of_le hx
    · exact subset_closure hx
    · exact mem_closure_tor (by simp) h hs

theorem mem_closure_outer (h : 0 < r) (hs : r < 1/2) :
    x ∈ closure (outer r) ↔ r ≤ torRad x := by
  rw [show outer r = torRad ⁻¹' Ioi r from ext fun _ => mem_outer]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have := MapsTo.closure (show MapsTo torRad _ (Ioi r) from fun _ => id) continuous_torRad hx
    rw [closure_Ioi] at this
    exact this
  · obtain hx | rfl := lt_or_eq_of_le hx
    · exact subset_closure hx
    · exact mem_closure_tor (by simp) h hs

theorem closure_ball (h : 0 < r) (hs : r < 1/2) :
    closure (ball r) = copies {x | rad x ≤ r} :=
  ext fun _ => (mem_closure_ball h hs).trans mem_copies_rad_le.symm

theorem closure_ballI : closure (ball 0.133) = copies ki :=
  closure_ball (by norm_num) (by norm_num)

theorem isCompact_ki : IsCompact ki := isCompact_rad_le _

theorem ki_cube : ki ⊆ cube :=
  fun _ h => mem_cube_of_rad (le_trans (show _ ≤ 0.133 from h) (by norm_num))

/-! ## Differentiability through edges -/

theorem convex_rad_le (r) : Convex ℝ {x : V 3 | rad x ≤ r} := by
  intro x hx y hy a b ha hb hab
  refine le_trans (rad_add_le _ _) ?_
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)) ?_
  rw [← add_mul, hab, one_mul]

theorem uniqueDiffOn_rad_le (h : 0 < r) :
    UniqueDiffOn ℝ {x : V 3 | rad x ≤ r} := by
  refine uniqueDiffOn_convex (convex_rad_le r) ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact continuous_rad.continuousAt.preimage_mem_nhds
    (ge_mem_nhds (show rad (0 : V 3) < r by simpa using h))

theorem uniqueDiffOn_rad_ring (ha : 0 < a) (h : a < r) :
    UniqueDiffOn ℝ {x : V 3 | rad x ∈ Icc a r} := by
  intro x hx
  obtain ⟨hl,hr⟩ := hx
  let m := (a+r)/2
  let c := m • dir x
  let lift (y : V 3) := y + c
  have hd := rad_dir (rad_pos_iff.mp (ha.trans_le hl))
  have hc : rad c = m := by rw [rad_smul, hd, mul_one, abs_of_pos (by unfold m; rarith [ha,h])]
  have hu : UniqueDiffOn ℝ (lift '' {y | rad y ≤ r-m}) :=
    (uniqueDiffOn_rad_le (by unfold m; rarith [h])).image
      (f' := fun _ => .id ℝ _) (fun y _ => ((hasFDerivAt_id y).add_const c).hasFDerivWithinAt)
      (fun _ _ => denseRange_id)
  have hx : rad ((rad x - m) • dir x) ≤ r-m := by
    rw [rad_smul, hd, mul_one, abs_le]
    unfold m
    constructor <;> rarith [hl,hr]
  have e : lift ((rad x - m) • dir x) = x := by
    unfold lift c
    rw [sub_smul, sub_add_cancel, rad_smul_dir]
  refine (hu x ⟨_,hx,e⟩).mono ?_
  rintro _ ⟨y,hy,rfl⟩
  have b := abs_rad_sub_rad_le (lift y) c
  rw [hc, show lift y - c = y from add_sub_cancel_right .., abs_le] at b
  change rad y ≤ r-m at hy
  constructor <;> rarith [b.1, b.2, hy, show m = (a+r)/2 from rfl]

theorem uniqueDiffOn_ki : UniqueDiffOn ℝ ki :=
  uniqueDiffOn_rad_le (by norm_num)

theorem uniqueDiffOn_tx {T : Set ℝ} (ht : UniqueDiffOn ℝ T) (hk : UniqueDiffOn ℝ K) :
    UniqueDiffOn ℝ {z : V 4 | z 0 ∈ T ∧ sp z ∈ K} := by
  have h := (txCLE 3).uniqueDiffOn_image (ht.prod hk)
  rw [ContinuousLinearEquiv.image_eq_preimage_symm] at h
  exact h

theorem uniqueDiffOn_sp (hk : UniqueDiffOn ℝ K) :
    UniqueDiffOn ℝ {z : V 4 | sp z ∈ K} := by
  simpa using uniqueDiffOn_tx uniqueDiffOn_univ hk

/-! ## The expanding chamber

`radF` records depth on the expanding rim and extends smoothly to the
whole chart. Interval comparisons in the collar agree with radial inversion.
We only need closure formulas for bands reaching the center; not every
interval is a regular shell (`radF` is flat near the center).
-/

theorem interior_cube_of_radF (h : 0.1 ≤ radF x) : x ∈ interior cube := by
  refine interior_maximal
    (show {x : V 3 | rad x < 1/2} ⊆ cube from
      fun _ hx => mem_cube_of_rad (le_of_lt hx))
    (isOpen_lt continuous_rad continuous_const) ?_
  exact ((le_radF_iff (by norm_num) (by norm_num)).mp h).trans_lt (by norm_num [rflip])

theorem mem_cube_of_radF (h : 0.1 ≤ radF x) : x ∈ cube :=
  interior_subset (interior_cube_of_radF h)

theorem ke_cube : ke r ⊆ cube :=
  fun _ hx => mem_cube_of_radF (le_trans (by norm_num) hx.1)

theorem isCompact_ke (r) : IsCompact (ke r) :=
  (isCompact_le_radF (a := 0.123) (by norm_num) (by norm_num)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_radF) (fun _ h => h.1)

private theorem rad_torRay : rad (torRad x • dir (1 : V 3)) = torRad x := by
  rw [rad_smul, rad_dir one_ne_zero, abs_of_nonneg (torRad_nonneg x), mul_one]

theorem torRadF_eq (h : x ∈ cube) : torRadF x = radF x := by
  rw [torRadF, radF, radF, softRad, softRad, rad_torRay, torRad_eq h]

theorem torRadF_lt (x : V 3) : torRadF x < 0.18 := radF_lt _

theorem le_torRadF (x : V 3) : radF x ≤ torRadF x := by
  rcases le_total 0.1 (radF x) with h|h
  · rw [torRadF_eq (mem_cube_of_radF h)]
  · have e (y : V 3) : radF x ≤ radF y ↔ rad y ≤ rflip (radF x) :=
      le_radF_iff (radF_pos x) (h.trans (by norm_num))
    rw [torRadF, e, rad_torRay]
    exact (torRad_le _).trans ((e x).mp le_rfl)

theorem torRadF_per : TPer torRadF := by
  intro x k
  rw [torRadF, torRad_per]
  rfl

theorem torRadF_cube (x : V 3) :
    ∃ k, x + grid k ∈ cube ∧ torRadF x = radF (x + grid k) := by
  obtain ⟨k,hk⟩ := exists_grid_cube x
  exact ⟨k,hk,(torRadF_per x k).symm.trans (torRadF_eq hk)⟩

theorem continuous_torRadF : Continuous torRadF :=
  continuous_radF.comp (continuous_torRad.smul continuous_const)

theorem mem_ballE : x ∈ ballE r ↔ torRadF x < r := Iff.rfl

theorem ballE_mono (h : a ≤ r) : ballE a ⊆ ballE r :=
  fun _ hx => lt_of_lt_of_le hx h

theorem tor_ballE (r) : TorOpen (ballE r) :=
  ⟨isOpen_lt continuous_torRadF continuous_const,
   fun x k => by rw [mem_ballE, mem_ballE, torRadF_per]⟩

theorem ballE_eq_outer (h : 0 < r) (hs : r ≤ 0.175) :
    ballE r = outer (rflip r) := by
  ext x
  rw [mem_ballE, mem_outer, torRadF, radF_lt_iff h hs, rad_torRay]

theorem rflip_mem (h : 0.1 ≤ r) (hs : r ≤ 0.175) :
    rflip r ∈ Icc 0.05 0.25 :=
  ⟨(le_rflip_iff (by norm_num) (lt_of_lt_of_le (by norm_num) h)).mpr
     (hs.trans (by norm_num [rflip])),
   (rflip_le_iff (lt_of_lt_of_le (by norm_num) h) (by norm_num)).mpr
     (le_trans (by norm_num [rflip]) h)⟩

theorem mem_closure_ballE (h : 0.1 ≤ r) (hs : r ≤ 0.175) :
    x ∈ closure (ballE r) ↔ torRadF x ≤ r := by
  have hp : 0 < r := lt_of_lt_of_le (by norm_num) h
  rw [ballE_eq_outer hp hs, mem_closure_outer (rflip_pos hp)
      ((rflip_mem h hs).2.trans_lt (by norm_num)),
    torRadF, radF_le_iff hp hs, rad_torRay]

theorem mem_band : x ∈ band r ↔ torRadF x ∈ Ioo 0.123 r := Iff.rfl

theorem tor_band (r) : TorOpen (band r) :=
  ⟨isOpen_Ioo.preimage continuous_torRadF, fun x k =>
    by rw [mem_band, mem_band, torRadF_per]⟩

theorem band_eq (h : 0.18 ≤ r) : band r = ball (rflip 0.123) := by
  ext x
  rw [mem_band, mem_Ioo, and_iff_left ((torRadF_lt x).trans_le h),
    torRadF, lt_radF_iff (by norm_num) (by norm_num), rad_torRay, mem_ball]

theorem closure_band (h : 0.18 ≤ r) :
    closure (band r) = copies (ke r) := by
  rw [band_eq h, closure_ball (by norm_num [rflip]) (by norm_num [rflip]), ke_eq h]

theorem uniqueDiffOn_radF_ring (ha : 0 < a) (h : a < r) (hs : r ≤ 0.175) :
    UniqueDiffOn ℝ {x : V 3 | radF x ∈ Icc a r} := by
  have hp := ha.trans h
  simp_rw [radF_mem_iff ha h.le hs]
  exact uniqueDiffOn_rad_ring (rflip_pos hp) (rflip_antitone ha hp h)

theorem uniqueDiffOn_ke (h : 0.18 ≤ r) : UniqueDiffOn ℝ (ke r) := by
  rw [ke_eq h]
  exact uniqueDiffOn_rad_le (rflip_pos (by norm_num))

theorem closure_radF_ring (ha : 0 < a) (h : a < r) (hs : r ≤ 0.175) :
    closure {x : V 3 | radF x ∈ Ioo a r} = {x | radF x ∈ Icc a r} := by
  have hp := ha.trans h
  have he (x : V 3) : radF x ∈ Ioo a r ↔ rad x ∈ Ioo (rflip r) (rflip a) := by
    rw [mem_Ioo, lt_radF_iff ha (h.le.trans hs), radF_lt_iff hp hs]
    exact and_comm
  simp_rw [he, radF_mem_iff ha h.le hs]
  exact closure_rad_ring (rflip_pos hp) (rflip_antitone ha hp h)

theorem closure_radF_ring_full (ha : 0 < a) (hs : a ≤ 0.175) (h : 0.18 ≤ r) :
    closure {x : V 3 | radF x ∈ Ioo a r} = {x | radF x ∈ Icc a r} := by
  have he (x : V 3) : radF x ∈ Ioo a r ↔ rad x < rflip a := by
    rw [mem_Ioo, and_iff_left ((radF_lt _).trans_le h), lt_radF_iff ha hs]
  have he' (x : V 3) : radF x ∈ Icc a r ↔ rad x ≤ rflip a := by
    rw [mem_Icc, and_iff_left ((radF_lt _).le.trans h), le_radF_iff ha hs]
  simp_rw [he, he']
  exact closure_rad_lt (rflip_pos ha)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
