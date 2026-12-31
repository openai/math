module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Gevrey
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.Cost
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleBasic
public import Mathlib.Analysis.Real.Pi.Bounds

import OAI.Analysis.IncompressibleFlow.AmbientExtension.Ambient.Extend
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Rotate
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.TubeAmbient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Elementary tools for moving apparatus

As in `Layout.Cost`, we price moves. Here we'll show we have a few
elementary ones at our disposal given sufficient funds. The cash
tiers at which we place our targets are chosen with lots of slack
(the constraints we face are of the form "cost of tool A fits easily
inside budget for tool B"; and there are finitely many tools).
Geometric features:

* `Resizes`: circular rescaling at polynomial price.
* `Turn`: rotate a ball (to start the deep replay).
* `Ferries`: take a compact to a storage depot by translation,
  provided it is separated in one axis. Useful alternative to doing
  relative isotopy with knotted-looking objects!
* `Circular`: prices on the fixed unit circular placement, including
  separation up to periods.
* `Bends`: an *exact* straight window in a deformed circular placement.
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Layout

open Set Filter Metric VortexLayer VortexWinding
open scoped Real Topology ContDiff FastVector

open Resonance (diag)

theorem free_of_gev {F : Motion} (h : F.IsMove) (hg : F.IsGevrey)
    (hs : ∃ S, IsCompact S ∧ F.SupportedIn S) : ∃ C, Free F C := by
  obtain ⟨P, hb, hs⟩ := (h.eventually_bounded hg hs).exists
  exact ⟨max _ P, h, (Cost.of_bound hb).mono (le_max_left ..),
    hs.mono (closedBall_subset_closedBall (le_max_right ..))⟩

/-! ## Circular resize

Dilate a circular placement by $4^n$, simultaneously shrinking its
meridian cross-section in circular volume coordinates (so, no change
to the winding). Thus the new solid torus may be very thin compared
to its core circle.

We want to do this as **one** ambient move. For a resize by a factor
four, we use `resize_volumeCoordinates` (an application of volume extension).
Although the total resize is built from a long sequence of these,
the pointwise composition admits polynomial cost in the enlargement,
by multiplicativity of `Cost`.
-/

private theorem resize_one :
    ∃ (F : Motion) (P : ℝ), Free F P ∧
      ∀ x ∈ ctube 10 2, F 1 (volumeCoordinates x) = (4 : ℝ) • volumeCoordinates (zoom 8⁻¹ 1 x) := by
  obtain ⟨F, h, hg, hs, he⟩ := resize_volumeCoordinates 10 2 4 8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C, hC⟩ := free_of_gev h hg hs
  refine ⟨F, C, hC, fun x hx => ?_⟩
  rw [he x hx]
  congr 2
  ext i; fin_cases i <;> simp [div_eq_inv_mul]

private theorem resize_pow :
    ∃ P ≥ (1 : ℝ), ∀ n : ℕ, ∃ F : Motion, Free F (8 * P ^ n) ∧
      ∀ x ∈ ctube 10 2, F 1 (volumeCoordinates x) =
        (4 : ℝ) ^ n • volumeCoordinates (zoom ((8 ^ n)⁻¹) 1 x) := by
  obtain ⟨F, P, h, he⟩ := resize_one
  refine ⟨P * 256, by bill [h.one], fun n => ?_⟩
  induction n with
  | zero => exact ⟨.refl, by simpa only [pow_zero, mul_one] using Free.refl, by simp⟩
  | succ n ih =>
    obtain ⟨G, g, ge⟩ := ih
    refine ⟨_, (h.trans (g.dilate (D := 4) 4 (by bill []))).mono ?_, fun x hx => ?_⟩
    · rw [pow_succ]; apply le_of_eq; ring
    · have hy : zoom 8⁻¹ 1 x ∈ ctube 10 2 := by
        constructor
        · rw [zoom_0, abs_mul]; bill [hx.1]
        · rw [zoom_1, abs_mul]; bill [hx.2]
      rw [Motion.trans_apply, he x hx, G.dilate_apply (by norm_num),
        inv_smul_smul₀ (by norm_num), ge _ hy, smul_smul, zoom_zoom,
        one_mul, pow_succ' (4 : ℝ), pow_succ (8 : ℝ), mul_inv]

/-- Resize move available for all the indicated powers of four.
`d` is the physical size of the placement at the start. -/
def Resizes (p : TierBudgets) : Prop :=
  ∀ n : ℕ, (4 : ℝ) ^ n ≤ p.tierBudget 32000 →
    ∀ d : ℝ, 0 < d ∧ Within (p.tierBudget 32300) d 1 →
      ∃ F : Motion, Free F (p.tierBudget 32400) ∧
        ∀ x ∈ ctube 10 2,
          F 1 (d • volumeCoordinates x) = (d * 4 ^ n) • volumeCoordinates (zoom ((8 ^ n)⁻¹) 1 x)

theorem resizes : ∀ᶠ p in funded, Resizes p := by
  obtain ⟨P, hP, h⟩ := resize_pow
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt P (by norm_num : (1 : ℝ) < 4)
  filter_upwards [steep k] with p hp n hn d hd
  have hn' : P ^ n ≤ p.tierBudget 32100 :=
    calc
      _ ≤ (4 ^ k) ^ n := pow_le_pow_left₀ (by bill [hP]) hk.le n
      _ ≤ (p.tierBudget 32000) ^ k := by
        rw [pow_right_comm]
        exact pow_le_pow_left₀ (by positivity) hn _
      _ ≤ _ := by simpa using hp 32000 32100 (by decide)
  obtain ⟨F, f, e⟩ := h n
  refine ⟨_, (f.dilate d hd).mono (by bill [hn']), fun x hx => ?_⟩
  rw [F.dilate_apply hd.1.ne', inv_smul_smul₀ hd.1.ne', e x hx, smul_smul]

/-! ## Rotate the whole working model -/

/-- Available final turn. -/
def Turn (p : TierBudgets) : Prop :=
  ∃ F : Motion, Free F (p.tierBudget 31000) ∧
    ∀ x, ‖x‖ ≤ p.tierBudget 30500 → F 1 x = cyc3 x

theorem turn : ∀ᶠ p in funded, Turn p := by
  obtain ⟨C, hC, h⟩ := Motion.rotate
  filter_upwards [pennies C] with p hp
  obtain ⟨F, m, s, c, e⟩ := h (r := p.tierBudget 30600) (by bill []) cyc3 det_cyc3
  exact ⟨F, ⟨m, (Cost.of_bound c).mono (by bill [hp, hC]),
    s.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by bill [])))⟩,
    fun x hx => e (mem_closedBall_zero_iff.mpr (by bill [hx]))⟩

/-! ## Ferry

Transfer to storage by axial translation. The object may be deep
in a narrow channel where it must as yet avoid fellow travellers!

Use fixed extensions in anisotropically scaled spaces:

* "Lift" the object by translation in a **transverse** direction,
  operating within boarding slabs. Two slabs at once (e.g. storing
  two 'wings'). Even though the travel distance $D$ is large, the shape
  of this maneuver is fixed up to axis rescaling (axial unit
  $e$ and transverse unit $D$).
* At this point everything along for the ride has separated from
  everything staying behind by almost $D$. Use another fixed shape
  (this time with unit $D$ in all directions), a translation across to
  the actual destination, working within a diagonal slab to miss what stays.

Thus the overall translation is $D$ along the first axis. This
choice enables a second use as a slide tool for the circular rooms
in Paper III. Here `Job` precisely says what we need of the ferry,
including the identity effect on the stay-behinds.
-/

namespace Ferry

/-- Passengers in axial locations `board` will travel; those in `stay`
remain put. Locations measured in units of a given $e$. The two
bands are for two wings; their actual boundaries reflect the room
buffers available; later one band also serves for the spectator. -/
def board := Icc (-10 : ℝ) (-0.33) ∪ Icc 4.33 40

/-- Bands for stay-behinds (see `board`). -/
def stay := Icc (-0.32 : ℝ) 4.32 ∪ Iic (-11 : ℝ)

/-- Job: move (in unit time) to storage at distance $D$. -/
def Job (F : Motion) (e D : ℝ) : Prop :=
  ∀ x : R3, ‖x‖ ≤ D / 10 →
    (x 0 / e ∈ board → F 1 x = x + D • unitVec 0) ∧
    (x 0 / e ∈ stay → F 1 x = x)

private theorem offset {a b r x : ℝ} (hx : |x| ≤ r) (c : ℝ)
    (h : a ≤ -r + c) (h' : r + c ≤ b) : x + c ∈ Icc a b :=
  ⟨h.trans (add_le_add_left (abs_le.mp hx).1 _), (add_le_add_left (abs_le.mp hx).2 _).trans h'⟩

/-- Translation within a slab. -/
private theorem band (g : R3 →L[ℝ] ℝ) (v : R3) (hv : g v = 0)
    {a b A B : ℝ} (ha : A < a) (hb : b < B) :
    ∃ (F : Motion) (P : ℝ), Free F P ∧ F.SupportedIn (g ⁻¹' Ioo A B) ∧
      ∀ x, ‖x‖ ≤ 1000 → g x ∈ Icc a b → F 1 x = x + v := by
  let K := closedBall 0 1000 ∩ g ⁻¹' Icc a b
  let U := g ⁻¹' Ioo A B
  have sub : K ⊆ U := fun _ hx => Icc_subset_Ioo ha hb hx.2
  have ht : Ambient.Realizable K U (fun x => x + v) :=
    Ambient.extend_convex
      ((isCompact_closedBall ..).inter_right (isClosed_Icc.preimage g.continuous))
      ((convex_closedBall ..).inter ((convex_Icc ..).linear_preimage g.toLinearMap))
      (isOpen_Ioo.preimage g.continuous)
      ((convex_Ioo ..).linear_preimage g.toLinearMap).isPreconnected sub
      (fun _ _ => gevreyAt_id.add gevreyAt_const) (fun _ _ _ _ h => add_right_cancel h)
      (fun x hx => by change g (x + v) ∈ Ioo A B; rw [map_add, hv, add_zero]; exact sub hx)
      (.of_forall fun x => by rw [fderiv_add_const, fderiv_fun_id]; exact LinearMap.det_id)
  obtain ⟨F, m, f, ⟨S, k, s, t⟩, e⟩ := ht
  obtain ⟨P, hP⟩ := free_of_gev m f ⟨S, k, t⟩
  exact ⟨F, P, hP, t.mono s, fun _ hx hy =>
    e.self_of_nhdsSet ⟨mem_closedBall_zero_iff.mpr hx, hy⟩⟩

private theorem lift :
    ∃ (H : Motion) (P : ℝ), Free H P ∧
      (∀ x : R3, ‖x‖ ≤ 1000 → x 0 ∈ board → H 1 x = x + unitVec 1) ∧
      (∀ x : R3, x 0 ∈ stay → H 1 x = x) := by
  obtain ⟨F, P, h, s, e⟩ := band (EuclideanSpace.proj 0) (unitVec 1) (by simp)
    (by norm_num : (-11 : ℝ) < -10) (by norm_num : (-0.33 : ℝ) < -0.32)
  obtain ⟨G, Q, g, t, d⟩ := band (EuclideanSpace.proj 0) (unitVec 1) (by simp)
    (by norm_num : (4.32 : ℝ) < 4.33) (by norm_num : (40 : ℝ) < 41)
  refine ⟨_, _, h.trans g, fun x hx hx' => ?_, fun x hx => ?_⟩
  · rw [Motion.trans_apply]
    rcases hx' with l | r
    · rw [e x hx l]
      apply t
      intro k
      have : 4.32 < x 0 := by simpa using k.1
      linarith only [this, l.2]
    · rw [s 1 x (fun k => k.2.not_ge ((by norm_num : (-0.32 : ℝ) ≤ 4.33).trans r.1))]
      exact d x hx r
  · have hs : F 1 x = x := by
      apply s
      rintro ⟨l, r⟩
      rcases hx with i | i
      · exact r.not_ge i.1
      · exact l.not_ge i
    rw [Motion.trans_apply, hs]
    apply t
    intro k
    rcases hx with i | i
    · exact k.1.not_ge i.2
    · exact k.1.not_ge (le_trans i (by norm_num))

private theorem transfer :
    ∃ (H : Motion) (P : ℝ), Free H P ∧
      ∀ x : R3, ‖x‖ ≤ 0.1 →
        H 1 x = x ∧ H 1 (x + unitVec 1) = x + unitVec 0 := by
  let g : R3 →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  obtain ⟨F, P, h, s, e⟩ := band g (unitVec 0 - unitVec 1) (by simp [g])
    (by norm_num : (0.4 : ℝ) < 0.5) (by norm_num : (1.5 : ℝ) < 2)
  refine ⟨F, P, h, fun x hx => ?_⟩
  have lo : |g x| ≤ 0.4 :=
    (abs_add_le (x 0) (x 1)).trans (by bill [abs_entry x 0, abs_entry x 1, hx])
  refine ⟨s 1 x (fun k => k.1.not_ge (abs_le.mp lo).2), ?_⟩
  rw [e]
  · abel
  · exact (norm_add_le ..).trans (by rw [norm_unitVec]; bill [hx])
  · rw [map_add, show g (unitVec 1) = 1 by simp [g]]
    exact offset lo 1 (by norm_num) (by norm_num)

end Ferry

/-- All ferry jobs can be done at polynomial cost (provided also that
the band unit is between reciprocal and direct storage distance). -/
def Ferries (C : ℝ) : Prop :=
  ∀ e D : ℝ, 0 < |e| ∧ Within D |e| 1 →
    ∃ F : Motion, Free F ((C * D) ^ 10) ∧ Ferry.Job F e D

theorem ferries : ∃ C ≥ (1 : ℝ), ∀ K ≥ C, Ferries K := by
  obtain ⟨F, P, h, l, k⟩ := Ferry.lift
  obtain ⟨G, Q, g, t⟩ := Ferry.transfer
  refine ⟨8 * P * Q, by bill [h.one, g.one], fun K hK e D he => ?_⟩
  have he' := abs_pos.mp he.1
  have hD : 0 < D := by bill [he]
  let w := ContinuousLinearEquiv.equivOfInverse (diag e D D) (diag e⁻¹ D⁻¹ D⁻¹)
    (fun x => by ext i; fin_cases i <;> simp [he', hD.ne'])
    (fun x => by ext i; fin_cases i <;> simp [he', hD.ne'])
  have hnr : 1 ≤ D ∧ ‖diag e D D‖ ≤ D ∧ ‖diag e⁻¹ D⁻¹ D⁻¹‖ ≤ D := by bill [he]
  refine ⟨_, ((h.conjugate w hnr).trans (g.dilate (D := D) D (by bill [he]))).mono
    (by bill [he, hK, h.one, g.one]), fun x hx => ?_⟩
  have ht := t (D⁻¹ • x) (by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD).le]
    bill [hx, hD])
  have h0 : w.symm x 0 = x 0 / e := by rw [div_eq_inv_mul]; exact diag_0 e⁻¹ D⁻¹ D⁻¹ x
  rw [Motion.trans_apply, Motion.conjugate_apply, G.dilate_apply hD.ne']
  constructor
  · intro hb
    have hb' : w.symm x 0 ∈ Ferry.board := h0.symm ▸ hb
    have hb0 : |w.symm x 0| ≤ 40 := by
      rw [abs_le]
      rcases hb' with b | b <;> exact Icc_subset_Icc (by norm_num) (by norm_num) b
    have hbx : ‖w.symm x‖ ≤ 1000 := by
      apply (norm_le_three _).trans
      have w1 : w.symm x 1 = _ := diag_1 e⁻¹ D⁻¹ D⁻¹ x
      have w2 : w.symm x 2 = _ := diag_2 e⁻¹ D⁻¹ D⁻¹ x
      rw [w1, w2, abs_mul, abs_mul]
      bill [hb0, hD, hx, abs_entry x 1, abs_entry x 2]
    have hw : w (unitVec 1) = D • unitVec 1 := by
      apply Clasp.vec_ext <;> simp [w]
    rw [l _ hbx hb', map_add, w.apply_symm_apply, hw, smul_add, inv_smul_smul₀ hD.ne', ht.2,
      smul_add, smul_inv_smul₀ hD.ne']
  · intro hs
    rw [k _ (by rwa [h0]), w.apply_symm_apply, ht.1, smul_inv_smul₀ hD.ne']

/-- Another instance of the ferry maneuver, for the room slide in the
sharp asymptotic geometry (used by III). Negative band unit puts the
second room in the negative boarding band. -/
theorem slide :
    ∃ C : ℝ, ∀ d : ℝ, 100 ≤ d → ∃ M : Motion,
      PotentialSynthesis.Device.Input ((C * d) ^ 10) ((C * d) ^ 10) M ∧
      (∀ p ∈ ctube 1 1, M 1 (circZ p) = circZ p) ∧
      (∀ p ∈ ctube 1 1,
        M 1 (circZ p + !₂[0, 0, 4]) = circZ p + !₂[0, 0, 4] + !₂[0, 0, d]) := by
  obtain ⟨C, hC, h⟩ := ferries
  refine ⟨2 * C, fun d hd => ?_⟩
  obtain ⟨F, c, j⟩ := h C le_rfl (-4) d (by bill [hd])
  have gap : (C * d) ^ 10 < (2 * C * d) ^ 10 := by bill [hd, hC]
  have core (p) (hp : p ∈ ctube 1 1) := (norm_lt_two_of_mem_disk (volumeCoordinates_mem_disk hp)).le
  have radius (p) (hp : p ∈ ctube 1 1) : |p 0 / -4| ≤ 0.25 := by
    rw [abs_div, div_le_iff₀ (by norm_num)]
    exact hp.1.trans (by norm_num)
  refine ⟨F.conjOrtho cyc3, ⟨c.move.conjOrtho _, (c.supp.conjOrtho _).mono ?_,
    (c.bound.mono gap.le).conjOrtho _⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using closedBall_subset_ball gap hx
  · intro p hp
    rw [circZ, Motion.conjOrtho_apply, cyc3.symm_apply_apply, (j _ (by bill [hd, core p hp])).2]
    left
    exact Icc_subset_Icc (by norm_num) (by norm_num) (mem_Icc.mpr (abs_le.mp (radius p hp)))
  · intro p hp
    have vec (r : ℝ) : !₂[0, 0, r] = cyc3 (r • unitVec 0) := by
      apply Clasp.vec_ext <;> simp
    have hs : ‖volumeCoordinates p + (4 : ℝ) • unitVec 0‖ ≤ d / 10 :=
      (norm_add_le ..).trans (by rw [norm_smul, norm_unitVec]; bill [hd, core p hp])
    rw [circZ, vec, vec d, ← map_add, Motion.conjOrtho_apply, cyc3.symm_apply_apply,
      (j _ hs).1, map_add]
    left
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitVec_apply, ite_eq_left rfl, mul_one, add_div]
    exact Ferry.offset (radius p hp) _ (by norm_num) (by norm_num)

/-! ## Circular coordinates

* Fixed-scale costs on a generously buffered tube.
* Euclidean metric at the core, after an axis rescaling.
* Straight-window bend by an explicit volume embedding. In particular
  we do not need to classify tubular neighbourhood isotopies.
-/

/-- Buffered fixed tube used also for resize and bend. -/
abbrev region := ctube 10 2

theorem region_pi {x} (hx : x ∈ region) : -π < x 1 := by
  linarith only [(abs_le.mp hx.2).1, Real.pi_gt_three]

/-- Fixed circular costs. -/
structure Circular (p : TierBudgets) : Prop where
  rate (x) : x ∈ region → Rate volumeCoordinates x (p.tierBudget 0)⁻¹ (p.tierBudget 0)
  size (x) : x ∈ region → ‖volumeCoordinates x‖ ≤ p.tierBudget 0
  lift (x y) : x ∈ region → y ∈ region → ∃ k : ℤ,
    dist x (y + period k) ≤ p.tierBudget 0 * dist (volumeCoordinates x) (volumeCoordinates y)
  open_zero : closedBall (volumeCoordinates 0) (p.tierBudget 0)⁻¹ ⊆ volumeCoordinates '' tube 0.1 0.1

private theorem lift_local {x y} (hx : x ∈ region) (hy : y ∈ region) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (x, y), ∃ k : ℤ,
      dist z.1 (z.2 + period k) ≤ C * dist (volumeCoordinates z.1) (volumeCoordinates z.2) := by
  by_cases he : volumeCoordinates y = volumeCoordinates x
  · obtain ⟨k, hk⟩ := (volumeCoordinates_eq_volumeCoordinates (region_pi hy) (region_pi hx)).mp he
    have h := (gAt_volumeCoordinates (region_pi hx)).contDiffAt.hasStrictFDerivAt (by simp)
    obtain ⟨e, he⟩ := invertible_det (L := fderiv ℝ volumeCoordinates x)
      (by rw [det_volumeCoordinates (region_pi hx)]; exact one_ne_zero)
    rw [← he] at h
    obtain ⟨C, hC⟩ := (h.isTheta_sub e.toHomeomorph.isInducing).2.bound
    have ht : Tendsto (fun z : R3 × R3 => (z.1, z.2 + period k)) (𝓝 (x, y)) (𝓝 (x, x)) :=
      continuousAt_fst.prodMk_nhds (by nth_rw 2 [hk]; exact continuousAt_snd.add_const _)
    refine ⟨C, ?_⟩
    filter_upwards [ht.eventually hC] with z hz
    exact ⟨k, by simpa only [dist_eq_norm_sub, volumeCoordinates_add_period] using hz⟩
  · obtain ⟨C, hC⟩ := exists_gt (dist x y / dist (volumeCoordinates x) (volumeCoordinates y))
    rw [div_lt_iff₀ (dist_pos.mpr (Ne.symm he))] at hC
    have hc : IsOpen {z : R3 × R3 | dist z.1 z.2 < C * dist
      (volumeCoordinates z.1) (volumeCoordinates z.2)} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    refine ⟨C, ?_⟩
    filter_upwards [hc.mem_nhds (x := (x, y)) hC] with z hz
    exact ⟨0, by rw [period_zero, add_zero]; exact le_of_lt hz⟩

private theorem lift_cell :
    ∀ᶠ p in funded, ∀ z ∈ cell 10 2 ×ˢ cell 10 2, ∃ k : ℤ,
      dist z.1 (z.2 + period k) ≤ p.tierBudget 0 * dist
        (volumeCoordinates z.1) (volumeCoordinates z.2) := by
  refine (isCompact_cell.prod isCompact_cell).induction_on ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ i h => h.mono fun _ hp _ hz => hp _ (i hz)
  · intro _ _ h g
    filter_upwards [h, g] with p h g z hz
    exact hz.elim (h z) (g z)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨C, hC⟩ := lift_local (cell_subset_ctube hx) (cell_subset_ctube hy)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hC, ?_⟩
    filter_upwards [pennies C] with p hp z hz
    obtain ⟨k, h⟩ := hz
    exact ⟨k, h.trans (mul_le_mul_of_nonneg_right hp dist_nonneg)⟩

theorem circular : ∀ᶠ p in funded, Circular p := by
  obtain ⟨d, hd, hc⟩ := nhds_basis_closedBall.mem_iff.mp
    (show volumeCoordinates '' tube 0.1 0.1 ∈ 𝓝 (volumeCoordinates 0) from
      (volumeCoordinates_chart (le_trans (by norm_num) Real.two_le_pi)).image_open.mem_nhds
        (mem_image_of_mem _ (by constructor <;> norm_num)))
  have h : Tendsto (fun p : TierBudgets => p.tierBudget 0) funded atTop := tendsto_atTop.2 pennies
  have k : 2 < π := lt_trans (by norm_num) Real.pi_gt_three
  filter_upwards [h.eventually (jetOn_volumeCoordinates 10 k), pennies d⁻¹, lift_cell]
    with p rate pd lift
  refine ⟨fun x hx => .of_jet (by bill []) (fun k => rate k x hx),
    fun x hx => (rate 0 x hx).norm_le, fun x y hx hy => ?_,
    (closedBall_subset_closedBall (by bill [pd, hd])).trans hc⟩
  obtain ⟨i, hi⟩ := exists_add_period_mem_cell' hx
  obtain ⟨j, hj⟩ := exists_add_period_mem_cell' hy
  obtain ⟨k, hk⟩ := lift (_, _) ⟨hi, hj⟩
  simp only [volumeCoordinates_add_period] at hk
  refine ⟨j + k + -i, ?_⟩
  rw [← dist_add_right _ _ (period i), period_add, period_add, period_neg,
    show y + (period j + period k + -period i) + period i = y + period j + period k by abel]
  exact hk

open VortexWinding.Clasp Resonance

/-- Meridian units making $D circ$ an isometry at radius 1. -/
def meridian := diag 1 (2 * π) (2 * π)⁻¹

theorem meridian_isometry {x : R3} (hx : x 1 = 0) (h : R3) :
    ‖fderiv ℝ volumeCoordinates x (meridian h)‖ = ‖h‖ := by
  rw [fderiv_volumeCoordinates (by rw [hx]; exact neg_neg_of_pos Real.pi_pos), hx, jacR, radius_zero,
    mul_one, inv_inv, LinearIsometryEquiv.norm_map]
  refine congrArg _ ?_
  change diag 1 _ _ (diag _ _ _ h) = h
  apply vec_ext <;> simp only [diag_0, diag_1, diag_2, one_mul,
    inv_mul_cancel_left₀ (show 2 * π ≠ 0 by positivity),
    mul_inv_cancel_left₀ (show 2 * π ≠ 0 by positivity)]

/-! ### Bend

We want to deform the circle placement so that:

* it is **straight** on an angular window, with Cartesian $y$ equal to
  label $y+z$ (the carrier feature);
* it still factors over $x$ on the full solid torus, so the straightening
  is done by a plane map.

Rather than localize successive isotopies on angular sectors, here
is an explicit area-preserving plane **embedding**. How to invert
$y,z$ polar coordinates locally using just two simple triangular maps?
On a sector with $y > 0.2$, do

1. $(y,z) ↦ (s,t)=(z/y, y²/2)$;
2. $(s,t) ↦ (t/g'(s)-π+g(s), g(s))$ where $g(s)=\arctan(s)/(2π)$.

Indeed $t/g'(s)=π(y²+z²)$, giving the circular volume coordinate;
$g$ gives the angular coordinate on the sector, and is added into
the volume coordinate to get the desired shear. Both steps are
orientation-reversing, both cotangent lifts with fiber translations
and a coordinate swap. Thus it's easy also to define each globally
with determinant −1. Hence the composite goes straight into the
volume extension theorem on a convex domain of our choice. There
is no large-parameter cost here.
-/

namespace Bend

/-- Swapped cotangent lift with fiber translation; use with $h'>0$. -/
def swapLift (h k : ℝ → ℝ) (p : R3) : R3 :=
  vec (p 0) (p 2 / deriv h (p 1) + k (p 1)) (h (p 1))

theorem embedding {h k : ℝ → ℝ} (a : LocallyGevrey h)
    (pos : ∀ y, 0 < deriv h y) (b : LocallyGevrey k) :
    LocallyGevrey (swapLift h k) ∧ Function.Injective (swapLift h k) ∧
      ∀ p, (fderiv ℝ (swapLift h k) p).det = -1 := by
  have reg : LocallyGevrey (swapLift h k) := by
    intro p
    rw [gevreyAt_piLp]
    have u i := gevreyAt_id.piLp_apply (x := p) i
    intro i; fin_cases i
    · exact u _
    · exact ((u 2).div ((u 1).post (a _).deriv_right) (pos _).ne').add ((u 1).post (b _))
    · exact (u 1).post (a _)
  refine ⟨reg, fun p q e => ?_, fun p => ?_⟩
  · have he i := congrArg (fun z : R3 => z i) e
    have y : p 1 = q 1 := (strictMono_of_deriv_pos pos).injective (he 2)
    have h1 := he 1
    simp only [swapLift, vec_y, y, add_left_inj] at h1
    exact vec_ext (he 0) y ((div_left_inj' (pos _).ne').mp h1)
  · obtain ⟨x, y, z, rfl⟩ : ∃ x y z, vec x y z = p := ⟨_, _, _, vec_eta p⟩
    have u : DifferentiableAt ℝ (fun v => z / deriv h v + k v) y :=
      ((gevreyAt_const.div (a y).deriv_right (pos _).ne').add (b y)).differentiableAt
    rw [det_lines (reg.differentiable _)
      (hasDerivAt_vec (hasDerivAt_id' x) (hasDerivAt_const _ (z / deriv h y + k y))
        (hasDerivAt_const _ (h y)))
      (hasDerivAt_vec (hasDerivAt_const _ x) u.hasDerivAt (a.differentiable y).hasDerivAt)
      (hasDerivAt_vec (hasDerivAt_const _ x)
        (((hasDerivAt_id' z).div_const (deriv h y)).add_const (k y))
        (hasDerivAt_const _ (h y)))]
    simp [vol, (pos y).ne']

/-- Quadratic at the positive end; tangent extended to the left. -/
def f (y : ℝ) : ℝ :=
  (0.10 * y - 0.005) +
    Real.smoothTransition (10 * y - 1) * ((y - 0.10) ^ 2 / 2)

def g (s : ℝ) : ℝ := Real.arctan s / (2 * π)

theorem f_quadratic {y : ℝ} (hy : 0.2 < y) :
    f y = y ^ 2 / 2 ∧ deriv f y = y := by
  have e : f =ᶠ[𝓝 y] fun s => s ^ 2 / 2 := by
    filter_upwards [lt_mem_nhds hy] with s hs
    change 0.2 < s at hs
    rw [f, Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  refine ⟨e.self_of_nhds, ?_⟩
  rw [e.deriv_eq]
  simp

theorem g_deriv (s : ℝ) : deriv g s = (2 * π * (1 + s ^ 2))⁻¹ := by
  unfold g
  rw [deriv_div_const, Real.deriv_arctan]
  field_simp

theorem g_pos (s : ℝ) : 0 < deriv g s := by rw [g_deriv]; positivity

theorem gev_f : LocallyGevrey f := by
  intro y
  unfold f
  fun_prop

theorem gev_g : LocallyGevrey g := by
  intro y
  apply contDiffAt_gevreyAt
  exact (Real.contDiff_arctan.div_const _).contDiffAt

theorem f_pos (y : ℝ) : 0 < deriv f y := by
  suffices h : Monotone (fun s => f s - 0.10 * s) by
    have d := h.deriv_nonneg (x := y)
    rw [deriv_fun_sub (gev_f.differentiable y) (by fun_prop)] at d
    simp at d
    linarith
  intro a b hab
  simp only [f, show ∀ x u : ℝ, (x - 0.005) + u - x = -0.005 + u by intros; ring]
  apply add_le_add_right
  rcases le_total a 0.10 with ha | ha
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (by positivity)
  · apply mul_le_mul (Real.smoothTransition.monotone (by linarith)) _
      (by positivity) (Real.smoothTransition.nonneg _)
    gcongr

abbrev first := swapLift f (fun _ => 0)
abbrev second := swapLift g (fun s => -π + g s)

/-- Bent circular placement. -/
def straighten (p) := second (first (volumeCoordinates p))

theorem window {p} (hp : p ∈ region) (hz : |p 2| ≤ 0.05) :
    straighten p = vec (p 0) (p 1 + p 2) (p 2) := by
  let t := 2 * π * p 2
  have ht : |t| < π / 3 := by
    rw [show t = 2 * π * p 2 from rfl, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    bill [hz, Real.pi_pos]
  have hc : 1 / 2 < Real.cos t := by
    rw [← Real.cos_abs t, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by bill [Real.pi_pos, ht]⟩
      ⟨by positivity, by bill [Real.pi_pos]⟩ ht
  let y := volumeCoordinates p 1
  let z := volumeCoordinates p 2
  have hr := radius_pos (region_pi hp)
  have hs := radius_sq (region_pi hp)
  have hy : 0.2 < y := by
    have hp' : -0.75 < p 1 / π := by
      rw [lt_div_iff₀ Real.pi_pos]
      linarith only [(abs_le.mp hp.2).1, Real.pi_gt_three]
    have h : 1 / 2 < radius (p 1) :=
      (sq_lt_sq₀ (by norm_num) hr.le).mp (by linarith only [hp', hs])
    exact lt_of_lt_of_le (by norm_num)
      (mul_le_mul h.le hc.le (by norm_num) hr.le)
  have hz' : g (z / y) = p 2 := by
    have hz' : z / y = Real.tan t := by
      rw [Real.tan_eq_sin_div_cos]
      exact mul_div_mul_left _ _ hr.ne'
    have ht' : |t| < π / 2 := by bill [ht, Real.pi_pos]
    rw [g, hz', Real.arctan_tan (abs_lt.mp ht').1 (abs_lt.mp ht').2]
    exact mul_div_cancel_left₀ _ (by positivity)
  have hy' : f y / deriv g (z / y) - π = p 1 := by
    rw [g_deriv, (f_quadratic hy).1, div_inv_eq_mul]
    have : 0 < y := by bill [hy]
    convert! level_volumeCoordinates (region_pi hp) using 1
    change _ = π * (y ^ 2 + z ^ 2 - 1)
    field_simp
  let s := z / deriv f y + 0
  change vec (p 0) (f y / deriv g s + (-π + g s)) (g s) = _
  rw [show s = z / y by simp [s, (f_quadratic hy).2], ← add_assoc, ← sub_eq_add_neg, hz', hy']

theorem axis (p q : R3) (h : p 1 = q 1) (k : p 2 = q 2) :
    straighten p - straighten q = p - q := by
  apply vec_ext <;> simp [straighten, second, first, swapLift,
    volumeCoordinates_snd, volumeCoordinates_thd, h, k]

private theorem fixed :
    ∃ (F : Motion) (P : ℝ), Free F P ∧ ∀ x ∈ region, F 1 (volumeCoordinates x) = straighten x := by
  obtain ⟨D, hD⟩ := (compact_volumeCoordinates_image 10 2).isBounded.subset_closedBall 0
  obtain ⟨gev_first, inj_first, det_first⟩ :=
    embedding gev_f f_pos (k := fun _ => 0) (fun _ => gevreyAt_const)
  obtain ⟨gev_second, inj_second, det_second⟩ :=
    embedding gev_g g_pos (k := fun s => -π + g s) (fun _ => gevreyAt_const.add (gev_g _))
  have h : Ambient.Realizable (closedBall 0 D) univ (second ∘ first) :=
    Ambient.extend_convex (isCompact_closedBall ..) (convex_closedBall ..)
      isOpen_univ isPreconnected_univ (subset_univ _)
      (fun _ _ => (gev_first _).post (gev_second _)) (inj_second.comp inj_first).injOn
      (mapsTo_univ ..) (.of_forall fun x => by
        rw [det_fderiv_comp (gev_second.differentiable _) (gev_first.differentiable _),
          det_first, det_second, neg_mul_neg, one_mul])
  obtain ⟨F, m, g, ⟨S, k, -, s⟩, e⟩ := h
  obtain ⟨P, p⟩ := free_of_gev m g ⟨S, k, s⟩
  exact ⟨F, P, p, fun _ hx => e.self_of_nhdsSet (hD ⟨_, hx, rfl⟩)⟩

end Bend

/-- Available bend. -/
def Bends (p : TierBudgets) : Prop :=
  ∃ F : Motion, Free F (p.tierBudget 0) ∧ ∀ x ∈ region, F 1 (volumeCoordinates x) = Bend.straighten x

theorem bends : ∀ᶠ p in funded, Bends p := by
  obtain ⟨F, P, h, e⟩ := Bend.fixed
  exact (pennies P).mono fun _ hp => ⟨F, h.mono hp, e⟩

end VorticityPreparation.LayerGeneration.Layout

end

end OAI.MathematicalPhysics.NavierStokes
