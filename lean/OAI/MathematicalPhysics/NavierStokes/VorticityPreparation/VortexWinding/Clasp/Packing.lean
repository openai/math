module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Clasp.Phase
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleBasic
public import OAI.Analysis.IncompressibleFlow.AmbientExtension.Shape


open OAI.Analysis.Calculus.Gevrey OAI.Analysis.IncompressibleFlow.AmbientExtension
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexWinding.Clasp

open Set Filter
open scoped Real Topology

/-! ## Packing a clasp -/

section

/-- Parameters for the packing in the room. One of two transverse
directions may be thin. -/
structure Packing (m : ℕ) (a b : ℝ) : Prop where
  pos_x : 0 < a
  pos_y : 0 < b
  small_x : a ≤ 0.00001
  small_y : b ≤ 0.00001
  thin : ∃ D : ℝ, Spacing D ∧ turns m * (100000 * min a b) < D

/-- Level after the final radial change. -/
def depth (z : ℝ) := π * (0.005 * (radial z ^ 2 - 1))

variable {x y z a b t : ℝ} {m : ℕ} {p q : R3}

@[fun_prop] theorem gAt_depth : GevreyAt depth z := by unfold depth; fun_prop

theorem Same.depth_eq (h : Same x y) : depth x = depth y := by
  unfold depth; rw [h.radial_eq]

@[simp] theorem depth_zero : depth 0 = 0 := by simp [depth]

theorem abs_depth (z) : |depth z| ≤ 0.02 := by
  have hs : |radial z ^ 2 - 1| ≤ 1 := by
    have := radial_mem z
    rw [abs_le]
    constructor
    · linarith [sq_nonneg (radial z)]
    · nlinarith [this.1, this.2]
  rw [depth, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num)]
  calc
    _ ≤ (4 : ℝ) * (0.005 * 1) := by gcongr; exact Real.pi_le_four
    _ = _ := by norm_num

theorem depth_neg (h : coord z ∈ active) : depth z ≤ -0.009 := by
  have hs : radial z ^ 2 ≤ 0.01 :=
    (pow_le_pow_left₀ (radial_pos z).le (scale_small h) 2).trans (by norm_num)
  have h' : 0.005 * (radial z ^ 2 - 1) ≤ -0.0049 := by linarith
  exact (mul_le_mul_of_nonneg_left h' Real.pi_pos.le).trans (by linarith [Real.two_le_pi])

theorem in_strip (h : depth z < 0) : coord z ∈ strip := by
  contrapose! h
  simp [depth, radial_one h]

theorem depth_separates (hx : coord x ∈ plateau) (hy : coord y ∈ plateau) :
    |coord x - coord y| ≤ 10000 * |depth x - depth y| := by
  have hs : radial x - radial y = 0.1 * (coord x - coord y) := by
    rw [radial, radial, scale_eq hx, scale_eq hy]
    ring
  have e : depth x - depth y =
      (π * (0.0005 * (radial x + radial y))) * (coord x - coord y) := by
    unfold depth
    linear_combination π * 0.005 * (radial x + radial y) * hs
  rw [e, abs_mul, ← mul_assoc]
  apply le_mul_of_one_le_left (abs_nonneg _)
  have hsum : 0.00005 ≤ 0.0005 * (radial x + radial y) := by
    linarith [(radial_mem x).1, (radial_mem y).1]
  linarith [(mul_le_mul Real.two_le_pi hsum (by norm_num) Real.pi_pos.le).trans (le_abs_self _)]

theorem coord_eq_abs (h : coord z ∈ strip) : coord z = |sn z| := by
  rw [← abs_coord, abs_of_nonneg (by linarith [h.1])]

theorem flatten_strip (h : coord z ∈ strip) (t) : flatten t z = -0.05 * sn z :=
  flatten_eq_height (by rw [← coord_eq_abs h]; linarith [h.1]) _

theorem common_branch (hx : coord x ∈ strip) (hy : coord y ∈ strip)
    (h : |sn x - sn y| ≤ 0.1) : ∃ σ, Branch σ x ∧ Branch σ y := by
  obtain ⟨σ, hx'⟩ := branch x
  obtain ⟨τ, hy'⟩ := branch y
  refine ⟨σ, hx', ?_⟩
  suffices σ = τ from this ▸ hy'
  rw [hx'.sn_eq, hy'.sn_eq, abs_le] at h
  rcases sign_cases hx'.sign with rfl | rfl <;>
    rcases sign_cases hy'.sign with rfl | rfl
  · rfl
  · linarith [hx.1, hy.1, h.2]
  · linarith [hx.1, hy.1, h.1]
  · rfl

theorem same_of_coord_eq {σ : ℝ} (hx : Branch σ x) (hy : Branch σ y)
    (h : coord x = coord y) : Same x y := by
  apply Same.of_trig
  · have hs : σ ≠ 0 := abs_pos.mp (by rw [hx.sign]; norm_num)
    apply mul_left_cancel₀ hs
    rw [← sq_eq_sq₀ hx.nonneg hy.nonneg, hx.cs_sq, hy.cs_sq, h]
  rw [hx.sn_eq, hy.sn_eq, h]

theorem Packing.same_active (P : Packing m a b)
    (ha : |flatten t x - flatten t y| ≤ 4 * a)
    (hb : |depth x - depth y| ≤ 4 * b)
    (h : Same (phase m x) (phase m y)) (hx : coord x ∈ active) : Same x y := by
  have hy : coord y ∈ strip := in_strip (by
    linarith only [P.small_y, depth_neg hx, (abs_le.mp hb).1])
  have hx' := active_strip hx
  rw [flatten_strip hx', flatten_strip hy, ← mul_sub, abs_mul, abs_neg,
    abs_of_pos (by norm_num)] at ha
  have hsn : |sn x - sn y| ≤ 0.01 := by linarith only [ha, P.small_x]
  have hc : |coord x - coord y| ≤ |sn x - sn y| := by
    rw [coord_eq_abs hx', coord_eq_abs hy]
    exact abs_abs_sub_abs_le_abs_sub ..
  have hpy : coord y ∈ plateau := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hc.trans hsn)
    exact ⟨by linarith only [hu, hx.1], by linarith only [hl, hx.2]⟩
  have hdist : |coord x - coord y| ≤ 100000 * min a b := by
    rcases min_choice a b with e | e
    · rw [e]
      linarith only [P.pos_x, hc, ha]
    · rw [e]
      linarith only [P.pos_y, hb, depth_separates (active_plateau hx) hpy]
  obtain ⟨σ, hσ, hτ⟩ := common_branch hx' hy (hsn.trans (by norm_num))
  apply same_of_coord_eq hσ hτ
  obtain ⟨D, hD, hsmall⟩ := P.thin
  refine hD.sep hx' hy ?_ ((mul_le_mul_of_nonneg_left hdist
    (Nat.cast_nonneg (turns m))).trans_lt hsmall)
  obtain ⟨xc, xs⟩ := hσ.phase_bend (strip_collar hx') m
  obtain ⟨yc, ys⟩ := hτ.phase_bend (strip_collar hy) m
  have hne : σ ≠ 0 := abs_pos.mp (by rw [hσ.sign]; norm_num)
  exact Same.of_trig (mul_left_cancel₀ hne (xc.symm.trans (h.cos.trans yc)))
    (mul_left_cancel₀ hne (xs.symm.trans (h.sin.trans ys)))

theorem Packing.separate (P : Packing m a b)
    (ha : |flatten t x - flatten t y| ≤ 4 * a)
    (hb : |depth x - depth y| ≤ 4 * b)
    (h : Same (phase m x) (phase m y)) : Same x y := by
  by_cases hx : coord x ∈ active
  · exact P.same_active ha hb h hx
  by_cases hy : coord y ∈ active
  · rw [abs_sub_comm] at ha hb
    exact (P.same_active ha hb h.symm hy).symm
  exact (off_active m hx).1.trans (h.trans (off_active m hy).1.symm)

def ribbon (m : ℕ) (a b t : ℝ) (p : R3) : R3 :=
  vec (a * p 0 + flatten t (slide m t (p 2)))
      (b * p 1 + depth (slide m t (p 2))) (phase m (slide m t (p 2)))

/-- A path of charts for the final packing. It reparametrizes the phase
to be linear and makes the transverse offset locally constant at zero. -/
def ribbonChart (m : ℕ) (a b t : ℝ) (p : R3) : R3 := volumeCoordinates (ribbon m a b t p)

theorem Packing.maps_ribbon (P : Packing m a b) (ht : t ∈ Icc (0 : ℝ) 1) (hp : p ∈ tube 2 2) :
    ribbon m a b t p ∈ tube (1 / 2) (1 / 2) := by
  have hf : |flatten t (slide m t (p 2))| ≤ 0.05 :=
    abs_flatten ht _
  constructor
  · rw [ribbon, vec_x]
    refine (abs_add_le ..).trans_lt ?_
    rw [abs_mul, abs_of_pos P.pos_x]
    exact lt_of_le_of_lt (add_le_add (mul_le_mul P.small_x hp.1.le (abs_nonneg _) (by norm_num))
      hf) (by norm_num)
  · rw [ribbon, vec_y]
    refine (abs_add_le ..).trans_lt ?_
    rw [abs_mul, abs_of_pos P.pos_y]
    exact lt_of_le_of_lt (add_le_add (mul_le_mul P.small_y hp.2.le (abs_nonneg _) (by norm_num))
      (abs_depth _)) (by norm_num)

theorem Packing.ribbon_level (P : Packing m a b) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ tube 2 2) : -π < ribbon m a b t p 1 :=
  tube_radius (by linarith [Real.two_le_pi]) (P.maps_ribbon ht hp)

private theorem gap {w : ℝ} (hx : |x| < 2) (hy : |y| < 2) (ha : 0 < a)
    (he : a * x + z = a * y + w) : |z - w| ≤ 4 * a := by
  rw [show z - w = (y - x) * a by linarith, abs_mul, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) ha.le

theorem Same.slide_map (h : Same x y) (m t) : Same (slide m t x) (slide m t y) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, slide_shift ..⟩

theorem ribbon_rel (h : Rel p q) (m a b t) : Rel (ribbon m a b t p) (ribbon m a b t q) := by
  obtain ⟨hx, hy, hz⟩ := rel_iff.mp h
  have hs := Same.slide_map hz m t
  simp only [rel_iff, ribbon, vec_x, vec_y, vec_z, hx, hy, hs.depth_eq, hs.flatten_eq, true_and]
  exact hs.phase_eq m

theorem ribbonChart_eq (h : Rel p q) (m a b t) :
    ribbonChart m a b t p = ribbonChart m a b t q := by
  obtain ⟨k, e⟩ := ribbon_rel h m a b t
  rw [ribbonChart, ribbonChart, e, volumeCoordinates_add_period]

theorem Packing.ribbon_inj (P : Packing m a b) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ tube 2 2) (hq : q ∈ tube 2 2)
    (e : ribbonChart m a b t p = ribbonChart m a b t q) : Rel p q := by
  rw [ribbonChart, ribbonChart, volumeCoordinates_eq_volumeCoordinates (P.ribbon_level ht hp)
    (P.ribbon_level ht hq), rel_iff] at e
  simp only [ribbon, vec_x, vec_y, vec_z] at e
  obtain ⟨hx, hy, hz⟩ := e
  have hs := P.separate (gap hp.1 hq.1 P.pos_x hx) (gap hp.2 hq.2 P.pos_y hy) hz
  rw [hs.flatten_eq] at hx
  rw [hs.depth_eq] at hy
  exact rel_iff.mpr ⟨mul_left_cancel₀ P.pos_x.ne' (add_right_cancel hx),
    mul_left_cancel₀ P.pos_y.ne' (add_right_cancel hy), (same_slide m ht).mp hs⟩

theorem Packing.ribbon_rail (P : Packing m a b) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ tube 2 2) :
    ribbonChart m a b t p ∈ rail ↔ volumeCoordinates p ∈ rail := by
  rw [ribbonChart, volumeCoordinates_mem_rail (P.ribbon_level ht hp),
    volumeCoordinates_mem_rail (tube_radius Real.two_le_pi hp)]
  simp only [ribbon, vec_y, vec_z]
  have h : (∃ k : ℤ, p 2 = k) ↔ Same 0 (slide m t (p 2)) := by
    simpa [Same] using (same_slide (x := 0) (y := p 2) m ht).symm
  rw [h]
  by_cases hs : Same 0 (slide m t (p 2))
  · have he : ∃ k : ℤ, phase m (slide m t (p 2)) = k := by
      simpa [Same] using hs.phase_eq m
    simp only [← hs.depth_eq, depth_zero, add_zero, he, hs,
      and_true, mul_eq_zero, P.pos_y.ne', false_or]
  simp only [hs, and_false, iff_false]
  rintro ⟨hy, hz⟩
  have hp' : Same 0 (phase m (slide m t (p 2))) := by simpa [Same] using hz
  have ho : coord (slide m t (p 2)) ∉ active := by
    intro h
    linarith only [hy, depth_neg h,
      mul_le_mul_of_nonneg_left (abs_lt.mp hp.2).2.le P.pos_y.le, P.small_y]
  exact hs (hp'.trans (off_active m ho).1.symm)

@[fun_prop] theorem gAt_ribbon
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : E → ℝ} {q : E → R3} {x : E} (ht : GevreyAt t x) (hq : GevreyAt q x) :
    GevreyAt (fun y => ribbon m a b (t y) (q y)) x := by unfold ribbon; fun_prop

theorem Packing.ribbon_joint (P : Packing m a b) :
    GevreyOn (Function.uncurry (ribbonChart m a b)) (Icc 0 1 ×ˢ tube 2 2) :=
  fun _ h => (gAt_ribbon gevreyAt_fst gevreyAt_snd).post
    (gAt_volumeCoordinates (P.ribbon_level h.1 h.2))

theorem det_ribbon (p) :
    (fderiv ℝ (ribbon m a b t) p).det =
      a * b * (deriv (phase m) (slide m t (p 2)) * deriv (slide m t) (p 2)) := by
  have hf : GevreyAt (ribbon m a b t) p := gAt_ribbon gevreyAt_const gevreyAt_id
  have ds := (gAt_slide (z := id) (t := fun _ => t) (x := p 2) m
    gevreyAt_const gevreyAt_id).differentiableAt.hasDerivAt
  rw [det_horizontal _ (fun v => vec (a * v 0) (b * v 1) 0) _
    (vertical_eq hf ((gAt_phase m).differentiableAt.hasDerivAt.comp _ ds) (fun _ => rfl))
    (fun v hv => along_affine hf (.of_forall fun t => by
      apply vec_ext <;> simp [ribbon, hv] <;> ring))]
  simp [ax]

theorem Packing.ribbon_chart (P : Packing m a b) (ht : t ∈ Icc (0 : ℝ) 1) :
    TubeChart 2 2 (ribbonChart m a b t) where
  gev p hp := (gAt_ribbon gevreyAt_const gevreyAt_id).post
    (gAt_volumeCoordinates (P.ribbon_level ht hp))
  det p hp := by
    have hd : GevreyAt (ribbon m a b t) p := gAt_ribbon gevreyAt_const gevreyAt_id
    change 0 < Ambient.detD (volumeCoordinates ∘ _) p
    rw [Ambient.detD_comp (gAt_volumeCoordinates (P.ribbon_level ht hp)) hd,
      Ambient.detD, Ambient.detD,
      det_volumeCoordinates (P.ribbon_level ht hp), one_mul, det_ribbon]
    exact mul_pos (mul_pos P.pos_x P.pos_y)
      (mul_pos (deriv_phase_pos ..) (deriv_slide_pos m ht _))
  eq _ hp _ hq := ⟨P.ribbon_inj ht hp hq, fun h => ribbonChart_eq h ..⟩

theorem ribbon_start (m a b p) :
    ribbon m a b 0 p =
      vec (a * p 0 + height (p 2)) (b * p 1 + depth (p 2)) (phase m (p 2)) := by
  simp [ribbon, slide]

def offset (m : ℕ) (z : ℝ) : R2 :=
  !₂[flatten 1 (straighten m z), depth (straighten m z)]

theorem gev_offset (m) : LocallyGevrey (offset m) := by
  intro z; unfold offset; fun_prop

theorem periodic_offset (m) : Function.Periodic (offset m) 1 := by
  intro x
  have h : Same (straighten m x) (straighten m (x + 1)) :=
    ⟨1, by simpa using straighten_shift m x 1⟩
  rw [offset, offset, h.flatten_eq, h.depth_eq]

theorem eventually_offset (m) : ∀ᶠ z in 𝓝 (0 : ℝ), offset m z = 0 := by
  have h := (gAt_straighten m (x := 0)).continuousAt
  rw [ContinuousAt, straighten_zero] at h
  filter_upwards [h.eventually eventually_flatten, h.eventually eventually_radial] with z hx hy
  ext i; fin_cases i <;> simp [offset, hx, depth, hy]

theorem norm_offset (m z) : ‖offset m z‖ ≤ 0.1 := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have hx : |flatten 1 (straighten m z)| ≤ 0.05 :=
    abs_flatten (right_mem_Icc.mpr zero_le_one) _
  simp [Fin.sum_univ_succ, offset]
  obtain ⟨hl, hu⟩ := abs_le.mp (abs_depth (straighten m z))
  linarith [sq_le_sq' hl hu, sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2]

theorem slope_offset : ∃ B, ∀ m z, ‖deriv (offset m) z‖ ≤ B * turns m := by
  let f (y : ℝ) : R2 := !₂[flatten 1 y, depth y]
  have hf : LocallyGevrey f := by intro y; unfold f; fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.contDiff.continuous_deriv (by simp)).continuousOn
  have bound (y : ℝ) : ‖deriv f y‖ ≤ B := by
    have he : (fun x => f (x + ⌊y⌋)) = f := by
      funext x
      have h : Same x (x + ⌊y⌋) := ⟨_, rfl⟩
      unfold f; rw [h.flatten_eq, h.depth_eq]
    rw [← Int.fract_add_floor y, ← deriv_comp_add_const, he]
    exact hB _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨B, fun m z => ?_⟩
  change ‖deriv (f ∘ straighten m) z‖ ≤ _
  rw [((hf _).differentiableAt.hasDerivAt.scomp z
    (gAt_straighten m).differentiableAt.hasDerivAt).deriv, norm_smul,
    Real.norm_of_nonneg (deriv_straighten_pos ..).le, mul_comm B]
  exact mul_le_mul (deriv_straighten_upper ..) (bound _) (norm_nonneg _) (by positivity)

theorem ribbon_end {d e : ℕ} (h : d * e = turns m) (b : ℝ) (p) :
    ribbon m (1 / (b * d)) (1 / (b * e)) 1 p = coil b d e (offset m) p := by
  unfold ribbon coil offset
  apply vec_ext <;> simp [slide, ← h] <;> ring

end

/-! ## Coordinates for the spanning disk -/

open Ambient

variable {p q : R3} {f : R3 → R3} {a b : ℝ}

def rho (p : R3) := p 1 ^ 2 + p 2 ^ 2

def flat : Set R3 := {p | p 0 = 0 ∧ rho p ≤ 1}

def axis : Set R3 := {p | p 1 = 0 ∧ p 2 = 0}

def box (a b : ℝ) : Set R3 := {p | |p 0| ≤ a ∧ rho p ≤ b}

@[fun_prop] theorem continuous_rho : Continuous rho := by unfold rho; fun_prop

@[fun_prop] theorem gAt_rho : GevreyAt rho p := by unfold rho; fun_prop

theorem rho_nonneg (p) : 0 ≤ rho p := by unfold rho; positivity

theorem rho_le_of_coord {p : R3} (ha : |p 1| ≤ a) (hb : |p 2| ≤ b) :
    rho p ≤ a ^ 2 + b ^ 2 :=
  add_le_add (sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2)
    (sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2)

theorem coord_le_of_rho (ha : 0 ≤ a) (h : rho p ≤ a ^ 2) :
    |p 1| ≤ a ∧ |p 2| ≤ a := by
  constructor
  · apply le_of_sq_le_sq _ ha
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
  · apply le_of_sq_le_sq _ ha
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h

theorem level_eq (p) : level p = π * (rho p - 1) := rfl

theorem isCompact_box : IsCompact (box a b) := by
  refine (isCompact_closedBall (0 : R3) (√(a ^ 2 + b))).of_isClosed_subset
    ((isClosed_le (by fun_prop : Continuous fun p : R3 => |p 0|) continuous_const).inter
      (isClosed_le continuous_rho continuous_const)) (fun p hp => ?_)
  rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  simpa [Fin.sum_univ_succ, rho] using
    add_le_add (sq_le_sq' (abs_le.mp hp.1).1 (abs_le.mp hp.1).2) hp.2

theorem isCompact_flat : IsCompact flat := by
  have : flat = box 0 1 := by ext; simp [flat, box]
  rw [this]
  exact isCompact_box

theorem mem_axis : p ∈ axis ↔ p 1 = 0 ∧ p 2 = 0 := Iff.rfl

theorem rho_zero : rho p = 0 ↔ p ∈ axis := by
  rw [rho, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [mem_axis]

theorem rho_rail (h : p ∈ rail) : rho p = 1 := by simp [rho, h.1, h.2]

def core (z : ℝ) : R3 := vec 0 0 z

theorem volumeCoordinates_core (z) : volumeCoordinates
    (core z) = v z := by simp [core, volumeCoordinates_repr]

theorem rho_v (z) : rho (v z) = 1 := unit z

def pole (x : ℝ) := vec x 1 0

theorem pole_rail (x) : pole x ∈ rail := ⟨rfl, rfl⟩

theorem eq_pole (h : p ∈ rail) : p = pole (p 0) := vec_ext rfl h.1 h.2

/-- Global ambient diffeomorphism preserving the access rail. -/
structure Good (f : R3 → R3) : Prop extends IsDiff f where
  rail_iff : ∀ p, f p ∈ rail ↔ p ∈ rail

theorem Good.comp {g} (hg : Good g) (hf : Good f) : Good (g ∘ f) where
  toIsDiff := hg.toIsDiff.comp hf.toIsDiff
  rail_iff p := (hg.rail_iff _).trans (hf.rail_iff p)

theorem Good.fixed (hf : IsDiff f) (hr : ∀ p ∈ rail, f p = p) : Good f := by
  refine ⟨hf, fun p => ⟨fun h => ?_, fun h => (hr _ h).symm ▸ h⟩⟩
  rwa [hf.bij.injective (hr _ h)] at h

/-- Plane-to-plane minor upper triangular with positive diagonal. -/
structure PlaneJet (f : R3 → R3) (p : R3) : Prop where
  pos_u : 0 < fderiv ℝ f p (vec 0 1 0) 1
  pos_v : 0 < fderiv ℝ f p (vec 0 0 1) 2
  zero : fderiv ℝ f p (vec 0 1 0) 2 = 0

theorem PlaneJet.jac_pos (h : PlaneJet f p) (h0 : ∀ d, fderiv ℝ f p d 0 = d 0) :
    0 < detD f p := by
  rw [detD, det_cols, vol, h.zero]
  simp [h0, ax]
  exact mul_pos h.pos_u h.pos_v

/-- Points of the spanning disk carried to the axis. -/
def hits (f : R3 → R3) := flat ∩ f ⁻¹' axis

/-- Common data before and after a local adjustment near each crossing. -/
structure Span (f : R3 → R3) (δ : ℝ) : Prop extends Good f where
  core_away : ∀ z, 0.05 ^ 2 ≤ rho (f (v z))
  bounds : ∀ p ∈ flat, |f p 0| < 1 / 2 ∧ rho (f p) < 25
  inside : ∀ p ∈ hits f, rho p ≤ 0.97 ^ 2
  δ_pos : 0 < δ
  sep : ∀ ⦃p⦄, p ∈ hits f → ∀ ⦃q⦄, q ∈ hits f → p ≠ q →
    δ ≤ |p 2 - q 2| ∧ δ ≤ |f p 0 - f q 0|

variable {δ : ℝ}

theorem Span.finite (h : Span f δ) : (hits f).Finite := by
  have hc : IsClosed axis := by
    rw [show axis = {p | rho p = 0} by ext; exact rho_zero.symm]
    exact isClosed_eq continuous_rho continuous_const
  apply (isCompact_flat.inter_right (hc.preimage h.gev.continuous)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro p hp
  refine ⟨{q | |p 2 - q 2| < δ}, isOpen_lt (by fun_prop) continuous_const, ?_⟩
  ext q
  constructor
  · rintro ⟨hg : |p 2 - q 2| < δ, hq⟩
    change q = p
    by_contra hn
    exact hg.not_ge (h.sep hp hq (Ne.symm hn)).1
  · rintro rfl
    exact ⟨by simpa using h.δ_pos, hp⟩

def Transverse (f : R3 → R3) : Prop := ∀ p ∈ hits f, PlaneJet f p

def Straight (f : R3 → R3) : Prop :=
  ∀ p ∈ hits f, ∀ᶠ q in 𝓝 p, f q = q - p + f p

end VorticityPreparation.VortexWinding.Clasp

end

end OAI.MathematicalPhysics.NavierStokes
