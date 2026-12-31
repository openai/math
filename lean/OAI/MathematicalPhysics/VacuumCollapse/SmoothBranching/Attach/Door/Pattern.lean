module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Door-pattern compatibility

The echo symmetry gives a global speed bound in the Cartesian frame,
so the door pattern with sufficiently remote bend has spacelike cuts.
This property then transfers to drawings with a small time translation,
needing uniform convergence only on compact subsets off the puncture.

We also relate the *label* in a quiet-cap shape made with an effective
radial optical function to that appearing in the door marker.
The actual construction also uses a projection onto the zero level
of the marker; neither its radius nor the horizon section need then
be round.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door.Pattern

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions

open _root_.Filter _root_.Set Cyl
open scoped Topology Matrix.Norms.Elementwise

/-- Echo symmetry allows a uniformly gentle bend. -/
public theorem upright_eventually {g : Fabric} (hg : Cyl.Good g)
    (hc : ∀ x ∈ X, ContinuousAt (met g) x) {p : ℕ} (hp : 0 < p) (he : Echo p g) :
    ∀ᶠ B in atTop, Upright ⟨B, 0, 1⟩ (met g) := by
  have compact : IsCompact (met g '' X) := by
    have eq : met g '' X = met g '' band 0 (0 + shift p) := by
      refine Subset.antisymm ?_ (image_mono (band_subset_X ..))
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, hm⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr hp)
      exact ⟨_, hm, congrArg EAlg.mat (he.int_mul k x)⟩
    rw [eq]
    exact (isCompact_band ..).image_of_continuousOn fun x h =>
      (hc x (band_subset_X _ _ h)).continuousWithinAt
  obtain ⟨M, hM, spd⟩ := exists_uniform_speed compact (forall_mem_image.mpr hg)
  obtain ⟨K, _, hK⟩ := gentle M hM
  filter_upwards [eventually_gt_atTop (2 * 1 : ℝ), eventually_gt_atTop (K * 1)] with B hB hb
  have h : Pattern.Good ⟨B, 0, 1⟩ := ⟨zero_lt_one, by norm_num, hB⟩
  refine hK _ _ h hb hg fun x hx v hv => ?_
  obtain ⟨hv, pos⟩ := (hg _ (h.bend_ne hx)).causal_iff.mp hv
  have hh := subset_of_mem_nhdsSet spd (mem_image_of_mem _ (h.bend_ne hx)) v hv
  rw [abs_of_nonneg pos] at hh
  exact (norm_sp_le _).trans hh

variable {P : Pattern} {x : V 4} {ι : Type*} {l : Filter ι} {ℓ : ι → ℝ}

/-- Changing the seam time changes the defining functions by a constant. -/
public theorem UprightAt.reset {m : Mat 4 4} (h : P.UprightAt m x) (t : ℝ) :
    UprightAt { P with ℓ := t } m x := by
  have same (f : V 4 → ℝ) : grad (fun y => f y + (P.ℓ - t)) x = grad f x := by
    funext i
    rw [grad, pd, fderiv_add_const]
    rfl
  let Q := { P with ℓ := t }
  have e : (fun p => p 0 - Q.plus (sp p)) = fun p => p 0 - P.plus (sp p) + (P.ℓ - t) := by
    funext p
    simp only [Q, plus]
    abel
  have e' : (fun p => p 0 - Q.minus (sp p)) = fun p => p 0 - P.minus (sp p) + (P.ℓ - t) := by
    funext p
    simp only [Q, minus]
    abel
  rw [UprightAt, e, e', same, same]
  exact h

private theorem translate_back (t : ℝ) (hx : x ∈ bend { P with ℓ := t }) :
    x - tx (t - P.ℓ) 0 ∈ P.bend := by
  simp only [bend, slab, mem_inter_iff, mem_ofPred_eq, mem_Icc, sp_sub, sp_tx,
    sub_zero, Pi.sub_apply, tx_zero, plus, minus] at hx ⊢
  exact ⟨⟨by linarith only [hx.1.1], by linarith only [hx.1.2]⟩, hx.2⟩

public theorem Good.stable_offset (hP : P.Good) (hℓ : Tendsto ℓ l (𝓝 P.ℓ)) :
    ∀ᶠ i in l, Good { P with ℓ := ℓ i } := by
  filter_upwards [hℓ.abs.eventually (eventually_lt_nhds hP.small)] with i hi
  exact ⟨hP.pos, hi, hP.large⟩

/-- Stability with the seam time also moving. -/
public theorem Upright.stable {g : V 4 → Mat 4 4} {f : ι → V 4 → Mat 4 4}
    (h : P.Upright g) (hP : P.Good) (hs : ∀ x ∈ X, Sliced (g x))
    (hi : ∀ᶠ i in l, ∀ x ∈ X, Sliced (f i x))
    (ht : ∀ x ∈ X, Tendsto (Function.uncurry f) (l ×ˢ 𝓝 x) (𝓝 (g x)))
    (hℓ : Tendsto ℓ l (𝓝 P.ℓ)) :
    ∀ᶠ i in l, Upright { P with ℓ := ℓ i } (f i) := by
  let d (i : ι) : V 4 := tx (ℓ i - P.ℓ) 0
  have hd : Tendsto d l (𝓝 0) := by
    have c : Continuous (fun a => (tx (a - P.ℓ) 0 : V 4)) :=
      (continuous_id.sub continuous_const).tx continuous_const
    simpa only [sub_self, tx_zero_zero] using! (c.tendsto _).comp hℓ
  have hu : ∀ᶠ i in l, ∀ x ∈ P.bend, P.UprightAt (f i (x + d i)) (x + d i) := by
    apply hP.compact_bend.eventually_all
    intro x hx
    have hn := hP.bend_ne hx
    have t₂ : Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    have t : Tendsto (fun z => z.2 + d z.1) (l ×ˢ 𝓝 x) (𝓝 x) := by
      simpa only [add_zero] using! t₂.add (hd.comp tendsto_fst)
    refine UprightAt.eventually (h x hn hx.1) hP (hs _ hn) ?_
      ((ht x hn).comp (tendsto_fst.prodMk t)) t
    filter_upwards [tendsto_fst.eventually hi, t.eventually (eventually_ne_nhds hn)]
      with z hz hn'
    exact hz _ hn'
  filter_upwards [hP.stable_offset hℓ, hi, hu] with i hQ hf hu
  refine hQ.of_bend hf fun x hx => ?_
  have hx' := hu (x - d i) (translate_back _ hx)
  rw [sub_add_cancel] at hx'
  exact hx'.reset _

end

/-! ## Projecting to the cut -/

section

open Set Filter Real Cyl
open scoped ContDiff Topology

variable {P : Pattern} {r : Section} {y : V 3}

/-- Chamber point on the section (spatial coordinates). -/
@[expose] public def profile (r : Section) (y : V 3) := r (angle y) • angle y

/-- Move to the zero level of the marker along a radial line. -/
@[expose] public def project (P : Pattern) (r : Section) (y : V 3) :=
  P.Q • toDisk (profile r y)

private theorem profile_pos (hr : InBand r) (y : V 3) : 0 < r (angle y) :=
  lt_trans (by norm_num) (hr _ (rad_angle _)).1

private theorem rad_profile (hr : InBand r) (y : V 3) :
    rad (profile r y) = r (angle y) := by
  rw [profile, rad_smul, abs_of_pos (profile_pos hr _), rad_angle, mul_one]

public theorem profile_ne (hr : InBand r) (y : V 3) : profile r y ≠ 0 := by
  rw [← rad_pos_iff, rad_profile hr]
  exact profile_pos hr _

public theorem Good.angle_project (h : P.Good) (hr : InBand r) (y : V 3) :
    angle (P.project r y) = angle y := by
  rw [project, angle_smul h.Q_pos, toDisk, angle_smul (exp_pos _), profile,
    angle_smul (profile_pos hr _), angle_angle]

public theorem Good.marker_project (h : P.Good) (hr : InBand r) (y : V 3) :
    P.marker r (P.project r y) = 0 := by
  have e : P.project r y ≠ 0 :=
    smul_ne_zero h.Q_pos.ne' (toDisk_eq_zero.not.mpr (profile_ne hr _))
  rw [marker, ite_eq_right e, h.angle_project hr, project, inv_smul_smul₀ h.Q_pos.ne',
    ofDisk_toDisk, rad_profile hr, sub_self]

public theorem ne_of_nonneg (hm : 0 ≤ P.marker r y) : y ≠ 0 := by
  rintro rfl
  rw [marker_zero] at hm
  norm_num at hm

public theorem Good.project_eq (h : P.Good) (hm : P.marker r y = 0) :
    P.project r y = y := by
  rw [marker, ite_eq_right (ne_of_nonneg hm.ge), sub_eq_zero] at hm
  have a : angle (ofDisk (P.Q⁻¹ • y)) = angle y := by
    rw [ofDisk, angle_smul (exp_pos _), angle_smul (inv_pos.mpr h.Q_pos)]
  rw [project, profile, hm, ← a, rad_smul_angle, toDisk_ofDisk, smul_inv_smul₀ h.Q_pos.ne']

/-- Projection lands on the section in the chamber. -/
public theorem Good.project_toE (h : P.Good) (hr : InBand r) (y : V 3) :
    rad (P.project r y) < P.B ∧
    toE (tx P.Q (P.project r y)) = tx P.T (profile r y) := by
  have hy : 0.126 ≤ rad (profile r y) := by
    rw [rad_profile hr]
    exact le_trans (by norm_num) (hr _ (rad_angle y)).1.le
  obtain ⟨hb, he⟩ := h.plus_at hy
  rw [h.plus_inner hb.le] at he
  exact ⟨hb, (congrArg _ he.symm).trans (toE_ofE _)⟩

public theorem Good.marker_rescale (h : P.Good) {P₀ : Pattern} (h₀ : P₀.Good)
    (r : Section) (y : V 3) :
    P.marker r y = P₀.marker r (P₀.Q • P.Q⁻¹ • y) := by
  by_cases hy : y = 0
  · simp only [hy, smul_zero, marker_zero]
  have hn := smul_ne_zero h₀.Q_pos.ne' (smul_ne_zero (inv_ne_zero h.Q_pos.ne') hy)
  rw [marker, marker, ite_eq_right hy, ite_eq_right hn, angle_smul h₀.Q_pos, angle_smul (inv_pos.mpr h.Q_pos),
    inv_smul_smul₀ h₀.Q_pos.ne']

end

/-! ## Marker units in a triangular cap -/

open Set Filter Real Cyl Quiet Cartan
open scoped ContDiff Topology

variable {P : Pattern} {r : Section} {y : V 3} {a t : ℝ}

/-- Disk inversion as a function of radius. -/
private def ρ (t : ℝ) := exp (-log (8 * t) / 99) / 8

private theorem rho_disk (hy : y ≠ 0) : rad (ofDisk y) = ρ (rad y) := by
  have hp : 0 < 8 * rad y := mul_pos (by norm_num) (rad_pos_iff.mpr hy)
  have eq : -log (8 * rad y) / 99 = rD y + log (8 * rad y) := by unfold rD rI; ring
  rw [ofDisk, rad_smul, abs_of_pos (exp_pos _), ρ, eq, exp_add, exp_log hp]
  ring

private theorem cd_rho (ht : 0 < t) : ContDiffAt ℝ ∞ ρ t :=
  ((((contDiffAt_const.mul contDiffAt_id).log
    (mul_pos (by norm_num) ht).ne').neg).div_const 99).exp.div_const 8

private theorem rho_deriv (ht : 0 < t) : deriv ρ t < 0 := by
  have hp := ((hasDerivAt_id' t).const_mul 8).log (mul_pos (by norm_num) ht).ne'
  refine ((hp.neg.div_const 99).exp.div_const 8).deriv.trans_lt ?_
  apply div_neg_of_neg_of_pos _ (by norm_num)
  apply mul_neg_of_pos_of_neg (exp_pos _)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num)

private theorem anti_rho : StrictAntiOn ρ (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ hx => (cd_rho hx).continuousAt.continuousWithinAt)
    (fun _ hx => rho_deriv (interior_subset hx))

private def relabel (a t : ℝ) : ℝ :=
  if 0 < a + t then ρ a - ρ (a + t) else -1

private theorem relabel_nonneg (ha : 0 < a) :
    0 ≤ relabel a t ↔ 0 ≤ t := by
  by_cases h : 0 < a + t
  · rw [relabel, ite_eq_left h, sub_nonneg, anti_rho.le_iff_ge h ha]
    simp
  · rw [relabel, ite_eq_right h]
    exact iff_of_false (by norm_num) (fun ht => h (add_pos_of_pos_of_nonneg ha ht))

private theorem relabel_pos (ha : 0 < a) :
    0 < relabel a t ↔ 0 < t := by
  by_cases h : 0 < a + t
  · rw [relabel, ite_eq_left h, sub_pos, anti_rho.lt_iff_gt h ha]
    simp
  · rw [relabel, ite_eq_right h]
    exact iff_of_false (by norm_num) (fun ht => h (add_pos ha ht))

private theorem relabel_cd (h : 0 < a + t) :
    ContDiffAt ℝ ∞ (relabel a) t ∧ 0 < deriv (relabel a) t := by
  have e : relabel a =ᶠ[𝓝 t] fun s => ρ a - ρ (a + s) := by
    have c : Continuous (fun s => a + s) := continuous_const.add continuous_id
    exact (c.continuousAt.eventually (eventually_gt_nhds h)).mono fun _ hs => ite_eq_left hs
  constructor
  · exact (contDiffAt_const.sub ((cd_rho h).comp t
      (contDiffAt_const.add contDiffAt_id))).congr_of_eventuallyEq e
  · rw [e.deriv_eq, deriv_const_sub, deriv_comp_const_add]
    exact neg_pos.mpr (rho_deriv h)

/-- Agreement of a round cut of radius `a` with the chamber section. -/
@[expose] public def Round (r : Section) (a : ℝ) : Prop :=
  ∀ x, rad x = 1 → r x = rad (ofDisk (a • x))

private theorem marker_relabel (hq : P.Q = 1) (hr : Round r a) (ha : 0 < a) (y : V 3) :
    P.marker r y = relabel a (rad y - a) := by
  rw [relabel, add_sub_cancel]
  by_cases hy : y = 0
  · rw [hy, rad_zero, marker_zero, ite_eq_right (lt_irrefl _)]
  have hn : rad (a • angle y) = a := by
    rw [rad_smul, abs_of_pos ha, rad_angle, mul_one]
  rw [ite_eq_left (rad_pos_iff.mpr hy), marker, ite_eq_right hy, hq, inv_one, one_smul,
    hr _ (rad_angle y), rho_disk hy, rho_disk (rad_pos_iff.mp (hn.symm ▸ ha)), hn]

public theorem marker_nonneg (hq : P.Q = 1) (hr : Round r a) (ha : 0 < a) (y : V 3) :
    0 ≤ P.marker r y ↔ a ≤ rad y := by
  rw [marker_relabel hq hr ha y, relabel_nonneg ha, sub_nonneg]

variable {c : Cap} {K : Set (V 4)} {h : V 4 → ℝ}

private theorem relabel_grad {p : V 4} (hp : 0 < a + h p)
    (dh : ContDiffAt ℝ 2 h p) :
    Coord.gradUp c.g (relabel a ∘ h) p =
      deriv (relabel a) (h p) • Coord.gradUp c.g h p := by
  rw [Coord.gradUp, Coord.gradUp, ← Matrix.mulVec_smul]
  congr 1
  funext j
  have d := (relabel_cd hp).1.differentiableAt (by simp)
  rw [pd_comp d (dh.differentiableAt (by norm_num)), d.hasDerivAt.hasFDerivAt.fderiv]
  simp [mul_comm]

/-- Change the optical label of a triangular cap to marker units.
This lets us compare optical positions launched in the effective and actual metrics
using the same prescription. -/
public theorem future_round (hq : P.Q = 1) (hr : Round r a) (ha : 0 < a)
    (shape : FutureShape 2 c K h 0) (hh : ∀ p ∈ K, ContinuousAt h p)
    (bottom : ∀ y, h (tx 0 y) = rad y - a) :
    ∃ h', FutureShape 2 c K h' 0 ∧ (∀ p ∈ K, ContinuousAt h' p) ∧
      ∀ y, h' (tx 0 y) = P.marker r y := by
  have bot (y) : relabel a (h (tx 0 y)) = P.marker r y := by
    rw [bottom, marker_relabel hq hr ha]
  have hp {p} (hx : p ∈ K) : 0 < a + h p :=
    add_pos_of_pos_of_nonneg ha ((shape.local_iff hx).self_of_nhds.mp hx).2.2
  have le {p} : relabel a (h p) ≤ 0 → h p ≤ 0 := by
    rw [← not_lt, relabel_pos ha, not_lt]
    exact id
  refine ⟨relabel a ∘ h, ?_,
    fun _ hx => (relabel_cd (hp hx)).1.continuousAt.comp (hh _ hx), bot⟩
  refine ⟨shape.compact, ?_, shape.scri, shape.nonneg, ?_, ?_, ?_⟩
  · intro p hx
    simpa only [Function.comp_apply, relabel_nonneg ha] using shape.local_iff hx
  · intro p hx
    simpa only [Function.comp_apply, relabel_pos ha] using shape.outside hx
  · intro p hx ht
    have cont : ContinuousAt (fun q => a + h q) p := continuousAt_const.add (hh _ hx)
    filter_upwards [shape.optical hx (le ht), cont.eventually (eventually_gt_nhds (hp hx))]
      with q opt valid
    obtain ⟨cd, pos⟩ := relabel_cd valid
    refine ⟨(cd.of_le (by decide)).comp q opt.1, ?_⟩
    rw [Outflow, relabel_grad valid opt.1, bil_smul_smul, opt.2.2, mul_zero]
    exact ⟨mul_pos pos opt.2.1, rfl⟩
  · intro p hx ht he
    obtain ⟨hp₀, hn⟩ := shape.transverse hx (le ht) he
    rw [relabel_grad (hp hx) (shape.optical hx (le ht)).self_of_nhds.1, bil_smul_right]
    exact ⟨hp₀, mul_neg_of_pos_of_neg (relabel_cd (hp hx)).2 hn⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door.Pattern
