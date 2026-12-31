module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelNewsSide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse

/-!
# Slowly announcing the new frame

For one end, the metric model holds after a
Lorentz change and a sublinear gauge correction. To meet the Wide
neighborhood conclusion as well we need *uniform* decay at the
slightly lower rate appropriate to that topology. This file seeds
the new marking by an adjusted chart, agreeing with the model chart
sufficiently far out (depending freely on this solution), inserted
into the family at two scales. The Lorentz change is cut off at a
scale set by the size of the change itself; this doesn't happen
arbitrarily far out, or it would show up in the Wide norm!
The sublinear correction, in contrast, is cut off at arbitrarily
large distances: diagonal so its cost is uniform through all orders.

Also some basic tools for zooms in the asymptotically flat end. We
construct the analyzer and its ambient extension, then control
readout of data in analyzed charts, before any actual re-marking
of a development (which comes later).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Mark

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions

section
open Ultra.Extensions

open _root_.Filter _root_.Set Ultra
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed

/-! ## Hyper helpers -/

variable {u v d : Hy ℝ} {s t : ℝ}

structure Scale (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  tiny : d ≺ 1

namespace Scale
variable (h : Scale d)
include h

lemma near : Near (𝓝 0) d := near_zero_iff.mpr h.tiny

lemma nz : Ev (d ≠ 0) := h.pos.mono ne_of_gt

lemma rpow (ht : 0 < t) : Scale (d ^ t) where
  pos := h.pos.mono (Real.rpow_pos_of_pos · t)
  tiny := by
    apply near_zero_iff.mp
    exact h.near.tendsto.rpow_const_nhds_zero ht

lemma rpow_lt (hst : s < t) : d ^ t ≺ d ^ s := by
  have hs : Ev (d ^ s ≠ 0) := h.pos.mono fun hp => (Real.rpow_pos_of_pos hp _).ne'
  calc
    _ ≐ d ^ (t - s) * d ^ s := .of_ev_eq (h.pos.mono fun hp => by
      rw [← Real.rpow_add hp, sub_add_cancel])
    _ ≺ 1 * d ^ s := (h.rpow (sub_pos.mpr hst)).tiny.mul_bound .rfl hs
    _ ≐ d ^ s := .of_ev_eq (.of_forall (one_mul _))

lemma rpow_gt (hs : s < 1) : d ≺ d ^ s := by
  simpa only [Real.rpow_one] using h.rpow_lt hs

end Scale

lemma div_bnd (h : u ≲ v) : u / v ≲ 1 := by
  obtain ⟨c, hc, hu⟩ := h
  apply bound_one_iff.mpr
  refine ⟨c, hu.mono fun h => ?_⟩
  rw [abs_div]
  by_cases hv : v = 0
  · simpa only [hv, abs_zero, div_zero] using hc.le
  exact (div_le_iff₀ (abs_pos.mpr hv)).mpr h

lemma div_tiny (h : u ≺ v) : Near (𝓝 0) (u / v) := by
  apply near_zero_iff.mpr
  calc
    _ ≐ u * v⁻¹ := .of_ev_eq (.of_forall (div_eq_mul_inv ..))
    _ ≺ v * v⁻¹ := h.mul_bound .rfl (h.nz.mono inv_ne_zero)
    _ ≐ 1 := .of_ev_eq (h.nz.mono mul_inv_cancel₀)

lemma strict_lt (h : u ≺ v) (hv : Ev (0 < v)) : Ev (u < v) := by
  filter_upwards [h.lt, hv] with i h hv
  exact (le_abs_self _).trans_lt (h.trans_eq (abs_of_pos hv))

lemma near_bnd (h : Near (𝓝 t) u) : u ≲ 1 := by
  obtain ⟨c, -, hc⟩ := h.bounded
  exact bound_one_iff.mpr ⟨c, hc.mono fun h => h.le⟩

lemma near_same (h : Near (𝓝 t) u) (ht : t ≠ 0) : u ≐ 1 :=
  ⟨near_bnd h, not_not.mp fun hn => ht (h.unique (near_zero_iff.mpr hn))⟩

lemma shadow (h : u ≲ 1) : ∃ t, Near (𝓝 t) u :=
  (bound_one_iff.mp h).elim fun _ hc => exists_near_of_norm_le hc

lemma spatial_shadow {x : Hy (V 3)} (h : rad x ≐ 1) :
    ∃ y, Near (𝓝 y) x ∧ y ≠ 0 := by
  obtain ⟨c, hc⟩ := bound_one_iff.mp h.1
  obtain ⟨y, -, hy⟩ := (isCompact_rad_le c).exists_near (x := x)
    (hc.mono fun h => (le_abs_self _).trans h)
  refine ⟨y, hy, ?_⟩
  rintro rfl
  have hr := hy.map_nhds continuous_rad.continuousAt
  rw [rad_zero] at hr
  exact near_zero_iff.mp hr h.2

variable {E : Type*} [NormedAddCommGroup E]

lemma add_tiny {x y : Hy E} {w : E} (h : Near (𝓝 w) y)
    (hxy : ‖x - y‖ ≺ 1) : Near (𝓝 w) x := by
  apply h.trans_dist
  apply near_zero_iff.mpr
  refine SameOrder.bound (y := ‖x - y‖) ?_ |>.trans_strict hxy
  exact .of_ev_eq (.of_forall (by intro; rw [dist_comm, dist_eq_norm]))

variable [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev J (u : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  AllJetAt .base u f x

variable {f : Hy (E → F)} {z : Hy E}

lemma loosen (h : J u f z) (hv : u ≲ v) : J v f z :=
  h.mono (Budget.bound_base.mpr hv)

lemma one_cost (h : J (1 * u) f z) : J u f z :=
  loosen h (.of_ev_eq (.of_forall (one_mul _)))

lemma cost_one (h : J (u * 1) f z) : J u f z :=
  loosen h (.of_ev_eq (.of_forall (mul_one _)))

lemma j_val (h : J u f z) : ‖f z‖ ≲ u := Budget.bound_base.mp h.val

lemma j_const {w : Hy F} (h : ‖w‖ ≲ u) : J u (fun _ => w) z :=
  .const (Budget.bound_base.mpr h)

lemma j_fixed (w : F) : J 1 (fun _ => w) z := j_const (.const _)

lemma j_id {w : E} (hz : Near (𝓝 w) z) : J 1 id z :=
  .of_near contDiffAt_id hz

def mv : Mat 4 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  (matCL 4 4).toContinuousLinearMap

lemma j_mv {B : Hy (Mat 4 4)} {w : Hy (E → V 4)}
    (h : ‖B‖ ≲ u) (hw : J v w z) :
    J (u * v) (fun X => B *ᵥ w X) z :=
  .bilinear mv (j_const h) hw

/-! ## Tilted analyzer and zooms -/

abbrev Map4 := V 4 → V 4

abbrev iota (x : V 3) : V 4 := tx 0 x

def R (X : V 4) : ℝ := rad (sp X)

def focus (d : ℝ) (T : Map4) : Map4 :=
  fun X => d • T (d⁻¹ • X)

lemma iota_smul (a : ℝ) (x : V 3) : iota (a • x) = a • iota x := by
  rw [iota, iota, ← tx_smul, mul_zero]

lemma cd_iota : ContDiff ℝ ∞ iota :=
  contDiff_const.tx contDiff_id

lemma R_iota (x : V 3) : R (iota x) = rad x :=
  congrArg rad (sp_tx ..)

lemma R_smul (a : ℝ) (X : V 4) : R (a • X) = |a| * R X := by
  rw [R, sp_smul, rad_smul]
  rfl

lemma R_big {a : ℝ} (ha : 0 < a) (X : V 4) :
    R (a⁻¹ • X) = a⁻¹ * R X := by
  rw [R_smul, abs_of_pos (inv_pos.mpr ha)]

lemma cR : Continuous R := continuous_rad.comp continuous_sp

lemma cdR {X : V 4} (hx : 0 < R X) : ContDiffAt ℝ ∞ R X :=
  (contDiffAt_rad (rad_pos_iff.mp hx)).comp _ contDiff_sp.contDiffAt

/-- Input: pointwise through all orders, ultimately at infinity,
not uniformly over the family. -/
def Decline (W : Map4) : Prop :=
  ∀ {d : Hy ℝ} {x : Hy (V 3)}, Scale d → rad x ≐ 1 →
    J (d ^ (0.62 : ℝ)) (focus d W - id) (iota x) ∧
      Ev (ContDiffAt ℝ ∞ W (d⁻¹ • iota x))

/-- Output: adjusting uniformly well. This is a chart requirement
only along the marking, not on an open cone. -/
structure Tilt (α : Hy ℝ) (B : Hy (Mat 4 4)) (T : Hy Map4) : Prop where
  scale : Scale α
  near : Near (𝓝 1) B
  core : Ev (∀ X, α * R X < 1 → T X = X)
  tail {d : Hy ℝ} {x : Hy (V 3)} : Scale d → rad x ≐ 1 →
    J (d ^ (0.61 : ℝ)) (fun X => focus d T X - B *ᵥ X) (iota x) ∧
      Ev (ContDiffAt ℝ ∞ T (d⁻¹ • iota x))

variable {α β : Hy ℝ} {x : Hy (V 3)}

lemma Tilt.identity (h : Scale α) : Tilt α 1 id where
  scale := h
  near := .const _
  core := .of_forall fun _ _ => rfl
  tail hd _ := by
    refine ⟨AllJetAt.zero.congr ?_, .of_forall contDiffAt_id⟩
    filter_upwards [hd.nz] with i hi
    apply Eventually.of_forall
    intro X
    dsimp only
    rw [focus, id_eq, smul_inv_smul₀ hi, Matrix.one_mulVec, sub_self]

/-! ## Diagonal

For each hyper-order m find a hyper-small radius such that we meet
the target peak zoom cost .61, even through order m and across all
marked points on the m'th annulus, on all smaller scales. When m
is unlimited this covers everything needed at once, below (say)
a much smaller cutoff scale β. -/

namespace Diagonal

def Test (W : Map4) (m : ℕ) (d : ℝ) : Prop :=
  ∀ x : V 3, 1 / (m + 1 : ℝ) ≤ rad x → rad x ≤ m + 1 →
    (ContDiffAt ℝ m (focus d W - id) (iota x) ∧
      jnorm m (focus d W - id) (iota x) ≤ d ^ (0.61 : ℝ)) ∧
    ContDiffAt ℝ ∞ W (d⁻¹ • iota x)

lemma test {W : Map4} (h : Decline W) (m : ℕ) :
    ∃ r > 0, ∀ d ∈ Ioo 0 r, Test W m d := by
  suffices he : ∀ᶠ d in 𝓝[>] (0 : ℝ), Test W m d by
    obtain ⟨r, hr, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
    exact ⟨r, hr, fun _ hd => ht hd⟩
  refine eventually_iff_near.mpr fun d hd =>
    ev_forall.mpr fun x => ev_imp.mpr fun lo => ev_imp.mpr fun hi => ?_
  have lo' := near_same (.const (1 / (m + 1 : ℝ))) (by positivity)
  have hx : rad x ≐ 1 := ⟨
    (Bound.of_le (.of_forall (rad_nonneg _)) hi).trans (.const _),
    lo'.2.trans (.of_le (ev_const.mpr (by positivity)) lo)⟩
  have sc : Scale d := ⟨hd.mem_of_within, near_zero_iff.mp hd.of_within⟩
  obtain ⟨hj, hc⟩ := h sc hx
  have hb := (Budget.bound_base.mp (hj m).bound).trans_strict
    (sc.rpow_lt (s := 0.61) (by norm_num))
  exact ((hj m).cd.and ((strict_lt hb (sc.rpow (by norm_num)).pos).mono le_of_lt)).and hc

lemma pack {W : Hy Map4} (hw : Ev (Decline W)) (ha : Scale α) :
    ∃ β : Hy ℝ, Scale β ∧ ∀ {d : Hy ℝ} {x : Hy (V 3)},
      Scale d → d ≲ β → rad x ≐ 1 →
      J (d ^ (0.61 : ℝ)) (focus d W - id) (iota x) ∧
        Ev (ContDiffAt ℝ ∞ W (d⁻¹ • iota x)) := by
  let m : Hy ℕ := UIdx.index
  obtain ⟨r, hr⟩ := ev_exists.mp (hw.mono fun h => test h m)
  let s : Hy ℝ := min 1 r
  have ps : Ev (0 < s) := hr.left.mono fun p => lt_min one_pos p
  have sm : α * s ≺ s := by
    simpa only [one_mul] using ha.tiny.mul_bound .rfl (ps.mono ne_of_gt)
  refine ⟨α * s, ⟨(ha.pos.and ps).mono fun h => mul_pos h.1 h.2,
    sm.trans_bound (.of_le (ps.mono le_of_lt) (.of_forall (min_le_left ..)))⟩, ?_⟩
  intro d x hd hdb hx
  have lt := strict_lt (hdb.trans_strict sm) ps
  obtain ⟨y, hy, hy0⟩ := spatial_shadow hx
  have yr := hy.map_nhds continuous_rad.continuousAt
  have hm : Near atTop (id ((m : ℝ) + 1)) :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp (near_atTop.mpr ev_index).tendsto)
  have mn : Near (𝓝 0) (1 / ((m : ℝ) + 1)) :=
    tendsto_const_nhds.div_atTop hm.tendsto
  have both : Ev ((ContDiffAt ℝ m (focus d W - id) (iota x) ∧
      jnorm m (focus d W - id) (iota x) ≤ d ^ (0.61 : ℝ)) ∧
      ContDiffAt ℝ ∞ W (d⁻¹ • iota x)) := by
    filter_upwards [hr.right, hd.pos, lt, mn.ev_lt yr (rad_pos_iff.mpr hy0),
      yr.ev_lt (.const _) (lt_add_one _), near_atTop.mp hm (rad y + 1)]
      with i ht hp hds lo hi hiy
    exact ht d ⟨hp, hds.trans_le (min_le_right ..)⟩ x lo.le (hi.le.trans hiy)
  exact ⟨fun k => (JetAt.of_bound .rfl both.left).of_le (ev_index k), both.right⟩

end Diagonal

/-! ## Radial switch -/

namespace Switch

def flip (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

lemma cd : ContDiff ℝ ∞ flip :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma zero (hs : s ≤ 1) : flip s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

lemma one (hs : 2 ≤ s) : flip s = 1 :=
  Real.smoothTransition.one_of_one_le
    (le_sub_iff_add_le.mpr (le_trans (by norm_num) hs))

def onR (a : ℝ) (X : V 4) : ℝ := flip (a * R X)

lemma low {X : V 4} (h : s * R X < 1) :
    onR s =ᶠ[𝓝 X] fun _ => 0 :=
  ((continuous_const.mul cR).continuousAt.eventually (gt_mem_nhds h)).mono
    fun _ h => zero (le_of_lt h)

lemma high {X : V 4} (h : 2 < s * R X) :
    onR s =ᶠ[𝓝 X] fun _ => 1 :=
  ((continuous_const.mul cR).continuousAt.eventually (lt_mem_nhds h)).mono
    fun _ h => one (le_of_lt h)

lemma cd_onR (a : ℝ) (X : V 4) : ContDiffAt ℝ ∞ (onR a) X := by
  rcases (rad_nonneg (sp X)).eq_or_lt with h | h
  · have hx : R X = 0 := h.symm
    exact contDiffAt_const.congr_of_eventuallyEq
      (low (by rw [hx, mul_zero]; exact zero_lt_one))
  · exact cd.contDiffAt.comp X (contDiffAt_const.mul (cdR h))

variable {X : Hy (V 4)} {Y : V 4}

lemma tiny (hd : Scale d) (h : α ≺ d) (hx : Near (𝓝 Y) X) :
    Ev (α * R (d⁻¹ • X) < 1) := by
  have yr := hx.map_nhds cR.continuousAt
  have hlo := ((div_tiny h).mul yr).ev_lt (.const 1) (by rw [zero_mul]; exact zero_lt_one)
  filter_upwards [hlo, hd.pos] with i hi hp
  rw [R_big hp, ← mul_assoc, ← div_eq_mul_inv]
  exact hi

def far (a d : ℝ) (X : V 4) : ℝ := onR a (d⁻¹ • X)

lemma huge (ha : Scale α) (hd : Scale d) (h : d ≺ α)
    (hx : Near (𝓝 Y) X) (hy : 0 < R Y) :
    Ev (far α d =ᶠ[𝓝 X] fun _ => 1) := by
  have yr := hx.map_nhds cR.continuousAt
  have hi := ((Near.const 2).mul (div_tiny h)).ev_lt yr (by rwa [mul_zero])
  filter_upwards [hi, hd.pos, ha.pos] with i h hp ap
  have hx : 2 < α * R (d⁻¹ • X) := by
    rw [R_big hp, ← div_eq_inv_mul, ← mul_div_assoc, lt_div_iff₀ hp, mul_comm α,
      ← div_lt_iff₀ ap, mul_div_assoc]
    exact h
  exact (high hx).comp_tendsto
    ((continuous_const (y := d⁻¹)).smul continuous_id).continuousAt

lemma jet (ha : Scale α) (hd : Scale d) (hx : Near (𝓝 Y) X) (hy : 0 < R Y) :
    J 1 (far α d) X := by
  by_cases h : α ≲ d
  · obtain ⟨t, ht⟩ := shadow (div_bnd h)
    let m : Hy (V 4 → ℝ) := fun Z => α / d * R Z
    have hj : J 1 m X :=
      one_cost ((j_const (near_bnd ht.norm)).mul (.of_near (cdR hy) hx))
    apply (hj.comp_left (.of_near cd.contDiffAt (ht.mul (hx.map_nhds cR.continuousAt)))).congr
    filter_upwards [hd.pos] with i hp
    apply Eventually.of_forall
    intro Z
    change flip (α * R (d⁻¹ • Z)) = flip (α / d * R Z)
    rw [R_big hp, ← mul_assoc, div_eq_mul_inv]
  · exact (j_fixed 1).congr (huge ha hd h hx hy)

end Switch

namespace Make

open Switch

/-! ### Sublinear adjustment -/

def drift (b : ℝ) (W : Map4) (X : V 4) : V 4 :=
  onR b X • (W X - X)

def Drifting (G : Hy Map4) : Prop :=
  ∀ {d : Hy ℝ} {x : Hy (V 3)}, Scale d → rad x ≐ 1 →
    J (d ^ (0.61 : ℝ)) (focus d G) (iota x) ∧
      Ev (ContDiffAt ℝ ∞ G (d⁻¹ • iota x))

variable {W G : Hy Map4} {B : Hy (Mat 4 4)}

lemma drifting (hw : Ev (Decline W)) (ha : Scale α) :
    ∃ β : Hy ℝ, Scale β ∧ Drifting (drift β W) := by
  obtain ⟨β, hb, hh⟩ := Diagonal.pack hw ha
  refine ⟨β, hb, ?_⟩
  intro d x hd hx'
  obtain ⟨y, hy, hy0⟩ := spatial_shadow hx'
  have hx := hy.map_nhds cd_iota.continuous.continuousAt
  by_cases h : d ≲ β
  · obtain ⟨hj, hc⟩ := hh hd h hx'
    constructor
    · have hR : 0 < R (iota y) := by rw [R_iota]; exact rad_pos_iff.mpr hy0
      apply (one_cost ((Switch.jet hb hd hx hR).smul hj)).congr
      filter_upwards [hd.nz] with i hi
      apply Eventually.of_forall
      intro Z
      dsimp only [focus, drift, far, Pi.sub_apply, id_eq]
      rw [smul_comm d, smul_sub, smul_inv_smul₀ hi]
    · exact hc.mono fun hc => (cd_onR _ _).smul (hc.sub contDiffAt_id)
  · have hg : Ev (drift β W =ᶠ[𝓝 (d⁻¹ • iota x)] fun _ => 0) := by
      filter_upwards [tiny hd h hx] with i hi
      filter_upwards [Switch.low hi] with Z hZ
      rw [drift, hZ, zero_smul]
    constructor
    · apply AllJetAt.zero.congr
      filter_upwards [hg] with i hi
      have ht := ((continuous_const (y := d⁻¹)).smul continuous_id).continuousAt (x := iota x)
      filter_upwards [ht.tendsto.eventually hi] with Z hZ
      exact (congrArg (d • ·) hZ).trans (smul_zero _)
    · exact hg.mono fun hg => contDiffAt_const.congr_of_eventuallyEq hg

/-! ### Boost -/

def boost (a : ℝ) (B : Mat 4 4) (G : Map4) (X : V 4) : V 4 :=
  B *ᵥ X +
    ((onR a X - 1) • ((B - 1) *ᵥ X) + onR a X • (B *ᵥ G X))

lemma boost_cd (a : ℝ) (B : Mat 4 4) {G : Map4} {X : V 4}
    (hc : ContDiffAt ℝ ∞ G X) : ContDiffAt ℝ ∞ (boost a B G) X :=
  (mv B).contDiff.contDiffAt.add
    ((((cd_onR a X).sub contDiffAt_const).smul (mv (B - 1)).contDiff.contDiffAt).add
      ((cd_onR a X).smul ((mv B).contDiff.contDiffAt.comp X hc)))

lemma booster (ha : Scale α) (hB : ‖B - 1‖ ≲ α) (hg : Drifting G) :
    Tilt α B (boost α B G) := by
  have hn : Near (𝓝 1) B := add_tiny (.const 1) (hB.trans_strict ha.tiny)
  refine ⟨ha, hn, .of_forall ?_, ?_⟩
  · intro i X h
    rw [boost, (Switch.low h).eq_of_nhds, zero_smul, add_zero, zero_sub, neg_one_smul,
      Matrix.sub_mulVec, Matrix.one_mulVec, neg_sub, add_sub_cancel]
  intro d x hd hx'
  obtain ⟨y, hy, hy0⟩ := spatial_shadow hx'
  have hx := hy.map_nhds cd_iota.continuous.continuousAt
  have hR : 0 < R (iota y) := by rw [R_iota]; exact rad_pos_iff.mpr hy0
  obtain ⟨hj, hc⟩ := hg hd hx'
  refine ⟨?_, hc.mono fun hc => boost_cd _ _ hc⟩
  have hjS := Switch.jet ha hd hx hR
  have hjL : J (d ^ (0.61 : ℝ)) (fun X => (far α d X - 1) • ((B - 1) *ᵥ X)) (iota x) := by
    by_cases h : α ≲ d
    · have hm := cost_one (j_mv hB (j_id hx))
      exact one_cost ((hjS.sub (j_fixed 1)).smul
        (loosen hm (h.trans (hd.rpow_gt (by norm_num)).bound)))
    · apply AllJetAt.zero.congr
      filter_upwards [huge ha hd h hx hR] with i hi
      filter_upwards [hi] with Z hZ
      rw [hZ, sub_self, zero_smul]
  apply (hjL.add (one_cost (hjS.smul (one_cost (j_mv (near_bnd hn.norm) hj))))).congr
  filter_upwards [hd.nz] with i hi
  apply Eventually.of_forall
  intro Z
  dsimp only [focus, boost, far]
  rw [smul_add, ← Matrix.mulVec_smul, smul_inv_smul₀ hi, add_sub_cancel_left, smul_add,
    smul_comm d, ← Matrix.mulVec_smul, smul_inv_smul₀ hi,
    smul_comm d, Matrix.mulVec_smul]

lemma ultimate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (B : Mat 4 4) (W : Map4) :
    ∃ r, ∀ X, r < R X →
      boost a B (drift b W) =ᶠ[𝓝 X] fun Y => B *ᵥ W Y := by
  refine ⟨max (2 / a) (2 / b), fun X h => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  filter_upwards [high ((div_lt_iff₀' ha).mp h₁), high ((div_lt_iff₀' hb).mp h₂)] with Y u v
  rw [boost, drift, u, v, sub_self, zero_smul, one_smul, one_smul, zero_add,
    Matrix.mulVec_sub, add_sub_cancel]

end Make

/-- Form the tilted analyzer T, ultimately exactly the desired BW. -/
lemma tilt {B : Hy (Mat 4 4)} {W : Hy Map4} (ha : Scale α)
    (hB : ‖B - 1‖ ≲ α) (hw : Ev (Decline W)) :
    ∃ T : Hy Map4, Tilt α B T ∧
      Ev (∃ r, ∀ X, r < R X → T =ᶠ[𝓝 X] fun Y => B *ᵥ W Y) := by
  obtain ⟨β, hb, hg⟩ := Make.drifting hw ha
  refine ⟨_, Make.booster ha hB hg, ?_⟩
  filter_upwards [ha.pos, hb.pos] with i a b
  exact Make.ultimate a b B W

/-! ## Differentiated zooms -/

variable {B : Hy (Mat 4 4)} {T : Hy Map4} {X : Hy (V 4)} {Y : V 4}

lemma jac4 (g : Map4) (Z : V 4) :
    jacmat g Z = (matCL 4 4).symm (fderiv ℝ g Z) := by rw [jacmat_eq_jac, jac_flat]

lemma jac_focus {c : ℝ} (hc : c ≠ 0) (g : Map4) (Z : V 4) :
    jacmat (focus c g) Z = jacmat g (c⁻¹ • Z) := by
  rw [jac4, jac4]
  change (matCL 4 4).symm (fderiv ℝ (c • fun A => g (c⁻¹ • A)) Z) = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_inv_smul₀ hc]

lemma jac_jet {g : Hy Map4} (h : J u (fun Z => g Z - B *ᵥ Z) X) :
    J u (fun Z => jacmat g Z - B) X := by
  let m := matCL 4 4
  apply (h.fderiv.map m.symm.toContinuousLinearMap).congr
  filter_upwards [(h 1).cd] with i hi
  filter_upwards [hi.eventually (by norm_num)] with Z hZ
  have hf : DifferentiableAt ℝ (g - ⇑(m B)) Z := hZ.differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ g Z := by
    simpa only [sub_add_cancel] using hf.add (m B).differentiableAt
  change jacmat g Z - B = m.symm (fderiv ℝ (g - ⇑(m B)) Z)
  rw [fderiv_sub hg (m B).differentiableAt, (m B).fderiv, map_sub, m.symm_apply_apply, jac4]

lemma near_det (h : Near (𝓝 1) B) : Ev (B.det ≠ 0) :=
  (h.map_nhds continuous_id.matrix_det.continuousAt).ev_ne (.const 0) (by simp)

/-- First-order quality of an adjustment in a zoom. -/
structure Transparent (d : Hy ℝ) (T : Hy Map4) (X : Hy (V 4)) (Y : V 4) : Prop where
  cd : Ev (ContDiffAt ℝ ∞ T (d⁻¹ • X))
  val : Near (𝓝 Y) (focus d T X)
  jac : Near (𝓝 1) (jacmat T (d⁻¹ • X))

lemma transparent (hd : Scale d) (hx : Near (𝓝 Y) X)
    (hc : Ev (ContDiffAt ℝ ∞ T (d⁻¹ • X)))
    (h : J u (focus d T - id) X) (hu : u ≺ 1) :
    Transparent d T X Y := by
  refine ⟨hc, add_tiny hx ((j_val h).trans_strict hu), ?_⟩
  have hj := jac_jet (B := 1) (g := focus d T) (X := X) (u := u) (by
    simp only [Matrix.one_mulVec]
    exact h)
  have hn : Near (𝓝 1) (jacmat (focus d T) X) :=
    add_tiny (.const 1) ((j_val hj).trans_strict hu)
  exact hn.congr (hd.nz.mono fun hn => jac_focus hn ..)

lemma Tilt.small (ht : Tilt α B T) (hd : Scale d) (hx : rad x ≐ 1) :
    ∃ u : Hy ℝ, u ≺ 1 ∧ J u (focus d T - id) (iota x) := by
  obtain ⟨y, hy, -⟩ := spatial_shadow hx
  have hn := hy.map_nhds cd_iota.continuous.continuousAt
  have he : ‖B - 1‖ ≺ 1 := by
    simpa only [dist_eq_norm] using near_nhds_iff.mp ht.near
  have hz : (d ^ (0.61 : ℝ)) ≺ 1 := (hd.rpow (by norm_num)).tiny
  obtain ⟨u, hu, hb, hd'⟩ : ∃ u : Hy ℝ, u ≺ 1 ∧ ‖B - 1‖ ≲ u ∧ d ^ (0.61 : ℝ) ≲ u := by
    rcases bound_total ‖B - 1‖ (d ^ (0.61 : ℝ)) with h | h
    · exact ⟨_, hz, h, .rfl⟩
    · exact ⟨_, he, .rfl, h⟩
  refine ⟨u, hu, ?_⟩
  apply ((loosen (ht.tail hd hx).1 hd').add (cost_one (j_mv hb (j_id hn)))).congr
  refine .of_forall (Eventually.of_forall fun Z => ?_)
  dsimp only [Pi.sub_apply, id_eq]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_sub_cancel]

lemma Tilt.clear (ht : Tilt α B T) (hd : Scale d)
    {y : V 3} (hx : Near (𝓝 y) x) (hy : y ≠ 0) :
    Transparent d T (iota x) (iota y) := by
  have hr := near_same (hx.map_nhds continuous_rad.continuousAt) (rad_pos_iff.mpr hy).ne'
  obtain ⟨u, hu, hj⟩ := ht.small hd hr
  exact transparent hd (hx.map_nhds cd_iota.continuous.continuousAt) (ht.tail hd hr).2 hj hu

/-! ## Ambient extension

For changing the temporal function, extend to a neighborhood of the
marking, cutting off on cones. Only values on the equator have to be
matched, not derivatives. -/

-- Same ratio as ratioY, here in physical coordinates.

def clock (Z : V 4) : ℝ := Z 0 / R Z

def shutter (a : ℝ) (Z : V 4) : ℝ :=
  Real.smoothTransition (1 - clock Z / a) * Real.smoothTransition (1 + clock Z / a)

def twist (a : ℝ) (g : Map4) (Z : V 4) : V 4 :=
  Z + shutter a Z • (g (iota (sp Z)) - iota (sp Z))

def band (a σ : ℝ) : Set (V 4) :=
  {Z | 1 ≤ σ * R Z ∧ |Z 0| ≤ a * R Z}

variable {a : ℝ} {Z : V 4}

lemma closed_band (a σ : ℝ) : IsClosed (band a σ) :=
  (isClosed_le continuous_const (continuous_const.mul cR)).inter
    (isClosed_le (continuous_apply 0).abs (continuous_const.mul cR))

lemma twist_iota (a : ℝ) (g : Map4) (y : V 3) : twist a g (iota y) = g (iota y) := by
  unfold twist shutter clock iota
  rw [tx_zero, zero_div, zero_div, sub_zero, add_zero,
    Real.smoothTransition.one_of_one_le le_rfl, mul_one, one_smul, sp_tx,
    add_sub_cancel]

lemma cd_clock (hr : 0 < R Z) : ContDiffAt ℝ ∞ clock Z :=
  contDiffAt_ratioY (rad_pos_iff.mp hr)

lemma clock_smul (hp : 0 < s) : clock (s • Z) = clock Z := ratioY_smul hp Z

lemma shutter_cd (a : ℝ) (hr : 0 < R Z) : ContDiffAt ℝ ∞ (shutter a) Z :=
  (Real.smoothTransition.contDiff.contDiffAt.comp Z
    (contDiffAt_const.sub ((cd_clock hr).div_const a))).mul
  (Real.smoothTransition.contDiff.contDiffAt.comp Z
    (contDiffAt_const.add ((cd_clock hr).div_const a)))

lemma shutter_zero (ha : 0 < a) (hr : 0 < R Z) (hh : a * R Z < |Z 0|) :
    shutter a Z = 0 := by
  unfold shutter clock
  rcases lt_abs.mp hh with h | h
  · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact sub_nonpos.mpr ((one_le_div ha).mpr ((le_div_iff₀ hr).mpr h.le))
  · have ht := (one_le_div ha).mpr ((le_div_iff₀ hr).mpr h.le)
    rw [neg_div, neg_div] at ht
    rw [Real.smoothTransition.zero_of_nonpos (show 1 + Z 0 / R Z / a ≤ 0 by linarith only [ht]),
      mul_zero]

namespace Tilt

lemma off_band (ht : Tilt α B T) (ha : 0 < a) :
    Ev (EqOn (twist a T) id (band a α)ᶜ) := by
  filter_upwards [ht.core] with i hi
  intro Z hZ
  change twist a T Z = Z
  by_cases h : α * R Z < 1
  · rw [twist, hi _ (by rw [R_iota]; exact h), sub_self, smul_zero, add_zero]
  · have hh : a * R Z < |Z 0| := lt_of_not_ge (fun hc => hZ ⟨not_lt.mp h, hc⟩)
    have hr : 0 < R Z := (rad_nonneg _).lt_of_ne' fun he =>
      h (by change R Z = 0 at he; rw [he, mul_zero]; exact zero_lt_one)
    rw [twist, shutter_zero ha hr hh, zero_smul, add_zero]

lemma clear_twist (ht : Tilt α B T) (a : ℝ) (hd : Scale d)
    (hx : Near (𝓝 Y) X) (hy : 0 < R Y) :
    Transparent d (twist a T) X Y := by
  have hr : rad (sp X) ≐ 1 := near_same (hx.map_nhds cR.continuousAt) hy.ne'
  obtain ⟨u, hu, hj⟩ := ht.small hd hr
  have hcd := cd_iota.comp contDiff_sp
  apply transparent hd hx _ _ hu
  · filter_upwards [hd.pos, (hx.map_nhds cR.continuousAt).ev_pos hy, (ht.tail hd hr).2]
      with i hp hr hc
    have hr' : 0 < R (d⁻¹ • X) := by rw [R_big hp]; exact mul_pos (inv_pos.mpr hp) hr
    rw [← iota_smul, ← sp_smul] at hc
    change ContDiffAt ℝ ∞ T ((iota ∘ sp) (d⁻¹ • X)) at hc
    exact contDiffAt_id.add ((shutter_cd a hr').smul
      ((hc.comp _ hcd.contDiffAt).sub hcd.contDiffAt))
  · apply (one_cost ((AllJetAt.of_near (shutter_cd a hy) hx).smul
      ((AllJetAt.of_near hcd.contDiffAt hx).comp_left hj))).congr
    filter_upwards [hd.pos] with i hp
    apply Eventually.of_forall
    intro Z
    dsimp only [focus, twist, Pi.sub_apply, id_eq, Function.comp_apply]
    rw [sp_smul, iota_smul, smul_add, smul_inv_smul₀ hp.ne', add_sub_cancel_left,
      smul_comm d, smul_sub, smul_inv_smul₀ hp.ne', shutter, clock_smul (inv_pos.mpr hp)]
    rfl

end Tilt

/-- Passing to a zoom on the support. -/
lemma band_zoom {W : Hy (V 4)} (ha : Scale α) (hw : Ev (W ∈ band a α)) :
    ∃ (d : Hy ℝ) (X : Hy (V 4)) (Y : V 4),
      Scale d ∧ Near (𝓝 Y) X ∧ 0 < R Y ∧ |Y 0| ≤ a * R Y ∧ Ev (W = d⁻¹ • X) := by
  have hp : Ev (0 < R W) := by
    filter_upwards [ha.pos, hw] with i hi hb
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hb.1) hi.le
  let d : Hy ℝ := (R W)⁻¹
  let X : Hy (V 4) := d • W
  have dp : Ev (0 < d) := hp.mono inv_pos.mpr
  have le : d ≲ α := by
    apply Bound.of_le (dp.mono le_of_lt)
    filter_upwards [hp, hw] with i hi hb
    exact (inv_le_iff_one_le_mul₀ hi).mpr hb.1
  have hd : Scale d := ⟨dp, le.trans_strict ha.tiny⟩
  have hr : Ev (R X = 1) := by
    filter_upwards [hp, dp] with i hi hp
    dsimp only [X]
    rw [R_smul, abs_of_pos hp]
    exact inv_mul_cancel₀ hi.ne'
  have ht : Ev (|X 0| ≤ a) := by
    filter_upwards [hp, dp, hw] with i hi hp hb
    dsimp only [X]
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hp]
    exact (inv_mul_le_iff₀ hi).mpr (hb.2.trans_eq (mul_comm ..))
  have hn : Ev (‖X‖ ≤ max a 1) := by
    filter_upwards [hr, ht] with i hi ht
    rw [← tx_sp X, norm_tx]
    exact max_le_max ht ((norm_le_rad _).trans hi.le)
  obtain ⟨Y, hy⟩ := exists_near_of_norm_le hn
  have yr := (hy.map_nhds cR.continuousAt).eq_of_const hr
  refine ⟨d, X, Y, hd, hy, yr.symm ▸ zero_lt_one, ?_, ?_⟩
  · rw [yr, mul_one]
    exact ((hy.apply 0).map_nhds continuous_abs.continuousAt).le (.const a) ht
  · exact hd.nz.mono fun hn => (inv_smul_smul₀ hn W).symm

def clean (P : Map4) (Z : V 4) : Prop :=
  ContDiffAt ℝ ∞ P Z ∧ (jacmat P Z).det ≠ 0

/-- A global diffeomorphism supported on `s`. -/
structure Push (s : Set (V 4)) (P : Map4) : Prop where
  good : ∀ Z, clean P Z
  bij : Function.Bijective P
  off : EqOn P id sᶜ

lemma half_bij {P : Map4} (h : Differentiable ℝ P)
    (hb : ∀ Z, ‖fderiv ℝ P Z - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 2) :
    Function.Bijective P := by
  have hL : LipschitzWith (1 / 2) (P - id) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (h.sub differentiable_id)
    intro Z
    rw [fderiv_sub (h Z) differentiableAt_id, fderiv_id]
    exact_mod_cast hb Z
  let i := ContinuousLinearEquiv.refl ℝ (V 4)
  have ha : ApproximatesLinearOn P i.toContinuousLinearMap univ (1 / 2) :=
    ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.mpr (hL.lipschitzOnWith)
  exact (ApproximatesLinearOn.toHomeomorph P ha (.inr (by norm_num [i]))).bijective

/-- Extend to a global diffeomorphism. Across all points, our zoom
analyses show the derivative close to the identity (even through the
switch). -/
lemma Tilt.push (ht : Tilt α B T) (ha : 0 < a) :
    Ev (Push (band a α) (twist a T)) := by
  let P : Hy Map4 := twist a T
  have all (W : Hy (V 4)) :
      Ev (ContDiffAt ℝ ∞ P W) ∧ Near (𝓝 1) (jacmat P W) := by
    by_cases h : Ev (W ∈ band a α)
    · obtain ⟨d, X, Y, hd, hx, hy, -, hw⟩ := band_zoom ht.scale h
      have hs := ht.clear_twist a hd hx hy
      refine ⟨?_, hs.jac.congr ?_⟩
      · filter_upwards [hw, hs.cd] with i hi hc
        rw [hi]
        exact hc
      · exact hw.mono fun h => congrArg (jacmat P) h.symm
    · have he : Ev (P =ᶠ[𝓝 W] id) := by
        filter_upwards [ev_not.mpr h, ht.off_band ha] with i hi he
        exact Filter.eventually_of_mem ((closed_band a α).isOpen_compl.mem_nhds hi) he
      refine ⟨he.mono (fun h => contDiffAt_id.congr_of_eventuallyEq h),
        (Near.const 1).congr ?_⟩
      filter_upwards [he] with i hi
      rw [jac4, hi.fderiv_eq, fderiv_id, ← matCL_one, ContinuousLinearEquiv.symm_apply_apply]
  have good : Ev (∀ Z, clean P Z) :=
    ev_forall.mpr fun W => (all W).1.and (near_det (all W).2)
  have half : Ev (∀ Z, ‖fderiv ℝ P Z - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 2) := by
    refine ev_forall.mpr fun W => ?_
    have hn := (all W).2.map_nhds (matCL 4 4).continuous.continuousAt
    rw [matCL_one] at hn
    have hb := ((hn.sub (.const (ContinuousLinearMap.id ℝ _))).norm).ev_lt
      (.const (1 / 2)) (by rw [sub_self, norm_zero]; norm_num)
    filter_upwards [hb] with i hi
    rw [jac4, ContinuousLinearEquiv.apply_symm_apply] at hi
    exact hi.le
  filter_upwards [good, half, ht.off_band ha] with i good half he
  exact ⟨good, half_bij (fun Z => (good Z).1.differentiableAt (by simp)) half, he⟩

/-! ## Conjugating a supported diffeomorphism -/

variable {φ P Ω : Map4} {S U K : Set (V 4)}

namespace clean

lemma diff (h : clean P Z) : DifferentiableAt ℝ P Z :=
  h.1.differentiableAt (by simp)

lemma ident : clean id Z := ⟨contDiffAt_id, by rw [jacmat_id, Matrix.det_one]; exact one_ne_zero⟩

lemma comp (hg : clean φ (P Z)) (hf : clean P Z) : clean (φ ∘ P) Z := by
  refine ⟨hg.1.comp Z hf.1, ?_⟩
  rw [jacmat_comp hg.diff hf.diff, Matrix.det_mul]
  exact mul_ne_zero hg.2 hf.2

lemma congr (h : clean P Z) (he : Ω =ᶠ[𝓝 Z] P) : clean Ω Z :=
  ⟨h.1.congr_of_eventuallyEq he, he.jacmat_eq.symm ▸ h.2⟩

attribute [local irreducible] CdWithinAt

lemma map_nhds (h : clean P Z) : map P (𝓝 Z) = 𝓝 (P Z) :=
  (cdAt_flat_iff.mpr h.1).map_nhds_eq (by simp) (by rw [← jacmat_eq_jac]; exact h.2)

lemma of_comp (hf : clean P Z) (h : clean (φ ∘ P) Z) : clean φ (P Z) := by
  have hg := cdAt_flat_iff.mp ((cdAt_flat_iff.mpr hf.1).cdAt_of_comp_right (by simp)
    (by rw [← jacmat_eq_jac]; exact hf.2) (cdAt_flat_iff.mpr h.1))
  refine ⟨hg, ?_⟩
  have hn := h.2
  rw [jacmat_comp (hg.differentiableAt (by simp)) hf.diff, Matrix.det_mul] at hn
  exact left_ne_zero_of_mul hn

end clean

/-- Smooth diffeomorphism along `K`, supported in `S`. -/
structure Shift (K S : Set (V 4)) (Ω : Map4) : Prop where
  bij : Function.Bijective Ω
  off : EqOn Ω id Sᶜ
  away : ∀ z ∈ K, z ∉ S → Ω =ᶠ[𝓝 z] id
  good : ∀ z ∈ K, clean Ω z

lemma stable (hb : Function.Bijective Ω) (ho : EqOn Ω id Sᶜ) (hs : S ⊆ U) :
    Ω Z ∈ U ↔ Z ∈ U := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h => by_contra fun hn => ?_⟩
  · have e : Ω Z = Z := ho (show Z ∉ S from fun hz => hn (hs hz))
    rw [e] at h
    exact hn h
  · have e : Ω Z = Z := hb.1 (ho (show Ω Z ∉ S from fun hz => hn (hs hz)))
    exact hn (by rwa [e])

namespace Shift

variable (h : Shift K S Ω)
include h

lemma mem (hs : S ⊆ U) : Ω Z ∈ U ↔ Z ∈ U := stable h.bij h.off hs

open Function

lemma left (Z) : invFun Ω (Ω Z) = Z := leftInverse_invFun h.bij.1 _
lemma right (Z) : Ω (invFun Ω Z) = Z := rightInverse_invFun h.bij.2 _

lemma mem_inv (hs : S ⊆ U) : invFun Ω Z ∈ U ↔ Z ∈ U := by
  rw [← h.mem hs, h.right]

lemma inverse (hs : S ⊆ K) (hz : Z ∈ K) : clean (invFun Ω) Z := by
  have hh := h.good _ ((h.mem_inv hs).mpr hz)
  rw [← h.right Z]
  exact hh.of_comp (clean.ident.congr (.of_forall h.left))

lemma away_inv (hz : Z ∈ K) (hZ : Z ∉ S) : invFun Ω =ᶠ[𝓝 Z] id := by
  filter_upwards [h.away Z hz hZ] with Y e
  exact (congrArg (invFun Ω) e.symm).trans (h.left Y)

/-- Stability of a topological embedding with range in `K`. -/
lemma embedding {σ : V 3 → V 4} (he : Topology.IsEmbedding σ)
    (hσ : range σ ⊆ K) (hs : S ⊆ K) : Topology.IsEmbedding (Ω ∘ σ) := by
  let τ : V 3 → K := fun y => ⟨Ω (σ y), (h.mem hs).mpr (hσ (mem_range_self _))⟩
  have c : Continuous τ := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    exact fun y => (h.good _ (hσ (mem_range_self _))).1.continuousAt.comp he.continuous.continuousAt
  have ci : Continuous (K.domRestrict (invFun Ω)) :=
    ContinuousOn.domRestrict (fun _ hz => (h.inverse hs hz).1.continuousAt.continuousWithinAt)
  have eq : K.domRestrict (invFun Ω) ∘ τ = σ := funext fun _ => h.left _
  exact Topology.IsEmbedding.subtypeVal.comp (.of_comp c ci (eq.symm ▸ he))

end Shift

open Classical in
/-- Conjugation, extended by identity. -/
def conjugate (U : Set (V 4)) (φ P : Map4) (Z : V 4) : V 4 :=
  if Z ∈ φ '' U then φ (P (Function.invFunOn φ U Z)) else Z

structure Patch (U : Set (V 4)) (φ : Map4) : Prop where
  op : IsOpen U
  inj : InjOn φ U
  good : ∀ Z ∈ U, clean φ Z

namespace Patch

variable (h : Patch U φ)
include h

lemma commute (P : Map4) (hz : Z ∈ U) :
    conjugate U φ P (φ Z) = φ (P Z) := by
  rw [conjugate, ite_eq_left (mem_image_of_mem φ hz), h.inj.leftInvOn_invFunOn hz]

lemma inverse {Q : Map4} (hm : MapsTo P U U) (hi : Function.LeftInverse Q P) :
    Function.LeftInverse (conjugate U φ Q) (conjugate U φ P) := by
  intro z
  by_cases hz : z ∈ φ '' U
  · obtain ⟨y, hy, rfl⟩ := hz
    rw [h.commute _ hy, h.commute _ (hm hy), hi]
  · have e : conjugate U φ P z = z := ite_eq_right hz
    rw [e]
    exact ite_eq_right hz

lemma neutral : conjugate U φ id = id := by
  ext z : 1
  by_cases hz : z ∈ φ '' U
  · obtain ⟨y, hy, rfl⟩ := hz
    exact h.commute id hy
  · exact ite_eq_right hz

lemma off (hp : Push S P) : EqOn (conjugate U φ P) id (φ '' S)ᶜ := by
  intro z hz
  by_cases hu : z ∈ φ '' U
  · obtain ⟨y, hy, rfl⟩ := hu
    rw [h.commute _ hy]
    exact congrArg φ (hp.off (show y ∉ S from fun hy => hz (mem_image_of_mem φ hy)))
  · exact ite_eq_right hu

open Function

/-- Transfer support, even for `K` not closed. Require that points
of `K` outside the patch are away from the transferred support. -/
lemma transfer (hp : Push S P) (hc : IsClosed S) (hs : S ⊆ U)
    (hK : ∀ z ∈ K, z ∉ φ '' U → (φ '' S)ᶜ ∈ 𝓝 z) :
    Shift K (φ '' S) (conjugate U φ P) := by
  have hm : MapsTo P U U := fun _ hz => (stable hp.bij hp.off hs).mpr hz
  have hn : MapsTo (invFun P) U U := by
    intro z hz
    rw [← stable hp.bij hp.off hs, rightInverse_invFun hp.bij.2]
    exact hz
  refine ⟨⟨(h.inverse hm (leftInverse_invFun hp.bij.1)).injective,
    (h.inverse hn (rightInverse_invFun hp.bij.2)).surjective⟩,
    h.off hp, ?_, ?_⟩
  · intro z hz hk
    by_cases hu : z ∈ φ '' U
    · obtain ⟨y, hy, rfl⟩ := hu
      have hs : y ∈ Sᶜ := fun hy => hk (mem_image_of_mem φ hy)
      rw [← (h.good y hy).map_nhds, EventuallyEq, eventually_map]
      filter_upwards [h.op.mem_nhds hy, hc.isOpen_compl.mem_nhds hs] with z hu hs
      rw [h.commute _ hu]
      exact congrArg φ (hp.off hs)
    · exact eventually_of_mem (hK z hz hu) (h.off hp)
  · intro z hz
    by_cases hu : z ∈ φ '' U
    · obtain ⟨y, hy, rfl⟩ := hu
      apply (h.good y hy).of_comp
      exact ((h.good _ (hm hy)).comp (hp.good _)).congr
        (eventually_of_mem (h.op.mem_nhds hy) (fun _ => h.commute P))
    · exact clean.ident.congr (eventually_of_mem (hK z hz hu) (h.off hp))

end Patch

lemma twist_id (a : ℝ) : twist a id = id := by
  funext Z
  rw [twist, id_eq, sub_self, smul_zero, add_zero]
  rfl

end

/-!
# Readout of initial data in an asymptotically flat chart

Here we give the scale-covariant estimates transferring a homogeneous
spacetime model at rate 1.6 into spatial model data at rates 1.6, 2.6,
and a weaker version used for Wide control through the switch regions
of our chart construction.
-/

open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Ultra
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed

open scoped FastInstances.Elementwise
sb_fix_matrix

abbrev Field := V 4 → Mat 4 4
abbrev flatG : Field := fun _ => eta 4

abbrev scope (d : ℝ) (g : Field) : Field := fun Z => g (d⁻¹ • Z)

/-- Zoom of data, normalizing the dimension-one second form on rescaled shells. -/
abbrev scan (d : ℝ) (D : Data) : Data :=
  fun x => ((D (d⁻¹ • x)).1, d⁻¹ • (D (d⁻¹ • x)).2)

/-! ## Readout

Separate the normal-vector coefficient from the covariant derivative
expression, which then simplifies to an exactly bilinear expression
in the normal and the metric derivative. -/

namespace Read

abbrev S := Mat 3 3
abbrev DG := V 4 →L[ℝ] Mat 4 4

def tang : Mat 4 4 →L[ℝ] S :=
  LinearMap.toContinuousLinearMap {
    toFun := sliceMetric
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

abbrev unitV (i : Fin 4) : V 4 := Pi.single i 1

def firstKind (i j : Fin 3) : DG →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun D k => D (unitV i.succ) j.succ k + D (unitV j.succ) i.succ k -
      D (unitV k) i.succ j.succ
    map_add' := by
      intro D E
      funext k
      simp only [add_apply, Matrix.add_apply, Pi.add_apply]
      abel
    map_smul' := by
      intro c D
      funext k
      simp only [smul_apply, Matrix.smul_apply, RingHom.id_apply,
        Pi.smul_apply, smul_sub, smul_add]
  }

def kv (v : V 4) : DG →L[ℝ] S :=
  LinearMap.toContinuousLinearMap {
    toFun := fun D => Matrix.of fun i j => -(2⁻¹ * (v ⬝ᵥ firstKind i j D))
    map_add' := by
      intro D E
      ext
      simp only [Matrix.of_apply, Matrix.add_apply, map_add, dotProduct_add, mul_add, neg_add]
    map_smul' := by
      intro c D
      ext
      simp only [Matrix.of_apply, Matrix.smul_apply, map_smul, dotProduct_smul,
        RingHom.id_apply, smul_eq_mul]
      ring
  }

lemma kv_val (v : V 4) (D : DG) (i j : Fin 3) : kv v D i j = -(2⁻¹ * (v ⬝ᵥ firstKind i j D)) := rfl

def kMap : V 4 →L[ℝ] DG →L[ℝ] S :=
  LinearMap.toContinuousLinearMap {
    toFun := kv
    map_add' := by
      intro v w
      apply ContinuousLinearMap.ext
      intro D
      ext
      rw [add_apply, Matrix.add_apply, kv_val, kv_val, kv_val,
        add_dotProduct, mul_add, neg_add]
    map_smul' := by
      intro c v
      apply ContinuousLinearMap.ext
      intro D
      ext
      rw [smul_apply, Matrix.smul_apply, kv_val, kv_val,
        smul_dotProduct, RingHom.id_apply, smul_eq_mul, smul_eq_mul]
      ring
  }

lemma kMap_val (v : V 4) (D : DG) (i j : Fin 3) :
    kMap v D i j = -(2⁻¹ * (v ⬝ᵥ firstKind i j D)) := rfl

def face (g : Field) (v Z : V 4) : S × S :=
  (tang (g Z), kMap v (fderiv ℝ g Z))

def data (g : Field) : Data :=
  fun x => face g (sliceNormal (g (iota x))) (iota x)

/-- Linearized-data expression (including the flat background). -/
def lin (g : Field) : Data := fun x => face g (unitV 0) (iota x)

section classical

variable {g g' : Field} {x : V 3}

lemma data_congr (h : g =ᶠ[𝓝 (iota x)] g') : data g x = data g' x := by
  unfold data face
  rw [h.eq_of_nhds, h.fderiv_eq]

lemma scan_data (d : ℝ) (g : Field) : scan d (data g) = data (scope d g) := by
  funext y
  dsimp only [scan, data, face, scope]
  rw [fderiv_comp_smul, map_smul, iota_smul]

lemma scan_lin (d : ℝ) (g : Field) : scan d (lin g) = lin (scope d g) := by
  funext y
  dsimp only [scan, lin, face, scope]
  rw [fderiv_comp_smul, map_smul, iota_smul]

lemma data_lor [SecondAPI] [SurfaceAPI] (h : Sliced (g (iota x))) :
    (Lor.ofSlice g).data iota x = data g x := by
  unfold iota
  rw [Lor.data, Lor.dataK, Lor.flat_second, Lor.flat_first,
    Lor.ofSlice_normal_tx g _ _ h, Coord.slice_pullback]
  refine Prod.ext rfl ?_
  let v := sliceNormal (g (iota x))
  change Coord.second g (tx 0) x v = kMap v (fderiv ℝ g (tx 0 x))
  ext i j
  have he : Coord.acc g (tx 0) x i j = (2⁻¹ : ℝ) •
      ((g (tx 0 x))⁻¹ *ᵥ firstKind i j (fderiv ℝ g (tx 0 x))) := by
    rw [Coord.acc_tx]
    rfl
  rw [Coord.second, Matrix.of_apply, he, bil, Matrix.mulVec_smul,
    mulVec_inv_mulVec₀ h.det_ne, dotProduct_smul, smul_eq_mul, kMap_val]

/-! ## Leading fields -/

def mass (b : Blueprint) (Z : V 4) : S :=
  (1 + 2 * b.m / rad (sp Z)) • 1

def leading (b : Blueprint) : Field := fun Z => eta 4 + b.H Z

variable {b : Blueprint} {Z : V 4}

lemma tang_leading (b : Blueprint) (Z : V 4) :
    tang (leading b Z) = mass b Z + Plane.L b.T Z := by
  have he : tang (eta 4) = 1 := sliceMetric_eta 3
  have hu : tang 1 = 1 := by
    change (1 : Mat 4 4).submatrix Fin.succ Fin.succ = 1
    ext i j
    simp [Matrix.one_apply]
  have hp (A : S) : tang (Plane.pad A) = A := by
    ext i j
    change Plane.pad A i.succ j.succ = _
    rw [Plane.pad, Matrix.of_apply, Fin.cases_succ, Fin.cases_succ]
  rw [leading, Blueprint.H, Plane.field, map_add, he, map_add, map_smul, hu, hp,
    mass, add_smul, one_smul, add_assoc]

lemma offdiag (b : Blueprint) (Z : V 4) (i : Fin 3) : leading b Z i.succ 0 = 0 := by
  have he : eta 4 i.succ 0 = 0 := by
    change (eta 4).col 0 i.succ = 0
    rw [eta_col_zero]
    simp
  rw [leading, Blueprint.H, Plane.field, Matrix.add_apply, he, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply_ne (Fin.succ_ne_zero _), smul_zero,
    Plane.pad, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, add_zero, add_zero]

lemma mass_pd (b : Blueprint) (hx : x ≠ 0) :
    DifferentiableAt ℝ (mass b) (tx 0 x) ∧ pd 0 (mass b) (tx 0 x) = 0 := by
  have hc : DifferentiableAt ℝ (mass b) (tx 0 x) := by
    have hR : 0 < R (tx 0 x) := (R_iota x).symm ▸ rad_pos_iff.mpr hx
    exact ((contDiffAt_const.add (contDiffAt_const.div (cdR hR) hR.ne')).smul
      contDiffAt_const).differentiableAt (by simp)
  refine ⟨hc, ?_⟩
  have h := hasDerivAt_tx_left hc
  rw [← h.deriv]
  unfold mass
  simp only [sp_tx, deriv_const']

lemma cone_iota (hx : x ≠ 0) : |tx 0 x 0| < rad (sp (tx 0 x)) := by
  rw [tx_zero, abs_zero, sp_tx]; exact rad_pos_iff.mpr hx

lemma lin_leading (hb : RestModel b.H) (hx : x ≠ 0) :
    lin (leading b) x = Plane.data b.m b.T x := by
  unfold lin face Plane.data
  rw [tang_leading, mass, iota, sp_tx]
  refine Prod.ext rfl ?_
  dsimp only
  have h : DifferentiableAt ℝ (leading b) (tx 0 x) :=
    (differentiableAt_const _).add ((hb.cd _ (cone_iota hx)).differentiableAt (by simp))
  have e : Plane.L b.T = (tang ∘ leading b) - mass b := by
    funext Z
    rw [Pi.sub_apply, Function.comp_apply, tang_leading, add_sub_cancel_left]
  rw [e, pd_sub (tang.differentiableAt.comp _ h) (mass_pd b hx).1,
    pd_comp tang.differentiableAt h, tang.fderiv, (mass_pd b hx).2, sub_zero]
  have hz (i : Fin 4) (j : Fin 3) : pd i (leading b) (tx 0 x) j.succ 0 = 0 := by
    rw [← pd_matrix_elem h, show (fun Z => leading b Z j.succ 0) = fun _ => 0 from
      funext (fun _ => offdiag ..), pd_const]
  ext i j
  rw [kMap_val, unitV, single_one_dotProduct, Matrix.smul_apply, smul_eq_mul]
  change -(2⁻¹ * (pd i.succ (leading b) (tx 0 x) j.succ 0 +
    pd j.succ (leading b) (tx 0 x) i.succ 0 -
    pd 0 (leading b) (tx 0 x) i.succ j.succ)) = _
  rw [hz, hz, add_zero, zero_sub, mul_neg, neg_neg]
  rfl

end classical

/-! ## Quadratic error -/

variable {d u v : Hy ℝ} {x : Hy (V 3)} {y : V 3} {X : Hy (V 4)} {g q : Hy Field}

lemma normal_est (hu : u ≺ 1) (h : J u (g - flatG) X) :
    J u (fun Z => sliceNormal (g Z) - unitV 0) X := by
  have hg : CloseJet u g flatG X (eta 4) :=
    ⟨hu, ⟨.const _, j_fixed _⟩, h⟩
  have hc : ContDiffAt ℝ ∞ sliceNormal (eta 4) :=
    contDiffAt_id.sliceNormal (sliced_eta _)
  refine (hg.map hc).diff.congr (.of_forall (Eventually.of_forall fun Z => ?_))
  rw [Pi.sub_apply, flatG, sliceNormal_eta]

lemma k_est (hu : u ≺ 1) (hb : u * u ≲ v)
    (h : J u (g - flatG) X) (he : J v (g - q) X) :
    J v (fun Z => kMap (sliceNormal (g Z)) (fderiv ℝ g Z) -
                  kMap (unitV 0) (fderiv ℝ q Z)) X := by
  have hd : J u (fderiv ℝ g) X :=
    h.fderiv.congr (.of_forall (Eventually.of_forall fun _ => (fderiv_sub_const _).symm))
  have h₁ := loosen ((normal_est hu h).bilinear kMap hd) hb
  apply (h₁.add (he.fderiv.map (kMap (unitV 0)))).congr
  filter_upwards [(h 1).cd, (he 1).cd] with i hi hj
  filter_upwards [hi.eventually (by norm_num), hj.eventually (by norm_num)] with Z hz he
  have df : DifferentiableAt ℝ flatG Z := differentiableAt_const _
  have dg : DifferentiableAt ℝ g Z := by
    rw [← sub_add_cancel g flatG]
    exact (hz.differentiableAt (by norm_num)).add df
  have dq : DifferentiableAt ℝ q Z := by
    rw [← sub_sub_cancel g q]
    exact dg.sub (he.differentiableAt (by norm_num))
  rw [map_sub, sub_apply, fderiv_sub dg dq, map_sub, sub_add_sub_cancel]

lemma quadratic (hu : u ≺ 1) (hb : u * u ≲ v)
    (hx : Near (𝓝 y) x) (h : J u (g - flatG) (iota x))
    (he : J v (g - q) (iota x)) :
    J v (data g - lin q) x := by
  have hpair := (he.map tang).prodMk (k_est hu hb h he)
  apply ((AllJetAt.of_near cd_iota.contDiffAt hx).comp_left hpair).congr
  refine .of_forall (Eventually.of_forall fun z => Prod.ext ?_ rfl)
  exact (tang.map_sub _ _).symm

lemma flat_est (hu : u ≺ 1) (hx : Near (𝓝 y) x)
    (h : J u (scope d g - flatG) (iota x)) :
    J u (scan d (data g) - lin flatG) x := by
  have hb : u * u ≲ u :=
    (hu.bound.mul Bound.rfl).trans (.of_ev_eq (.of_forall (one_mul _)))
  apply (quadratic hu hb hx h h).congr
  refine .of_forall ?_
  intro i
  rw [scan_data]

/-! ## Scale transfer -/

variable {b : Blueprint}

lemma cost2 (hd : Scale d) : d * d ≲ d ^ (1.6 : ℝ) := by
  calc
    _ ≐ d ^ (2 : ℝ) := .of_ev_eq (.of_forall (by intro; rw [Real.rpow_two, sq]))
    _ ≲ _ := (hd.rpow_lt (by norm_num)).bound

lemma model_est (hb : RestModel b.H) (hd : Scale d)
    (hx : Near (𝓝 y) x) (hy : y ≠ 0)
    (he : J (d ^ (1.6 : ℝ)) (fun Z => scope d g Z - eta 4 - d • b.H Z) (iota x)) :
    J (d ^ (1.6 : ℝ)) (scan d (data g) - scan d (lin (leading b))) x := by
  have hx' := hx.map_nhds cd_iota.continuous.continuousAt
  have hcone := cone_iota hy
  have hj : J 1 b.H (iota x) := .of_near (hb.cd _ hcone) hx'
  have hdj := cost_one (hj.const_smul (c := d) .rfl)
  have hcost : d ^ (1.6 : ℝ) ≲ d := by
    simpa only [Real.rpow_one] using (hd.rpow_lt (s := 1) (t := 1.6) (by norm_num)).bound
  have hg : J d (scope d g - flatG) (iota x) :=
    ((loosen he hcost).add hdj).congr (.of_forall
      (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))
  have herr : J (d ^ (1.6 : ℝ)) (scope d g - scope d (leading b)) (iota x) := by
    apply he.congr
    let D := {Z : V 4 | |Z 0| < R Z}
    have ho : IsOpen D := isOpen_lt (continuous_apply 0).abs cR
    filter_upwards [hd.pos, hx'.open ho hcone] with i hp hD
    filter_upwards [ho.mem_nhds hD] with Z hz
    rw [Pi.sub_apply, scope, scope, leading, ← hb.homog Z hz d⁻¹ (inv_pos.mpr hp),
      smul_inv_smul₀ hp.ne', sub_add_eq_sub_sub]
  apply (quadratic hd.tiny (cost2 hd) hx hg herr).congr
  refine .of_forall ?_
  intro i
  rw [scan_data, scan_lin]

lemma far_germ (r : ℝ) (hd : Scale d) (hx : Near (𝓝 y) x) (hy : y ≠ 0) :
    Ev (∀ᶠ z in 𝓝 x, r < rad (d⁻¹ • z)) := by
  have hn := hx.map_nhds continuous_rad.continuousAt
  have h := (hd.near.mul (.const r)).ev_lt hn (by rw [zero_mul]; exact rad_pos_iff.mpr hy)
  filter_upwards [hd.pos, h] with i hp hi
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hi)] with z hz
  rw [rad_smul, abs_of_pos (inv_pos.mpr hp), lt_inv_mul_iff₀ hp]
  exact hz

lemma stitched {G : Field} {D : Data}
    (hb : RestModel b.H)
    (ha : ∃ r, ∀ z, r < rad z → D z = data G z)
    (he : ∀ {d : Hy ℝ} {x : Hy (V 3)}, Scale d → rad x ≐ 1 →
      J (d ^ (1.6 : ℝ)) (fun Z => scope d G Z - eta 4 - d • b.H Z) (iota x)) :
    Stitched b D := by
  unfold Stitched
  intro e d x hp ht hx
  have hd : Scale d := ⟨hp, ht⟩
  obtain ⟨y, hn, hy⟩ := spatial_shadow hx
  obtain ⟨r, ha⟩ := ha
  have hj : J (d ^ (1.6 : ℝ)) (scan d e) x := by
    apply (model_est hb hd hn hy (he hd hx)).congr
    filter_upwards [far_germ (max r 0) hd hn hy] with i hi
    filter_upwards [hi] with z hz
    obtain ⟨hz, hp⟩ := max_lt_iff.mp hz
    dsimp only [Pi.sub_apply, scan, e]
    rw [ha _ hz, lin_leading hb (rad_pos_iff.mp hp)]
    exact Prod.ext rfl (smul_sub ..)
  refine ⟨hj.fst, ?_⟩
  have hbnd : d * d ^ (1.6 : ℝ) ≲ d ^ (2.6 : ℝ) :=
    .of_ev_eq (hp.mono fun hp => by
      rw [show (2.6 : ℝ) = 1 + 1.6 by norm_num, Real.rpow_add hp, Real.rpow_one])
  apply (loosen (hj.snd.const_smul (c := d) .rfl) hbnd).congr
  exact hd.nz.mono fun hh => .of_forall fun _ => (smul_inv_smul₀ hh _).symm

end Read

/-! ## Model-end coordinates -/

/-- Initial physical chart at infinity (before boosts and gauge). -/
def chart (r : Rig) : Map4 := r.YZ ∘ invert 1

/-- Exact change-of-frame formula; no matter what fields do away
from infinity, since derivatives taken with junk values still
commute with invertible linear changes. -/
lemma change_frame {B : Mat 4 4} (hb : pull (eta 4) B = eta 4) (hd : B.det ≠ 0)
    (r : Rig) (W : Map4) (G : Field) :
    Coord.pullback (fun Z => B *ᵥ W Z) (Coord.pullback (chart r) G) =
      Coord.pullback W (Coord.pullback (r.YZ ∘ invert B) G) := by
  let i : V 4 ≃L[ℝ] V 4 := (B.toLinearEquiv'
    ((B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)).invertible)).toContinuousLinearEquiv
  have ei (Z) : i Z = B *ᵥ Z := rfl
  have e : r.YZ ∘ invert B = chart r ∘ i := by
    funext Z
    dsimp only [chart, Function.comp_apply, invert]
    rw [ei, Matrix.one_mulVec, Q, Q, ← bil_pull, hb]
  have j₁ (Z) : jacmat (chart r ∘ i) Z = jacmat (chart r) (i Z) * B := by
    apply (matCL 4 4).injective
    rw [matCL_mul, matCL_jacmat, matCL_jacmat, i.comp_right_fderiv]
    rfl
  have j₂ (Z) : jacmat (i ∘ W) Z = B * jacmat W Z := by
    apply (matCL 4 4).injective
    rw [matCL_mul, matCL_jacmat, matCL_jacmat, i.comp_fderiv]
    rfl
  change Coord.pullback (i ∘ W) _ = _
  rw [e]
  funext Z
  dsimp only [Coord.pullback]
  rw [j₁, j₂, pull_mul, pull_mul]
  rfl

def Models (g : Field) (b : Blueprint) (T : Map4) : Prop :=
  ∀ {d : Hy ℝ} {x : Hy (V 3)}, Scale d → rad x ≐ 1 →
    J (d ^ (1.6 : ℝ)) (fun Z => scope d (Coord.pullback T g) Z - eta 4 - d • b.H Z) (iota x)

section

variable {g : Field} {b : Blueprint} {T T' : Map4}

lemma Models.germ (h : Models g b T)
    (he : ∃ r, ∀ Z, r < R Z → T' =ᶠ[𝓝 Z] T) :
    Models g b T' := by
  obtain ⟨r, he⟩ := he
  intro d x hd hx
  apply (h hd hx).congr
  obtain ⟨y, hn, hy⟩ := spatial_shadow hx
  filter_upwards [Read.far_germ r hd hn hy] with i hi
  have hr : r < R (d⁻¹ • iota x) := by
    rw [← iota_smul, R_iota]; exact hi.self_of_nhds
  have hc : ContinuousAt (fun Z => R (d⁻¹ • Z)) (iota x) :=
    cR.continuousAt.comp (((continuous_const (y := d⁻¹)).smul continuous_id).continuousAt)
  filter_upwards [hc.eventually (lt_mem_nhds hr)] with Z hz
  dsimp only [scope, Coord.pullback]
  rw [(he _ hz).eq_of_nhds, (he _ hz).jacmat_eq]

end

/-- Agreement on far shells. -/
def Reads (g : Hy Field) (T : Hy Map4) (D : Hy Data) : Prop :=
  ∀ {d : Hy ℝ} {x : Hy (V 3)}, Scale d → rad x ≐ 1 →
    Ev (D (d⁻¹ • x) = Read.data (Coord.pullback T g) (d⁻¹ • x))

variable {g : Hy Field} {b : Hy Blueprint} {D : Hy Data} {T : Hy Map4}
variable {d α : Hy ℝ} {x : Hy (V 3)}

/-- If an internal predicate holds for all points with the same
shadow it holds as a germ. -/
lemma near_germ {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {P : Hy (E → Prop)} {x : Hy E} {y : E} (hx : Near (𝓝 y) x)
    (h : ∀ z : Hy E, Near (𝓝 y) z → Ev (P z)) :
    Ev (∀ᶠ Z in 𝓝 x, P Z) := by
  obtain ⟨s, hs, h⟩ := exists_set_of_near P h
  filter_upwards [h, hx.ev (eventually_eventually_nhds.mpr hs)] with i hi hs
  exact hs.mono hi

lemma Reads.germ (h : Reads g T D) (hd : Scale d) (hx : rad x ≐ 1) :
    Ev (scan d D =ᶠ[𝓝 x] scan d (Read.data (Coord.pullback T g))) := by
  obtain ⟨y, hn, hy⟩ := spatial_shadow hx
  refine near_germ hn (fun z hz => ?_)
  filter_upwards [h hd (near_same (hz.map_nhds continuous_rad.continuousAt)
    (rad_pos_iff.mpr hy).ne')] with i hi
  unfold scan
  rw [hi]

/-- The equation in Reads also holds ultimately in the classical
sense for almost all family members, so we can use the sharp
(per-member) metric estimate against the model to get Stitched. -/
lemma Reads.stitched (h : Reads g T D) (hm : Ev (Models g b T)) (hb : Ev (RestModel b.H)) :
    Ev (Stitched b D) := by
  have hr : Near atTop (Nat.cast (R := ℝ) UIdx.index) :=
    tendsto_natCast_atTop_atTop.comp (near_atTop.mpr ev_index).tendsto
  have ha : Ev (∀ z, (UIdx.index : ℝ) < rad z → D z = Read.data (Coord.pullback T g) z) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    have hz' : Near atTop (rad z) := tendsto_atTop_mono' _ (hz.mono fun h => h.le) hr.tendsto
    let d : Hy ℝ := (rad z)⁻¹
    have hp : Ev (0 < rad z) := hz'.ev (eventually_gt_atTop _)
    have hd : Scale d :=
      ⟨hp.mono inv_pos.mpr, near_zero_iff.mp (hz'.map tendsto_inv_atTop_zero)⟩
    have hx : rad (d • z) ≐ 1 := by
      apply SameOrder.of_ev_eq
      filter_upwards [hp, hd.pos] with i hp hd
      rw [rad_smul, abs_of_pos hd]
      exact inv_mul_cancel₀ hp.ne'
    filter_upwards [h hd hx, hd.nz] with i hi hn
    rwa [inv_smul_smul₀ hn] at hi
  filter_upwards [ha, hm, hb] with i ha hm hb
  exact Read.stitched hb ⟨_, ha⟩ hm

/-! ## Wide propagation -/

/-- Uniform metric estimate before re-marking. -/
structure Uniform (w : ℝ) (g : Hy Field) : Prop where
  pos : 0 < w
  est {d : Hy ℝ} {X : Hy (V 4)} {Y : V 4} :
    Scale d → Near (𝓝 Y) X → |Y 0| < w * R Y →
      J (d ^ (0.62 : ℝ)) (scope d g - flatG) X

variable {w : ℝ} {X : Hy (V 4)} {Y : V 4}

lemma scope_pull {d : ℝ} (hd : d ≠ 0) (g : Field) (T : Map4) :
    scope d (Coord.pullback T g) = Coord.pullback (focus d T) (scope d g) := by
  funext Z
  dsimp only [scope, Coord.pullback]
  rw [jac_focus hd, focus, inv_smul_smul₀ hd]

lemma Uniform.near (hg : Uniform w g) (hd : Scale d)
    (ht : Transparent d T X Y) (hy : |Y 0| < w * R Y) :
    Near (𝓝 (eta 4)) ((Coord.pullback T g) (d⁻¹ • X)) := by
  have hn : Near (𝓝 (eta 4)) (scope d g (focus d T X)) :=
    add_tiny (.const _) ((j_val (hg.est hd ht.val hy)).trans_strict (hd.rpow (by norm_num)).tiny)
  have hn' := hn.tendsto.pull ht.jac.tendsto
  rw [pull_one] at hn'
  refine Near.congr hn' ?_
  filter_upwards [hd.nz] with i hi
  rw [scope, focus, inv_smul_smul₀ hi]
  rfl

variable {B : Hy (Mat 4 4)}

lemma Uniform.jet (hg : Uniform w g) (ht : Tilt α B T)
    (hb : Ev (pull (eta 4) B = eta 4)) (hd : Scale d) (hx : rad x ≐ 1) :
    J (d ^ (0.61 : ℝ)) (scope d (Coord.pullback T g) - flatG) (iota x) := by
  obtain ⟨y, hn, hy⟩ := spatial_shadow hx
  let u : Hy ℝ := d ^ (0.61 : ℝ)
  have hu : u ≺ 1 := (hd.rpow (by norm_num)).tiny
  have hy' : |iota y 0| < w * R (iota y) := by
    rw [R_iota, iota, tx_zero, abs_zero]
    exact mul_pos hg.pos (rad_pos_iff.mpr hy)
  have hjT : J 1 (focus d T) (iota x) := by
    obtain ⟨v, hv, hj⟩ := ht.small hd hx
    apply ((loosen hj hv.bound).add
      (j_id (hn.map_nhds cd_iota.continuous.continuousAt))).congr
    exact .of_forall (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
  have hjg : CloseJet u (fun Z => scope d g (focus d T Z)) flatG (iota x) (eta 4) :=
    ⟨hu, ⟨.const _, j_fixed _⟩,
      hjT.comp_left (loosen (hg.est hd (ht.clear hd hn hy).val hy')
        (hd.rpow_lt (by norm_num)).bound)⟩
  have hjb : CloseJet u (jacmat (focus d T)) (fun _ => B) (iota x) 1 :=
    ⟨hu, ⟨ht.near, j_const (near_bnd ht.near.norm)⟩, jac_jet (ht.tail hd hx).1⟩
  apply ((hjg.prodMk hjb).map (contDiffAt_id.fst.pull contDiffAt_id.snd)).diff.congr
  filter_upwards [hb, hd.nz] with i h hi
  rw [scope_pull hi]
  apply Eventually.of_forall
  intro Z
  exact congrArg ((Coord.pullback (focus d T) (scope d g) Z) - ·) h.symm

lemma Reads.jet (h : Reads g T D) (hg : Uniform w g)
    (ht : Tilt α B T) (hb : Ev (pull (eta 4) B = eta 4))
    (hd : Scale d) (hx : rad x ≐ 1) :
    J (d ^ (0.61 : ℝ)) (scan d D - Read.lin flatG) x := by
  obtain ⟨y, hn, -⟩ := spatial_shadow hx
  apply (Read.flat_est (hd.rpow (by norm_num)).tiny hn (hg.jet ht hb hd hx)).congr
  exact (h.germ hd hx).mono fun e => e.sub (EventuallyEq.refl ..)

variable {D₀ : Hy Data}

lemma data_core {g : Field} {T : Map4} {x : V 3} {a : ℝ}
    (hc : ∀ Z, a * R Z < 1 → T Z = Z) (hx : a * R (iota x) < 1) :
    Read.data (Coord.pullback T g) x = Read.data (Coord.pullback id g) x := by
  apply Read.data_congr
  have he : T =ᶠ[𝓝 (iota x)] id :=
    ((continuous_const.mul cR).continuousAt.eventually (gt_mem_nhds hx)).mono fun _ h => hc _ h
  filter_upwards [eventually_eventually_nhds.mpr he] with Z h
  have h' : T =ᶠ[𝓝 Z] id := h
  dsimp only [Coord.pullback]
  rw [h'.eq_of_nhds, h'.jacmat_eq]

lemma Reads.core (h : Reads g T D) (ht : Tilt α B T) (h₀ : Reads g id D₀)
    (hd : Scale d) (hx : rad x ≐ 1) (ha : α ≺ d) :
    Ev (scan d D =ᶠ[𝓝 x] scan d D₀) := by
  obtain ⟨y, hn, hy⟩ := spatial_shadow hx
  refine near_germ hn (fun z hz => ?_)
  have hr := near_same (hz.map_nhds continuous_rad.continuousAt) (rad_pos_iff.mpr hy).ne'
  have hs := Switch.tiny hd ha (hz.map_nhds cd_iota.continuous.continuousAt)
  filter_upwards [ht.core, h hd hr, h₀ hd hr, hs] with i hc h h₀ hs
  rw [← iota_smul] at hs
  unfold scan
  rw [h, h₀, data_core hc hs]

lemma Scale.rpow_mono (hd : Scale d) (ha : Scale α) (h : d ≲ α) {t : ℝ} (ht : 0 ≤ t) :
    d ^ t ≲ α ^ t := by
  obtain ⟨c, hc, hb⟩ := h
  apply Bound.of_at (c ^ t)
  filter_upwards [hd.pos, ha.pos, hb] with i p q h
  rw [abs_of_pos p, abs_of_pos q] at h
  rw [abs_of_pos (Real.rpow_pos_of_pos p t), abs_of_pos (Real.rpow_pos_of_pos q t),
    ← Real.mul_rpow hc.le q.le]
  exact Real.rpow_le_rpow p.le h ht

/-- Cost of the adjustment, in a slightly lighter weight, with
a uniformly infinitesimal prefactor. -/
lemma compare (h : Reads g T D) (ht : Tilt α B T) (h₀ : Reads g id D₀)
    (hg : Uniform w g) (hb : Ev (pull (eta 4) B = eta 4))
    (hd : Scale d) (hx : rad x ≐ 1) :
    J (α ^ (0.01 : ℝ) * d ^ (0.6 : ℝ)) (scan d D - scan d D₀) x := by
  by_cases ha : d ≲ α
  · have cost : d ^ (0.61 : ℝ) ≲ α ^ (0.01 : ℝ) * d ^ (0.6 : ℝ) := by
      calc
        _ ≐ d ^ (0.01 : ℝ) * d ^ (0.6 : ℝ) := .of_ev_eq (hd.pos.mono fun hp => by
          rw [← Real.rpow_add hp, show (0.01 : ℝ) + 0.6 = 0.61 by norm_num])
        _ ≲ _ := (hd.rpow_mono ht.scale ha (by norm_num)).mul .rfl
    have flat := h₀.jet hg (Tilt.identity ht.scale) (.of_forall (pull_one _)) hd hx
    apply (loosen ((h.jet hg ht hb hd hx).sub flat) cost).congr
    exact .of_forall (Eventually.of_forall fun _ => (sub_sub_sub_cancel_right ..).symm)
  · apply AllJetAt.zero.congr
    filter_upwards [h.core ht h₀ hd hx ha] with i hi
    exact hi.mono fun _ he => sub_eq_zero.mpr he

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Mark
