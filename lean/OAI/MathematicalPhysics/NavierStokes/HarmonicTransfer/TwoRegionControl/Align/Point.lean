module
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Tropical.Matrix
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace HarmonicTransfer.TwoRegionControl.Align

open Analysis.AsymptoticField
open scoped FastCol Matrix

section
variable [Scale]

abbrev unit : Set AsymptoticVector3 := ball 0 1

open Filter
open scoped Topology

lemma unit_iff {x} : x ∈ unit ↔ ‖x‖ < 1 := mem_ball_zero_iff
lemma zero_unit : 0 ∈ unit := mem_ball_self one_pos

/-- Iterate to find a point with B-value vertical. -/
def adjust (l : Shore) (B : ReturnData) (x : AsymptoticVector3) :=
  plane x - l.s⁻¹ • plane (B x)

/-- Aim at this point. -/
def mark (l : Shore) (B : ReturnData) :=
  limUnder atTop (fun n => (adjust l B)^[n] 0)

variable [p : Params]

abbrev price (i : ℚ) := Real.exp (p.B i)
abbrev m (l : Shore) := Nscl * l.s

structure Ok (l : Shore) (B : ReturnData) : Prop where
  shore : l.Good
  cove : Cove l B

structure Family (l : Shore) (B : 𝓡 → ReturnData) : Prop where
  ok (z) (hz : ‖z‖ < 1) : Ok l (B z)
  disc : CoveDisc B

/-! ## Pointing -/

abbrev core := closedBall (0 : AsymptoticVector3) ((e 170)⁻¹)
lemma core_iff {x} : x ∈ core ↔ ‖x‖ ≤ (e 170)⁻¹ := mem_closedBall_zero_iff
lemma zero_core : 0 ∈ core := mem_closedBall_self (by trop [])

variable [FarApart]

lemma core_sub : core ⊆ coveBall :=
  closedBall_subset_closedBall (by trop [])

variable {l : Shore} {B B' : ReturnData} {U : 𝓡 → ReturnData} {δ : ℝ} {x y : AsymptoticVector3}

namespace Ok
variable (h : Ok l B)
include h

lemma adjust_lip (hx : x ∈ core) (hy : y ∈ core) :
    ‖adjust l B x - adjust l B y‖ ≤ wi 0.5 * ‖x - y‖ := by
  have eqn : _ = adjust l B x - adjust l B y :=
    show l.s⁻¹ • (l.s • plane (x - y) - plane (B x - B y)) = _ by
      rw [smul_sub, inv_smul_smul₀ h.shore.pos_s.ne', plane_sub, plane_sub, smul_sub,
        sub_sub_sub_comm]; rfl
  rw [← eqn, norm_smul, norm_sub_rev]
  trop [h.cove.tangent (core_sub hx) (core_sub hy)]

lemma adjust_maps : MapsTo (adjust l B) core core := by
  have h0 : ‖adjust l B 0‖ ≤ (e 170)⁻¹ := by
    rw [adjust, plane_zero]
    trop [h.cove.center]
  intro x hx
  have hx0 := h.adjust_lip hx zero_core
  rw [sub_zero] at hx0
  rw [core_iff]
  trop [hx0, core_iff.mp hx, h0]

lemma aiming : mark l B ∈ core ∧ adjust l B (mark l B) = mark l B ∧
    Tendsto (fun n => (adjust l B)^[n] 0) atTop (𝓝 (mark l B)) := by
  obtain ⟨_, hy, e, ht⟩ := exists_fix_norm isClosed_closedBall.isComplete zero_core
    h.adjust_maps (by trop []) (fun _ hx _ hy => h.adjust_lip hx hy)
  rw [mark, ht.limUnder_eq]
  exact ⟨hy, e, ht⟩

lemma mark_mem : mark l B ∈ core := h.aiming.1

lemma mark_last : mark l B 2 = 0 := by
  rw [← h.aiming.2.1]
  simp [adjust, plane_last]

lemma mark_hit : plane (B (mark l B)) = 0 := by
  simpa [adjust, plane_tan h.mark_last, h.shore.pos_s.ne'] using h.aiming.2.1

lemma mark_lip (h' : Ok l B') (hd : CoveDist B B' δ) :
    ‖mark l B - mark l B'‖ ≤ ‖l.s‖⁻¹ * δ := by
  have t := h.cove.tangent (core_sub h.mark_mem) (core_sub h'.mark_mem)
  rw [plane_sub, plane_sub, plane_tan h.mark_last, plane_tan h'.mark_last, h.mark_hit,
    zero_sub] at t
  have e := (norm_plane_le _).trans (hd _ (core_sub h'.mark_mem))
  rw [plane_sub, h'.mark_hit, sub_zero] at e
  trop [h.shore.norm_s, t, e]

end Ok

lemma Family.mark_disc (h : Family l U) : Disc (fun z => mark l (U z)) := by
  refine Disc.of_tendsto ?_ (fun z hz => (h.ok z hz).aiming.2.2)
  intro n
  induction n with
  | zero => exact .const _
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact (ih.map planeL).sub ((Disc.const _).smul ((h.disc _ ih (fun z hz =>
      core_iff.mp (((h.ok z hz).adjust_maps.iterate n) zero_core))).map planeL))

/-! ## Normalization -/

/-- Magnification parameter; a projected component will be
magnified by its square, the transverse plane shrunk by its reciprocal. -/
abbrev mag := cpowN (p.B 300)
abbrev porthole := width 0.93
/-- Normalization length at entry. -/
abbrev lens := porthole / mag ^ 2

omit [FarApart] in
lemma lens_pos : 0 < lens :=
  div_pos (cpowN_pos _) (pow_pos (cpowN_pos _) _)

/-- Auxiliary larger disc to see the normalized return as nearly linear. -/
abbrev wide := ball (0 : AsymptoticVector3) (price 200)

lemma unit_wide : unit ⊆ wide := ball_subset_ball (by trop [])

section
variable (l : Shore) (B : ReturnData)

def zoom (x : AsymptoticVector3) := mark l B + lens • x

def surface (x : AsymptoticVector3) := l.flat (B (zoom l B x))

def height := surface l B 0 2

/-- Scaled, flattened return, centered at zero. -/
def profile (x : AsymptoticVector3) :=
  (l.s * lens)⁻¹ • (surface l B x - surface l B 0)

end

omit [FarApart] in
lemma zoom_zero : zoom l B 0 = mark l B := by simp [zoom]

omit [FarApart] in
lemma profile_zero : profile l B 0 = 0 := by simp [profile]

abbrev stage := ball (0 : AsymptoticVector3) ((e 215)⁻¹)

omit [FarApart] in
lemma rig_g (hl : l.Good) : RigOn l.g stage :=
  rigOn_ball_of_cjet (by trop []) (hl.reg.mono (subset_univ _)) (fun y _ => by
    rw [um_box_eq]; exact hl.jet y)

omit [FarApart] in
lemma rig_flat (hl : l.Good) : RigOn l.flat stage :=
  fun _ hp hm => hp.sub ((rig_g hl hp hm).map vertical)

namespace Ok
variable (h : Ok l B)
include h

omit h in
lemma zoom_near (hx : x ∈ wide) :
    zoom l B x ∈ ball (mark l B) (Real.exp (-p.B 271)) := by
  rw [zoom, mem_ball, dist_eq_norm, add_sub_cancel_left]
  trop [mem_ball_zero_iff.mp hx]

lemma zoom_sub : ball (mark l B) (Real.exp (-p.B 271)) ⊆ core := by
  intro x hx
  rw [core_iff]
  trop [mem_ball.mp hx, core_iff.mp h.mark_mem]

lemma zoom_in (hx : x ∈ wide) : zoom l B x ∈ coveBall :=
  core_sub (h.zoom_sub (zoom_near hx))

lemma height_bound : ‖height l B‖ ≤ (e 193)⁻¹ := by
  rw [height, surface, l.flat_last]
  exact h.cove.thin (h.zoom_in (unit_wide zero_unit))

lemma surface_base : surface l B 0 = vertical (height l B) := by
  have hz : plane (surface l B 0) = 0 := by
    rw [surface, l.plane_flat, zoom_zero, h.mark_hit]
  simpa only [vertical_apply, height, hz, zero_add] using (plane_split (surface l B 0)).symm

lemma oscillation (hx : x ∈ wide) :
    ‖surface l B x - surface l B 0‖ ≤ ‖l.s * lens‖ * ‖x‖ := by
  rw [surface, surface, h.shore.flat_norm_sub]
  refine (h.cove.lip (h.zoom_in hx) (h.zoom_in (unit_wide zero_unit))).trans ?_
  rw [zoom_zero, zoom, add_sub_cancel_left]
  rw [norm_smul, norm_mul, mul_assoc]

lemma focus (hx : x ∈ wide) : B (zoom l B x) ∈ stage := by
  have hh : ‖surface l B 0‖ ≤ (e 193)⁻¹ := by
    rw [h.surface_base, vertical_apply, Pi.norm_single]
    exact h.height_bound
  rw [stage, mem_ball_zero_iff, ← h.shore.norm_flat]
  change ‖surface l B x‖ < _
  trop [hh, h.oscillation hx, mem_ball_zero_iff.mp hx, h.shore.norm_s]

lemma profile_norm (hx : x ∈ wide) : ‖profile l B x‖ ≤ ‖x‖ := by
  rw [profile]
  trop [h.oscillation hx]

lemma profile_bound (hx : x ∈ unit) : ‖profile l B x‖ ≤ 1 :=
  (h.profile_norm (unit_wide hx)).trans (unit_iff.mp hx).le

lemma profile_top (hx : x ∈ unit) :
    ‖plane (profile l B x - x)‖ ≤ wi 0.5 := by
  have ht := h.cove.tangent (h.zoom_in (unit_wide hx)) (h.zoom_in (unit_wide zero_unit))
  have eqn : zoom l B x - zoom l B 0 = lens • x := by rw [zoom_zero, zoom, add_sub_cancel_left]
  have hn : l.s * lens ≠ 0 := mul_ne_zero h.shore.pos_s.ne' lens_pos.ne'
  rw [eqn, plane_smul, smul_smul] at ht
  rw [profile, plane_sub, plane_smul, surface, surface, plane_sub, l.plane_flat,
    l.plane_flat, ← plane_sub, ← inv_smul_smul₀ hn (plane x), ← smul_sub]
  trop [ht, unit_iff.mp hx]

lemma profile_reg : RegularOn (profile l B) wide :=
  (RegularOn.const _).smul <|
    (h.shore.regular_flat.after (h.cove.reg.comp
      ((RegularOn.const _).add ((RegularOn.const _).smul .id)) (fun _ => h.zoom_in))).sub (.const _)

lemma profile_rig : RigOn (profile l B) wide := by
  have m := h.zoom_sub.trans core_sub
  have hB : RigOn B (ball (mark l B) (Real.exp (-p.B 271))) :=
    rigOn_ball_of_cjet (by trop []) (h.cove.reg.mono m) (fun x hx => by
      rw [um_box_eq]; exact h.cove.jet x (m hx))
  intro u hu hm
  have hs : Disc (fun z => surface l B (u z)) :=
    rig_flat h.shore (hB ((Disc.const _).add ((Disc.const _).smul hu))
      (fun z hz => zoom_near (hm z hz))) (fun z hz => h.focus (hm z hz))
  exact (Disc.const _).smul (hs.sub (.const _))

variable (h' : Ok l B') (hd : CoveDist B B' δ)
include h' hd

lemma surface_lip (hx : x ∈ wide) : ‖surface l B x - surface l B' x‖ ≤ δ := by
  rw [surface, surface, h.shore.flat_norm_sub, ← sub_add_sub_cancel _ (B (zoom l B' x))]
  have e := h.cove.lip (h.zoom_in hx) (h'.zoom_in hx)
  have eqn : zoom l B x - zoom l B' x = mark l B - mark l B' :=
    add_sub_add_right_eq_sub ..
  rw [eqn] at e
  trop [e, h.mark_lip h' hd, hd _ (h'.zoom_in hx)]

lemma height_lip : ‖height l B - height l B'‖ ≤ δ :=
  (norm_le_pi_norm _ 2).trans (h.surface_lip h' hd (unit_wide zero_unit))

lemma profile_lip (hx : x ∈ wide) :
    ‖profile l B x - profile l B' x‖ ≤ price 300.5 * δ := by
  rw [profile, profile, ← smul_sub, sub_sub_sub_comm]
  trop [h.surface_lip h' hd hx, h.surface_lip h' hd (unit_wide zero_unit), h.shore.norm_s]

end Ok

namespace Family
variable (h : Family l U)
include h

lemma surface_disc (hx : x ∈ wide) : Disc (fun z => surface l (U z) x) :=
  rig_flat (h.ok 0 (by simp)).shore
    (h.disc _ (h.mark_disc.add (.const _)) (fun z hz =>
      core_iff.mp ((h.ok z hz).zoom_sub (Ok.zoom_near hx))))
    (fun z hz => (h.ok z hz).focus hx)

lemma height_disc : Disc (fun z => height l (U z)) :=
  (h.surface_disc (unit_wide zero_unit)).apply 2

lemma profile_disc (hx : x ∈ wide) : Disc (fun z => profile l (U z) x) :=
  (Disc.const _).smul ((h.surface_disc hx).sub (h.surface_disc (unit_wide zero_unit)))

end Family

/-! ## Volume -/

section
omit p [FarApart]

lemma shear_det {g : AsymptoticVector3 → 𝓡} (hg : RegularAt g x) :
    (jacobianWithin univ (fun y => y - vertical (g y)) x).det =
      1 - dirDerivWithin univ (asymptoticUnitVec 2) g x := by
  rw [Matrix.det_fin_three]
  simp only [jacobianWithin_apply, RegularAt.id.cdr.dirDerivWithin_sub
    (hg.clm vertical).cdr, hg.cdr.dirDerivWithin_clm,
    dirDerivWithin_id uniqueDiffWithinAt_univ]
  simp [asymptoticUnitVec, vertical_apply]

/-- Vanishing normal derivative of tangential data. -/
lemma shear_dirDerivWithin {g : AsymptoticVector3 → 𝓡}
    (hg : Regular g) (hp : ∀ y, g (plane y) = g y) :
    dirDerivWithin univ (asymptoticUnitVec 2) g x = 0 := by
  have e : dirDerivWithin univ (asymptoticUnitVec 2) plane x = 0 := by
    change dirDerivWithin univ (asymptoticUnitVec 2) (fun y => planeL y) x = 0
    rw [RegularAt.id.cdr.dirDerivWithin_clm, dirDerivWithin_id uniqueDiffWithinAt_univ]
    exact plane_normal 1
  rw [← show (fun y => g (plane y)) = g from funext hp,
    (hg.regAt univ_mem).cdr.dirDerivWithin_comp
      (regular_plane.regAt univ_mem).cdr (mapsTo_univ ..), e]
  simp [dirDerivWithin]

end

omit [FarApart] in
lemma flat_det (hl : l.Good) : (jacobianWithin univ l.flat x).det = 1 :=
  (shear_det (hl.reg.regAt univ_mem)).trans
    (by rw [shear_dirDerivWithin hl.reg hl.plane_eq, sub_zero])

lemma Ok.profile_det (h : Ok l B) (hx : x ∈ unit) :
    (jacobianWithin univ (profile l B) x).det = (m l ^ 3)⁻¹ := by
  have hj := h.zoom_in (unit_wide hx)
  unfold profile
  rw [det_jacobianWithin_smul_left, jacobianWithin_sub_const]
  change _ * (jacobianWithin univ (fun y => (l.flat ∘ B) (mark l B + lens • y)) x).det = _
  rw [jacobianWithin_on_affine, Matrix.det_smul, Fintype.card_fin, ← zoom,
    det_jacobianWithin_comp_left (flat_det h.shore)
      (h.cove.reg.regAt (isOpen_coveBall.mem_nhds hj)).diff,
    h.cove.det _ hj, inv_pow, m, mul_pow, mul_pow]
  rw [mul_inv, mul_inv, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ lens_pos.ne'), mul_comm]

/-! ## Normal and slope -/

open scoped MatRules DiffRules

section
omit p [FarApart]

lemma jet_rig_ball {f : ReturnData} {A r} (hr : 0 < r)
    (hf : RegularOn f (ball 0 r)) (hg : RigOn f (ball 0 r))
    (ha : ∀ x ∈ ball 0 r, ‖f x‖ ≤ A) (hx : x ∈ ball 0 r) :
    JetBound (closedBall 0 r) f x A := by
  rw [← um_box_eq]
  have h := discRegion_ball (x := (0 : AsymptoticVector3)) hr le_rfl
  exact (hg.discMap ha h).cjet h hf.ni hx

end

lemma dirDerivWithin_rig {f : ReturnData} (hr : RegularOn f wide) (hf : RigOn f wide)
    {A : ℝ} (ha : ∀ x ∈ unit, ‖f x‖ ≤ A) (j : Fin 3) :
    ‖dirDerivWithin univ (asymptoticUnitVec j) f 0‖ ≤ A :=
  (jet_rig_ball one_pos (hr.mono unit_wide)
    (hf.mono unit_wide) ha zero_unit).bound [asymptoticUnitVec j]
    (by simp [norm_asymptoticUnitVec])

def col (l : Shore) (B : ReturnData) (j : Fin 3) :=
  dirDerivWithin univ (asymptoticUnitVec j) (profile l B) 0

/-- Cross product of first two columns; last entry near one. -/
def normal (l : Shore) (B : ReturnData) := col l B 0 ⨯₃ col l B 1
def minor (l : Shore) (B : ReturnData) := normal l B 2

/-- Negative normalized normal, to serve as slope on the tangent plane. -/
def slope (l : Shore) (B : ReturnData) := -((minor l B)⁻¹ • normal l B)

omit p [FarApart] in
lemma cross_last (u v : AsymptoticVector3) :
    (plane u ⨯₃ plane v) 2 = (u ⨯₃ v) 2 := by simp [plane, cross_apply]

attribute [local trop_rule] norm_plane_le

namespace Ok
variable (h : Ok l B)
include h

lemma profile_at (hx : x ∈ unit) : RegularAt (profile l B) x :=
  h.profile_reg.regAt (isOpen_ball.mem_nhds (unit_wide hx))

lemma col_bound (j) : ‖col l B j‖ ≤ 1 :=
  dirDerivWithin_rig h.profile_reg h.profile_rig (fun _ => h.profile_bound) j

lemma col_top (j) : ‖plane (col l B j - asymptoticUnitVec j)‖ ≤ wi 0.5 := by
  have hc := dirDerivWithin_rig ((h.profile_reg.sub .id).clm planeL)
    ((h.profile_rig.sub .id).map planeL) (fun _ => h.profile_top) j
  have hr := h.profile_at zero_unit
  rw [(hr.sub .id).cdr.dirDerivWithin_clm, hr.cdr.dirDerivWithin_sub RegularAt.id.cdr,
    dirDerivWithin_id uniqueDiffWithinAt_univ] at hc
  exact hc

lemma normal_bound : ‖normal l B‖ ≤ 1 := by
  rw [normal]
  trop [h.col_bound 0, h.col_bound 1]

lemma minor_near : ‖minor l B - 1‖ ≤ wi 0.5 := by
  have c : (plane (asymptoticUnitVec 0) ⨯₃ plane (asymptoticUnitVec 1)) 2 =
    1 := by rw [cross_last]; simp [asymptoticUnitVec, cross_apply]
  rw [minor, normal, ← cross_last, ← c, ← Pi.sub_apply]
  refine (norm_le_pi_norm _ 2).trans ?_
  have g j := h.col_top j
  simp only [plane_sub] at g
  trop [g 0, g 1, h.col_bound 0, norm_asymptoticUnitVec (1 : Fin 3)]

lemma minor_norm : ‖minor l B‖ = 1 := by trop [h.minor_near]
lemma minor_ne : minor l B ≠ 0 := norm_pos_iff.mp (by trop [h.minor_norm])

lemma slope_bound : ‖slope l B‖ ≤ 1 := by
  rw [slope]
  trop [h.minor_norm, h.normal_bound]

lemma col_lip (h' : Ok l B') (hd : CoveDist B B' δ) (j) :
    ‖col l B j - col l B' j‖ ≤ price 300.5 * δ := by
  have hc := dirDerivWithin_rig (h.profile_reg.sub h'.profile_reg) (h.profile_rig.sub h'.profile_rig)
    (fun _ hx => h.profile_lip h' hd (unit_wide hx)) j
  rw [(h.profile_at zero_unit).cdr.dirDerivWithin_sub (h'.profile_at zero_unit).cdr] at hc
  exact hc

lemma slope_lip (h' : Ok l B') (hd : CoveDist B B' δ) :
    ‖slope l B - slope l B'‖ ≤ price 300.5 * δ := by
  have n : ‖normal l B - normal l B'‖ ≤ price 300.5 * δ := by
    unfold normal
    trop [h.col_bound 0, h'.col_bound 1, h.col_lip h' hd 0, h.col_lip h' hd 1]
  have s : ‖minor l B - minor l B'‖ ≤ price 300.5 * δ := (norm_le_pi_norm _ 2).trans n
  rw [slope, slope]
  trop [n, s, h.minor_norm, h'.minor_norm, h.normal_bound, h'.normal_bound]

end Ok

lemma Family.slope_disc (h : Family l U) : Disc (fun z => slope l (U z)) := by
  have hc j : Disc (fun z => col l (U z) j) := by
    refine Disc.cd ?_ (fun z hz => (h.ok z hz).profile_at zero_unit) _
    filter_upwards [isOpen_ball.mem_nhds (unit_wide zero_unit)] with y hy
    exact h.profile_disc hy
  have hn : Disc (fun z => normal l (U z)) := (hc 0).bilin (hc 1) crossBiLinear
  have hm : Disc (fun z => minor l (U z)) := hn.apply 2
  exact ((hm.inv_of_norm_le (fun z hz =>
    by rw [(h.ok z hz).minor_norm, (h.ok 0 (by simp)).minor_norm])).smul hn).neg

/-! ## Normalization to a volume germ -/

section
omit p [FarApart]

/-- Tangential slope. Any vector gives one. -/
def readout (k : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] 𝓡 := (dotBiLinear k).comp planeL

lemma readout_apply (k x) : readout k x = k ⬝ᵥ plane x := rfl

lemma readout_plane (k x) : readout k (plane x) = readout k x := by
  rw [readout_apply, readout_apply, plane_plane]

lemma norm_readout (k) : ‖readout k‖ ≤ ‖k‖ :=
  (readout k).opNorm_le_bound (norm_nonneg _) fun x => by rw [readout_apply]; trop []

def last : AsymptoticVector3 →L[𝓡] 𝓡 := .proj 2

def liftRow (c : 𝓡) (k : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] 𝓡 :=
  last - c • (last - readout k)

/-- Subtract slope, then expand vertically by factor c. -/
def pivot (c : 𝓡) (k : AsymptoticVector3) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  ContinuousLinearMap.id .. - vertical.comp (liftRow c k)

lemma pivot_plane (c k x) : plane (pivot c k x) = plane x := plane_drop ..

lemma pivot_last (c k x) : pivot c k x 2 = c * (x 2 - readout k x) := by
  change x 2 - vertical (x 2 - c * (x 2 - readout k x)) 2 = _
  simp [vertical_apply]

lemma pivot_det (c k x) : (jacobianWithin univ (pivot c k) x).det = c := by
  have h : RegularAt (fun y => liftRow c k y) x := RegularAt.id.clm _
  change (jacobianWithin univ (fun y => y - vertical (liftRow c k y)) x).det = c
  rw [shear_det h, RegularAt.id.cdr.dirDerivWithin_clm, dirDerivWithin_id uniqueDiffWithinAt_univ]
  change 1 - (asymptoticUnitVec (2 : Fin 3) 2 - c *
    (asymptoticUnitVec (2 : Fin 3) 2 - readout k (asymptoticUnitVec 2))) = _
  simp [asymptoticUnitVec, readout_apply, plane_normal]

end

/-- Profile, after shearing vertically to level the
tangent plane at zero, then expanding vertically to fix volume. -/
def targetMap (l : Shore) (B : ReturnData) (x : AsymptoticVector3) :=
  pivot (m l ^ 3) (slope l B) (profile l B x)

omit [FarApart] in
lemma target_zero (l B) : targetMap l B 0 = 0 := by rw [targetMap, profile_zero, map_zero]

lemma Family.target_disc (h : Family l U) (hx : x ∈ unit) :
    Disc (fun z => targetMap l (U z) x) := by
  have f := h.profile_disc (unit_wide hx)
  exact f.sub (((f.map last).sub ((Disc.const _).mul
    ((f.map last).sub (h.slope_disc.bilin (f.map planeL) dotBiLinear)))).map vertical)

omit [FarApart] in
lemma m_pos (hl : l.Good) : 0 < m l := mul_pos (cpowN_pos _) hl.pos_s

omit [FarApart] in
lemma cove_nonneg (hd : CoveDist B B' δ) : 0 ≤ δ :=
  (norm_nonneg _).trans (hd 0 zero_mem_coveBall)

namespace Ok
variable (h : Ok l B)
include h

lemma target_reg : RegularOn (targetMap l B) unit :=
  (h.profile_reg.mono unit_wide).clm _

lemma target_rig : RigOn (targetMap l B) unit :=
  (h.profile_rig.mono unit_wide).map _

lemma target_det (hx : x ∈ unit) : (jacobianWithin univ (targetMap l B) x).det = 1 := by
  unfold targetMap
  rw [← comp_def, jacobianWithin_comp (by fun_prop) (h.profile_at hx).diff, Matrix.det_mul, pivot_det,
    h.profile_det hx, mul_inv_cancel₀ (pow_ne_zero _ (m_pos h.shore).ne')]

lemma target_lip (h' : Ok l B') (hd : CoveDist B B' δ) (hx : x ∈ unit) :
    ‖targetMap l B x - targetMap l B' x‖ ≤ price 301 * δ := by
  have k := h.profile_lip h' hd (unit_wide hx)
  have t : ‖plane (profile l B x) - plane (profile l B' x)‖ ≤ price 300.5 * δ :=
    by rw [← plane_sub]; exact (norm_plane_le _).trans k
  have z : ‖profile l B x 2 - profile l B' x 2‖ ≤ price 300.5 * δ :=
    (norm_le_pi_norm _ 2).trans k
  rw [targetMap, targetMap, plane_split_norm, plane_sub, pivot_plane, pivot_plane, Pi.sub_apply,
    pivot_last, pivot_last, ← mul_sub, sub_sub_sub_comm, readout_apply, readout_apply]
  trop [cove_nonneg hd, z, t, h.slope_bound, h.slope_lip h' hd, h'.profile_bound hx, h.shore.norm_s]

/-- Normal component of the profile derivative, by adjugate. -/
lemma normal_dirDerivWithin (x) :
    normal l B ⬝ᵥ dirDerivWithin univ x (profile l B) 0 = (m l ^ 3)⁻¹ * x 2 := by
  let J := jacobianWithin univ (profile l B) 0
  have e : J.adjugate 2 = normal l B := CrossMatrix.adjugate_eq_cross ..
  rw [← jacobianWithin_mulVec, ← e]
  change (J.adjugate *ᵥ J *ᵥ x) 2 = _
  rw [adj_mulVec, show J.det = _ from h.profile_det zero_unit]
  rfl

lemma minor_mul (x) :
    minor l B * targetMap l B x 2 = m l ^ 3 * (normal l B ⬝ᵥ profile l B x) := by
  rw [targetMap, pivot_last, slope, readout_apply, neg_dotProduct, smul_dotProduct, smul_eq_mul,
    mul_left_comm, sub_neg_eq_add, mul_add, mul_inv_cancel_left₀ h.minor_ne,
    plane, dotProduct_sub, dotProduct_single]
  rw [minor, add_sub_cancel]

/-- Remainder on the unit ball by jet control on the much wider disc. -/
lemma profile_error (hx : x ∈ unit) :
    ‖profile l B x - dirDerivWithin univ x (profile l B) 0‖ ≤ (price 200)⁻¹ := by
  have p : 0 < price 200 := by trop []
  have b y (hy : y ∈ wide) := (h.profile_norm hy).trans (mem_ball_zero_iff.mp hy).le
  have e := h.profile_reg.approx_closedBall isOpen_ball
    (fun _ => jet_rig_ball p h.profile_reg h.profile_rig b) p
    (closedBall_subset_ball (by trop [])) (mem_closedBall_self zero_le_one)
    (ball_subset_closedBall hx)
  rw [profile_zero, sub_zero, sub_zero] at e
  trop [e, unit_iff.mp hx]

lemma target_bound (hx : x ∈ unit) : ‖targetMap l B x - x‖ ≤ wi 0.5 := by
  rw [plane_split_norm, Pi.sub_apply]
  refine max_le ?_ ?_
  · rw [plane_sub, targetMap, pivot_plane, ← plane_sub]
    exact h.profile_top hx
  rw [← one_mul ‖_‖, ← h.minor_norm, ← norm_mul, mul_sub, h.minor_mul,
    ← sub_add_sub_cancel _ (x 2)]
  have e : m l ^ 3 * (normal l B ⬝ᵥ profile l B x) - x 2 =
      m l ^ 3 * (normal l B ⬝ᵥ (profile l B x - dirDerivWithin univ x (profile l B) 0)) := by
    rw [dotProduct_sub, h.normal_dirDerivWithin, mul_sub,
      mul_inv_cancel_left₀ (pow_ne_zero _ (m_pos h.shore).ne')]
  rw [e, ← neg_sub _ (x 2), ← sub_one_mul]
  trop [h.normal_bound, h.profile_error hx, h.shore.norm_s, h.minor_near,
    (norm_le_pi_norm x 2).trans (unit_iff.mp hx).le]

end Ok
end

end HarmonicTransfer.TwoRegionControl.Align

end

end

end OAI.MathematicalPhysics.NavierStokes
