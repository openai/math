module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber.Rim
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber.Proof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Vacuum
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Physical
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Archway.ExtensionLock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingTransport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Distinguishing exteriors up to isometry
-/

set_option autoImplicit false

noncomputable section

section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching
open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground Stabilization.IsoChamber Stabilization.Obstruction
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "M" => V 4
local notation "G" => Ten ℝ

section

/-!
## Transport: extension by zero and periodization

Isometries are only given on the chamber, which has boundary.
We will move fields there and need a regular spatial torus field
with zeroes outside. First, the general paste step.
-/

public abbrev R : ℝ := rflip 0.130
public abbrev room := cylinder R
abbrev away := ballE 0.130

variable {z : M}

lemma R_pos : 0 < R := rflip_pos (by norm_num)

public lemma mem_room : z ∈ room ↔ 0.130 ≤ radF (sp z) :=
  (le_radF_iff (by norm_num) (by norm_num)).symm

public lemma mem_inside : z ∈ inside R ↔ 0.130 < radF (sp z) :=
  (lt_radF_iff (by norm_num) (by norm_num)).symm

lemma room_close (hz : z ∈ room) : z ∈ closure (interior room) :=
  closure_mono (interior_maximal inside_sub isOpen_inside) (dense_inside R_pos hz)

lemma away_open : IsOpen away := isOpen_lt continuous_torRadF continuous_const

lemma room_shift (hz : z ∈ room) (T : ℝ) : z + tx T 0 ∈ room := by
  show rad (sp _) ≤ _
  rwa [sp_add, sp_tx, add_zero]

open SmoothBranching.Micro Stabilization.Branching.Micro

lemma room_cube (hz : z ∈ room) : sp z ∈ interior cube :=
  interior_cube_of_radF ((by norm_num : (0.1 : ℝ) ≤ 0.130).trans (mem_room.mp hz))

lemma all_space {q : M → Prop}
    (in_room : ∀ z ∈ room, q z) (out : ∀ z, sp z ∈ away → q z)
    (per : ∀ z n, q (z + tx 0 (grid n)) → q z) (z) : q z := by
  by_cases hz : sp z ∈ away
  · exact out z hz
  rw [away, ballE_eq_outer (by norm_num) (by norm_num), outer, notMem_compl_iff] at hz
  obtain ⟨n,h⟩ := hz
  exact per z n (in_room _ (by show rad (sp _) ≤ R; rwa [sp_add, sp_tx]))

open scoped Classical

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Keep in chamber, extend by zero, periodize. -/
def paste : (M → E) →ₗ[ℝ] Ground E :=
  LinearMap.pi fun t => LinearMap.pi fun x =>
    if x ∈ away then 0 else LinearMap.proj (tx t (Archway.roll x))

lemma paste_out (w : M → E) {z : M} (hz : sp z ∈ away) : (paste w).uncurry z = 0 := by
  rw [paste, Ground.uncurry, LinearMap.pi_apply, LinearMap.pi_apply, ite_eq_left hz]
  rfl

lemma paste_here (w : M → E) (hz : z ∈ room) : (paste w).uncurry z = w z := by
  have ne : sp z ∉ away := by
    rw [away, mem_ballE, torRadF_eq (interior_subset (room_cube hz))]
    exact not_lt.mpr (mem_room.mp hz)
  rw [paste, Ground.uncurry, LinearMap.pi_apply, LinearMap.pi_apply, ite_eq_right ne,
    Archway.roll_eq_depth (le_trans (by norm_num) (mem_room.mp hz)), tx_sp]
  rfl

lemma paste_per (w : M → E) : (paste w).Per univ := by
  intro t _ x n
  simp only [paste, LinearMap.pi_apply, away, mem_ballE, torRadF_per x n, Archway.roll_per x n]

lemma paste_adv {w v : M → E} {T : ℝ}
    (adv : ∀ z ∈ room, w (z + tx T 0) = v z) :
    advance T (paste w) = paste v := by
  apply ext_field
  rw [advance_uncurry]
  refine funext (all_space (fun z hz => ?_) (fun z hz => ?_) (fun z n h => ?_))
  · rw [paste_here _ (room_shift hz T), paste_here _ hz, adv z hz]
  · rw [paste_out w (by rwa [sp_add, sp_tx, add_zero]), paste_out v hz]
  · rwa [add_right_comm, per_iff.mp (paste_per w) n, per_iff.mp (paste_per v) n] at h

lemma paste_supported {k m n : ℕ} {T : ℝ} {f : M → M} {u : Ground F} {w : M → E}
    (hu : Supported away n u) (hf : Extends m T R f) (maps : MapsTo f room room)
    (reg : ∀ z ∈ room, ContDiffAt ℝ k w z)
    (van : ∀ z, u.uncurry (f z) = 0 → w z = 0) :
    Supported away k (paste w) := by
  have per := per_iff.mp (paste_per w)
  refine ⟨class_iff.mpr (contDiff_iff_contDiffAt.mpr ?_), per_iff.mpr per, fun t x hx => ?_⟩
  · refine all_space ?_ ?_ ?_
    · intro z hz
      refine (reg z hz).congr_of_eventuallyEq ?_
      have into {y : M} (hy : y ∈ room) : ∀ᶠ v in 𝓝 y, v ∉ room → sp v ∈ away := by
        filter_upwards [continuous_sp.continuousAt (mem_interior_iff_mem_nhds.mp (room_cube hy))]
          with v hv h
        rw [mem_room, not_le] at h
        rw [away, mem_ballE, torRadF_eq hv]
        exact h
      filter_upwards [hf.detects z hz, into hz,
        (hf.regular z hz).continuousAt.eventually (into (maps hz))] with y det hy hfy
      by_cases h : y ∈ room
      · exact paste_here w h
      · exact (paste_out w (hy h)).trans (van _ (hu.eqZero (hfy (mt det h)))).symm
    · intro z hz
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(away_open.preimage continuous_sp).eventually_mem hz] with v hv
      exact paste_out w hv
    · intro z n h
      exact (h.comp (g := (paste w).uncurry) z (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => (per n y).symm)
  · have e := paste_out w (z := tx t x) (by rwa [sp_tx])
    rwa [uncurry_tx] at e

end

section

/-!
## Isometries transport vacuum packets

Given an isometry of exteriors commuting with a time translation,
we can move the vacuum packets with that return time. Pure gauge
can be transported back. We don't require the extension of the
isometry to be periodic off the chamber.
-/

open Stabilization.Regauge _root_.Matrix SmoothBranching.WJ Stabilization.Branching.WJ

variable {T : ℝ} {u v : Ground G} {f l : M → M} {z : M}

lemma physical_eq (u : Ground G) (z : M) :
    mat (gland .e u z) = physical u z :=
  (congrFun physical_mat z).symm

lemma physical_ne (hu : Reduced.Good (u.uncurry z)) :
    (physical u z).det ≠ 0 := by
  rw [← physical_eq]
  exact gland_det _ hu

lemma gland_match (hf : Preserves R (physical v) (physical u) f) :
    EqOn (gland .e v) (fun z => pullMat (jacmat f z) *ᵥ gland .e u (f z)) room := by
  intro z hz
  apply mat_injective
  rw [mat_pullMat, physical_eq, physical_eq]
  exact (hf.pulls hz).symm

lemma jac_echo (hf : Preserves R (physical v) (physical u) f)
    (ef : Extends 257 T R f) (hz : z ∈ room) :
    jacmat f (z + tx T 0) = jacmat f z := by
  have e : EqOn (fun y => f (y + tx T 0)) (fun y => f y + tx T 0) room :=
    fun _ hy => ef.commutes _ hy
  have hd := D_eq e hz (uniqueDiff R_pos)
    ((hf.diff (room_shift hz T)).comp z (differentiableAt_id.add_const _))
    ((hf.diff hz).add_const _)
  rw [fderiv_comp_add_right, fderiv_add_const] at hd
  exact Matrix.ext_of_mulVec_single (fun i => by rw [jacmat_mulVec, jacmat_mulVec, hd])

lemma jac_left (p : Pair R (physical v) (physical u) f l) (hz : z ∈ room) :
    jacmat l (f z) * jacmat f z = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [one_mulVec, ← mulVec_mulVec, jacmat_mulVec, jacmat_mulVec]
  exact DFunLike.congr_fun (p.D_left R_pos hz) _

/-! ### Pulling metric variations -/

open Stabilization.Branching.EAlg.Reduced

def raw (f : M → M) (u v : Ground G) : Ground G →ₗ[ℝ] (M → G) where
  toFun a z := (Reduced.lift (v.uncurry z))⁻¹ *ᵥ
    ((Real.exp (theta (seam .e z) (v.uncurry z)))⁻¹ •
      (pullMat (jacmat f z) *ᵥ dGland .e u a (f z)))
  map_add' a b := funext fun z => by
    rw [dGland_add, mulVec_add, smul_add, mulVec_add]
    rfl
  map_smul' c a := funext fun z => by
    rw [dGland_smul, mulVec_smul (pullMat _), smul_comm _ c, mulVec_smul]
    rfl

def move (f : M → M) (u v : Ground G) := paste.comp (raw f u v)

lemma d_move (f : M → M) (u v a : Ground G) (gv : ∀ z, Good (v.uncurry z))
    (hz : z ∈ room) :
    dGland .e v (move f u v a) z = pullMat (jacmat f z) *ᵥ dGland .e u a (f z) := by
  rw [dGland, move, LinearMap.comp_apply, paste_here _ hz, raw,
    LinearMap.coe_mk, AddHom.coe_mk, mv_inv (lift_det (gv z)), smul_inv_smul₀ (Real.exp_ne_zero _)]

lemma d_advance {a : Ground G} (hu : Function.Periodic u T) (z : M) :
    dGland .e u a (z + tx T 0) = Real.exp (2 * T) • dGland .e u (advance T a) z := by
  have e := congrFun (dGland_shift .e hu (du := a) (dv := advance T a) (fun _ => rfl)) z
  rwa [show Cyl.Ch.sgn .e = 1 from rfl, one_mul] at e

section

variable (hu : Background T away 257 u) (hv : Background T away 257 v)
  (hf : Preserves R (physical v) (physical u) f) (ef : Extends 257 T R f)
  {a : Ground G}

include hu hv hf ef

lemma move_supported (ha : Supported away 256 a) :
    Supported away 256 (move f u v a) := by
  refine paste_supported ha ef hf.maps ?_ ?_
  · intro z hz
    have cv := Obstruction.cd hv.regular 256 (by decide) (z := z)
    exact ((lift_cd cv).matrix_inv (lift_det (hv.good z))).matrix_mulVec
      (((theta_cd (seam_cd .e) cv).exp.fun_inv (Real.exp_ne_zero _)).fun_smul
        (pullMat_jac_cd (ef.regular z hz)
          (dGland_cd .e (Obstruction.cd hu.regular 256 (by decide)) (ha.regular.at trivial))))
  · intro z hz
    rw [raw, LinearMap.coe_mk, AddHom.coe_mk, dGland, hz,
      mulVec_zero, smul_zero, mulVec_zero, smul_zero, mulVec_zero]

lemma move_shift :
    advance T (move f u v a) = move f u v (advance T a) := by
  refine paste_adv fun z hz => ?_
  have eq := d_move f u v a hv.good (room_shift hz T)
  rw [d_advance hv.periodic, jac_echo hf ef hz, ef.commutes _ hz, d_advance hu.periodic,
    mulVec_smul, ← d_move f u v _ hv.good hz,
    smul_right_inj (Real.exp_ne_zero _), dGland_inj _ (hv.good z), advance_uncurry] at eq
  simpa only [move, LinearMap.comp_apply, paste_here _ (room_shift hz T), paste_here _ hz] using eq

end

lemma move_vacuum [CovarianceAPI]
    (hu : Background T away 257 u) (hv : Background T away 257 v)
    (hf : Preserves R (physical v) (physical u) f) (ef : Extends 257 T R f)
    {a : Ground G} (ha : Supported away 256 a) (eq : dWeft .e u a = 0) :
    dWeft .e v (move f u v a) = 0 := by
  have hb := move_supported hu hv hf ef ha
  refine funext (all_space ?_ ?_ ?_)
  · intro z hz
    have cu := Obstruction.cd hu.regular 2 (by decide) (z := f z)
    have cv := Obstruction.cd hv.regular 2 (by decide) (z := z)
    have e : dWeft .e v (move f u v a) z = weigh (jacmat f z) *ᵥ dWeft .e u a (f z) := by
      unfold dWeft
      exact ein_lin_overlap ((ef.regular z hz).of_le (by decide))
        (jac_ne (hf.pulls hz) (physical_ne (hv.good z)))
        (gland_cd .e cu) (gland_cd .e cv) (gland_det .e (hu.good _))
        (room_close hz) (gland_match hf)
        (dGland_cd .e cu (Obstruction.cd ha.regular 2 (by decide)))
        (dGland_cd .e cv (Obstruction.cd hb.regular 2 (by decide)))
        (fun _ => d_move f u v a hv.good) 0
    rw [e, eq, Pi.zero_apply, mulVec_zero, Pi.zero_apply]
  · exact fun _ hz => hv.dWeft_exterior (by decide) (hb.of_le (by decide)) (subset_closure hz)
  · exact fun z n h => (period_dWeft hv.per hb.per n z).symm.trans h

/-! ### Pulling gauge fields (opposite direction) -/

def backRaw (l : M → M) : Ground M →ₗ[ℝ] (M → M) where
  toFun w z := (jacmat l z)⁻¹ *ᵥ w.uncurry (l z)
  map_add' a b := funext fun z => mulVec_add _ (a.uncurry (l z)) (b.uncurry (l z))
  map_smul' c a := funext fun z => mulVec_smul _ c (a.uncurry (l z))

def back (l : M → M) := paste.comp (backRaw l)

lemma back_here (l : M → M) (w : Ground M) (hz : z ∈ room) :
    (back l w).uncurry z = (jacmat l z)⁻¹ *ᵥ w.uncurry (l z) :=
  paste_here (backRaw l w) hz

lemma back_supported (hu : Background T away 257 u)
    (hl : Preserves R (physical u) (physical v) l) (el : Extends 257 T R l)
    {w : Ground M} (hw : Supported away 128 w) : Supported away 128 (back l w) := by
  refine paste_supported hw el hl.maps ?_ ?_
  · intro z hz
    have c := el.regular z hz
    exact ((c.jacmat (by decide)).matrix_inv
      (jac_ne (hl.pulls hz) (physical_ne (hu.good z)))).matrix_mulVec
        ((hw.regular.at trivial).comp z (c.of_le (by decide)))
  · intro z hz
    show _ *ᵥ w.uncurry (l z) = 0
    rw [hz, mulVec_zero]

lemma back_shift
    (hl : Preserves R (physical u) (physical v) l) (el : Extends 257 T R l) (w : Ground M) :
    advance T (back l w) = back l (advance T w) := by
  refine paste_adv fun z hz => ?_
  simp only [backRaw, LinearMap.coe_mk, AddHom.coe_mk, advance_uncurry,
    jac_echo hl el hz, el.commutes z hz]

lemma reflects [CovarianceAPI]
    (hu : Background T away 257 u) (hv : Background T away 257 v)
    (p : Pair R (physical v) (physical u) f l)
    {a : Ground G} {w : Ground M}
    (ha : Supported away 256 a) (hw : Supported away 128 w)
    (hb : Supported away 128 (back l w))
    (eq : move f u v a = pureGauge v w) : a = pureGauge u (back l w) := by
  have hs := hu.supported (k := 127) (by decide) hb
  refine ext_field (funext (all_space ?_ ?_ ?_))
  · intro z hz
    rw [uncurry_pureGauge, eq_drape_iff _ (hu.good z), lie_overlap (p.bwd.regular z hz)
      (jac_ne (p.bwd.pulls hz) (physical_ne (hu.good z)))
      (gland_cd .e (Obstruction.cd hv.regular 1 (by decide)))
      (gland_cd .e (Obstruction.cd hu.regular 1 (by decide)))
      (gland_det .e (hv.good _)) (room_close hz) (gland_match p.bwd)
      (Obstruction.cd hw.regular 1 (by decide)) (Obstruction.cd hb.regular 1 (by decide))
      (fun _ => back_here l w)]
    have e : (move f u v a).uncurry (l z) = drape .e v w (l z) := by rw [eq, uncurry_pureGauge]
    rw [eq_drape_iff _ (hv.good _), d_move _ _ _ _ hv.good (p.bwd.maps hz), p.symm.left hz] at e
    rw [← e, mulVec_mulVec, ← pullMat_mul, jac_left p.symm hz, pullMat_one, one_mulVec]
  · exact fun _ hz => (ha.eqZero hz).trans (hs.eqZero hz).symm
  · intro z n h
    rwa [per_iff.mp ha.per n z, per_iff.mp hs.per n z] at h

theorem transfers [CovarianceAPI]
    (hu : Background T away 257 u) (hv : Background T away 257 v)
    (p : Pair R (physical v) (physical u) f l)
    (ef : Extends 257 T R f) (el : Extends 257 T R l)
    {d : ℕ} {S : V d → V d} {H}
    (h : Packet away T u S 256 H) : Transfers away T u v S H := by
  refine ⟨(move f u v).comp H, ⟨?_, ?_, ?_⟩, back l, back_shift p.bwd el, ?_⟩
  · exact fun x => move_supported hu hv p.fwd ef (h.supported x)
  · intro x
    rw [LinearMap.comp_apply, move_shift hu hv p.fwd ef, h.shifts]
    rfl
  · exact fun x => move_vacuum hu hv p.fwd ef (h.supported x) (h.vacuum x)
  · intro x w hw eq
    have hb := back_supported hu p.bwd el hw
    exact ⟨hb.of_le (by decide), reflects hu hv p (h.supported x) hw hb eq⟩

end

section

/-!
## Intrinsic comparison at an expanding station

* The physical chamber has spacelike rim.
* When there is no infinitesimal symmetry, the echo conjugacy
  argument applies; we obtain a spectral invariant for isometry,
  by combining the packet transport and the intertwining lemma.
* Absence of infinitesimal symmetry persists near a station.
-/

open Stabilization.Regauge Stabilization.East

variable {θ : Turf} {γ k : ℕ} {P : ℝ} {s : Setup} {u v : Ground G}

lemma depth {z : M} (hz : z ∈ rim R) : radF (sp z) = 0.130 :=
  le_antisymm ((radF_le_iff (by norm_num) (by norm_num)).mpr (ge_of_eq hz))
    (mem_room.mp (rim_sub hz))

lemma tangent {z y : M} (hz : z ∈ rim R) (hy : sp z ⬝ᵥ sp y = 0) :
    grad (fun w : M => radF (sp w)) z ⬝ᵥ y = 0 := by
  obtain ⟨c,e⟩ := conormal_rim R_pos hz
    ((contDiff_radF.comp contDiff_sp).contDiffAt.hasStrictFDerivAt (by decide))
    (fun _ hx => (depth hx).trans (depth hz).symm)
  rw [dotProduct_comm]
  exact (fderiv_apply_eq_sum_pd _ z y).symm.trans ((e y).trans (by rw [hy, mul_zero, mul_zero]))

lemma low_257 {u} (h : Base θ γ P k s u) : 257 ≤ k :=
  Nat.le_trans (by decide) h.low

lemma geometry [ClipAPI] (h : Base θ γ P k s u) :
    Geometry 258 P R (physical u) := by
  have good (z) : Reduced.Good (u.uncurry z) := ClipAPI.safe_good (h.ready _ _ trivial)
  have slice (z) : Sliced (met u z) := (Reduced.sliced_decode _).mpr (good z)
  refine ⟨fun z => ⟨?_, ?_, physical_ne (good z)⟩, fun z => ?_, fun z hz y hy yn => ?_⟩
  · exact (contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt).exp.smul
      (Reduced.decode_cd (Obstruction.cd h.hall.profile.class 258
        (Nat.le_trans (by decide) h.low)))
  · exact Eventually.of_forall fun z => (slice z).isSymm.smul _
  · rw [physical, physical, met, met, Pi.add_apply, tx_zero,
      add_comm (z 0), mul_add, Real.exp_add, mul_smul]
    rw [← congrFun (advance_uncurry P u) z, Obstruction.periodic_iff.mp h.hall.periodic]
  · have out := h.hall.studio.rim z (by rw [depth hz, mem_Icc]; norm_num)
    have pos : 0 < bil (met u z) y y :=
      (slice z).good.temporal_spacelikeKer out (tangent hz hy) yn
    rw [physical, smul_bil]
    exact mul_pos (Real.exp_pos _) pos

section
variable [CovarianceAPI] [ClipAPI] [Obstruction.API]
  {d : ℕ} {β : ℝ} {reader : Reader d}

public lemma intertwine {s' : Setup}
    (hu : Frame θ γ P k s u β reader) (hv : Frame θ γ P k s' v β reader)
    (huc : (s.expand 0).C u = 0) (hvc : (s'.expand 0).C v = 0)
    (huw : ∀ z, sp z ∈ core → weft .e u z = 0)
    (hvw : ∀ z, sp z ∈ core → weft .e v z = 0)
    {f l : M → M} {n : ℕ} (hn : 0 < n)
    (p : Pair R (physical v) (physical u) f l)
    (ef : Extends 257 (n*P) R f) (el : Extends 257 (n*P) R l) :
    ∃ L : V d ≃ₗ[ℝ] V d, ∀ x,
      L (((ret γ P β s u).action reader ^ n) x) =
        ((ret γ P β s' v).action reader ^ n) (L x) :=
  Obstruction.API.intertwine hu huw huc hv hvw hvc hn fun _ =>
    transfers
      ((background hu.toBase huw).of_le (low_257 hu.toBase) |>.nat_mul n)
      ((background hv.toBase hvw).of_le (low_257 hv.toBase) |>.nat_mul n)
      p ef el
end

lemma asymmetric_iff :
    Asymmetric u ↔ Coord.NoKilling (physical u) (inside R) := by
  rw [show inside R = {z | 0.130 < radF (sp z)} from Set.ext fun _ => mem_inside]

lemma determinant {d n : ℕ} (hn : 0 < n)
    (a b : V d →L[ℝ] V d) (e : V d ≃ₗ[ℝ] V d)
    (h : ∀ x, e ((a ^ n) x) = (b ^ n) (e x)) :
    |a.det| = |b.det| := by
  have eq : (e : V d →ₗ[ℝ] V d) ∘ₗ (a ^ n : V d →L[ℝ] V d).toLinearMap ∘ₗ
      e.symm.toLinearMap = (b ^ n : V d →L[ℝ] V d).toLinearMap := by
    refine LinearMap.ext fun x => ?_
    exact (h _).trans (congrArg (b ^ n) (e.apply_symm_apply x))
  have det := LinearMap.det_conj (a ^ n : V d →L[ℝ] V d).toLinearMap e
  rw [eq, ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.toLinearMap_pow, map_pow, map_pow] at det
  refine (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hn.ne').mp ?_
  rw [← abs_pow, ← abs_pow]
  exact congrArg _ det.symm

lemma abs_det [CovarianceAPI] [ClipAPI] [Obstruction.API] [CurvatureAPI] [Coord.KillingAPI]
    {β : ℝ} {d : ℕ} {reader : Reader d}
    (hu : Frame θ γ P k s u β reader) (hv : Frame θ γ P k s v β reader)
    (huc : (s.expand 0).C u = 0) (hvc : (s.expand 0).C v = 0)
    (huw : ∀ z, sp z ∈ core → weft .e u z = 0)
    (hvw : ∀ z, sp z ∈ core → weft .e v z = 0)
    (hn : Asymmetric u)
    (iso : Isometric R (physical u) (physical v)) :
    |((ret γ P β s u).action reader).det| = |((ret γ P β s v).action reader).det| := by
  obtain ⟨n, pos, f, l, p, ef, el⟩ := IsoChamber.conjugacy (by decide)
    (zero_lt_one.trans_le hu.one) R_pos (geometry hu.toBase) (geometry hv.toBase)
    (asymmetric_iff.mp hn) iso
  obtain ⟨L, h⟩ := intertwine hu hv huc hvc huw hvw pos p.symm el ef
  exact determinant pos _ _ L h

/-! ### Persistence -/

lemma regular2 (hu : Base θ γ P k s u) (z : M) : ContDiffAt ℝ 2 u.uncurry z :=
  Obstruction.cd hu.hall.profile.class 2 (Nat.le_trans (by decide) hu.low)

lemma persist [ClipAPI] (hu : Base θ γ P k s u) (hn : Asymmetric u) :
    ∃ δ > (0 : ℝ), ∀ {k' s' v}, Base θ γ P k' s' v → Iso 4 univ (v - u) δ →
      Asymmetric v := by
  by_contra! contra
  let e (n : ℕ) := 1 / (n + 1 : ℝ)
  choose k' s' v base small sym using fun n => contra (e n) (by unfold e; positivity)
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have lim : Tendsto e L (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have tc : TendsCOn 2 L (fun i => physical (v i)) (physical u) (inside R) := by
    intro z _
    have t : TendsCAt 2 L (fun i => (v i).uncurry) u.uncurry z :=
      TendsCAt.of_tendsto_jnorm_sub (k := 2) (regular2 hu z)
        (.of_forall fun q => regular2 (base q.1) q.2)
        (squeeze_zero (fun _ => jnorm_nonneg ..)
          (fun q => (jnorm_mono (by decide : 2 ≤ 3)).trans
            (Iso_jnorm (small q.1) isOpen_univ (mem_univ _))) (lim.comp tendsto_fst))
    exact (contDiffAt_const.mul (contDiff_apply ℝ ℝ 0).contDiffAt).exp.tendsCAt.smul
      (t.post (Reduced.decode_cd contDiffAt_id))
  have ho : IsOpen (inside R) := isOpen_inside
  have hc : IsPreconnected (inside R) := convex_inside.isPreconnected
  obtain ⟨X, c, zero, ne, eq, Y, b, ty, _⟩ :=
    Coord.Killing.compact (hom := false) (D := fun _ => inside R) ho hc (zero_inside R_pos)
      (fun z _ => ((geometry hu).metric z).det_ne) tc
      (fun _ hz => tendsto_snd.eventually (ho.eventually_mem hz))
      (.of_forall fun i => ⟨ho, hc,
        fun z _ => ((geometry (base i)).metric z).of_le (by decide),
        asymmetric_iff.not.mp (sym i)⟩)
  exact ne (asymmetric_iff.mp hn X c zero (fun _ hz => (ty _ hz).contDiffAt) eq)

end

section

/-!
## Provider

Collar agreement follows directly from the radial uniqueness result
for the reduced equation used in building the through-overlap solution.
-/

open Stabilization.Branching.Ha.Archway

variable {θ : Turf} {γ k : ℕ} {P : ℝ} {s : Setup} {u : Ground G}

lemma c2 (hu : East.Base θ γ P k s u) : u.Class 2 univ :=
  hu.hall.profile.class.of_le (Nat.le_trans (by decide) hu.low)

lemma rowContinuous (hu : East.Base θ γ P k s u) (t) : Continuous (u t) := by
  have c := (ct (c2 hu)).comp (continuous_const.tx continuous_id)
    (f := fun x : V 3 => tx t x)
  simpa only [Function.comp_def, uncurry_tx] using c

public theorem proof [CovarianceAPI] [ClipAPI] [PanelAPI] [PDE.FinitePropagation]
    [Obstruction.API] [CurvatureAPI] [Coord.KillingAPI] : API where
  persist := persist
  abs_det := abs_det
  collar {θ γ P k k' s u v} hu hv safe eq t x hx := by
    have mutex : Mutex u v := by
      intro τ y hy
      have e : EqOn (v τ) (u τ) away := fun _ h => sub_eq_zero.mp (safe τ _ h)
      refine (e.closure (rowContinuous hv τ) (rowContinuous hu τ) ?_).symm
      rw [away, mem_closure_ballE (by norm_num) (by norm_num),
        torRadF_eq (ke_cube (rim_lip hy))]
      exact hy.2
    have st := hu.hall.studio
    have c := Archway.core st (γ := γ) (fun _ _ _ => hu.ready _ _ trivial)
    have wind := c.wind (c2 hu) (zero_lt_one.trans_le hu.one) hu.hall.periodic st.rim
    have one : (1 : ℕ∞) ≤ k := by exact_mod_cast Nat.le_trans (by decide : 1 ≤ 600000) hu.low
    refine (wind.agree (fun _ _ _ => hu.ready _ _ trivial)
      ((st.setup.shape 0).of_le one) (band (c2 hv)) (fun _ _ _ => hv.ready _ _ trivial)
      mutex ?_ t hx).symm
    intro τ y hy
    have e := congrFun (congrFun eq.symm τ) y
    rwa [Scene.F, Scene.F, c.toArena.local_eval orthodox u τ (ke_cube hy) (lip_low hy),
      c.toArena.local_eval orthodox v τ (ke_cube hy) (lip_low hy)] at e

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Distinguish.proof

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish
