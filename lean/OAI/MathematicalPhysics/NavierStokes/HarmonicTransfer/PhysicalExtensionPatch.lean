module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.CylinderSelfPotential
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.Tracking
import OAI.Analysis.AsymptoticField.JetScale
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.NonlinearVacuumMapsOnGraph

/-!
# Continuation at a displaced wall

Identify radial Taylor coefficients on a physical face with evaluated
packet coefficients. Both obey the same recursion starting from the
two traces on the reference wall. Then sum to the actual graph height.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalExtension

open Analysis.AsymptoticField Set Filter ExteriorPotential TrigonometricField
open scoped Topology FastCol FastPack
open SpaceNotation

variable [Scale]

namespace Collar

section
/-!
## Collar profiles

Pull a harmonic wall germ back to the collar in polar coordinates.
There it obeys a simple first-order evolution system for the velocity
components.
-/

def band (c : 𝓡) : Tile 𝓡 where
  dom := {y | ‖y - c‖ ≤ depth}
  cap := {y | ‖y‖ ≤ depth}
  cap_mem := um_box_mem_nhds depth_pos
  nonempty := ⟨c, by simpa using depth_pos.le⟩
  step y v hy hv t ht := by
    rw [mem_ofPred, add_sub_right_comm]
    exact um_add hy (um_smul_left ht hv)

lemma center_mem (c : 𝓡) : c ∈ (band c).dom := by simpa [band] using depth_pos.le

abbrev collar := band (1 / 2)

lemma collar_pos {y} (hy : y ∈ collar.dom) : 0 < y :=
  half_before_pos (.of_dist' hy)

lemma collar_unit {y} (hy : y ∈ collar.dom) : ‖y‖ = 1 :=
  um_eq PhysicalExtension.norm_half (lt_of_le_of_lt hy depth_lt)

/-- Axial-azimuth coordinates on the cylinder near `z`. -/
abbrev face (z : 𝓡) : Tile (𝓡 × 𝓡) := (band z).prod (Tile.full depth depth_pos)

/-- Collar of `face z` (area as extra coordinate). -/
abbrev volume (z : 𝓡) : Tile Orbit := (face z).prod collar

variable {z : 𝓡}

lemma point_mem {q} (hq : q ∈ (volume z).dom) : point q ∈ box z := by
  refine ⟨hq.1.1, ?_⟩
  rw [point, area_polar _ _ (collar_pos hq.2).le]
  exact hq.2

lemma area_unit {x} (hx : x ∈ box z) : ‖area x‖ = 1 := collar_unit hx.2

def boxTile (z : 𝓡) : Tile AsymptoticVector3 where
  dom := box z
  cap := {v | ‖v‖ ≤ depth}
  cap_mem := um_box_mem_nhds depth_pos
  nonempty := by
    obtain ⟨q, hq⟩ := (volume z).nonempty
    exact ⟨_, point_mem hq⟩
  step x v hx hv t ht := by
    refine ⟨(band z).step hx.1 ((norm_le_pi_norm v 2).trans hv) ht, um_trans ?_ hx.2⟩
    simpa only [area_unit hx, max_self, mul_one] using area_step x (um_smul_left ht hv)

instance : Bounded (boxTile z) where
  bound _ hi := ⟨1, fun x hx => (coord_le_area x hi).trans (max_le le_rfl (area_unit hx).le)⟩

lemma point_jet {q} (hq : q ∈ (volume z).dom) :
    PositiveOrderJetBound (volume z).cap point q (boxTile z).cap := by
  let U (r) := {v : 𝓡 | ‖v‖ ≤ r}
  let P := {v : Orbit | ‖v‖ ≤ 1}
  have eq (r) : {v : Orbit | ‖v‖ ≤ r} = ((U r ×ˢ U r) ×ˢ U r) := by
    ext
    simp [Prod.norm_def, U]
  have h : PositiveOrderJetBound P (fun x => x) q ((U 1 ×ˢ U 1) ×ˢ U 1) :=
    (PositiveOrderJetBound.id_box q zero_le_one).mono (eq 1).subset
  have hy := (h.snd.cjet (collar_unit hq.2).le).mono (collar_unit hq.2).ge
  have hxy := Polar.cjet_xy (z := fun x => x.1.1) hy (collar_pos hq.2) h.fst.snd
  rw [collar_unit hq.2, Real.sqrt_one] at hxy
  have hj : PositiveOrderJetBound P point q {v | ‖v‖ ≤ 1} := by
    refine (PositiveOrderJetBound.pi (R := fun _ => U 1) ?_).mono
      (fun _ hv => (pi_norm_le_iff_of_nonneg zero_le_one).mpr hv)
    intro i
    fin_cases i
    · exact hxy.1.map
    · exact hxy.2.map
    · exact h.fst.fst
  have small := hj.shrink_ball depth_pos depth_lt.le
  rw [mul_one, eq] at small
  exact small

lemma point_maps (z : 𝓡) : (volume z).Maps (boxTile z) point :=
  .of_cjetMap (fun _ => point_mem) (reg_point (fun _ h => collar_pos h.2)) (fun _ => point_jet)

abbrev annulus : TrigonometricField (boxTile z) →L[𝓒] TrigonometricField
    (volume z) := pull (point_maps z)

/-- Radius squared. -/
def weight : TrigonometricField (volume z) := annulus (X ^ 2 + Y ^ 2)

lemma weight_apply {q} (hq : q ∈ (volume z).dom) :
    weight (z := z) q = (2 * q.2 : 𝓡) := by
  rw [weight, pull_apply _ _ hq, quad_apply (point_mem hq), area_point _ (collar_pos hq.2).le]

lemma pd_weight (v : Orbit) : pd v (weight (z := z)) = TrigonometricField.const (2 * v.2 : 𝓡) := by
  let L : Orbit →L[𝓡] 𝓡 := (2 : 𝓡) • ContinuousLinearMap.snd 𝓡 _ _
  have h (q) : L q = 2 * q.2 := rfl
  rw [← h]
  exact pd_linear _ L (fun _ hq => by rw [weight_apply hq, h]) _

lemma azimuth_weight : pd azimuth (weight (z := z)) = 0 := by rw [pd_weight]; simp [azimuth]; rfl

lemma radial_weight : pd radial (weight (z := z)) = 2 := by
  rw [pd_weight, radial, mul_one, map_ofNat]
  rfl

lemma weight_unit : IsUnit (weight (z := z)) := by
  have h : ‖1 - weight (z := z)‖ ≤ depth := by
    refine norm_le fun q hq => ?_
    rw [TrigonometricField.sub_apply, TrigonometricField.one_apply, weight_apply hq, norm_sub_rev,
        ← map_one (algebraMap 𝓡 𝓒), ← map_sub, norm_algebraMap',
        show 2 * q.2 - 1 = 2 * (q.2 - 1 / 2) by ring, norm_mul, norm_ofNat_col, one_mul]
    exact hq.2
  simpa using isUnit_one_sub_of_norm_lt_one (h.trans_lt depth_lt)

section
variable (f : TrigonometricField (boxTile z))

lemma pd_annulus (v : Orbit) {q} (hq : q ∈ (volume z).dom) :
    pd v (annulus f) q = dirDerivWithin univ v (fun q => f (point q)) q := by
  exact pd_germ hq (eventually_of_mem ((volume z).isOpen.mem_nhds hq)
    (fun _ h => pull_apply (point_maps z) f h)) v

lemma axial_annulus : pd axial (annulus f) = annulus (DZ f) := by
  refine TrigonometricField.ext fun q hq => ?_
  rw [pd_annulus _ _ hq, pull_apply _ _ hq]
  exact dirDerivWithin_axial f (point_mem hq) (collar_pos hq.2)

lemma azimuth_annulus : pd azimuth (annulus f) = annulus (rotation f) := by
  refine TrigonometricField.ext fun q hq => ?_
  rw [pd_annulus _ _ hq, pull_apply _ _ hq]
  exact dirDerivWithin_azimuth f (point_mem hq) (collar_pos hq.2)

lemma radial_annulus : weight * pd radial (annulus f) = annulus (dilation f) := by
  refine TrigonometricField.ext fun q hq => ?_
  rw [TrigonometricField.mul_apply, weight_apply hq, pd_annulus _ _ hq, pull_apply _ _ hq]
  exact dirDerivWithin_radial f (point_mem hq) (collar_pos hq.2)

lemma axial_lap (hf : lap f = 0) :
    weight * pd radial (weight * pd radial (annulus f)) +
      pd azimuth (pd azimuth (annulus f)) + weight * pd axial (pd axial (annulus f)) = 0 := by
  rw [radial_annulus, radial_annulus, azimuth_annulus, azimuth_annulus, axial_annulus, axial_annulus]
  have h := dil_rot_lap f
  rw [hf, mul_zero] at h
  have hr := congrArg annulus h
  rw [map_add, map_add, map_zero] at hr
  exact hr

end

/-- Profile velocity system, including the potential equations. -/
structure Equations (p : TrigonometricField (volume z))
    (u : Dir → TrigonometricField (volume z)) : Prop where
  axial_eq : pd axial p = u .z
  azimuth_eq : pd azimuth p = weight * u .a
  radial_eq : pd radial p = u .w
  div : pd radial (weight * u .w) = -pd axial (u .z) - pd azimuth (u .a)

def components (p : TrigonometricField (volume z)) : Dir → TrigonometricField (volume z)
  | .z => pd axial p
  | .a => ↑((weight_unit (z := z)).unit⁻¹) * pd azimuth p
  | .w => pd radial p

lemma equations {f : TrigonometricField (boxTile z)} (hf : lap f = 0) :
    Equations (annulus f) (components (annulus f)) := by
  have ha : pd azimuth (annulus f) = weight * components (annulus f) .a := by
    rw [components, ← mul_assoc, weight_unit.mul_val_inv, one_mul]
  refine ⟨rfl, ha, rfl, weight_unit.mul_right_inj.mp ?_⟩
  have h := axial_lap f hf
  rw [ha, pd_mul azimuth, azimuth_weight, zero_mul, zero_add,
      add_eq_zero_iff_eq_neg, ← eq_sub_iff_add_eq] at h
  rw [mul_sub, mul_neg]
  exact h

variable {p : TrigonometricField (volume z)} {u : Dir → TrigonometricField (volume z)}

lemma Equations.dρ_axial (h : Equations p u) : pd radial (u .z) = pd axial (u .w) := by
  rw [← h.axial_eq, ← h.radial_eq, pd_comm]

lemma Equations.dρ_azimuth (h : Equations p u) :
    pd radial (weight * u .a) = pd azimuth (u .w) := by
  rw [← h.azimuth_eq, ← h.radial_eq, pd_comm]

variable {τ : Tile 𝓡} {t : 𝓡} {P W : Sheet τ} {φ : AsymptoticVector3 → 𝓒}

/-- Fields in the collar representing a patch. -/
structure Represents (t z : 𝓡) (P W : Sheet τ) (φ : AsymptoticVector3 → 𝓒)
    (p : TrigonometricField (volume z))
      (u : Dir → TrigonometricField (volume z)) : Prop extends Equations p u where
  wall (q) : q ∈ (face z).dom → p (q, 1 / 2) = Packet.eval (t, q.1) q.2 P
  flux (q) : q ∈ (face z).dom → u .w (q, 1 / 2) = Packet.eval (t, q.1) q.2 W
  point_eq (q) : q ∈ (volume z).dom → φ (point q) = p q
  grad_eq (q) : q ∈ (volume z).dom →
    cgrad univ φ (point q) = velocity (point q) (fun d => u d q)

lemma decode {x : AsymptoticVector3} (h : 0 < area x)
    {g : Fin 3 → 𝓒} {v : Dir → 𝓒}
    (hz : g 2 = v .z)
    (hw : x 0 * g 0 + x 1 * g 1 = (2 * area x : 𝓡) * v .w)
    (ha : x 0 * g 1 - x 1 * g 0 = (2 * area x : 𝓡) * v .a) :
    g = velocity x v := by
  have hn := (map_ne_zero (algebraMap 𝓡 𝓒)).mpr (mul_pos zero_lt_two h).ne'
  funext i
  fin_cases i
  · change g 0 = _ - _
    apply mul_left_cancel₀ hn
    rw [(decode_mul x hw ha).1, mul_sub, mul_assoc, mul_assoc]
  · change g 1 = _ + _
    apply mul_left_cancel₀ hn
    rw [(decode_mul x hw ha).2, mul_add, mul_assoc, mul_assoc]
  · exact hz

lemma represents (h : Patch t z P W φ) :
    ∃ p u, Represents t z P W φ p u := by
  have hf : (boxTile z).Fits φ := ⟨h.reg, h.jets⟩
  let f := of φ hf
  have germ (x) (hx : x ∈ (boxTile z).dom) : f =ᶠ[𝓝 x] φ :=
    eventually_of_mem ((boxTile z).isOpen.mem_nhds hx) (fun _ hy => of_apply _ _ hy)
  have hl : lap f = 0 := TrigonometricField.ext fun x hx =>
    (lap_apply f hx (germ x hx)).trans (h.harm x hx)
  have eqs := equations hl
  let u := components (annulus f)
  have hpoint (q) (hq : q ∈ (volume z).dom) : φ (point q) = annulus f q := by
    rw [pull_apply _ _ hq]
    exact (of_apply φ hf (point_mem hq)).symm
  have hg (q) (hq : q ∈ (volume z).dom) (i) :
      cgrad univ φ (point q) i = pd (asymptoticUnitVec i) f (point q) :=
    cgrad_eq _ (point_mem hq) (germ _ (point_mem hq)) i
  have hw (q) (hq : q ∈ (volume z).dom) :
      dilate φ (point q) = (2 * q.2 : 𝓡) * u .w q := by
    have hx : point q ∈ (boxTile z).dom := point_mem hq
    rw [dilate, hg q hq, hg q hq, ← dilation_apply f hx,
        ← pull_apply (point_maps z) _ hq, ← radial_annulus,
          TrigonometricField.mul_apply, weight_apply hq]
    rfl
  refine ⟨_, u, eqs, ?_, ?_, hpoint, ?_⟩
  · intro q hq
    rw [← hpoint _ ⟨hq, center_mem _⟩]
    exact h.dirichlet _ _ hq.1
  · intro q hq
    refine Eq.trans ?_ (h.neumann _ _ hq.1)
    simpa only [point, show (2 : 𝓡) * (1 / 2) = 1 by ring, map_one, one_mul] using
      (hw (q, 1 / 2) ⟨hq, center_mem _⟩).symm
  · intro q hq
    have hx : point q ∈ (boxTile z).dom := point_mem hq
    have ha : area (point q) = q.2 := area_point _ (collar_pos hq.2).le
    refine decode (ha.symm ▸ collar_pos hq.2) ?_ ?_ ?_
    · change _ = components (annulus f) .z q
      rw [hg q hq, ← eqs.axial_eq, axial_annulus, pull_apply _ _ hq]
    · rw [ha]; exact hw q hq
    · rw [hg q hq, hg q hq, ha, ← rotation_apply f hx,
          ← pull_apply (point_maps z) _ hq, ← azimuth_annulus,
            eqs.azimuth_eq, TrigonometricField.mul_apply,
          weight_apply hq]

end

open Packet (eval da red)

variable {z : 𝓡}

/-! ## Radial coefficients -/

def trace : TrigonometricField (volume z) →L[𝓒] TrigonometricField (face z) := slice (1 / 2)

lemma trace_apply (f : TrigonometricField (volume z)) {q} (hq : q ∈ (face z).dom) :
    trace f q = f (q, 1 / 2) := slice_apply f (center_mem _) hq

lemma trace_weight (f : TrigonometricField (volume z)) : trace (weight * f) = trace f := by
  refine TrigonometricField.ext fun q hq => ?_
  have hx : (q, 1 / 2) ∈ (volume z).dom := ⟨hq, center_mem _⟩
  rw [trace_apply _ hq, trace_apply _ hq, TrigonometricField.mul_apply, weight_apply hx]
  simp

lemma pd_trace (f : TrigonometricField (volume z)) (v) :
    pd v (trace f) = trace (pd (v, 0) f) := pd_slice ..

def coeff (n : ℕ) : TrigonometricField (volume z) →L[𝓒] TrigonometricField (face z) :=
  (n.factorial : 𝓒)⁻¹ • (trace ∘L pdn radial n)

lemma coeff_eq (n : ℕ) (f : TrigonometricField (volume z)) :
    coeff n f = (n.factorial : 𝓒)⁻¹ • trace (pdn radial n f) := rfl

lemma coeff_zero (f : TrigonometricField (volume z)) : coeff 0 f = trace f := by
  simp [coeff_eq]

lemma coeff_succ (n : ℕ) (f : TrigonometricField (volume z)) :
    coeff (n + 1) f = (n + 1 : 𝓒)⁻¹ • coeff n (pd radial f) := by
  rw [coeff_eq, coeff_eq, pdn_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, mul_inv, smul_smul]

lemma coeff_weight (n : ℕ) (f : TrigonometricField (volume z)) :
    coeff (n + 1) f =
      (n + 1 : 𝓒)⁻¹ • coeff n (pd radial (weight * f)) - 2 * coeff n f := by
  have hn : (n + 1 : 𝓒) ≠ 0 := by rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_ne_zero n
  have hw : pd radial (pd radial (weight (z := z))) = 0 := by
    rw [radial_weight]
    exact pd_const _ 2
  rw [← coeff_succ, eq_sub_iff_add_eq, coeff_eq, coeff_eq, coeff_eq, pdn_affine hw, radial_weight,
      map_add, trace_weight, map_smul, two_mul (pdn radial n f), map_add, ← two_mul, smul_add]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv_rev, mul_smul _ _ (_ • _),
      inv_smul_smul₀ hn, mul_smul_comm]

lemma pd_coeff (n : ℕ) (f : TrigonometricField (volume z)) (v) :
    pd v (coeff n f) = coeff n (pd (v, 0) f) := by
  rw [coeff_eq, coeff_eq, map_smul, pd_trace, pdn_pd]

/-- Taylor expansion including all points at distance strictly less than depth. -/
lemma expansion (f : TrigonometricField (volume z)) {q} (hq : q ∈ (face z).dom)
    {y : 𝓡} (hy : ‖y - 1 / 2‖ < depth) :
    HasSum (fun n => ((y - 1 / 2 : 𝓡) : 𝓒) ^ n * coeff n f q) (f (q, y)) := by
  have hv (r : 𝓡) (hr : ‖r‖ < depth) : r • radial ∈ (volume z).cap := by
    rw [show r • radial = (0, r) by simp [radial]]
    exact ⟨(face z).zero_mem_cap, hr.le⟩
  have hx : (q, 1 / 2) ∈ (volume z).dom := ⟨hq, center_mem _⟩
  have h := f.hasSum_step hx hv hy
  rw [show (q, (1 / 2 : 𝓡)) + (y - 1 / 2) • radial = (q, y) by ext <;> simp [radial]] at h
  refine h.congr_fun fun n => ?_
  rw [coeff_eq, TrigonometricField.smul_apply, trace_apply _ hq, smul_eq_mul]

/-! ## Sample packets on the face -/

variable {τ : Tile 𝓡} {t : 𝓡}

lemma insert_maps (z : 𝓡) (ht : t ∈ τ.dom) :
    (face z).Maps ((τ.prod zTile).prod Tile.angular) (fun q => ((t, q.1), q.2)) := by
  refine .prodMk (.prodMk (.const ht) ?_) ?_
  · exact .linear (a := face z) (b := zTile) (.fst ..)
      (fun _ _ => trivial) (fun _ hv => le_trans hv.1 depth_le_z)
  · exact .linear (a := face z) (b := Tile.angular) (.snd ..)
      (fun _ _ => trivial) (fun _ hv => le_trans hv.2 depth_lt.le)

/-- Evaluation on a cylindrical face (at fixed time). -/
def sample (z : 𝓡) (ht : t ∈ τ.dom) : Sheet τ →L[𝓒] TrigonometricField (face z) :=
  pull (insert_maps z ht) ∘L Packet.restore

lemma sample_apply (ht : t ∈ τ.dom) (f : Sheet τ) {q} (hq : q ∈ (face z).dom) :
    sample z ht f q = eval (t, q.1) q.2 f := by
  rw [sample, ContinuousLinearMap.comp_apply, pull_apply _ _ hq]
  exact Packet.restore_apply _ ((insert_maps z ht).mapsTo hq)

lemma pd_sample (z : 𝓡) (ht : t ∈ τ.dom) (f : Sheet τ) (v : 𝓡 × 𝓡) :
    pd v (sample z ht f) = sample z ht (Packet.pd (0, v.1) f + (v.2 : 𝓒) • da f) := by
  rw [sample, ContinuousLinearMap.comp_apply, pd_pull _ _ _ ((0, v.1), v.2), Packet.pd_restore]
  · rfl
  · exact fun _ _ => (((HasRegularDerivAlongAt.const t).prod HasRegularDerivAlongAt.id.fst).prod
      HasRegularDerivAlongAt.id.snd).eqn

lemma sample_dz (z : 𝓡) (ht : t ∈ τ.dom) (f : Sheet τ) :
    sample z ht (Packet.dz f) = pd (1, 0) (sample z ht f) := by
  rw [pd_sample, map_zero, zero_smul, add_zero]
  rfl

lemma sample_da (z : 𝓡) (ht : t ∈ τ.dom) (f : Sheet τ) :
    sample z ht (da f) = pd (0, 1) (sample z ht f) := by
  have h0 : Packet.pd (0, 0) f = 0 := Packet.pd_zero_dir _
  rw [pd_sample, h0, map_one, one_smul, zero_add]

/-! ## Match coefficients -/

variable {P W : Sheet τ} {φ : AsymptoticVector3 → 𝓒}
  {p : TrigonometricField (volume z)} {u : Dir → TrigonometricField (volume z)}
  (ht : t ∈ τ.dom) (h : Represents t z P W φ p u)

include h

lemma trace_p : trace p = sample z ht P := by
  refine TrigonometricField.ext fun q hq => ?_
  rw [trace_apply _ hq, sample_apply _ _ hq, h.wall q hq]

lemma trace_u (d : Dir) : trace (u d) = sample z ht (inc (red P) W d) := by
  cases d with
  | z =>
    rw [inc, Packet.gz_red, sample_dz, ← trace_p ht h, pd_trace, ← h.axial_eq]
    rfl
  | a =>
    rw [inc, Packet.da_red, sample_da, ← trace_p ht h, pd_trace, ← trace_weight (u _), ← h.azimuth_eq]
    rfl
  | w =>
    refine TrigonometricField.ext fun q hq => ?_
    rw [inc, trace_apply _ hq, sample_apply _ _ hq, h.flux q hq]

/-- The vacuum recurrence produces the radial Taylor coefficients. -/
lemma match_coeff (n : ℕ) (d : Dir) :
    sample z ht (taylorFrom (inc (red P) W) n d) = coeff n (u d) := by
  induction n generalizing d with
  | zero => rw [taylorFrom, coeff_zero, trace_u ht h]
  | succ n ih =>
    cases d with
    | z =>
      rw [taylorFrom, taylorStep, map_smul, sample_dz, ih, pd_coeff, coeff_succ, h.dρ_axial]
      rfl
    | a =>
      rw [taylorFrom, taylorStep, map_sub, map_smul, sample_da, ih, pd_coeff, coeff_weight n (u .a),
          h.dρ_azimuth, two_mul, map_add, ih, two_mul]
      rfl
    | w =>
      rw [taylorFrom, taylorStep, map_sub, map_smul, map_sub, map_neg, sample_dz, sample_da, ih, ih,
          pd_coeff, pd_coeff, coeff_weight n (u .w), h.div, map_sub, map_neg, two_mul, map_add, ih,
          two_mul]
      rfl

/-! ## Continue -/

omit h

public lemma eval_half (x : 𝓡 × 𝓡) (θ : 𝓡) : eval x θ (half (τ := τ)) = ((1 / 2 : 𝓡) : 𝓒) := by
  rw [half, map_smul, map_one, smul_eq_mul, mul_one, one_div, map_inv₀, map_ofNat]

public lemma wall_small {y : Sheet τ} (hy : ‖y - half‖ < depth) (x : 𝓡 × 𝓡) (θ : 𝓡) :
    ‖cre (eval x θ y) - 1 / 2‖ < depth := by
  have hb : ‖eval x θ (y - half)‖ < depth :=
    (Packet.norm_eval_le ..).trans_lt hy
  simpa only [map_sub, eval_half, cre_ofReal] using (norm_cre_le _).trans_lt hb

public lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.Valid.within
    {y : Sheet τ} (hy : Valid y) :
    ‖y - half‖ < depth :=
  lt_of_le_of_lt hy (Real.exp_lt_exp.mpr (by norm_num))

lemma reach {y : Sheet τ} (hy : ‖y - half‖ < depth) : (balcony y).Reach := by
  show ‖y - half‖ * ‖K‖ < 1
  unfold depth at hy
  trop

public lemma eval_real {y : Sheet τ} (hr : star y = y) (x : 𝓡 × 𝓡) (θ : 𝓡) :
    ((cre (eval x θ y)) : 𝓒) = eval x θ y :=
  ofReal_cre (by rw [← Packet.eval_star, hr])

variable [FrameCap (τ.prod zTile)]
include h ht

lemma continues {y : Sheet τ} (hy : ‖y - half‖ < depth) (hr : star y = y)
    {q} (hq : q ∈ (face z).dom) :
    let e := eval (t, q.1) q.2
    let a := cre (e y)
    let b := balcony y
    let v := inc (red P) W
    p (q, a) = e (P + b.prim v .w) ∧
    ∀ d, u d (q, a) = e (b.val v d) := by
  intro e a b v
  have small : ‖a - 1 / 2‖ < depth := wall_small hy _ _
  have lift : e b.lift = ((a - 1 / 2 : 𝓡) : 𝓒) := by
    rw [balcony_lift, map_sub, map_sub, eval_real hr, eval_half]
  have term (m n d) :
      e (b.lift ^ m * b.board (taylorFrom v n d)) =
        ((a - 1 / 2 : 𝓡) : 𝓒) ^ m * coeff n (u d) q := by
    rw [map_mul, map_pow, lift, ← match_coeff ht h, sample_apply _ _ hq, balcony_board]
  have hb : b.Reach := reach hy
  have he : Continuous e := Packet.continuous_eval ..
  constructor
  · have hs := (hb.hasSum_prim v .w).map e he
    apply (expansion p hq small).unique
    -- Peel off order zero; higher orders from integrating the area derivative.
    rw [map_add, add_comm, ← hasSum_nat_add_iff' 1, Finset.sum_range_one,
        pow_zero, one_mul, coeff_zero, trace_p ht h, sample_apply _ _ hq, add_sub_cancel_right]
    refine hs.congr_fun fun n => ?_
    change _ = e (b.intTerm v .w n)
    rw [Balcony.intTerm, map_smul, term, coeff_succ,
      h.radial_eq, TrigonometricField.smul_apply, mul_smul_comm]
  · intro d
    have hs := (hb.hasSum_val v d).map e he
    exact (expansion (u d) hq small).unique (hs.congr_fun fun n => (term n n d).symm)

end Collar

open Packet (eval red)
open Collar
variable {τ : Tile 𝓡}

public theorem isOpen_box (z : 𝓡) : IsOpen (box z) :=
  (boxTile z).isOpen

public theorem wall_mem_box {t z : 𝓡} {y : Sheet τ} (hy : ‖y - half‖ < depth) (θ : 𝓡) :
    polar z θ (cre (eval (t, z) θ y)) ∈ box z :=
  point_mem (q := ((z, θ), _)) ⟨⟨center_mem z, trivial⟩, (wall_small hy _ _).le⟩

/-- Continue a harmonic patch to a wall. -/
public theorem wall [FrameCap (τ.prod zTile)] {t z : 𝓡} (ht : t ∈ τ.dom)
    {P W : Sheet τ} {φ : AsymptoticVector3 → 𝓒} (hφ : Patch t z P W φ)
    {y : Sheet τ} (hy : ‖y - half‖ < depth) (hr : star y = y) (θ : 𝓡) :
    let x := polar z θ (cre (eval (t, z) θ y))
    let v := inc (red P) W
    φ x = eval (t, z) θ (P + (balcony y).prim v .w) ∧
    cgrad univ φ x = velocity x (fun d => eval (t, z) θ ((balcony y).val v d)) := by
  obtain ⟨p, u, h⟩ := represents hφ
  let q := (z, θ)
  have hq : q ∈ (face z).dom := ⟨center_mem z, trivial⟩
  have hx : (q, cre (eval (t, z) θ y)) ∈ (volume z).dom :=
    ⟨hq, (wall_small hy _ _).le⟩
  obtain ⟨hp, hu⟩ := continues ht h hy hr hq
  exact ⟨(h.point_eq _ hx).trans hp, (h.grad_eq _ hx).trans (congrArg _ (funext hu))⟩

end HarmonicTransfer.PhysicalExtension

end

end OAI.MathematicalPhysics.NavierStokes
