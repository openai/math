module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI

/-!
# Optical integrals: torque

For ADS `roptic`.

* Conservation of angular momentum in an axial zone;
* stability under a small change in root Hamiltonian.

Here we work at the level of analytic models.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Ultra ZoomCalc
open scoped Matrix

variable [Zoom]

abbrev PtK := Plate.Pt K

/-- Bare root Hamiltonian. -/
def bare (g : KV 4 → KMat 4 4) (z : PtK) : K := OpticK.root (g z.1) z.2

variable {z : PtK} {g : KV 4 → KMat 4 4}
variable {Y P Q : Plate.Fn K} {w p q : ℝ}

/-- Stability of the torque as we change the root Hamiltonian. -/
theorem drift_stable [ArcTheory] (hp : Hol P (disc w z)) (hq : Hol Q (disc w z))
    (hy : Hol Y (disc w z))
    (hpq : ∀ x ∈ disc w z, Price p (P x - Q x))
    (b : ∀ x ∈ disc w z, Price q (Y x)) :
    Price (q + (p - w) - w) (Plate.drift P Y z - Plate.drift Q Y z) := by
  rw [Plate.drift, Plate.drift, ← (show HolAt Y z from ⟨_,hy⟩).difZ_dir_sub]
  apply hy.price_difZ_disc b mem_disc_self
  have h (v : PtK) (hv : Price 0 v) : Price (p-w) (difZ P z v - difZ Q z v) := by
    rw [← (show HolAt P z from ⟨_,hp⟩).difZ_sub ⟨_,hq⟩]
    simpa only [add_zero] using (hp.sub hq).price_difZ_disc hpq mem_disc_self hv
  have e {n : ℕ} (i : Fin n) : Price 0 (Pi.single i 1 : Fin n → K) := by
    intro j
    rw [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  constructor
  · intro i
    induction i using Fin.cases with
    | zero =>
      change Price _ ((1:K) - 1)
      rw [sub_self]
      exact .zero
    | succ i => exact h _ (Price.zero.pair (e i))
  · intro i
    change Price _ (-Plate.dx P z i - -Plate.dx Q z i)
    rw [neg_sub_neg, ← neg_sub (Plate.dx P z i)]
    exact (h _ ((e i.succ).pair Price.zero)).neg

theorem euler (h : Plate.Conic Y) (hz : z.2 ≠ 0) :
    difZ Y z (0,z.2) = Y z := by
  have he : HasDifZ (fun x : K => x * Y z) 1 1 (Y z) := by
    simpa only [one_mul, add_zero] using
      (HasDifZ.id (x := (1 : K)) (v := 1)).mul (HasDifZ.const (Y z))
  apply HasDifZ.difZ
  refine he.congr_line ?_
  filter_upwards [eventually_high_nhdsZ 0] with t ht
  rw [sub_zero] at ht
  have hp : 0 < 1 + t := by
    have ht' : |t| < 1 := by simpa using ht.abs_lt_mon
    rw [add_comm]
    exact neg_lt_iff_pos_add.mp (abs_lt.mp ht').1
  have ez : z + t • (0,z.2) = Plate.zoom (1+t) z := by
    simp [Plate.zoom, add_smul, Prod.ext_iff]
  rw [ez, h hz hp, smul_eq_mul, mul_one]

/-! ## Quiet torque -/

section

open AxK
variable [AxK.Theory]

theorem root_rot (g : KMat 4 4) (ξ : KV 3) (θ : K) :
    OpticK.root (rotM θ * g * (rotM θ)ᵀ) (ksp (AxK.rot θ (ktx 0 ξ))) = OpticK.root g ξ := by
  have hi (t : K) : (rotM t)⁻¹ = rotM (-t) := Matrix.inv_eq_right_inv
    (by rw [← rotM_add, add_neg_cancel, rotM_zero])
  have hc (p : KV 4) : (rotM θ * g * (rotM θ)ᵀ)⁻¹ *ᵥ AxK.rot θ p = AxK.rot θ (g⁻¹ *ᵥ p) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_rotM, hi, hi, neg_neg,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rotM_mulVec, rotM_mulVec, rot_neg_rot]
  have ha : (rotM θ * g * (rotM θ)ᵀ)⁻¹ 0 0 = g⁻¹ 0 0 := by
    let e : KV 4 := Pi.single 0 1
    have he : AxK.rot θ e = e := by
      funext i
      fin_cases i
      · rfl
      · change _ * 0 - _ * 0 = (0:K)
        simp
      · change _ * 0 + _ * 0 = (0:K)
        simp
      · rfl
    have h := congrFun (he ▸ hc e) 0
    change (_ *ᵥ e) 0 = (g⁻¹ *ᵥ e) 0 at h
    simpa only [e, Matrix.mulVec_single_one, Matrix.col_apply] using h
  have hd (p q : KV 4) : AxK.rot θ p ⬝ᵥ AxK.rot θ q = p ⬝ᵥ q := by
    rw [← rotM_mulVec _ q, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      transpose_rotM, rotM_mulVec, rot_neg_rot]
  have hx : ktx 0 (ksp (AxK.rot θ (ktx 0 ξ))) = AxK.rot θ (ktx 0 ξ) :=
    ktx_ksp (AxK.rot θ (ktx 0 ξ))
  simp only [OpticK.root, hx, hc, ha, hd]
  rfl

theorem bare_axial (h : ToricAt g z.1) : Plate.AxialAt (bare g) z := by
  intro θ
  change OpticK.root (g (AxK.rot θ z.1)) _ = _
  rw [h.axial]
  exact root_rot ..

theorem drift_pPhi [ArcTheory] (hp : HolAt P z) (ha : Plate.AxialAt P z) :
    Plate.drift P Plate.pPhi z = 0 := by
  let v : PtK := (axis z.1, ksp (axis (ktx 0 z.2)))
  have he (p : KV 4) : HasDifZ (fun t => AxK.rot t p) 0 1 (axis p) := by
    have h : HolAt (fun t => AxK.rot t p) 0 :=
      ⟨0, (hol_rot 0).comp (Hol.id.pair (.const p)) (fun _ ht => ⟨ht,trivial⟩)⟩
    simpa only [difZ_rot, AxK.rot_zero] using h.hasDifZ 1
  have hd : HasDifZ (fun t => Plate.rot t z) 0 1 v :=
    (he _).pair (hasDifZ_pi_iff.mpr fun i => (he _).apply i.succ)
  have hr : Plate.rot 0 z = z := by simp only [Plate.rot, AxK.rot_zero]; rfl
  have h0 := (hd.comp (hr.symm ▸ hp)).difZ
  rw [hr, show (fun t => P (Plate.rot t z)) = (fun _ => P z) from funext ha, difZ_const] at h0
  let bx (i : Fin 3) : PtK := (Pi.single i.succ 1, 0)
  let bp (i : Fin 3) : PtK := (0, Pi.single i 1)
  have hv : v = (z.1 1 • bx 1 - z.1 2 • bx 0) + (z.2 0 • bp 1 - z.2 1 • bp 0) := by
    ext i
    · fin_cases i <;> simp [v, axis, bx, bp, vec4]
    · fin_cases i <;> simp [v, axis, bx, bp, vec4, ksp, ktx]
      rfl
  rw [hv] at h0
  simp only [hp.difZ_dir_add, hp.difZ_dir_sub, hp.difZ_dir_smul, smul_eq_mul] at h0
  change 0 = z.1 1 * Plate.dx P z 1 - z.1 2 * Plate.dx P z 0 +
    (z.2 0 * Plate.dp P z 1 - z.2 1 * Plate.dp P z 0) at h0
  have h := HasDifZ.id (x := z) (v := Plate.charVec P z)
  have e := (((h.fst.apply 1).mul (h.snd.apply 1)).sub
    ((h.fst.apply 2).mul (h.snd.apply 0))).difZ
  change Plate.drift P Plate.pPhi z = Plate.dp P z 0 * z.2 1 + z.1 1 * (-Plate.dx P z 1) -
    (Plate.dp P z 1 * z.2 0 + z.1 2 * (-Plate.dx P z 0)) at e
  rw [e]
  linear_combination h0

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain
