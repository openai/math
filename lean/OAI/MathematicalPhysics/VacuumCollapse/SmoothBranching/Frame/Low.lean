module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Profile

/-!
# Realizing the low frame at one time

Slot data through contact degree two are equivalent to:

* the centered phase,
* two angular columns tangent in the projective (unit direction)
  bundle, contact isotropic, positively oriented and nonfocal,
* spin.

We also show all high slot coefficients are free.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

open Taylor

variable {a : ℕ}

namespace Slot.OK
open SmoothBranching.Extensions

variable {s : Slot a} (hs : s.OK)

include hs

lemma rayNe : s.ray.2 ≠ 0 := hs.normal_ne _

lemma pCol_dot (i : Fin 2) : s.ray.2 ⬝ᵥ (s.pCol i).2 = 0 := by
  rw [← rad_smul_dir s.ray.2, smul_dotProduct, ← normed_snd, pCol, fderiv_normed_dot hs.rayNe,
    smul_zero]

lemma pCol_X (i : Fin 2) :
    (s.pCol i).1 = tx (coeff s.P {i}) (s.A.col i) := by
  rw [hs.pCol_fst, hs.col_fst]
  have h : coeff s.P {i} = grad s.P 0 i := by
    exact (coeff_pd (s := 0) i (s.cds_P 0)).symm.trans coeff_empty
  rw [h]
  ext j
  simp [DX_is]

lemma angular_pCol : angular s.pCol = s.A := by
  ext i j
  simp [angular, hs.pCol_X]

lemma col_pair (i j : Fin 2) :
    rad s.ray.2 * taut (s.pCol i) (s.pCol j) = taut (s.col i) (s.col j) := by
  have h : dir s.ray.2 ⬝ᵥ (s.col j).1 = 0 := by
    rw [dir, smul_dotProduct, ← taut, hs.taut_col j, smul_zero]
  rw [taut, hs.pCol_fst, pCol, fderiv_normed hs.rayNe, fderiv_dir hs.rayNe]
  simp only [smul_dotProduct, sub_dotProduct, h, mul_zero, sub_zero, smul_eq_mul]
  exact mul_inv_cancel_left₀ (rad_pos_iff.mpr hs.rayNe).ne' _

lemma pCol_Hess (i j : Fin 2) :
    coeff s.P (j ::ₘ {i}) = -s.c * (rad s.ray.2 * taut (s.pCol i) (s.pCol j)) := by
  have hd := cdDiff ((s.cds_P 0).pd j le_rfl)
  have h : coeff s.P (j ::ₘ {i}) = pd i (pd j s.P) 0 := by
    rw [← coeff_pd j (s.cds_P _)]
    exact (coeff_pd (s := 0) i ((s.cds_P 0).pd j le_rfl)).symm.trans coeff_empty
  have dp (θ) : pd j s.P θ = -(s.q θ ⬝ᵥ s.A.col j) := by
    rw [pd, hs.fderiv_P, Matrix.mulVec_single_one]
  obtain ⟨p,e,hp⟩ := exists_curve (0 : V 2) (Pi.single i 1)
  have h₁ := along hd hp e.symm
  have h₂ := ((along (hs.diff_q 0) hp e.symm).dotProduct (hasDerivAt_const _ (s.A.col j))).neg
  simp only [dp] at h₁
  rw [h, pd, h₁.unique h₂, hs.col_pair, taut, ← hs.pCol_fst j, hs.pCol_X, hs.col_formula]
  dsimp only
  rw [smul_dotProduct, dot_tx]
  simp [← mul_assoc, hs.1.ne']

lemma taut_pCol (i : Fin 2) : taut s.ray (s.pCol i) = 0 := by
  rw [taut, hs.pCol_fst]; exact hs.taut_col i

lemma mom_ext {x y : V 3} (h : x 0 = y 0)
    (h' : ∀ i, x ⬝ᵥ (s.pCol i).1 = y ⬝ᵥ (s.pCol i).1) : x = y := by
  apply Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (hs.unit_DX 0))
  funext i
  change x ⬝ᵥ (s.DX 0).col i = y ⬝ᵥ (s.DX 0).col i
  cases i using Fin.cases with
  | zero =>
    rw [show (s.DX 0).col 0 = tx s.c 0 from funext (s.DX_i0 _), dot_tx, dot_tx, h,
      dotProduct_zero, dotProduct_zero]
  | succ i => rw [← hs.col_fst, ← hs.pCol_fst, h']

lemma mom_ext' {x y : V 3} (h : s.ray.2 ⬝ᵥ x = s.ray.2 ⬝ᵥ y)
    (h' : ∀ i, x ⬝ᵥ (s.pCol i).1 = y ⬝ᵥ (s.pCol i).1) : x = y := by
  have hp : s.ray.2 0 ≠ 0 := (hs.normal_pos _).ne'
  let b := (x 0 - y 0) / s.ray.2 0
  have e : x - y = b • s.ray.2 := by
    apply hs.mom_ext ((div_mul_cancel₀ _ hp).symm)
    intro i
    rw [sub_dotProduct, h', sub_self, smul_dotProduct, ← taut, hs.taut_pCol, smul_zero]
  have z : s.ray.2 ⬝ᵥ (x - y) = 0 := by rw [dotProduct_sub, h, sub_self]
  rw [e, dotProduct_smul, smul_eq_mul] at z
  rw [← sub_eq_zero, e, (mul_eq_zero.mp z).resolve_right
    (mt dotProduct_self_eq_zero.mp hs.rayNe), zero_smul]

end Slot.OK

structure Captures (e : Phase) (J : Fin 2 → Phase) (φ : ℝ) (s : Slot a) : Prop where
  ok : s.OK
  ray : s.ray = e
  col : s.pCol = J
  spin : s.spin = φ

structure LowData (e : Phase) (J : Fin 2 → Phase) : Prop where
  pos : 0 < e.2 0
  angular_pos : Positive (angular J)
  contact (i : Fin 2) : taut e (J i) = 0
  ortho (i : Fin 2) : e.2 ⬝ᵥ (J i).2 = 0
  iso (i j : Fin 2) : dtaut (J i) (J j) = 0

namespace LowData

variable {e : Phase} {J : Fin 2 → Phase} (h : LowData e J)

def angularCoeff (e : Phase) (J : Fin 2 → Phase) : List (Fin 2) → ℝ
  | [] => e.1 0
  | [i] => (J i).1 0
  | [j,i] => -(e.2 0)⁻¹ * (rad e.2 * taut (J i) (J j))
  | _ => 0

def slot (e : Phase) (J : Fin 2 → Phase) (φ : ℝ) : Slot a
  | .scale => (e.2 0)⁻¹
  | .move i => sp e.1 i
  | .mat i j => angular J i j
  | .ang m => angularCoeff e J m.val.toList
  | .spin => φ

variable {s : Slot a} {φ : ℝ}

lemma forces (hs : Captures e J φ s) (k : Mode a) (hk : k.degree ≤ 2) :
    s k = slot e J φ k := by
  rw [← hs.col, ← hs.ray, ← hs.spin]
  have hc : (s.ray.2 0)⁻¹ = s.c := by simp [Slot.ray]
  cases k with
  | scale => exact hc.symm
  | move i => simp only [slot, Slot.ray, Slot.X_zero, sp_tx]; rfl
  | mat i j => rw [slot, hs.ok.angular_pCol]; rfl
  | spin => rfl
  | ang m =>
    have hlist (l : List (Fin 2)) (hl : l.length ≤ 2) :
        coeff s.P l = angularCoeff s.ray s.pCol l := by
      match l with
      | [] => simp [angularCoeff, Slot.ray, Slot.X_zero]
      | [i] => simp [angularCoeff, hs.ok.pCol_X]
      | [j,i] => rw [angularCoeff, hc]; exact hs.ok.pCol_Hess i j
      | _::_::_::l => simp at hl
    rw [slot, ← hlist _ (by rw [Multiset.length_toList]; exact hk), Multiset.coe_toList,
      Slot.coeff_P]

include h

lemma pair (i j : Fin 2) :
    angularCoeff e J (j ::ₘ {i}).toList =
    -(e.2 0)⁻¹ * (rad e.2 * taut (J i) (J j)) := by
  have he : (j ::ₘ {i}).toList.Perm [j,i] :=
    Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  rcases List.perm_pair.mp he with hh|hh <;> rw [hh, angularCoeff]
  rw [show taut (J j) (J i) = taut (J i) (J j) from sub_eq_zero.mp (h.iso j i)]

lemma captures (ha : 2 ≤ a) :
    Captures e J φ s ↔ ∀ k, k.degree ≤ 2 → s k = slot e J φ k := by
  refine ⟨forces, fun hk => ?_⟩
  have hc : s.c = (e.2 0)⁻¹ := hk .scale (by simp [Mode.degree])
  have hb : s.B = sp e.1 := funext fun i => hk (.move i) (by simp [Mode.degree])
  have hm : s.A = angular J := by
    ext i j; exact hk (.mat i j) le_rfl
  have hs : s.OK := ⟨hc ▸ inv_pos.mpr h.pos, hm ▸ h.angular_pos⟩
  have hp (m : Multiset (Fin 2)) (hm : m.card ≤ 2) :
      coeff s.P m = angularCoeff e J m.toList :=
    (s.coeff_P ⟨m, mem_through.mpr (hm.trans ha)⟩).trans (hk _ hm)
  have hcol (i) : (s.pCol i).1 = (J i).1 := by
    rw [hs.pCol_X, hp _ (by simp), Multiset.toList_singleton, angularCoeff, hm]
    exact tx_sp _
  have he : s.ray = e := by
    refine Prod.ext ?_ (hs.mom_ext ?_ (fun i => ?_))
    · have he0 := hp 0 (by simp)
      rw [Multiset.toList_zero, angularCoeff, coeff_empty] at he0
      change s.X 0 = _
      rw [Slot.X_zero, hb, he0, tx_sp]
    · simp [Slot.ray, hc]
    · calc
        _ = 0 := hs.taut_pCol i
        _ = _ := by rw [hcol]; exact (h.contact i).symm
  refine ⟨hs, he, ?_, hk .spin (by simp [Mode.degree])⟩
  funext i
  refine Prod.ext (hcol i) (hs.mom_ext' ?_ (fun j => ?_))
  · rw [hs.pCol_dot, he, h.ortho]
  · have hij := hp (j ::ₘ {i}) (by simp)
    rw [hs.pCol_Hess, h.pair, ← hc, ← he] at hij
    have hij' := mul_left_cancel₀ (rad_pos_iff.mpr hs.rayNe).ne'
      (mul_left_cancel₀ (neg_ne_zero.mpr hs.1.ne') hij)
    rw [← taut, hij', hcol]; rfl

end LowData

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
