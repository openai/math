module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.LaneAPI
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Input
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Indic

/-!
# Lane flags
-/

noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.FrameBridge OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy Frames
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

section

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι]
    (b : OAI.NumberTheory.ShaFiniteness.Blocks L ι)

private theorem flag_single [DecidableEq ι] (i : ι) :
    b.flag (Pi.single i 1) = indic (b.block i) := by
  apply cut_ext
  intro t
  rw [b.cut_flag, cut_indic]
  split_ifs
  · rw [← b.mask_univ]
    congr 1
    ext
    simp [Pi.single_apply]
    split <;> linarith
  · rw [← b.mask_singleton i]
    congr 1
    ext k
    by_cases k = i <;> simp_all
  · rw [← b.mask_empty]
    congr 1
    ext k
    by_cases k = i <;> simp_all

public theorem le_fd_flag {d : Deg L ℝ} (h : d.EBase)
    {c : ι → ℝ} (hr : ∀ i, d.Reg (b.block i)) (hc : ∀ i, c i ≤ d.deg (b.block i))
    (ht : d.deg ⊤ ≤ ∑ i, c i) (s : ι → ℝ) :
    d.FinReg (b.flag s) ∧ ∑ i, c i * s i ≤ d.fd (b.flag s) := by
  classical
  let P (f : ι → ℝ) := d.FinReg (b.flag f) ∧ ∑ i, c i * f i ≤ d.fd (b.flag f)
  have add {f g} (hf : P f) (hg : P g) : P (f + g) := by
    simp only [P, b.flag_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact ⟨h.finReg_cadd hf.1 hg.1,
      (add_le_add hf.2 hg.2).trans (h.le_fd_cadd hf.1 hg.1)⟩
  have const (t : ℝ) (ht' : t ≤ 0) : P (fun _ ↦ t) := by
    unfold P
    rw [b.flag_const, h.fd_anchor, ← Finset.sum_mul, smul_eq_mul, mul_comm t]
    exact ⟨h.finReg_anchor _, mul_le_mul_of_nonpos_right ht ht'⟩
  obtain ⟨t,ht'⟩ := ((Set.finite_range s).insert (0:ℝ)).bddBelow
  have ft (i) : 0 ≤ s i - t := sub_nonneg.mpr (ht' (Or.inr ⟨i, rfl⟩))
  have single (i) : P ((s i - t) • Pi.single i 1) := by
    unfold P
    rw [b.flag_smul (ft i), flag_single, h.fd_dil (ft i), h.fd_indic]
    refine ⟨(h.finReg_indic (hr i)).dil _, ?_⟩
    simpa [Pi.single_apply, mul_comm] using mul_le_mul_of_nonneg_left (hc i) (ft i)
  change P s
  rw [show s = (fun _ ↦ t) + ∑ i, (s i - t) • Pi.single i 1 by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  refine add (const _ (ht' (Or.inl rfl))) ?_
  exact Finset.sum_induction _ P (fun _ _ ↦ add) (const 0 le_rfl) (fun i _ ↦ single i)

end

public section
namespace Data

variable (A : Data)

theorem test_nonneg (i z) : 0 ≤ A.test i z := Form.sq_nonneg _ _
theorem K_nonneg : 0 ≤ A.K := by
  have h (i) : 0 ≤ A.Kr i :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ A.test_nonneg _ _)
      (Finset.sum_nonneg fun _ _ ↦ A.test_nonneg _ _)
  exact add_nonneg (h false) (h true)

/-- Lane comparison flag. -/
@[expose] def p (u : A.lane.U) : F A.L :=
  A.lanes.flag (A.lane.read u)

theorem p_smul {a : ℝ} (ha : 0 ≤ a) (u) : A.p (a • u) = dil a (A.p u) := by
  rw [p, p, map_smul, A.lanes.flag_smul ha]

namespace Valid
variable {A} (h : A.Valid)
include h

theorem lane : A.lane.Valid where
  pos := h.r_pos
  nonneg i := by rw [h.weight]; exact len_nonneg _
  sum := by
    classical
    simpa [h.weight, h.total] using (A.lanes.len_mask Set.univ).symm

theorem size_flag (f) : size (A.lanes.flag f) = ‖A.lane.pack f‖ := by
  rw [A.lanes.size_flag, ← Real.sqrt_sq (norm_nonneg _),
    Weighted.norm_pack_sq h.lane.nonneg]
  simp_rw [h.weight]

theorem dist_flag (f g) :
    dist (A.lanes.flag f) (A.lanes.flag g) = dist (A.lane.pack f) (A.lane.pack g) := by
  rw [A.lanes.dist_flag, h.size_flag, map_sub, dist_eq_norm]

theorem p_pack (f) : A.p (A.lane.pack f) = A.lanes.flag f := by
  rw [p, ← dist_eq_zero, h.dist_flag, Weighted.pack_read, dist_self]

theorem size_p (u) : size (A.p u) = ‖u‖ := by
  rw [p, h.size_flag, Weighted.pack_read]

theorem dist_p (u v) : dist (A.p u) (A.p v) = dist u v := by
  rw [p, p, h.dist_flag, Weighted.pack_read, Weighted.pack_read]

private theorem fd_p_aux (i z u) :
    A.d.FinReg (A.p u) ∧ ⟪A.lane.slope z, u⟫ ≤ (A.test i z).dot (A.d.fd (A.p u)) := by
  have hbase := h.good.toEBase
  have hh := le_fd_flag A.lanes (hbase.test (A.test_nonneg i z))
    h.reg (h.value i z) (h.top i z) (A.lane.read u)
  refine ⟨hh.1, ?_⟩
  rw [← (hbase.adm (show A.d.FinReg (A.p u) from hh.1)).fd_test]
  refine le_trans ?_ hh.2
  rw [LaneData.slope, ← Weighted.pack_read _ u, h.lane.inner_pack, LaneData.dot]
  simp only [Weighted.pack_read, mul_assoc]
  exact le_rfl

theorem adm_p (u) : A.d.Adm (A.p u) := h.good.toEBase.adm (h.fd_p_aux false 0 u).1

theorem le_fd_p (i z u) :
    ⟪A.lane.slope z, u⟫ ≤ (A.test i z).dot (A.d.fd (A.p u)) :=
  (h.fd_p_aux i z u).2

theorem add_K_p (u) :
    0 ≤ A.K.dot (A.d.fd (A.p u)) + A.K.dot (A.d.fd (A.p (-u))) := by
  rw [← map_add]
  let F := A.d.fd (A.p u) + A.d.fd (A.p (-u))
  have ht (i z) : 0 ≤ (A.test i z).dot F := by
    unfold F
    rw [map_add]
    exact le_trans (by rw [inner_neg_right, add_neg_cancel]) (add_le_add (h.le_fd_p i z u)
      (h.le_fd_p i z (-u)))
  change 0 ≤ A.K.dot F
  simp only [K, Kr, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
  apply add_nonneg <;> apply add_nonneg <;> exact Finset.sum_nonneg fun _ _ ↦ ht _ _

end Valid

/-- Full width. -/
@[expose] def width (x : F A.L) (u : A.lane.U) : ℝ :=
  -pair x (A.p u) - pair x (A.p (-u))

theorem width_eq (x u) : A.width x u = A.lanes.width x (A.lane.read u) := by
  rw [width, OAI.NumberTheory.ShaFiniteness.Blocks.width, p, p, map_neg]

theorem width_sum_le {ι : Type*} (x) (s : Finset ι) (f : ι → A.lane.U) :
    A.width x (∑ i ∈ s, f i) ≤ ∑ i ∈ s, A.width x (f i) := by
  classical
  simp only [width_eq, map_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (A.lanes.width_add_le ..).trans (by gcongr)

private theorem width_const (x c) : A.lanes.width x (fun _ ↦ c) = 0 := by
  rw [OAI.NumberTheory.ShaFiniteness.Blocks.width, show -(fun _ : A.Λ ↦ c) = fun _ ↦ -c from rfl,
    A.lanes.flag_const, A.lanes.flag_const, pair_anchor, pair_anchor]
  ring

namespace Valid
variable {A} (h : A.Valid)
include h

theorem width_pack (x f) : A.width x (A.lane.pack f) = A.lanes.width x f := by
  rw [width, h.p_pack, ← map_neg, h.p_pack]
  rfl

theorem width_center (x f) :
    A.width x (A.lane.pack (A.lane.center f)) = A.lanes.width x f := by
  rw [h.width_pack]
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine (A.lanes.width_sub ..).trans ?_
  rw [show A.lane.center f - f =
      (fun _ ↦ if A.lane.centered then -(∑ i, A.lane.w i * f i) else 0) by
        ext; rw [Pi.sub_apply, A.lane.center_apply]; split <;> ring, A.width_const]

theorem width_dist (x y u) :
    A.width x u ≤ A.width y u + 2 * dist x y * ‖u‖ := by
  rw [width_eq, width_eq, ← h.size_p]
  rw [← sub_le_iff_le_add']
  exact (abs_le.mp (A.lanes.width_dist ..)).2

end Valid
end Data
end
end OAI.NumberTheory.BSD.RADCOM.FrameBridge
