module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Disk
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.NearZero
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Rat
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Deep conditions and global sections -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Family

open Depth La Sel

variable {p : ℕ} [Fact p.Prime] {I : Type}
    (f : Family (Line.win p)) (b : f.A.TanBasis I)

lemma deep_near {j} (hj : ∀ v, 3*f.slack b v < j) :
    NearZero f (f.deep b j) := by
  intro v x hx
  obtain ⟨y,hy,e⟩ := show f.expandDisk v x ∈
    f.disk b (geo p v) (f.slack b v) j from hx
  have h := (geo p v).comm.symm.trans (by rw [← tipg_full, Scheme.pt.pt_map])
  refine ⟨_, y, h, ?_, ?_⟩
  · apply AGp.pt.ext
    have eq := congrArg (fun y => (f.aU.pt (geo p v).comm y).val) e
    dsimp only at eq
    rw [pt_along f (geo p v),expandDisk,f.aU.pt_map rfl (geo p v).comm _ (tipg_full p v) h.symm,
      AGp.val_map,AGp.val_map] at eq
    rw [AGp.val_map,AGp.val_map]
    exact eq
  · exact zero_of_mem_U (Grid.cell_le_level hy) _
      (by rw [map_pow, u, PowerSeries.constantCoeff_X, zero_pow];
          specialize hj v; omega) _

private lemma eventual_sep {X : Type*} [AddCommGroup X] {F : ℕ → AddSubgroup X}
    {i} (e : Complete F i) (x : X) : ∀ᶠ j in atTop, x ∈ F j → x = 0 := by
  by_cases h : ∀ j, i ≤ j → x ∈ F j
  · exact Eventually.of_forall fun _ _ => e.sep x h
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  exact (eventually_ge_atTop j).mono fun _ hk hx => (h (e.anti hj hk hx)).elim

lemma eventual_deep_loc [Finite I] (x : f.A.ratPt) :
    ∀ᶠ j in atTop, (f.deep b j).loc x = 0 → x = 0 := by
  have e := disk_complete (f.slack_spec b false).1 (Nat.lt_succ_self _)
  filter_upwards [eventual_sep e (f.A.ratMap (tip p false) x)] with j h hj
  have hx := h (((f.deep b j).loc_eq_zero_iff _).mp hj false)
  change f.A.ratMap (Sp.pt (ι false)) x = 0 at hx
  rw [AGp.ratMap_sp] at hx
  rw [← map_zero (f.A.map (s := Sp.pt (.id _)) (ι false) (by simp))] at hx
  exact (agp_injective (ι_injective false) _ _) hx

lemma deep_torsFree [Finite I] (fg : Module.Finite ℤ f.Aη.ratPt) :
    ∀ᶠ j in atTop, Module.IsTorsionFree ℤ (f.deep b j).loc.ker := by
  have : Module.Finite ℤ f.A.ratPt :=
    Module.Finite.equiv f.ratA.symm.toIntLinearEquiv
  let T := Submodule.torsion ℤ f.A.ratPt
  have : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  have h : ∀ᶠ j in atTop, ∀ x : T, (f.deep b j).loc x = 0 → x.val = 0 :=
    eventually_all.mpr fun x => f.eventual_deep_loc b x
  filter_upwards [h] with j hj
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x e => or_iff_not_imp_left.mpr fun ha => ?_
  have hx : x.val ∈ T := (Submodule.mem_torsion_iff _).mpr
    ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩,congrArg Subtype.val e⟩
  exact Subtype.ext (hj ⟨_,hx⟩ x.property)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Family
