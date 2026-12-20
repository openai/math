module
public import OAI.NumberTheory.BSD.C02.Backup.API
import OAI.NumberTheory.BSD.C02.Assign.Core
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra
import OAI.NumberTheory.BSD.C02.Backup.Engine

/-!
# Comparison extension: instantiation
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Backup

open HeckeWeil.AR

section Core
variable {I : Type 1} {K S : Type} [Field K] [CharZero K]
variable {a : Atmos I K} [a.Air] {C : Catalog S}
variable (W : WOps a C) [WCore W]

private def coreSplit (R : Rack C) {A B : Row I} (h : Row.Match a.U A B) :
    Split (W R A) (W R B) (W R (A+B)) where
  add := W.sum h
  first := W.pr h
  last := W.res h
  p := Row.prop a.U A B
  q := Row.prop a.U B A
  hp := (Row.prop_pos ..).le
  hq := (Row.prop_pos ..).le
  one := h.prop_add
  zero := W.sum_zero R h
  mono := W.sum_mono h
  dist_sq_add x y x' y' := WCore.dist_sq_sum h x y x' y'
  dist_sq_ge x y z := by
    simpa only [W.pr_sum, W.res_sum] using WCore.dist_sq_grade h (W.sum h x y) z
  upper z := ⟨_, W.le_sum_pr h z⟩
  lower z := ⟨_, W.sum_res_le h z⟩

private def coreSlice : Slice W.toRowWeb where
  U := a.U
  cut := coreSplit W
  p_eq _ _ _ _ := rfl
  move_add h k e a b x y := by
    change W.via e (W.perm _ (W.sum h x y)) = W.sum k (W.via e (W.perm a x)) (W.via e (W.perm b y))
    rw [W.perm_sum _ _ h k, WAlgebra.via_sum]
  move_first h e z := by
    change W.pr h (W.via e (W.perm (.refl _) z)) = W.via e (W.perm (.refl _) (W.pr h z))
    simp only [W.perm_refl, ← WAlgebra.via_pr]
  move_last h e z := by
    change W.res h (W.via e (W.perm (.refl _) z)) = W.via e (W.perm (.refl _) (W.res h z))
    simp only [W.perm_refl, ← WAlgebra.via_res]
  ten_add h x y z := by
    rw [W.toRowWeb_reindex]
    exact WAlgebra.ten_sum h x y z
  ten_first h x y := by
    rw [W.toRowWeb_reindex]
    exact (WAlgebra.ten_pr h x y).symm
  ten_last h x y := by
    rw [W.toRowWeb_reindex]
    exact (WAlgebra.ten_res h x y).symm

end Core

open Assign

variable {B : Bench} {R : Run B} {D : Catalog Arena2} (s : Shoe R D)

private def sliced (ω : s.mesh.Ω) : Slice (s.web ω) :=
  (coreSlice (s.coda ω).W).pull (s.trial ω).time

private lemma ready [FixedAPI] (h : s.LenBase) :
    Ready (sliced s) s.base s.graded s.common where
  base_ten := s.base_ten
  grade := FixedAPI.graded_of_base s
  first L M := FixedAPI.graded_pr s L M
  last L M := FixedAPI.graded_res s L M
  common_of_graded := s.common_of_graded
  stable hx :=
    let t := FixedAPI.common_laws s h
    ⟨t.dist_eq hx (t.zero _ _), t.len_eq hx⟩
  dense hx ε hε := by
    obtain ⟨z, ⟨L, M, y, rfl⟩, hd⟩ := hx ε hε
    exact ⟨L, M, s.pt _ y, s.base_pt _ y, hd⟩

public theorem release [FixedAPI] : Release where
  amplify s _ _ _ _ h testLaws vowLaws het :=
    amplifyProbed (sliced s) (ready s h) (probed_mesh s.mesh) (parent s.mesh 0)
      testLaws vowLaws (fun {_ _ x y} => het x y)

end OAI.NumberTheory.BSD.C02.Backup
