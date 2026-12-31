module

public import OAI.NumberTheory.Langlands.LocalChar.LocalCharArch
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.Param.ArchWeights

/-!
# Archimedean parameters and their line expansions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArchBlock Param LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

namespace ArchBlock

variable (K) (b : ArchBlock)

theorem lines_twist (t : ℂ) :
    (b.twist t).lines K = (b.lines K).map (· * LocalChar.normPow K t) := by
  cases b <;> simp [lines, twist, ← LocalChar.arch_zero, ← LocalChar.arch_add]
  constructor <;> congr 1 <;> ring

theorem prod_lines_plane (k : ℕ+) (s : ℂ) :
    ((plane k s).lines K).prod = LocalChar.arch K (k.val + 1) (s + s) := by
  simp [lines, ← LocalChar.arch_zero, ← LocalChar.arch_add]

variable {K}

private theorem det_two {G : Type*} [Group G] [TopologicalSpace G]
    (P : Param G) (hd : P.dim = 2) (w : G) (hz : P.char w = 0) :
    P.det w = -(P.char (w^2)) / 2 := by
  obtain ⟨x, y, h⟩ := Multiset.card_eq_two.mp ((card_roots P w).trans hd)
  rw [← sum_roots, h] at hz
  rw [← prod_roots, ← sum_roots, roots_pow, h]
  simp at hz ⊢
  rw [eq_neg_of_add_eq_zero_left hz]
  ring

theorem det_plane_j (hr : absDegree K = 1) (k : ℕ+) (s : ℂ) :
    ((plane k s).param K).det (j K) = (-1 : ℂ)^(k.val + 1) := by
  have d : (plane k s).degree = absDegree K := hr.symm
  have h (a) : weightChar a (-1) = (-1 : ℂ)^a.1 := by simp [weightChar]
  rw [det_two _ (dim_param d) _ (by rw [char_param_j d]; rfl), j_sq hr,
    char_param_ofComplex d]
  simp [complexChar, weights, h, pow_succ]
  rw [← inv_pow, inv_neg, inv_one]
  ring

theorem det_plane_ofComplex (hr : absDegree K = 1) (k : ℕ+) (s : ℂ) (z : ℂˣ) :
    ((plane k s).param K).det (ofComplex K z) = weightChar (0, s+s) z := by
  rw [← prod_roots, roots_ofComplex, weights_param_archEmb (b := plane k s) hr.symm]
  simp [weights, ← weightChar_add]

theorem det_param (hd : b.degree = absDegree K) (w) :
    (b.param K).det w = (b.lines K).prod (classGeom K w) := by
  have hχ (χ : LocalChar K) : χ.toParam.det w = χ (classGeom K w) := by
    rw [← coe_detUnit, LocalChar.toParam, detUnit_lineUnit]
    rfl
  cases b with
  | real e s =>
    rw [← LocalChar.toParam_real hd.symm, hχ, lines, List.prod_singleton]
  | complex m s =>
    rw [← LocalChar.toParam_complex hd.symm, hχ, lines, List.prod_singleton]
  | plane k s =>
    clear hχ
    have hr : absDegree K = 1 := hd.symm
    rw [prod_lines_plane]
    induction w using arch_cases with
    | pos z => rw [det_plane_ofComplex hr, LocalChar.arch_classGeom_ofComplex_real hr]
    | neg _ z =>
      rw [map_mul, map_mul, map_mul, Units.val_mul, det_plane_j hr, det_plane_ofComplex hr,
        LocalChar.arch_classGeom_ofComplex_real hr, LocalChar.arch_classGeom_j_real hr,
        ← Int.natCast_one, ← Int.natCast_add, zpow_natCast]

end ArchBlock

namespace Param

variable (P Q : Param (LocalWeil K))

@[simp] theorem archLines_zero : (0 : Param (LocalWeil K)).archLines = 0 := by simp [archLines]

@[simp] theorem archLines_add : (P + Q).archLines = P.archLines + Q.archLines := by
  simp [archLines]

/-- The additive map for `archLines`. -/
def archLinesHom : Param (LocalWeil K) →+ Multiset (LocalChar K) where
  toFun x := x.archLines
  map_zero' := archLines_zero ..
  map_add' _ _ := archLines_add ..

@[simp] theorem archLinesHom_apply (x : Param (LocalWeil K)) : archLinesHom x = x.archLines := rfl

@[simp] theorem archLines_sum {ι : Type*} (s : Finset ι) (p : ι → Param (LocalWeil K)) :
    (∑ i ∈ s, p i).archLines = ∑ i ∈ s, (p i).archLines :=
  map_sum archLinesHom p s

@[simp] theorem archLines_multiset_sum (s : Multiset (Param (LocalWeil K))) :
    s.sum.archLines = (s.map (·.archLines)).sum :=
  map_multiset_sum archLinesHom s

@[simp] theorem archLines_nsmul (n : ℕ) (x : Param (LocalWeil K)) :
    (n • x).archLines = n • x.archLines :=
  map_nsmul archLinesHom n x

theorem archLines_param {b : ArchBlock} (hd : b.degree = absDegree K) :
    (b.param K).archLines = b.lines K := by simp [archLines, archBlocks_param hd]

@[simp] theorem archLines_one : (1 : Param (LocalWeil K)).archLines = {1} := by
  simpa using (1 : LocalChar K).archLines_toParam

@[simp] theorem card_archLines : P.archLines.card = P.dim := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block b hd => simp [archLines_param hd, dim_param hd]

@[simp] theorem archLines_twist (s : ℂ) :
    (P.twist s).archLines = P.archLines.map (· * LocalChar.normPow K s) := by
  simp [archLines, Multiset.map_bind, Multiset.bind_map, lines_twist]

theorem det_eq_archLines (w) : P.det w = P.archLines.prod (classGeom K w) := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block b hd => simp [det_param b hd, archLines_param hd]

theorem detUnit_eq_archLines : P.detUnit = P.archLines.prod.comp (classGeom K) := by
  ext
  rw [coe_detUnit, det_eq_archLines]
  rfl

end Param
end OAI.NumberTheory.Langlands
