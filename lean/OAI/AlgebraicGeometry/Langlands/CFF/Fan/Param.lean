module

public import OAI.AlgebraicGeometry.Langlands.CFF.Label
public import OAI.AlgebraicGeometry.Langlands.CFF.BranchParam

/-! # The line–branch correspondence -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [Algebra k K]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

namespace Fan

open NumberTheory.Langlands.BLine

variable (D : Fan K (Place k F))

def line (b : Branch K k F) : K :=
  D.z b.w b.coord

def BranchOK (b : Branch K k F) : Prop :=
  b.w = D.pole → 0 < b.paramNorm

variable [IsUltrametricDist K]

theorem r_line {b} (h : D.BranchOK b) :
    D.r b.w (pt (D.line b)) = b.paramNorm :=
  D.r_z b.param h

theorem dir_line {b} (h : D.BranchOK b) : D.dir (D.line b) = b.w := by
  rw [D.dir_eq, D.r_line h]
  exact b.param

theorem line_inj {a b} (ha : D.BranchOK a) (hb : D.BranchOK b)
    (he : D.line a = D.line b) : a = b := by
  have hw : a.w = b.w := by rw [← D.dir_line ha, he, D.dir_line hb]
  apply a.eq_of_coord _ hw
  rw [← D.t_z a.w a.coord, show D.z a.w a.coord = D.z b.w b.coord from he, hw, D.t_z]

variable [CompleteSpace K] (h : Stability.Represents k K)

include h

theorem line_surj (x : K) : ∃ b, D.BranchOK b ∧ D.line b = x := by
  obtain ⟨b, hb, he⟩ := Branch.exists_coord (D.dir x) (Branch.kle h)
    (D.t (D.dir x) x) (by rw [D.norm_t (D.r_dir x)]; exact D.r_dir x)
  refine ⟨b, fun hw => ?_, ?_⟩
  · change 0 < ‖b.coord‖
    rw [he, D.norm_t (D.r_dir x), ← hb, hw]
    exact D.r_pole_pos _
  · rw [line, hb, he, D.z_t]

def branch (x : K) : Branch K k F := (D.line_surj h x).choose

theorem branchOK_branch (x : K) : D.BranchOK (D.branch h x) :=
  (D.line_surj h x).choose_spec.1

theorem line_branch (x : K) : D.line (D.branch h x) = x :=
  (D.line_surj h x).choose_spec.2

theorem branch_line {b} (hb : D.BranchOK b) : D.branch h (D.line b) = b :=
  D.line_inj (D.branchOK_branch h _) hb (D.line_branch ..)

theorem w_branch (x : K) : (D.branch h x).w = D.dir x := by
  rw [← D.dir_line (D.branchOK_branch h x), D.line_branch]

theorem coord_branch (x : K) : (D.branch h x).coord = D.t (D.dir x) x := by
  rw [← D.w_branch h]
  conv_rhs => rhs; rw [← D.line_branch h x]
  rw [line, D.t_z]

theorem param_branch (x : K) : (D.branch h x).paramNorm = D.r (D.dir x) (pt x) := by
  rw [← D.r_line (D.branchOK_branch h x), D.w_branch, D.line_branch]

end Fan

namespace Fan.Cap

open NumberTheory.Langlands.BLine

variable {D : Fan K (Place k F)} (c : D.Cap)

/-- Branch satisfying the caps. -/
def Fits (b : Branch K k F) : Prop :=
  b.w ∈ c.S → c.r b.w ≤ b.paramNorm

theorem valid {b} (hb : c.Fits b) : b.Valid c.S :=
  fun hw => (c.pos _ hw).trans_le (hb hw)

theorem branchOK {b} (hb : c.Fits b) : D.BranchOK b :=
  fun he => c.valid hb (he.symm ▸ c.pole_mem)

variable [IsUltrametricDist K]

theorem box_line {b} (hb : D.BranchOK b) :
    pt (D.line b) ∈ c.box.set ↔ c.Fits b := by
  rw [c.mem_box, Fits, ← D.r_line hb]
  refine ⟨fun h => h _, fun h w hw => ?_⟩
  by_cases he : w = b.w
  · subst w; exact h hw
  rw [D.r_other ((D.r_line hb).trans_lt b.param) he]
  exact (c.lt _ hw).le

theorem fits_branch [CompleteSpace K] (h : Stability.Represents k K) (x : K) :
    c.Fits (D.branch h x) ↔ pt x ∈ c.box.set := by
  rw [← c.box_line (D.branchOK_branch h x), D.line_branch]

end Fan.Cap

end OAI.AlgebraicGeometry.Langlands.CFF
