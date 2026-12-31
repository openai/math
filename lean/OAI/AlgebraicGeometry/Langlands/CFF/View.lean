module

public import OAI.AlgebraicGeometry.Langlands.CFF.Fan.Param
public import OAI.AlgebraicGeometry.Langlands.CFF.Smooth

/-! # Choosing the labeling of a star model -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

open NumberTheory.Langlands.BLine

structure View (Γ : Frame K S A) (R : Place k F → ℝ) where
  m : Γ.Model R
  D : Fan K (Place k F)
  pole : D.pole ∈ S

namespace View

variable {Γ : Frame K S A} (V : View Γ R)

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
theorem exists_view [Countable k] (m : Γ.Model R) : Nonempty (View Γ R) := by
  obtain ⟨w, hw⟩ := m.nonempty
  obtain ⟨D, rfl⟩ := exists_fan m.rep w
  exact ⟨⟨m, D, hw⟩⟩

def c : V.D.Cap where
  S := S
  pole_mem := V.pole
  r w := Real.exp (-R w)
  pos _ _ := Real.exp_pos _
  lt _ hw := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (V.m.strict _ hw).1)
  strict _ hw := (V.m.strict _ hw).2

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
theorem fits (b : Branch K k F) : V.c.Fits b ↔ b.InStar S R := by
  have eq (hp : 0 < b.paramNorm) :
      V.c.r b.w ≤ b.paramNorm ↔ b.length ≤ R b.w := by
    change Real.exp _ ≤ _ ↔ -Real.log _ ≤ _
    rw [← Real.le_log_iff_exp_le hp]
    constructor <;> intro h <;> simpa using neg_le_neg h
  constructor
  · exact fun h => ⟨V.c.valid h, fun hw => (eq (V.c.valid h hw)).mp (h hw)⟩
  · exact fun h hw => (eq (h.1 hw)).mpr (h.2 hw)

def coord (z : A →ₐ[K] K) : K :=
  V.D.line (Γ.branch z)

theorem fits_z (z) : V.c.Fits (Γ.branch z) := (V.fits _).mpr (V.m.branch_inStar z)

theorem ok (z) : V.D.BranchOK (Γ.branch z) := V.c.branchOK (V.fits_z z)

theorem coord_inj : Function.Injective V.coord :=
  fun _ _ he => V.m.branch_injective (V.D.line_inj (V.ok _) (V.ok _) he)

theorem coord_mem (z) : pt (V.coord z) ∈ V.c.box.set :=
  (V.c.box_line (V.ok _)).mpr (V.fits_z _)

def point : K → (A →ₐ[K] K) :=
  have := V.m.points_nontrivial
  Function.invFun V.coord

theorem point_coord (z) : V.point (V.coord z) = z := by
  have := V.m.points_nontrivial
  exact Function.leftInverse_invFun V.coord_inj z

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
theorem coord_point {x} (hx : pt x ∈ V.c.box.set) : V.coord (V.point x) = x := by
  have := V.m.points_nontrivial
  change V.coord (Function.invFun _ x) = x
  apply Function.invFun_eq
  obtain ⟨z, hz⟩ := V.m.lift_branch _
    ((V.fits _).mp ((V.c.fits_branch V.m.rep x).mpr hx))
  exact ⟨z, by rw [coord, hz, V.D.line_branch]⟩

theorem branch_point {x} (hx : pt x ∈ V.c.box.set) :
    Γ.branch (V.point x) = V.D.branch V.m.rep x :=
  V.D.line_inj (V.ok _) (V.D.branchOK_branch _ _)
    ((V.coord_point hx).trans (V.D.line_branch ..).symm)

end View

end OAI.AlgebraicGeometry.Langlands.CFF
