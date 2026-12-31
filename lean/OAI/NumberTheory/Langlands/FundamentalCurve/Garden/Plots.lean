module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Seed
public import OAI.NumberTheory.Langlands.ED.Row
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-! # Rational symmetric widths -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac


variable {d : Type} {W V : Width d}

lemma real_zero : (0 : Width d) ∈ realWidths := fun _ _ => rfl

lemma real_add (h : W ∈ realWidths) (k : V ∈ realWidths) : W + V ∈ realWidths := by
  intro i j
  change (W.val i j + V.val i j).im = 0
  simp [h i j,k i j]

lemma real_smul (h : W ∈ realWidths) (q : ℚ) : q • W ∈ realWidths := by
  intro i j
  change (q • W.val i j).im = 0
  simp [Algebra.smul_def,h i j]

lemma real_diag (x : d → ℚ) : Width.diag x ∈ realWidths := by
  classical
  intro i j
  rw [Width.diag_val,Matrix.diagonal_apply]
  split <;> simp

lemma real_square (x : d → ℚ) : Width.sq (fun i => (x i : GaussRat)) ∈ realWidths := by
  intro i j
  simp

lemma real_coordinate [DecidableEq d] (i : d) :
    Width.sq (Pi.single i 1) ∈ realWidths := Width.sq_single_one i ▸ real_diag _

lemma real_domain : IsDomain (realWidths (d := d)) where
  nonempty := ⟨_,real_zero⟩
  add_diag _ h x _ := real_add h (real_diag x)

lemma real_generates [Fintype d] : completed (realWidths (d := d)) = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro W
  obtain ⟨q,hq⟩ := (Width.positive_one.eventually_smul_sub (-W)).exists
  right
  exact ⟨_,real_smul (real_diag 1) (-q),by simpa [add_comm] using hq⟩

lemma real_pull {x : d → GaussRat} (hx : Width.sq x ∈ realWidths) (U : Width Unit) :
    U.pull (row x) ∈ realWidths := by
  have h : ∃ q : ℚ, U = q • Width.sq (Pi.single () 1) := by
    have e := congrArg QuadraticAlgebra.im (U.hermitian.apply () ())
    change -(U.val () ()).im = _ at e
    have z : (U.val () ()).im = 0 := by linarith
    refine ⟨(U.val () ()).re, ?_⟩
    apply Width.ext
    rintro ⟨⟩ ⟨⟩
    ext <;> simp [Algebra.smul_def,z]
  obtain ⟨q,rfl⟩ := h
  simpa [row] using real_smul hx q

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
