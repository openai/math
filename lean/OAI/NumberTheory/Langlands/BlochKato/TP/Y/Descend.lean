module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Diagonal
import Mathlib.Tactic.Abel

/-!
# Charged interpolation and descent through an equalizer

Use in Y seam-global interpolation. Solve the interpolation problem
modulo many subgroups at once, on finitely many sufficiently wide
rectangles where the length estimates are available. If solutions
are unique modulo the seam kernel upon further common enlargement, an
equalizer modulo the seam kernel gives a descended element. That is,
an interpolant lying itself in a small desired rectangle, which solves
the original problems on all the enlargements considered. It need not
be known to solve the interpolation problem on the small rectangle,
and this is not needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open scoped ENNReal
variable (E : Point) {X I η : Type} [AddCommGroup X] [Module E.R X]

/-- Interpolate in `W₀` modulo systems of kernels on several larger
`W i`. In the proof `J` plays the role of a seam kernel at common
enlargement. We use only an equalizer for intersections modulo that
kernel; `K'` has no size requirements. -/
theorem descend [Fintype I] [Nonempty I] [Fintype η]
    (W₀ : Submodule E.R X) (W : I → Submodule E.R X)
    (K : I → η → Submodule E.R X)
    (J : Submodule E.R X) (K' : η → Submodule E.R X)
    (c : ℝ)
    (incl : ∀ i, W₀ ≤ W i)
    (fin : ∀ i, E.length ↥(W i) ≠ ⊤)
    (charge : ∀ i, (∑ j, E.drop (W i) (K i j)) - E.drop (W i) (⨅ j, K i j) ≤ c)
    (detect : (⨅ j, K' j) ≤ J)
    (up : ∀ i, K i ≤ K')
    (refl : ∀ i j, W i ⊓ J ≤ K i j)
    (eqr : (⨅ i, W i ⊔ J) ≤ W₀ ⊔ J)
    (v : η → X) (hv : ∀ j, v j ∈ W₀) :
    E.Force (Fintype.card I * c) fun m =>
      ∃ x ∈ W₀, ∀ i j, x - m • v j ∈ K i j := by
  have localSolve (i) : E.Force c fun m => ∃ y ∈ W i, ∀ j, m • v j - y ∈ K i j :=
    (E.force_diagonal (fun _ => fin i) (fun _ => le_rfl) _ v
      (fun j => incl i (hv j))).mono (charge i)
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply (Point.Force.pi localSolve).imp
  intro m solutions
  choose y wy err using solutions
  let a := Classical.arbitrary I
  have delta (i) : y a - y i ∈ J := by
    apply detect
    apply (Submodule.mem_iInf _).mpr
    intro j
    rw [show y a - y i = (m • v j - y i) - (m • v j - y a) by abel]
    exact (K' j).sub_mem (up i j (err i j)) (up a j (err a j))
  obtain ⟨x, wx, z, hz, e⟩ := Submodule.mem_sup.mp
    (eqr ((Submodule.mem_iInf _).mpr fun i =>
      Submodule.mem_sup.mpr ⟨y i, wy i, _, delta i, add_sub_cancel ..⟩))
  refine ⟨x, wx, fun i j => ?_⟩
  rw [show x - m • v j = (x - y i) - (m • v j - y i) by abel]
  refine (K i j).sub_mem (refl i j ⟨(W i).sub_mem (incl i wx) (wy i), ?_⟩) (err i j)
  rw [show x - y i = (y a - y i) - z by rw [← e]; abel]
  exact J.sub_mem (delta i) hz

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
