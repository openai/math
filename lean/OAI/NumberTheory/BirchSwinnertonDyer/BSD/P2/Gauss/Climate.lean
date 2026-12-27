module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Scalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

/-!
# Scalar functional hypotheses for spectral extension

Of the geometry we only need the value of a two-color diagonal array
on one or two points.
-/

open scoped Classical

variable {d : Type} [Fintype d]

def planeDist (x y : Plane d) : ℝ :=
  Real.sqrt ((x.1 - y.1)^2 + ∑ i, (x.2 i - y.2 i)^2)

structure Climate (p : SVal d) : Prop extends Scalar p where
  add (s : Finset (Point d)) : ∃ k : ℝ, 0 < k ∧
    ∀ {I} (F : Format (Point d) I), F.On s →
    ∀ (u v : I → ℚ), p F (u + v) ≤ k * max (p F u) (p F v)
  bit (P : Page d) (x y : Plane d) :
    p (Format.pi fun t : ({x,y} : Finset _) => P.place t)
      (blockSum (ι := fun _ _ => Unit) (fun _ : Bool => fun _ => 1)) =
      (2:ℝ) ^ planeDist x y

/-- Detect width -/
theorem combine_bool {u} (hu : 0 ≤ u) :
    combine u (fun _ : Bool => 1) = (2:ℝ)^u := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [combine]
  · norm_num [combine,hu]

theorem Geometric.climate {p : SVal d} (h : Geometric p) : Climate p where
  toScalar := h.toScalar
  add s := ⟨tagCost s, by unfold tagCost; positivity, fun F => h.add s F⟩
  bit P x y := by
    rw [h.page_law P _ (by simp),h.toScalar.one,combine_bool (h.width_nonneg _),h.width_pair]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
