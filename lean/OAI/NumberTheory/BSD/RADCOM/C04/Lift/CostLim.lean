module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankCone
public import Mathlib.Order.LiminfLimsup

/-!
# Relaxation of cost on cuts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankCone
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped ENNReal

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ}
variable {L : ι → Type*} [∀ i, ValLat (L i)] [∀ i, BoundedOrder (L i)]
variable {M : Type*} [RankLat M]
variable (c : RankCone l L M r)

/-- Relaxed cost. No scaling is implicit; include any scaling in `h`.
Use with an ultrafilter and surjective limit cone. -/
def relax (h : ∀ i, L i → ℝ≥0∞) (x : M) : ℝ≥0∞ :=
  ⨅ ys, ⨅ _ : c.lim ys = x, liminf (fun i => h i (ys i)) l

end OAI.NumberTheory.BSD.RADCOM.RankCone
