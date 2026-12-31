module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Mosaic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Runway

/-!
# Reading a cell after hoisting
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Double

open Pad Triangle

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths}
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ}
variable {L : Lot P} {D : Set (Cost P)}

variable {q : P} (m : L.Double A w D q) (H : Dock A w E W c)
include m H

/-- Pulldown for a pair of pieces of the pins. -/
lemma mend {u v : P} (hu : 0 ≤ u) (hv : 0 ≤ v) (pu : u ≤ L.p) (qv : v ≤ q)
    {x z : G} (hx : x ∈ W L.cutback)
    (hz : z ∈ twin W L.d (poi L.x (portion L.p)) (poi L.y (portion q)))
    (fit : x - z ∈ twin W L.d (poi L.x (portion u)) (poi L.y (portion v))) :
    x ∈ twin W L.cutback (poi L.x (portion u)) (poi L.y (portion v)) := by
  have hl := lo quarter
  have path : Passage L.x L.y u v L.cutback L.d := by
    obtain ⟨a, b, ha, hb, e⟩ := m.boxed quarter quarter m.base
    exact ⟨a, b, (ha.symm.mono hu pu).symm, (hb.symm.mono hv qv).symm, e⟩
  refine H.twin_pullback m.ne (path.scale hl hl) ?_ ?_ ⟨hx, ?_⟩
  · rw [map_smul, smul_eq_mul, cutback, m.toProper.wide_x]
    exact mul_le_mul_of_nonneg_left (A.mono pu) hl
  · rw [map_smul, smul_eq_mul, cutback, m.toProper.wide_y, ← m.match_y]
    exact mul_le_mul_of_nonneg_left (A.mono qv) hl
  · rw [← sub_add_cancel x z]
    exact add_mem fit (H.twin_mono le_rfl
      (poi_le_poi.mpr (smul_le_smul_of_nonneg_left pu hl))
      (poi_le_poi.mpr (smul_le_smul_of_nonneg_left qv hl)) hz)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Double
