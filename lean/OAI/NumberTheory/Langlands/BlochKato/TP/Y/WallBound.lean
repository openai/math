module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Diagonal
import Mathlib.Tactic.Linarith

/-!
# Wall length and saturation

This is length algebra in the decomposition at critical depth, TP Y3.
On the strong-cut side (width fully used by the wall), give each branch an
individual codimension bound. To get interpolation it remains to detect
elements in the intersection; after shallowing the wall slightly the length
(bound) in question tends to zero. Active axes may have to be widened
depending on this perturbation; away from the marking the widening reflects
membership in the base kernel, which suffices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open scoped ENNReal

variable (E : Point) {η X : Type} [AddCommGroup X] [Module E.R X] [Fintype η]

/-- Length bounds used for interpolation and costing unused space.
`K i` and `L` are submodules in the ambient rectangle `W`.
`L` = sum of the individual base-cut kernels (possibly none).
`K i` = `L` plus the i-th wall kernel. `w` = width on spare axis,
`V` = volume factor (including log-cardinality or log-length);
`s ≤ w` = wall depth (each branch). -/
structure WallBound (W L : Submodule E.R X) (K : η → Submodule E.R X)
    (V w s : ℝ) : Prop where
  sum_le : ∑ i, E.drop W (K i) ≤ E.drop W L - V * (w - s)
  unused : s < w → E.drop (⨅ i, K i) L ≤ V * (w - s)

variable {E} {V w s : ℝ}
variable {W L : Submodule E.R X} {K : η → Submodule E.R X}

/-- Uncharged interpolation. -/
def Reaches (E : Point) {X : Type} [AddCommGroup X] [Module E.R X]
    (W : Submodule E.R X) (K : η → Submodule E.R X) : Prop :=
  ∀ v : η → X, (∀ i, v i ∈ W) → ∃ x ∈ W, ∀ i, v i - x ∈ K i

theorem WallBound.reaches [Nonempty η] (h : WallBound E W L K V w s) (hs : s < w)
    (stone : E.Stone X) (fin : E.length W ≠ ⊤)
    (cw : E.Compact (W : Set X)) (ck : ∀ i, E.Compact (K i : Set X))
    (hl : ∀ i, L ≤ K i) (hk : ∀ i, K i ≤ W) :
    Reaches E W K := by
  apply E.diagonal (fun _ => fin) (fun _ => le_rfl) stone cw ck
  have le : (⨅ i, K i) ≤ W :=
    (iInf_le K (Classical.arbitrary η)).trans (hk _)
  apply h.sum_le.trans
  rw [sub_le_comm, ← E.drop_chain fin le (le_iInf hl)]
  exact h.unused hs

theorem WallBound.reaches_of_meet (h : WallBound E W L K V w w)
    (stone : E.Stone X) (fin : E.length W ≠ ⊤)
    (cw : E.Compact (W : Set X)) (ck : ∀ i, E.Compact (K i : Set X))
    (meet : (⨅ i, K i) ≤ L) :
    Reaches E W K := by
  apply E.diagonal (fun _ => fin) (fun _ => le_rfl) stone cw ck
  refine le_trans ?_ (E.drop_mono fin le_rfl meet)
  simpa using h.sum_le

/-- Detection by nearly full wall bounds on possibly `s`-dependent
wider rectangles. Membership in the base kernel reflects along widening,
and joint (base + wall) kernel membership ascends when widening and shallowing. -/
theorem wall_detection (V : ℝ) (hV : 0 ≤ V) (stone : E.Stone X)
    (cl : E.Compact (L : Set X)) (hk : (⨅ i, K i) ≤ W)
    (h : ∀ s : ℝ, 0 < s → s < 1 →
      ∃ W' L' K', WallBound E W' L' K' V 1 s ∧
        E.length ↥(⨅ i, K' i) ≠ ⊤ ∧ W ⊓ L' ≤ L ∧ K ≤ K') :
    (⨅ i, K i) ≤ L := by
  intro x hx
  apply Point.Force.reflect _ stone cl
  apply Point.Force.of_small
  intro ε he
  obtain ⟨δ, dp, d⟩ := exists_between
    (lt_min (show (0 : ℝ) < 1 from one_pos) (div_pos he (show 0 < V + 1 by linarith)))
  obtain ⟨d1, de⟩ := lt_min_iff.mp d
  have de' := (lt_div_iff₀ (show 0 < V + 1 by linarith)).mp de
  have s1 := sub_lt_self 1 dp
  obtain ⟨W', L', K', bound, fin, back, up⟩ := h (1 - δ) (sub_pos.mpr d1) s1
  have hx' : x ∈ ⨅ i, K' i := iInf_mono up hx
  refine ((E.force_drop fin L' hx').mono ((bound.unused s1).trans ?_)).imp ?_
  · linarith only [dp, de']
  · exact fun m hm => back ⟨E.stable_submodule W m (hk hx), hm⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
