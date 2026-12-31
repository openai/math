module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Act
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Finite palettes of labels and colors are Stone
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Label
variable {R : Type} [CommRing R] {E : Point} [Module E.R R] [Label.Stage E R]

namespace Label

theorem stone (h : E.Stone R) (α : Type) [Finite α] :
    letI := action E R α
    E.Stone (Label R α) := by
  let := action E R α
  let := Fintype.ofFinite α
  have k : E.Stone (α → R) := .pi (fun _ => h)
  have he : E.Equivar (cell : Label R α → (α → R)) :=
    fun _ _ => funext (cell_act E _ _)
  refine k.sub he (fun _ _ h => cell_ext (congrFun h)) ?_
  have hr : Set.range (cell : Label R α → (α → R)) =
      {e | ∑ i, e i = 1} ∩ ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {e | e i * e j = 0} := by
    ext e
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_iInter]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨sum_cell _ (fun _ => Finset.mem_univ _), fun _ _ => cell_mul_of_ne _⟩
    · rintro ⟨a,b⟩
      obtain ⟨x,hx⟩ := exists_cell_eq e a b
      exact ⟨x,funext hx⟩
  rw [hr]
  apply k.inter
  · apply k.equalizer h
    · intro m e
      simp only [Pi.smul_apply, Finset.smul_sum]
    · exact fun m _ => (Stage.one m).symm
  · refine k.iInter fun i => k.iInter fun j => k.iInter fun _ => ?_
    apply k.equalizer h
    · exact fun m e => (Stage.mul m (e i) (e j)).symm
    · exact fun m _ => (smul_zero m).symm

theorem compact_meas (h : E.Stone R) {A : Subring R} (ha : E.Compact (A : Set R))
    (α : Type) [Finite α] :
    letI := action E R α
    E.Compact {x : Label R α | Meas A x} := by
  let := action E R α
  have k := stone h α
  change E.Compact {x : Label R α | Meas A x}
  simp only [Meas, Set.ofPred_forall]
  refine k.iInter fun i => k.preimage h ?_ ha
  exact fun _ _ => cell_act E _ _ i

end Label

namespace Color

variable {Q : Subring R} [Safe E Q] (G : Type) [AddCommGroup G] [Finite G]

theorem stone (h : E.Stone R) (hq : E.Compact (Q : Set R)) :
    E.Stone (Color Q G) := by
  let := Label.action E R G
  have k : E.Stone (Label R G) := Label.stone h G
  refine k.quotient (equivar_of E) (of_surjective Q) ?_
  simp only [Color.of_eq]
  have he : E.Equivar (fun p : Label R G × Label R G => p.1 - p.2) :=
    fun _ _ => (act_sub E ..).symm
  exact (k.prod k).preimage k he (Label.compact_meas h hq G)

theorem compact_part (h : E.Stone R) {A : Subring R} (ha : E.Compact (A : Set R)) :
    E.Compact (part Q A G : Set (Color Q G)) := by
  let := Label.action E R G
  have hm : E.Compact {x : Label R G | Meas A x} := Label.compact_meas h ha G
  have he : (part Q A G : Set (Color Q G)) = of Q '' {x | Meas A x} := by
    ext x
    exact mem_part
  rw [he]
  exact hm.image (equivar_of E)

end Color
end OAI.NumberTheory.Langlands.BlochKato.TP
