module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-! Cold edge vanishing. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open DC Function

open Studio

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (K : Set D) {x a b z : D}

variable {F K}

lemma freeze (pos : F.Pos) (ha : F.Monic K a) (hb : F.Monic K b)
    (g : F.Guard (insert b K) a)
    (v : (F.slot K (x+a-b)).Van 0) :
    (F.slot K x).Van 0 := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z-a := ⟨x+a, by simp⟩
  rw [sub_add_cancel] at v
  refine ⟨fun s t => ?_⟩
  apply inj_of_van ((ha.short z).exact_δ_H (-1) 0 rfl)
    ((pos.slot _ _).atLeast _ (by decide))
  apply inj_of_van ((hb.short z).exact_H 0) v
  have eq (c : (F.slot K (z-a)).H 0) :
      (F.cut K b z).H 0 ((F.up K (sub_le_self z ha.nonneg)).H 0 c) = 0 := by
    obtain ⟨c, rfl⟩ := DC.mkH_surjective _ _ c
    rw [Hom.H_mkH, Hom.H_mkH]
    refine (congrArg _ (Subtype.ext ?_)).trans (map_zero _)
    rw [Hom.cycles_val, Hom.cycles_val]
    unfold Fabric.cut
    rw [F.res_up]
    exact g.zero _ (by simp) _
  rw [eq, eq]

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B]

lemma frozen {F : Fabric R (Twist P S)} {t : Bed P S B}
    (h : F.Aligned t) {i j : ℕ} (ij : i ≠ j) {e d} (he : 0 ≤ e)
    (c : t.Cold {i, j} d ∧ t.Cold {i, j} (d-e)) :
    (F.slot {e} d).Van 0 := by
  have van (w) (hw : t.Cold {i, j} w) : (F.slot ∅ w).AtLeast 2 := by
    apply ((F.rf ∅ w).quasi_of_bijective (F.rf_empty_bij _)).atLeast_iff.mp
    simpa [ij] using h.lower {i, j} (by simpa using hw)
  simpa using ((F.monic_empty he).short d).van_right 0
    (van _ c.1 _ (by decide)) (van _ c.2 _ (by decide))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
