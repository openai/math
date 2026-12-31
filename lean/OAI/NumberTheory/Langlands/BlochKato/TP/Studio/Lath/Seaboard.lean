module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lath
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck

/-!
# Restricting the panel to standard twists
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lath
open Filter Scale
open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K]

section
variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (I : ℕ → Type)

theorem safe {a b : Paint K} (h : Secure a b) :
    SafeCuts (HD.const I a) (HD.const I b) := by
  cases h with
  | marks m ha hb =>
    rw [const_mark, const_mark]
    exact .marks m (const_nn_p I ha) (const_nn_p I hb)
  | seam_mark m he ha ce =>
    rw [const_seam, const_mark]
    exact .seam_mark m (const_nn_s I he) (const_nn_p I ha) (HS.short_const ce)
  | mark_seam m ha he ce =>
    rw [const_mark, const_seam]
    exact .mark_seam m (const_nn_p I ha) (const_nn_s I he) (HS.short_const ce)
  | apart m he hf ce cf a =>
    rw [const_seam, const_seam]
    refine .apart m (const_nn_s I he) (const_nn_s I hf) (HS.short_const ce)
      (HS.short_const cf) ?_
    ultra with n i
    exact a
  | fork m n o he hf ce cf =>
    rw [const_seam, const_seam]
    exact .fork m n o (const_nn_s I he) (const_nn_s I hf) (HS.short_const ce)
      (HS.short_const cf)

end
variable [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable {R : Type} [Ring R] {I : ℕ → Type} [∀ n, Nonempty (I n)] {F : Fabric R (HD I K)}

theorem weft (h : F.HWeft) : ((rail I).base F).Weft where
  monic s := by
    apply monic; rw [Set.image_singleton]
    exact h.monic (safe I s)
  guard s e := by
    apply guard
    simp only [rail, Set.image_insert_eq, Set.image_singleton]
    refine h.guard (safe I s) ?_
    ultra with n i
    exact e
  triangle m n o e f g a b c d := by
    apply guard
    simp only [rail, Set.image_insert_eq, Set.image_singleton, const_seam]
    refine h.triangle m n o (const_nn_s I e) (const_nn_s I f) (const_nn_s I g)
      (HS.short_const a) (HS.short_const b) (HS.short_const c) ?_
    ultra with j i
    exact d
  grip m e s a b c := by
    apply guard
    simp only [rail, Set.image_insert_eq, Set.image_singleton, const_seam, const_mark]
    refine h.grip m (const_nn_s I e) (HS.short_const s)
      (const_nn_p I a) (const_nn_p I b) ?_
    ultra with j i
    exact c

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lath
