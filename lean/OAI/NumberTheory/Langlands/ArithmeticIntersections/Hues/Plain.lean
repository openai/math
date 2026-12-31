module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Paint

/-!
# Clearing bases and denominators in page presentations
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit BLine

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

/-- Plain graph, integral analytic matrix and fixed bounded shells. -/
inductive Plain (S : Study K) (V : Set (BLine K))
    (U : K → DShell p D) (w : ℝ) : Digit.End → Prop where
  | rows {E : Type} [AddCommGroup E] [Finite E] [PPower p E]
      {X : DShell p D} {Y : DShell p E} {m : ℝ → K → DA p D →ₗ[A] DA p E}
      (hX : Cubed X w) (hY : Cubed Y w) (hm : Painted S V m)
      (eqn : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
        U z u = X u ⊓ (Y u).comap (locMap (m u z))) : Plain S V U w .left
  | draws {E : Type} [AddCommGroup E] [Finite E] [PPower p E]
      {X : DShell p E} {Y : DShell p D} {m : ℝ → K → DA p E →ₗ[A] DA p D}
      (hX : Cubed X w) (hY : Cubed Y w) (hm : Painted S V m)
      (eqn : ∀ z, pt z ∈ V → ∀ u ∈ slit p,
        U z u = Y u ⊔ (X u).map (locMap (m u z))) : Plain S V U w .right

private lemma page_test (P : Page p D E) (u : ℝ) (z : K) :
    (P.tar.cell u z).comap (P.arrow u z) =
      (P.tar.rack.box (fun i => P.den u * logP p + P.tar.depth u i)).comap
        (locMap ((P.tar.basis u z).toLinearMap ∘ₗ P.m u z)) := by
  rw [← Rack.qshift_box, locMap_comp, Submodule.comap_comp, comap_qshift]
  refine Submodule.ext fun x => ?_
  rw [Submodule.mem_comap, Submodule.mem_comap, mem_qshift]
  rfl

private lemma page_image (P : Page p D E) (u : ℝ) (z : K) :
    (P.src.cell u z).map (P.arrow u z) =
      (P.src.rack.box (fun i => ((-P.den u : ℚ) : ℝ) * logP p + P.src.depth u i)).map
        (locMap (P.m u z ∘ₗ (P.src.basis u z).symm.toLinearMap)) := by
  rw [Page.arrow, ← Rack.qshift_box, map_qshift, locMap_comp, Submodule.map_comp,
    Submodule.map_comp, Pane.cell, comap_locMap_equiv]
  rfl

variable {w : ℝ} [ShellAPI]

lemma Rows.plain [Finite D] [PPower p D] {U : K → DShell p D} {P : Page p D E}
    (h : Rows S V U w P) (hw : 0 ≤ w) : Plain S V U w .left := by
  have hab : |-w| ≤ w := (abs_neg w).trans_le (abs_of_nonneg hw).le
  refine .rows (cubed_scalar hab) (h.src_depth.box.direct h.tar_depth.box)
    (h.src_basis.pair (h.tar_basis.comp h.paint)) ?_
  intro z hz u hu
  rw [direct_apply, comap_pairMap, ← page_test]
  change _ = _ ⊓ (P.src.cell u z ⊓ _)
  rw [h.shape z hz u hu]
  exact (inf_eq_right.mpr (inf_le_left.trans
    (pane_between _ _ _ (h.src_depth.box.depth hu)).2)).symm

lemma Draws.plain [Finite E] [PPower p E] {U : K → DShell p E} {P : Page p D E}
    (h : Draws S V U w P) (hw : 0 ≤ w) : Plain S V U w .right := by
  refine .draws (h.tar_depth.box.direct h.src_depth.box) (cubed_scalar (abs_of_nonneg hw).le)
    (h.tar_basis.copair (h.paint.comp h.src_basis)) ?_
  intro z hz u hu
  rw [direct_apply, map_copairMap, ← comap_locMap_equiv, ← page_image]
  change _ = _ ⊔ (P.tar.cell u z ⊔ _)
  rw [h.shape z hz u hu]
  exact (sup_eq_right.mpr ((pane_between _ _ _ (h.tar_depth.box.depth hu)).1.trans
    le_sup_left)).symm

lemma Printed.plain [Finite D] [PPower p D] {U : K → DShell p D} {e : Digit.End}
    (h : Printed S V U w e) (hw : 0 ≤ w) : Plain S V U w e := by
  cases h with
  | rows h => exact h.plain hw
  | draws h => exact h.plain hw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
