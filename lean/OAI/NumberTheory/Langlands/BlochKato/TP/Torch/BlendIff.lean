module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.LitLaw
public import Mathlib.Order.ModularLattice
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Edge.March
import Mathlib.Algebra.Group.Subgroup.Order

/-!
# Literal triangle characterization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter Edge

namespace Edge

variable {L : Type*} [CompleteLattice L] {d e : ℝ → L} {t a b : ℝ}

lemma blend_triangle (hd : Antitone d) (he : Antitone e) (h : a+b < t) :
    blend d e t ≤ d a ⊔ e b := by
  refine blend_le_of h fun r s hrs => ?_
  rcases le_or_gt a r with h|h
  · exact inf_le_left.trans ((hd h).trans le_sup_left)
  · exact inf_le_right.trans ((he (by linarith)).trans le_sup_right)

lemma le_blend_iff [IsModularLattice L]
    (hd : Antitone d) (he : Antitone e)
    {D E : ℝ} (hD : ∀ r > D, d r = ⊥) (hE : ∀ r > E, e r = ⊥)
    {x : L} :
    x ≤ blend d e t ↔ ∀ r s, r+s<t → x ≤ d r ⊔ e s := by
  refine ⟨fun hx _ _ h => hx.trans (blend_triangle hd he h),
    fun h => le_close_iff.mpr fun u hu => ?_⟩
  obtain ⟨v,hv,hv'⟩ := exists_between hu
  let B := D+1
  let A := min B (v-E-1)
  have hx : ∀ᶠ _ in (⊤ : Filter Unit), x ≤ burst d e u := by
    refine march (show A ≤ B from min_le_left ..) (show 0 < (v-u)/2 by linarith)
      (p := fun _ => d) (q := fun _ r => e (v-r))
      (fun _ => hd) (fun _ _ _ h => he (sub_le_sub_left h _)) ?_ ?_ ?_ ?_
    · exact fun _ => hE _ (by linarith [show A ≤ v-E-1 from min_le_right ..])
    · exact fun _ => hD _ (by unfold B; linarith)
    · exact fun s _ => Eventually.of_forall fun _ => h s (v-s) (by linarith)
    · exact fun _ _ _ _ _ _ _ => le_burst d e (by linarith)
  exact hx.exists.choose_spec

end Edge

namespace Dial

variable {μ : Type} {u : Ultrafilter ℕ} {F : GField} {a : μ → ℝ}
variable {p : Pin} {d e : Dial μ} {t : ℝ}

lemma lit_plus_triangle {r s : ℝ} (h : r+s<t) :
    (d.plus e).lit u F p a t ≤ d.lit u F p a r ⊔ e.lit u F p a s :=
  blend_triangle lit_anti lit_anti h

lemma le_lit_plus_iff [Finite μ] [BookAPI] (hu : (u : Filter ℕ) ≤ atTop)
    {X : Word μ u} :
    X ≤ (d.plus e).lit u F p a t ↔
      ∀ r s, r+s<t → X ≤ d.lit u F p a r ⊔ e.lit u F p a s :=
  le_blend_iff lit_anti lit_anti (fun _ => lit_high hu) (fun _ => lit_high hu)

end Dial

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
