module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
import OAI.NumberTheory.Langlands.PrismSandwich
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunRay
import OAI.NumberTheory.Langlands.IsSolarOps
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Distance preservation from color exactness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]

/-- Strip meet exactness criterion. -/
def Sharp (R : Scope L W) (x y : L) : Prop :=
  ∀ w, R.color w (x ⊓ y) = R.color w x ⊓ R.color w y

variable [RoomAPI] {R : Scope L W} (h : R.Valid)

omit [CutOK L] in
private theorem Sharp.strip {x y} (p : R.Sharp x y) {a b} (hab : a < b) :
    h.prism.strip a b (x ⊓ y) = h.prism.strip a b x ⊓ h.prism.strip a b y := by
  let w : PosReal := ⟨b-a, sub_pos.mpr hab⟩
  simp only [Prism.strip_eq_shift _ (w := w) (show b-a = w.val from rfl), h.rect_prism, p w,
    Weight.val_inf, RankIcc.val_inf, shift_inf]

namespace Valid

include h

private theorem sun_inf (x y : Score2 L) (p : ∀ s, R.Sharp (x.gt s) (y.gt s)) :
    R.sun (x ⊓ y) = R.sun x ⊓ R.sun y := by
  refine (h.sends (x ⊓ y)).unique (Prism.Sandwich.sends ⟨?_, ?_⟩)
  · intro s t st
    exact ((h.sends (x ⊓ y)).sandwich.lo st).trans
      (sup_le_sup (h.solar.map_inf_le x y) le_rfl)
  · intro s t st
    rw [Score2.toScore_inf, Score.gt_inf, (p s).strip h st]
    exact le_inf
      ((inf_le_inf (sup_le_sup inf_le_left le_rfl) le_rfl).trans
        ((h.sends x).sandwich.hi st))
      ((inf_le_inf (sup_le_sup inf_le_right le_rfl) le_rfl).trans
        ((h.sends y).sandwich.hi st))

theorem dist_sun (x y : Score2 L) (p : ∀ s t, R.Sharp (x.gt s) (y.gt t)) :
    dist (R.sun x) (R.sun y) = dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂, h.solar.d₂_eq_iff_mixed]
  intro t
  rw [← h.solar.map_shift, h.solar.gap_eq_iff_map_inf]
  apply h.sun_inf
  intro s
  rw [Score2.shift_eq, Score2.toScore_addConst, Score.gt_addConst]
  exact p _ _

theorem dist_view [SunAPI] (x y : Score2 L) (p : ∀ s t, R.Sharp (x.ge s) (y.ge t)) (w) :
    dist (R.view w x) (R.view w y) = dist x y := by
  have e : (R.view w x).pairLaw (R.view w y) = x.pairLaw y := by
    refine Score.pairLaw_unique _ _ ⟨inferInstance, fun s t => ?_⟩
    rw [Score.pairLaw_real_Ici_prod_Ici, (h.vf w).ge, (h.vf w).ge,
      ← p, h.fm.rk_color]
  rw [Score2.dist_eq, Score2.dist_eq, Score.d2, Score.d2, e]

end Valid
end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
