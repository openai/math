module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunRay
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.ViewBuild
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Layer formula and aperture readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

open MeasureTheory

namespace Valid

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]
  [RoomAPI] {R : Scope L W} (h : R.Valid)

include h

theorem J_layer (x : Score2 L) {p : R.Room} {a b : ℝ} (ha : shift 0 a ≤ p)
    (hb : p ≤ shift 0 b) :
    let f t := R.J (.ind (x.ge t)) p - if t ≤ 0 then R.J (.ind ⊤) p else 0
    Integrable f ∧ R.J x p = ∫ t, f t := by
  have hab := rk_mono (ha.trans hb)
  rw [rk_shift, rk_shift, add_le_add_iff_left, h.fm.mass, one_mul, one_mul] at hab
  simp_rw [← h.J_prism, Score2.toScore_ind, Prism.J_ind _ hab ha hb]
  exact (h.prism.hasRay x.l2).by_layer x.l2.l1 hab ha hb

theorem J_view (w : PosReal) (x : Score2 L) (p : R.Win w) :
    R.J x p.val.val = w.val * pairing (R.view w x) (Score2.ind p) := by
  have ha : shift 0 0 ≤ p.val.val := by rw [shift_zero]; exact p.val.lower
  have hb := p.val.upper
  rw [← h.J_prism, (h.prism.hasRay x.l2).layer w.prop.le ha hb, zero_mul, zero_add,
    Score2.pairing_eq, Score2.toScore_ind,
    (Score.pair_ind_by_layer (R.view w x).l2.l1 p).2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [Prism.intakeLayer, Prism.intake]
  rw [mul_sub, BTWin.len_eq, h.ge_view,
    Prism.strip_eq_shift _ (w := w) (by simp), h.rect_prism,
    shift_zero, shift_zero, inf_comm]
  split
  · rw [BTWin.len_eq]
    rfl
  · rw [mul_zero]
    rfl

end Valid

theorem sunAPI [RoomAPI] : SunAPI :=
  ⟨fun h => ⟨h.sunFacts, fun w => h.viewFacts_of w (h.J_view w), h.viewDepth⟩⟩

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
