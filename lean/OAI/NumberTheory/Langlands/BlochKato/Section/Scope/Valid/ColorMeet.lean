module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Room

/-!
# Color preserves meets at exact strip joins

Literal joins of representatives imply full meet preservation in the
window, by modularity of the rank and monotonicity.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Scope

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W]
    {R : Scope L W} [RoomAPI] (h : R.Valid)

include h

theorem Valid.color_inf_of_join (w : PosReal)
    {x y} (hx : R.Good x) (hy : R.Good y) (hz : R.Good (x ⊔ y))
    (e : R.strip 0 w.val (x ⊔ y) = R.strip 0 w.val x ⊔ R.strip 0 w.val y) :
    R.color w (x ⊓ y) = R.color w x ⊓ R.color w y := by
  have E {u} (hu : R.Good u) : R.pt (R.strip 0 w.val u) = (R.color w u).val.val := by
    simpa using h.fm.pt_strip w 0 hu
  have s : R.color w (x ⊔ y) = R.color w x ⊔ R.color w y := by
    ext
    change _ = (R.color w x).val.val ⊔ (R.color w y).val.val
    rw [← E hz, e, h.fm.pt_sup (h.sees_strip w.2.le hx) (h.sees_strip w.2.le hy), E hx, E hy]
  refine (show R.color w (x ⊓ y) ≤ _ from
    le_inf (h.fm.color_mono w inf_le_left) (h.fm.color_mono w inf_le_right)).eq_or_lt.resolve_right
    fun hl => ?_
  have := rk_strictMono hl
  have he := rk_sup_add_rk_inf (R.color w x) (R.color w y)
  rw [← s] at he
  simp only [h.fm.rk_color] at he this
  linarith only [he, this, rk_sup_add_rk_inf x y]

end OAI.NumberTheory.Langlands.BlochKato.Section.Scope
