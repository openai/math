module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Opposite

/-!
# Mirror service
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Opposite

theorem mirrorExists : MirrorExists := by
  constructor
  intro C
  obtain ⟨D,F,h,hz⟩ := Opposite.exists_simulation C
  let clip (X : C.Ob) (U : C.Cut) : L X := ⟨U ⊓ X.full, Set.mem_Iic.mpr inf_le_right⟩
  exact ⟨{
    cat := D
    ob := Equiv.ofBijective F.obj h.obj_bij
    arr := Equiv.ofBijective (flip F) (flip_bij F h)
    perp X U := F.cut (clip X U)
    orth X U := (h.back X U).1
  }, {
    arr_on := flip_on F
    ob_zero := hz
    ob_plus := h.obj_plus
    arr_id := F.arr_id
    arr_comp := fun _ => flip_comp F h _ _
    arr_add := flip_add F
    arr_fst := h.arr_inl
    arr_snd := h.arr_inr
    perp_le X U := F.cut_full (clip X U)
    orth_le X V := (h.back X V).2
    perp_orth X V := by
      have : clip X (h.back X V).1 = h.back X V :=
        Subtype.ext (inf_eq_left.mpr (full_le _))
      exact (congrArg F.cut this).trans (h.cut_back ..)
    orth_perp X U := congrArg (fun v => v.1) (h.back_cut (clip X U))
    perp_anti X := by
      intro U V le
      exact F.cut_mono (show clip X V ≤ clip X U from inf_le_inf_right _ le)
    orth_anti X := by
      intro U V le
      change h.back X U ≤ h.back X V
      rw [← h.cut_le, h.cut_back, h.cut_back]
      exact inf_le_inf_right _ le
    perp_comap f U hu := by
      let g : Hom f.tgt f.src := ⟨f,f.on_self⟩
      have : clip f.src (f.comap U) = (seed C).map g (clip f.tgt U) := by
        apply Subtype.ext
        change f.comap U ⊓ f.src.full = f.comap (U ⊓ f.tgt.full)
        rw [inf_eq_left.mpr (f.comap_le_full _), inf_eq_left.mpr hu]
      exact (congrArg F.cut this).trans (F.cut_map ..)
  }⟩

end OAI.NumberTheory.BSD.RADCOM.Builder
