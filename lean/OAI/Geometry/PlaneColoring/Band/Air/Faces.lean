module
public import OAI.Geometry.PlaneColoring.Book.Gap
public import OAI.Geometry.PlaneColoring.Cover.AirVisibility

import OAI.Geometry.PlaneColoring.Book.View.Blockers

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band.Air
open Book Pipes

/-- Can an edge in the crown `t` cover the complement of `m`? -/
def stripOK (t : Ty) (m : Mask) : Bool :=
  (m ||| 3 == 63) || (m ||| 6 == 63) || (m ||| 12 == 63) ||
    (if t == 0 then m ||| 9 == 63 else (m ||| 24 == 63) || (m ||| 17 == 63))

/-- Test for two crowns to be facing. `g` maps coordinates at first to second. -/
def faces (t u : Ty) (g : GI) : Bool :=
  stripOK t (g.inv.color u.pal) && stripOK u (g.color t.pal)

private lemma strip_spec (t : Ty) (m : Mask) (h : t.crown) :
    stripOK t m ↔ ∃ i j, (t.sig.next i j ∨ t.sig.next j i) ∧
      ∀ k : Color, ¬ m.getLsbD k.val → k = i ∨ k = j := by
  revert t m
  unfold Ty.sig
  decide +kernel

variable {H : Cover} {s : Score H}

private lemma strip_iff (v : View s) (h : v.ty.crown) (m : Mask) :
    stripOK v.ty m ↔ ∃ a b, H.Edge v.x a b ∧ (v.pal m)ᶜ ⊆ {a,b} := by
  rw [strip_spec _ _ h]
  let e := v.f.frame.perm
  rw [e.surjective.exists]
  refine exists_congr fun a => ?_
  rw [e.surjective.exists]
  refine exists_congr fun b => and_congr (v.crown_edge_iff h).symm ?_
  rw [e.surjective.forall]
  change _ ↔ ∀ ⦃i⦄, i ∈ (v.pal m)ᶜ → i ∈ ({a,b} : Palette)
  simp [View.mem_pal, e]

lemma faces_iff [Sound] (v w : View s) (hv : v.ty.crown) (hw : w.ty.crown) :
    faces v.ty w.ty (v.delta w) ↔ H.Facing v.x w.x := by
  have hi : (v.delta w).inv = w.delta v :=
    Sound.frame_inj (Sound.valid_inv _) (w.valid_delta v)
      (by simp [View.frame_delta])
  rw [faces, Bool.and_eq_true, hi, strip_iff v hv, strip_iff w hw,
    w.pal_delta, v.pal_delta, v.pal_ty, w.pal_ty]
  exact ⟨fun h => ⟨v.crown.mp hv, w.crown.mp hw, h.1, h.2⟩, fun h => ⟨h.forward, h.backward⟩⟩

end OAI.Geometry.PlaneColoring.Band.Air
