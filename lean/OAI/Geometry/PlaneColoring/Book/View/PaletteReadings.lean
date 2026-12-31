module

public import OAI.Geometry.PlaneColoring.Book.View

/-! Reading fields and palettes in a standardized view. -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book
open Pipes Sound

variable {H : Cover} {s : Score H}

namespace View

/-- Physical interpretation of a mask. -/
def pal (v : View s) (m : Mask) : Palette :=
  v.f.frame⁻¹.pal (paletteOf m)

/-- Encode a physical palette in local coordinates. -/
def mask (v : View s) (p : Palette) : Mask :=
  (v.f.frame.pal p).mask

variable (v w : View s)

@[simp]
lemma pal_mask (p : Palette) : v.pal (v.mask p) = p := by simp [pal, mask]

@[simp]
lemma mask_pal (m : Mask) : v.mask (v.pal m) = m := by simp [mask, pal]

lemma pal_injective : Function.Injective v.pal :=
  Function.LeftInverse.injective (v.mask_pal)

lemma mask_injective : Function.Injective v.mask :=
  Function.LeftInverse.injective (v.pal_mask)

lemma mem_pal {m : Mask} {i : Color} :
    i ∈ v.pal m ↔ m.getLsbD (v.f.frame.perm i).val := by
  rw [pal, Frame.mem_pal, mem_paletteOf]; rfl

lemma pal_card (m : Mask) :
    (v.pal m).card = (maskCount m).toNat := by
  simp [pal, paletteOf_card]

lemma pal_zero : v.pal 0 = ∅ := by rw [pal, paletteOf_zero, Frame.pal_empty]

lemma pal_and (m n : Mask) :
    v.pal (m &&& n) = v.pal m ∩ v.pal n := by ext; simp [mem_pal]

lemma pal_or (m n : Mask) :
    v.pal (m ||| n) = v.pal m ∪ v.pal n := by ext; simp [mem_pal]

lemma pal_not (m : Mask) :
    v.pal (~~~m) = (v.pal m)ᶜ := by
  ext i
  simp [mem_pal, (v.f.frame.perm i).isLt]

lemma pal_subset {m n : Mask} :
    v.pal m ⊆ v.pal n ↔ (m &&& n) = m := by
  rw [← v.pal_injective.eq_iff, pal_and, Finset.inter_eq_left]

lemma pal_disjoint {m n : Mask} :
    Disjoint (v.pal m) (v.pal n) ↔ (m &&& n) = 0 := by
  rw [← v.pal_injective.eq_iff, pal_and, pal_zero, Finset.disjoint_iff_inter_eq_empty]

lemma pal_delta [Sound] (m : Mask) :
    w.pal ((v.delta w).color m) = v.pal m := by
  simp [pal, frame_color, frame_delta, Frame.pal_mul]

lemma pal_ty : v.pal v.ty.pal = H.M v.x := by
  simp [pal, v.palette]

lemma pal_mark : v.pal v.ty.mark = H.mark v.x := by
  have h : paletteOf v.ty.mark = v.f.frame.pal (H.mark v.x) :=
    congrArg Sig.mark v.std.symm
  simp [pal, h]

lemma card : (H.M v.x).card = (maskCount v.ty.pal).toNat := by
  rw [← v.pal_ty, pal_card]

lemma next_rel (i j : Color) :
    s.next v.x i j ↔
      if v.f.rev then v.ty.sig.next (v.f.frame.perm j) (v.f.frame.perm i)
      else v.ty.sig.next (v.f.frame.perm i) (v.f.frame.perm j) := by
  rw [← v.std]
  cases h : v.f.rev <;> simp [Sig.turn, h, Score.sig]

lemma crown : v.ty.crown ↔ H.Crown v.x := by
  constructor
  · have e := congrArg (fun t => t.next 0 1) v.std
    intro vc
    have hn : v.ty.sig.next 0 1 := by
      have : ∀ t : Ty, t.crown → t.sig.next 0 1 := by
        unfold Ty.sig
        decide
      exact this v.ty vc
    have hx := e.mpr hn
    change (if v.f.frame.rev then s.next v.x _ _ else s.next v.x _ _) at hx
    split at hx <;> exact hx.choose
  · intro c
    let a := s.sectors v.x c
    have hn : s.next v.x (a.color 0) (a.color 1) := ⟨c, 0, rfl, rfl⟩
    rw [v.next_rel] at hn
    have hc (t : Ty) (i j : Color) : t.sig.next i j → t.crown := by
      intro h
      exact (Bool.and_eq_true _ _ |>.mp h).1
    split at hn <;> exact hc _ _ _ hn

theorem d (h : v.ty = 0) : H.D v.x := by
  have crown := v.crown.mp (by rw [h]; decide)
  exact crown.resolve_right (by rw [v.card, h]; decide)

variable [Census s]

lemma pal_letter (a : Ang) (b : Bool) :
    v.pal ((v.pipe a).letter b) = s.letter v.x a (v.f.frame.side b) := by
  have h : paletteOf ((v.pipe a).letter b) =
      v.f.frame.pal (s.letter v.x a (v.f.frame.side b)) :=
    congrArg (fun p => p.here.letter b) (v.pipe_decode a)
  simp [pal, h]

lemma pal_near (a : Ang) :
    v.pal (v.pipe a).near = (s.pipe v.x a).near := by
  have h : paletteOf (v.pipe a).near = v.f.frame.pal (s.pipe v.x a).near :=
    congrArg Pipe.near (v.pipe_decode a)
  simp [pal, h]

lemma pipe_heat (a : Ang) (b : Bool) :
    (v.pipe a).heat b ↔ s.active v.x a ∧ s.heat v.x a (v.f.frame.side b) :=
  Iff.of_eq (congrArg (fun p => p.here.hot b) (v.pipe_decode a))

lemma pipe_recv (a : Ang) (m : Mask) :
    (v.pipe a).recv.getLsbD m.toNat ↔
      s.active v.x a ∧ H.Crown v.x ∧ H.Pay v.x a (v.pal m) := by
  have h : (v.pipe a).recv.getLsbD (paletteOf m).mask.toNat ↔
      s.active v.x a ∧ H.Crown v.x ∧ H.Pay v.x a (v.pal m) :=
    Iff.of_eq (congrArg (fun p => p.here.recv (paletteOf m)) (v.pipe_decode a))
  simpa using h

variable [Sound]

lemma pal_next (a : Ang) (ha) (m : Mask) :
    (v.next a ha).pal m = v.pal ((v.pipe a).g.color m) := by
  simp [pal, frame_color, Frame.pal_mul]

lemma pal_pipe (a : Ang) (ha : (v.pipe a).on) :
    v.pal (v.pipe a).pal = H.M (v.x + dir a) := by
  rw [pal_eq ha, ← v.pal_next a ha]
  exact (v.next a ha).pal_ty

lemma pipe_spent (a : Ang) (m : Mask) :
    (v.pipe a).spent.getLsbD m.toNat ↔
      s.active v.x a ∧ H.Crown (v.x + dir a) ∧ H.Pay (v.x + dir a) (a+3) (v.pal m) := by
  have h := spent_iff (v.pipe_valid a) (paletteOf m)
  rw [mask_paletteOf, v.pipe_on] at h
  rw [h]
  by_cases ha : s.active v.x a
  · have he := congrArg Pipe.there (v.pipe_decode a)
    simp [Q.decode, Pipe.turn, Score.pipe, v.pipe_on, ha] at he
    rw [he]
    change _ ∧ (s.active (v.x + dir a) (a+3) ∧ _) ↔ _
    rw [s.active_opposite, and_self_left]
    rfl
  · simp [ha]

end View
end OAI.Geometry.PlaneColoring.Book
