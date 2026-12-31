module

public import OAI.Geometry.PlaneColoring.Book.AtlasProof.CoverageChecks
public import OAI.Geometry.PlaneColoring.Book.Place

/-!
Re-presenting square records preserves coverage even when changing the
chosen common frame, rerooting and swapping axes. The corner frames need
only satisfy local transform checks.
-/

namespace OAI.Geometry.PlaneColoring.Book.AtlasProof
open Pipes Sound
noncomputable section

namespace Reframe

variable (f : Reframe) (z : Place)

def place : Place where
  x := z.pos f.root
  a := z.dir f.root (f.axis false)
  b := z.dir f.root (f.axis true)
  f := f.g.comp z.f

lemma prev_other (i : Ix) (j : Bool) :
    f.prev (otherIx i j) = otherIx (f.prev i) (f.axis j) := by
  cases f with | mk r b _ => unfold prev axis; dsimp; revert i j r b; decide

lemma prev_surj (i : Ix) : ∃ k, f.prev k = i := by
  cases f with | mk r b _ => unfold prev; dsimp; revert i r b; decide

lemma direction (i : Ix) (j : Bool) :
    (f.place z).dir i j = z.dir (f.prev i) (f.axis j) := by
  change _ = if ixBit (f.prev i) (f.axis j) then _ else _
  have h : ixBit (f.prev i) (f.axis j) = (ixBit f.root (f.axis j) ^^ ixBit i j) := by
    cases f with | mk r b _ => unfold prev axis; dsimp; revert i j r b; decide
  let a := z.dir f.root (f.axis j)
  have a' : (f.place z).dir i j = if ixBit i j then a + 3 else a := by
    unfold a
    cases j <;> rfl
  rw [h,a']
  unfold a Place.dir
  cases ixBit f.root (f.axis j) <;> cases ixBit i j <;> simp [add_three_add_three]

lemma position (i : Ix) :
    (f.place z).pos i = z.pos (f.prev i) := by
  let P (i : Ix) := (f.place z).pos i = z.pos (f.prev i)
  have step (k j) (h : P k) : P (otherIx k j) := by
    unfold P at *
    rw [Place.pos_other,prev_other,Place.pos_other,h,direction]
  have h0 : P 0 := by
    have he : f.prev 0 = f.root := by
      clear step P
      cases f with | mk r b _ => unfold prev; dsimp; revert r b; decide
    unfold P
    rw [he]
    change z.pos f.root + 0 + 0 = _
    simp
  exact allFour_apply (P := P) ⟨h0, step 0 false h0, step 0 true h0,
    step 1 true (step 0 false h0)⟩ i

variable [Sound] {H : Cover} {s : Score H} [Census s]

lemma matchesNew {old new : Square} (c : Change f old new) (m : Match s z old) :
    Match s (f.place z) new := by
  have corners (i : Ix) (hi : (new.corner i).reached) :
      (new.corner i).g.valid ∧ (new.corner i).g.rev = false ∧
      ∃ w : View s, w.x = (f.place z).pos i ∧
        w.f = (new.corner i).g.inv.comp (f.place z).f ∧
        ∀ j, w.pipe ((f.place z).dir i j) = (new.corner i).pipe j := by
    let h := allFour_apply c.2 i
    have hr : (old.corner (f.prev i)).reached := h.1 ▸ hi
    obtain ⟨vld,rev,st,hp,hq⟩ := h.2 hi
    rw [← m.ty _ hr] at st
    refine ⟨vld,rev,(m.view _ hr).turn _ st, ?_, ?_, ?_⟩
    · rw [View.x_turn, m.x, position]
    · rw [View.f_turn, m.f]
      apply frame_inj (valid_comp ..) (valid_comp ..)
      simp [place, mul_assoc]
    · intro j
      rw [direction, View.pipe_turn, m.pipe]
      cases j
      · exact hp
      · exact hq
  refine ⟨valid_comp .., ?_, corners, ?_⟩
  · rw [c.1, m.gap_corner, Place.gap]
    unfold place
    dsimp only
    rw [frame_comp, Frame.sgn_mul, gapI_sgn f.g]
    unfold axis
    cases f.swap
    · rfl
    · dsimp
      rw [show (true ^^ false) = true from rfl, show (true ^^ true) = false from rfl]
      rw [show Pipes.gap (z.dir f.root true) (z.dir f.root false) = -_ from Pipes.gap_swap _ _,
        Frame.sgn_neg, gapI_neg]
  · intro i j hr hon
    obtain ⟨_,_,w,x,_,pipe⟩ := corners i hr
    rw [← pipe, w.pipe_on, x, position, direction] at hon
    rw [(allFour_apply c.2 _).1, prev_other]
    have hr' : (old.corner (f.prev i)).reached := (allFour_apply c.2 i).1 ▸ hr
    apply m.reach hr'
    rw [← m.pipe _ hr', View.pipe_on, m.x]
    exact hon

end Reframe

public lemma reframe [Sound] {H : Cover} {s : Score H} [Census s]
    {P Q : Square → Prop} (h : Coverage s P)
    (step : ∀ old, P old → ∃ new f, Q new ∧ Change f old new) :
    Coverage s Q := by
  intro x hx a b
  obtain ⟨old,hp,z,i,j,m,hr,x',a',b'⟩ := h x hx a b
  obtain ⟨new,f,hq,c⟩ := step old hp
  obtain ⟨k,rfl⟩ := f.prev_surj i
  refine ⟨new,hq,f.place z,k,f.axis j,f.matchesNew z c m, ?_, ?_, ?_, ?_⟩
  · rw [(allFour_apply c.2 k).1]; exact hr
  · rw [Reframe.position]; exact x'
  · have ej : f.axis (f.axis j) = j := by unfold Reframe.axis; cases j <;> cases f.swap <;> rfl
    rw [Reframe.direction, ej]
    exact a'
  · have ej : f.axis (!f.axis j) = !j := by unfold Reframe.axis; cases j <;> cases f.swap <;> rfl
    rw [Reframe.direction, ej]
    exact b'

end
end OAI.Geometry.PlaneColoring.Book.AtlasProof
