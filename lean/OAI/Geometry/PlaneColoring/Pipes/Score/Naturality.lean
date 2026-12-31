module

public import OAI.Geometry.PlaneColoring.Pipes.TurnScore

/-!
# Pipe reading commutes with a change of frame

Sector orientations, samples, signed-contact and payment data, activity
and both heat bits.
-/

public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pipes.Score

open Pipes.Frame

variable {H : Cover} (f : Frame) (s : Score H)

private lemma next_at {x : ℂ} (hx : H.Crown x) (a b : Color) :
    s.next x a b ↔ ∃ i, (s.sectors x hx).color i = a ∧ (s.sectors x hx).color (i+1) = b :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨hx,h⟩⟩

lemma turn_next (x : ℂ) (a b : Color) :
    (s.turn f).next (f.pt x) (f.perm a) (f.perm b) ↔
      if f.rev then s.next x b a else s.next x a b := by
  by_cases hx : H.Crown x
  · rw [next_at _ ((f.cover_Crown ..).mpr hx), next_at s hx, next_at s hx]
    simp only [turn_color, EmbeddingLike.apply_eq_iff_eq]
    rw [f.exists_consecutive
      (fun i j => (s.sectors x hx).color i = a ∧ (s.sectors x hx).color j = b)]
    simp [and_comm]
  · simp [next,hx]

@[simp] lemma turn_sig (x : ℂ) :
    (s.turn f).sig (f.pt x) = (s.sig x).turn f := by
  simp [sig, Sig.turn]
  funext a b
  obtain ⟨a,rfl⟩ := f.perm.surjective a
  obtain ⟨b,rfl⟩ := f.perm.surjective b
  simp [turn_next]

lemma turn_letter' (x : ℂ) (a : Ang) (b : Bool) :
    (s.turn f).letter (f.pt x) (f.sgn a) b = f.pal (s.letter x a (f.side b)) := by
  simpa using s.turn_letter f x a (f.side b)

lemma turn_both (x : ℂ) (a : Ang) :
    (s.turn f).letter (f.pt x) (f.sgn a) false ∪ (s.turn f).letter (f.pt x) (f.sgn a) true =
      f.pal (s.letter x a false ∪ s.letter x a true) := by
  cases h : f.rev <;> simp [turn_letter',side,h,pal_union,Finset.union_comm]

@[simp] lemma turn_fires (x : ℂ) (a : Ang) :
    (s.turn f).fires (f.pt x) (f.sgn a) ↔ s.fires x a := by
  unfold fires
  rw [f.side_surj.exists, turn_both]
  simp only [turn_letter', ← pt_add_dir, cover_Blocker]
  cases h : f.rev <;> simp [side,h,eq_comm]

lemma opp_sgn (a : Ang) : f.sgn a + 3 = f.sgn (a+3) := by simp [sgn_add]

@[simp] lemma turn_active (x : ℂ) (a : Ang) :
    (s.turn f).active (f.pt x) (f.sgn a) ↔ s.active x a := by
  simp [active, ← pt_add_dir, opp_sgn]

private lemma nonempty_pal (p : Palette) : (f.pal p).Nonempty ↔ p.Nonempty := by simp [pal]

@[simp] lemma turn_swap (x : ℂ) (a b : Ang) :
    (s.turn f).swap (f.pt x) (f.sgn a) (f.sgn b) ↔ s.swap x a b := by
  simp only [swap, turn_letter', ← pal_inter, nonempty_pal]
  cases h : f.rev <;> simp [side,h,and_comm,Finset.inter_comm]

lemma shift_sgn (a d : Ang) : f.sgn a + d = f.sgn (a + f.sgn d) := by simp [sgn_add]

@[simp] lemma turn_heat (x : ℂ) (a : Ang) (b : Bool) :
    (s.turn f).heat (f.pt x) (f.sgn a) (f.side b) ↔ s.heat x a b := by
  simp only [heat, ← pt_add_dir, sub_eq_add_neg, shift_sgn, sgn_three,
    cover_Ice, cover_D, cover_M, pal_card, turn_swap]
  rw [f.pal_surj.exists, f.side_surj.forall]
  simp only [cover_Pay, pal_disjoint_iff, turn_letter, pal_card]
  have h₁ : f.sgn (if f.side b then (1:Ang) else -1) = (if b then 1 else -1) := by
    cases b <;> cases h : f.rev <;> simp [sgn,side,h]
  have h₂ : (s.swap x a (a + f.sgn 1) ∨ s.swap x a (a + f.sgn (-1))) ↔
      (s.swap x a (a + 1) ∨ s.swap x a (a + -1)) := by
    cases h : f.rev <;> simp [sgn,h,or_comm]
  rw [h₁, h₂]

@[simp] lemma turn_half (x : ℂ) (a : Ang) :
    (s.turn f).half (f.pt x) (f.sgn a) = (s.half x a).turn f := by
  apply Half.ext
  · exact turn_sig ..
  · funext b
    exact turn_letter' ..
  · funext p
    obtain ⟨p,rfl⟩ := f.pal_surj p
    simp [Half.turn, half]
  · funext b
    obtain ⟨b,rfl⟩ := f.side_surj b
    simp [Half.turn, half]

@[simp] lemma turn_pipe (x : ℂ) (a : Ang) :
    (s.turn f).pipe (f.pt x) (f.sgn a) = (s.pipe x a).turn f := by
  by_cases h : s.active x a <;>
    simp [Pipe.turn, pipe, ← pt_add_dir, opp_sgn, turn_both, h, ← pal_inter, ← pal_union]

end OAI.Geometry.PlaneColoring.Pipes.Score
