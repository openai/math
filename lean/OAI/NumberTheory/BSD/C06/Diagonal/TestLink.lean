module

public import OAI.NumberTheory.BSD.C06.Diagonal.Test
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact
import OAI.NumberTheory.BSD.Cat.Ultra.Corr

/-! # Transport of marker tests -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RawActs
open ShaFiniteness Stage Obj

variable {I : Type*} {C : I → Stage} {E : Stage} {P : Transport C E} [P.Exact]
variable {α β : Type} [Finite α] {M : MarkAlg} {e : α ↪ β}
variable {X : ∀ i, Herm β ℚ → (C i).Obj} {Y : Herm β ℚ → E.Obj}

variable (L : ∀ A, P.Link (fun i => X i A) (Y A))

def Linked (r : ∀ i, RawActs M e (X i)) (s : RawActs M e Y) : Prop :=
  ∀ (a : M.Lbl α) {A B} (h : A + a.wt.pad e = B),
    ((L A).prod (L B)).relCut (fun i => r i a h) (s a h)

def through (r : ∀ i, RawActs M e (X i)) : RawActs M e Y :=
  fun a {A B} h => ((L A).prod (L B)).cut (fun i => r i a h)

theorem linked_through (r : ∀ i, RawActs M e (X i)) : Linked L r (through L r) :=
  fun _ _ _ _ => rfl

variable {L} {r : ∀ i, RawActs M e (X i)} {s : RawActs M e Y}
variable {D : ∀ i, WallAct WallPos.weight (X i)} {D' : WallAct WallPos.weight Y}
variable {η : ∀ i A, Kalg → (X i A ⟶ₒ X i A)} {η' : ∀ A, Kalg → (Y A ⟶ₒ Y A)}
variable (h : Linked L r s)
  (hD : ∀ p A B, (L A).relHom (L B) (fun i => (D i p).run A B) ((D' p).run A B))
  (hη : ∀ A c, (L A).relHom (L A) (fun i => η i A c) (η' A c))

include h hD hη in
theorem Linked.test (t : Test M e) :
    ((L t.src).prod (L t.tgt)).relCut
      (fun i => (r i).left (D i) (η i) t) (s.left D' η' t) ∧
    ((L t.src).prod (L t.tgt)).relCut
      (fun i => (r i).right (D i) (η i) t) (s.right D' η' t) := by
  rcases t with ⟨A, B, p⟩
  cases p with
  | total a ha =>
    simp only [left, right, pair]
    exact ⟨Transport.Link.rel_top _, (h a ha).sup ((L _).rel_fst (L _)).ker⟩
  | indet a ha =>
    simp only [left, right, pair]
    exact ⟨(h a ha).inf ((L _).rel_fst (L _)).ker, Transport.Link.rel_bot _⟩
  | scalar c =>
    simp only [left, right, pair]
    exact ⟨(hη _ c).graph, h _ _⟩
  | add a b c _ ha hb hc =>
    simp only [left, right, pair]
    exact ⟨((h a ha).ofCut.add (h b hb).ofCut).cut, h c hc⟩
  | mul a b _ _ hb ha hm =>
    simp only [left, right, pair]
    exact ⟨((h b hb).ofCut.trans (h a ha).ofCut).cut, h _ hm⟩
  | wall a p ha ha' _ _ =>
    simp only [left, right, pair]
    exact ⟨((h a ha).ofCut.trans (hD p _ _).corr).cut,
      ((hD p _ _).corr.trans (h a ha').ofCut).cut⟩
  | cover a b _ ha hb _ =>
    simp only [left, right, pair]
    exact ⟨Transport.Link.rel_top _, ((h a ha).sup (h b hb)).sup ((L _).rel_snd (L _)).ker⟩

include h hD hη

/-- Any relation always true of volumes along links also holds for errors.
Use e.g. with singleton transport for scaling, or finite-product transport
for additivity. -/
theorem Linked.err_rel (R : (I → ℝ) → ℝ → Prop)
    (hR : ∀ {U V}, P.Link U V → R (fun i => (U i).vol) V.vol) (t : Test M e) :
    R (fun i => (r i).err (D i) (η i) t) (s.err D' η' t) := by
  obtain ⟨hl, hr⟩ := h.test hD hη t
  simpa only [Cut.vol_interval, err] using hR (Transport.Link.interval _ hr hl)

open Filter Topology

theorem Linked.tendsto {u : Ultrafilter I} {scale : I → ℝ} (hu : P.Limit u scale)
    (t : Test M e) :
    Tendsto (fun i => scale i * (r i).err (D i) (η i) t) u (𝓝 (s.err D' η' t)) :=
  h.err_rel hD hη (fun f x => Tendsto (fun i => scale i * f i) u (𝓝 x))
    (fun l => hu.tendsto_vol l) t

theorem Linked.tendsto_unscaled {u : Ultrafilter I} (hu : P.Limit u)
    (t : Test M e) :
    Tendsto (fun i => (r i).err (D i) (η i) t) u (𝓝 (s.err D' η' t)) := by
  simpa using h.tendsto hD hη hu t

end OAI.NumberTheory.BSD.RawActs
