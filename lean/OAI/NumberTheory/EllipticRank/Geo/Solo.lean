module

public import OAI.NumberTheory.EllipticRank.Geo.Loop
public import OAI.NumberTheory.EllipticRank.Geo.Speed

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

abbrev Tones (p : Stage) := Flash p → ℤ
abbrev Flash.col (y : Flash p) := y.pitch.1.2.val
abbrev Flash.row (y : Flash p) := y.pitch.1.1.val

namespace Step

variable (f : Step p) (s : Tones p)

/-- Recipe on just labels designed for f, with given phases,
each at its own palette entry. With zero phases this gives the bare operator. -/
def solo : Recipe p := fun y i j =>
  if y.step = f ∧ i = y.col ∧ j = y.row then some (s y) else none

theorem solo_phase {s t : Tones p} (P : Flash p → Prop) (a : ℤ)
    (e : ∀ y, P y → t y = s y + a) :
    (f.solo t).filter P = ((f.solo s).filter P).offset a := by
  funext y i j
  simp only [Recipe.filter,Recipe.offset,solo]
  split_ifs with h
  · simp [e y h,add_comm]
  all_goals rfl

theorem solo_edge (P : Flash p → Prop) {z x : Slot p} {v}
    (h : ((f.solo s).filter P).table f z x v ≠ 0) :
    (Seat f.input x ∧ Seat f.output z) ∧
    ∃ y : Flash p, v = .inr y ∧ Recipe.Path f x y z ∧ y.step = f ∧ P y := by
  obtain ⟨y,rfl,k,a,j,-⟩ := Recipe.edge h
  simp only [Recipe.jump, Recipe.filter,solo] at j
  split_ifs at j with hp g
  rcases g with ⟨e,c,d⟩
  subst f
  exact ⟨⟨⟨k.src.1.false,k.src.2,c.trans_lt y.pitch.1.2.isLt⟩,
    k.dst.1.false,k.dst.2,d.trans_lt y.pitch.1.1.isLt⟩,y,rfl,k,rfl,hp⟩

end Step

/-- Restrict further by node readout (phase ignored by setting it to zero). -/
def focus (B : Scope p) (U : Mask p) : Scope p :=
  fun x => B x ∧ U (x.node.set 0)

theorem Rotates.focus {B : Scope p} (h : Rotates B) (U : Mask p) :
    Rotates (focus B U) := by
  rintro x a ⟨b,u⟩
  refine ⟨h x a b,?_⟩
  rw [Slot.roll,Slot.node_set]
  exact u

/-- No terms with momentum paths in this corner if position
condition forces the output mask. -/
theorem Step.solo_missing (f : Step p) (s : Tones p)
    (P : Flash p → Prop) (U W : Mask p)
    (h : ∀ a, U a → ∀ y, P y → ∀ b,
      (∀ i, |f.posX a i - (f.posZ b i + posY y i)| ≤ p.e.s^2) → W b) :
    Missing p.e p.stock
      (onGate (fun z => ¬ focus (Seat f.output) W z)
        (((f.solo s).filter P).table f) (focus (Seat f.input) U)) := by
  intro z x v a ha q r hx hy hz one
  rw [onGate_eval]
  split
  · rename_i e
    by_contra ne
    obtain ⟨⟨_,out⟩,y,rfl,k,eq,g⟩ := f.solo_edge s P ne
    exact e.2 ⟨out, h _ e.1.2 _ g _ (k.speed eq ha hx hy hz one)⟩
  · rfl

end OAI.NumberTheory.EllipticRank.Geo
