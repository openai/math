module

public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Two heats; internal interface
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

variable {G : Geo finiteKit} {A B C D : Lab finiteKit}
def Struck (r : State G (A.prod B)) : Prop := entropy (.snd ..) r = 0

def Duet (p : Piece A B) (q : Piece A C) (r : Piece A D) : Prop :=
  ∃ e : Gate D (B.prod C), ∀ a, e (r a) = (p a, q a)

theorem Duet.pair {p : Piece A B} {q : Piece A C} {r : Piece A (B.prod C)}
    (h : ∀ a, r a = (p a, q a)) : Duet p q r :=
  ⟨.refl _, h⟩

theorem Duet.symm {p : Piece A B} {q : Piece A C} {r : Piece A D}
    (h : Duet p q r) : Duet q p r :=
  let ⟨e,h⟩ := h
  ⟨e.trans (.swap ..), fun a => congrArg Prod.swap (h a)⟩

structure Couple (p : Piece A B) (q : Piece A C) (r : Piece A D)
    (x : State G A) : Prop where
  sub : entropy r x ≤ entropy p x + entropy q x
  mono (t : ℝ) : entropy q (heat p x t) ≤ entropy q x
  steady : entropy r x = entropy p x + entropy q x → ∀ t, entropy q (heat p x t) = entropy q x
  gap {t : ℝ} : 0 ≤ t → dist (heat q (heat p x t) t) (heat r x t) ^ 2 ≤
    2 * t * (entropy q x - entropy q (heat p x t))

class Duets : Prop where
  laws {G : Geo finiteKit} {A B C D : Lab finiteKit} {p : Piece A B} {q : Piece A C}
    {r : Piece A D} (h : Duet p q r) (x : State G A) : Couple p q r x

variable {p : Piece A B} {q : Piece A C} {r : Piece A D} {x : State G A}

theorem Duet.on [Duets] (h : Duet p q r) (x : State G A) : Couple p q r x :=
  Duets.laws h x

theorem Couple.both (h : Couple p q r x) (hp : entropy p x ≤ 0)
    (hq : entropy q x ≤ 0) (hr : entropy r x = 0) :
    entropy p x = 0 ∧ entropy q x = 0 := by
  constructor <;> linarith [h.sub]

theorem Couple.equal (h : Couple p q r x) {t : ℝ} (ht : 0 ≤ t)
    (hs : entropy r x = entropy p x + entropy q x) :
    heat q (heat p x t) t = heat r x t := by
  have d := h.gap ht
  rwa [h.steady hs, sub_self, mul_zero, sq_nonpos_iff, dist_eq_zero] at d

theorem Couple.still (h : Couple p q r x) {t : ℝ} (ht : 0 ≤ t)
    (hp : entropy p x ≤ 0) (hq : entropy q x ≤ 0) (hr : entropy r x = 0) :
    entropy q (heat p x t) = 0 ∧ heat q (heat p x t) t = heat r x t := by
  have ⟨a,b⟩ := h.both hp hq hr
  have hs : entropy r x = entropy p x + entropy q x := by rw [a,b,hr,zero_add]
  exact ⟨(h.steady hs _).trans b, h.equal ht hs⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
