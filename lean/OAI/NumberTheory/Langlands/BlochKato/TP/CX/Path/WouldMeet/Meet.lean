module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathTwins

/-!
# Meeting compatibility

Horizontal comparison core, TP.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Studio DC Function


namespace Path

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {X Y Z X' Y' Z' : Node R D}
variable {a b a' b' t t' : D}

/-- Meeting compatibility, i.e., at their destination the two
elements transported on the given paths will agree, provided both
journeys fit. A convenient predicate for linear relations. -/
def WouldMeet (p : Path X Z) (q : Path Y Z) (t : D) (x : X.obj a) (y : Y.obj b) : Prop :=
  ∀ ⦃f g⦄, Runs p a t f → Runs q b t g → f x = g y

namespace WouldMeet

variable {p : Path X Z} {q : Path Y Z} {x : X.obj a} {y : Y.obj b}


theorem zero : WouldMeet p q t (0 : X.obj a) (0 : Y.obj b) := by
  intro f g _ _
  rw [map_zero, map_zero]

theorem add {x' y'} (h : WouldMeet p q t x y) (k : WouldMeet p q t x' y') :
    WouldMeet p q t (x+x') (y+y') := by
  intro f g h₁ h₂
  rw [map_add, map_add, h h₁ h₂, k h₁ h₂]

theorem smul (h : WouldMeet p q t x y) (r : R) :
    WouldMeet p q t (r • x) (r • y) := by
  intro f g h₁ h₂
  rw [map_smul, map_smul, h h₁ h₂]

theorem eq {z w : Z.obj t} (h : WouldMeet p q t x y)
    (i : Lands p x z) (j : Lands q y w) : z = w := by
  obtain ⟨_, h₁, rfl⟩ := i
  obtain ⟨_, h₂, rfl⟩ := j
  exact h h₁ h₂

theorem meet (h : WouldMeet p q t x y)
    (hp : a + p.fee ≤ t) (hq : b + q.fee ≤ t) :
    ∃ z : Z.obj t, Lands p x z ∧ Lands q y z := by
  obtain ⟨z,i⟩ := p.land hp x
  obtain ⟨w,j⟩ := q.land hq y
  exact ⟨z,i,h.eq i j ▸ j⟩

theorem of {z : Z.obj t} (i : Lands p x z) (j : Lands q y z) :
    WouldMeet p q t x y := by
  intro f g h₁ h₂
  rw [i.uniq (h₁.lands _) |>.symm, j.uniq (h₂.lands _)]


theorem map {x' : X'.obj a'} {y' : Y'.obj b'}
    {u : Path X X'} {v : Path Y Y'} {w : Path Z Z'}
    {p' : Path X' Z'} {q' : Path Y' Z'}
    (h : WouldMeet p q t x y)
    (i : Lands u x x') (j : Lands v y y')
    (s : p ≫ₛ w ≤ u ≫ₛ p') (s' : q ≫ₛ w ≤ v ≫ₛ q')
    (e : t + w.fee = t') :
    WouldMeet p' q' t' x' y' := by
  intro f g hf hg
  obtain ⟨z,k,l⟩ := ((i.seq (hf.lands x')).cheaper s).splitBefore e
  obtain ⟨z',k',l'⟩ := ((j.seq (hg.lands y')).cheaper s').splitBefore e
  obtain rfl := h.eq k k'
  exact l.uniq l'

end WouldMeet
end Path


end OAI.NumberTheory.Langlands.BlochKato.TP.CX
