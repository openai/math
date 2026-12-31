module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Fog
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Finite tensor states

Wrappers for working directly over coordinate types `A` instead of
general labels. Elementary gate algebra for `Fog` comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab

abbrev Node (G : Geo finiteKit) (A : Type) [Finite A] [Nonempty A] :=
  State G (ofFinite A)

variable {G : Geo finiteKit} {A B C D : Type} [Finite A] [Finite B] [Finite C] [Finite D]
  [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

abbrev regate (e : A ≃ B) : Gate (ofFinite A) (ofFinite B) := ⟨e,trivial⟩
abbrev sendBy (e : A ≃ B) (x : Node G A) : Node G B := push (regate e) x
abbrev tandem (x : Node G A) (y : Node G B) : Node G (A × B) := x ⊗ₑ y

variable (d : Fog G)

lemma send_trans (e : A ≃ B) (f : B ≃ C) (x : Node G A) :
    sendBy (e.trans f) x = sendBy f (sendBy e x) :=
  push_trans (regate e) (regate f) _

lemma send_refl (x : Node G A) : sendBy (.refl _) x = x := push_refl _

lemma send_pair (e : A ≃ C) (f : B ≃ D) (x : Node G A) (y : Node G B) :
    sendBy (e.prodCongr f) (tandem x y) = tandem (sendBy e x) (sendBy f y) :=
  push_prod (regate e) (regate f) ..

namespace Fog

lemma pad2 {X Z : Lab finiteKit} (x y : State G X) (z : State G Z) :
    d.gap (z ⊗ₑ x) (z ⊗ₑ y) = d.gap x y := by
  rw [← d.iso (.swap ..), push_swap, push_swap, d.pad]

/-- Error of a move. -/
abbrev trip (e : A ≃ B) (x : Node G A) (y : Node G B) := d.gap (sendBy e x) y

abbrev shakes (x : Node G A) (e : Equiv.Perm A) := d.trip e x x

lemma trip_comm (e : A ≃ B) (x : Node G A) (y : Node G B) :
    d.trip e.symm y x = d.trip e x y := by
  unfold trip
  rw [← d.iso (regate e)]
  change d.gap (sendBy e (sendBy e.symm y)) (sendBy e x) = _
  rw [← send_trans, e.symm_trans_self, send_refl, d.symm]

lemma trip_trans (e : A ≃ B) (f : B ≃ C) (x : Node G A) (y : Node G B) (z : Node G C) :
    d.trip (e.trans f) x z ≤ d.trip e x y + d.trip f y z := by
  unfold trip
  rw [send_trans]
  exact (d.triangle _ (sendBy f y) _).trans_eq
    (congrArg (· + _) (d.iso (regate f) _ _))

lemma trip_pad (e : A ≃ B) (x : Node G A) (y : Node G B) (z : Node G C) :
    d.trip (e.prodCongr (.refl _)) (tandem x z) (tandem y z) = d.trip e x y := by
  unfold trip
  rw [send_pair, send_refl]
  exact d.pad ..

lemma trip_pad2 (e : A ≃ B) (x : Node G A) (y : Node G B) (z : Node G C) :
    d.trip ((Equiv.refl C).prodCongr e) (tandem z x) (tandem z y) = d.trip e x y := by
  unfold trip
  rw [send_pair, send_refl]
  exact d.pad2 ..

lemma trip_sq (e : A ≃ B) (f : C ≃ D) (g : A ≃ C) (h : B ≃ D)
    (x : Node G A) (y : Node G B) (hs : ∀ a, f (g a) = h (e a)) :
    d.trip f (sendBy g x) (sendBy h y) = d.trip e x y := by
  have eq : g.trans f = e.trans h := Equiv.ext hs
  unfold trip
  rw [← send_trans, eq, send_trans]
  exact d.iso (regate h) _ _

lemma commutator (x : Node G A) (a b c : Equiv.Perm A)
    (h : ∀ i, a (b (c i)) = b (a i)) :
    d.shakes x c ≤ 2 * (d.shakes x a + d.shakes x b) := by
  have eq : c = (a.trans b).trans (b.trans a).symm :=
    Equiv.ext fun i => ((b.trans a).eq_symm_apply).mpr (h i)
  unfold shakes
  rw [eq]
  refine (d.trip_trans _ _ x x x).trans ?_
  rw [d.trip_comm]
  linarith only [d.trip_trans a b x x x,d.trip_trans b a x x x]

end Fog

end OAI.NumberTheory.Langlands.BlochKato.Cal
