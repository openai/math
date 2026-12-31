module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Node
import Mathlib.Tactic.Abel

/-!
# Emission on tensor states

Approximate emission, including in coarser pseudometrics.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN

variable {G : Geo finiteKit} {A B C D : Type} [Finite A] [Finite B] [Finite C] [Finite D]

/-- Lower shear on independent registers. -/
def lowerWire [AddCommGroup B] (f : A → B) : Equiv.Perm (A × B) where
  toFun u := (u.1, u.2 + f u.1)
  invFun u := (u.1, u.2 - f u.1)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Upper shear. -/
def upperWire [AddCommGroup B] (f : A → B) : Equiv.Perm (B × A) :=
  (Equiv.prodComm ..).trans ((lowerWire f).trans (Equiv.prodComm ..))

lemma send_swap [Nonempty A] [Nonempty B] (x : Node G A) (y : Node G B) :
    sendBy (Equiv.prodComm ..) (tandem x y) = tandem y x :=
  push_swap x y

/-- Shuffle (AB × CD) to (AC × BD). -/
abbrev interlace : (A × B) × (C × D) ≃ (A × C) × (B × D) :=
  Equiv.prodProdProdComm ..

lemma send_interlace [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (x : Node G A) (y : Node G B) (z : Node G C) (w : Node G D) :
    sendBy interlace (tandem (tandem x y) (tandem z w)) =
      tandem (tandem x z) (tandem y w) :=
  push_shuffle x y z w

variable (d : Fog G)

section
variable {I : Type*} [Nonempty A] [Nonempty B]

/-- Tile node. -/
abbrev note (x : Node G A) (a : I → A) : Canvas G I := tile a x

lemma note_sendBy (e : A ≃ B) (x : Node G A) (b : I → B) :
    note (sendBy e x) b = note x (fun i => e.symm (b i)) :=
  tile_push b (regate e) _

namespace Fog

lemma near_trip (x : Node G A) (y : Node G B) (e : A ≃ B) (a : I → A) :
    d.Near (d.trip e x y) (note x a) (note y (fun i => e (a i))) :=
  push_tile (regate e) le_rfl a

lemma trip_le (x : Node G A) (y : Node G B) (e : A ≃ B) {t : ℝ}
    (h : d.Near t (note x id) (note y (fun i => e i))) :
    d.trip e x y ≤ t :=
  Near.push_le (e := regate e) (f := id) h Function.surjective_id

end Fog
end

namespace Fog

variable [AddCommGroup B]

section
variable [Nonempty A]

/-- Cost of feeding a value. -/
abbrev feed (x : Node G A) (y : Node G B) (f : A → B) :=
  d.shakes (tandem x y) (lowerWire f)

lemma shakes_upper (x : Node G A) (y : Node G B) (f : A → B) :
    d.shakes (tandem y x) (upperWire f) = d.feed x y f := by
  unfold shakes
  rw [← send_swap]
  exact d.trip_sq (lowerWire f) _ _ _ _ _ (fun _ => rfl)

lemma feed_add (x : Node G A) (y : Node G B) (f g : A → B) :
    d.feed x y (fun a => f a + g a) ≤ d.feed x y f + d.feed x y g := by
  have eq : lowerWire (fun a => f a + g a) = (lowerWire f).trans (lowerWire g) :=
    Equiv.ext fun _ => Prod.ext rfl (add_assoc _ _ _).symm
  unfold feed shakes
  rw [eq]
  exact d.trip_trans ..

lemma feed_neg (x : Node G A) (y : Node G B) (f : A → B) :
    d.feed x y (fun a => -f a) = d.feed x y f := by
  have eq : lowerWire (fun a => -f a) = (lowerWire f).symm :=
    Equiv.ext fun _ => Prod.ext rfl (sub_eq_add_neg ..).symm
  unfold feed shakes
  rw [eq,d.trip_comm]

lemma near_feed (x : Node G A) (y : Node G B) (f : A → B)
    {I : Type*} (a : I → A) (b : I → B) :
    d.Near (d.feed x y f) (note x a * note y b)
      (note x a * note y (fun i => b i + f (a i))) :=
  d.near_trip (tandem x y) _ (lowerWire f) (fun i => (a i,b i))

lemma feed_le (x : Node G A) (y : Node G B) (f : A → B) {t : ℝ}
    (h : d.Near t (note x (Prod.fst (β := B)) * note y Prod.snd)
      (note x Prod.fst * note y (fun i => i.2 + f i.1))) : d.feed x y f ≤ t :=
  d.trip_le _ _ _ h

lemma feed_transport [Nonempty C] [AddCommGroup D]
    (x : Node G A) (y : Node G B) (f : A → B) (g : C → D)
    (s : A ≃ C) (t : B ≃ D) (h : ∀ a b, t b + g (s a) = t (b + f a)) :
    d.feed (sendBy s x) (sendBy t y) g = d.feed x y f := by
  unfold feed shakes
  rw [← send_pair]
  exact d.trip_sq _ _ _ _ _ _ (fun _ => Prod.ext rfl (h ..))

lemma feed_snd [Nonempty C] (x : Node G A) (y : Node G B) (z : Node G C) (f : A → B) :
    d.feed (tandem z x) y (fun a => f a.2) = d.feed x y f := by
  let e := Equiv.prodAssoc C A B
  have h := d.trip_sq (lowerWire (fun a => f a.2))
    ((Equiv.refl C).prodCongr (lowerWire f)) e e (tandem (tandem z x) y)
    (tandem (tandem z x) y) (fun _ => rfl)
  have eq : sendBy e (tandem (tandem z x) y) = tandem z (tandem x y) := push_assoc z x y
  rw [eq,d.trip_pad2] at h
  exact h.symm

lemma feed_fst [Nonempty C] (x : Node G A) (y : Node G B) (z : Node G C) (f : A → B) :
    d.feed (tandem x z) y (fun a => f a.1) = d.feed x y f := by
  simpa only [send_swap,send_refl,d.feed_snd] using
    d.feed_transport (tandem z x) y (fun a => f a.2) (fun a => f a.1)
      (Equiv.prodComm ..) (.refl _) (fun _ _ => rfl)

lemma feed_left [AddCommGroup C] (x : Node G A) (y : Node G B) (z : Node G C) (f : A → B) :
    d.feed x (tandem y z) (fun a => (f a,0)) = d.feed x y f := by
  let e := Equiv.prodAssoc A B C
  have h := d.trip_sq ((lowerWire f).prodCongr (.refl C)) (lowerWire (fun a => (f a,0)))
    e e (tandem (tandem x y) z) (tandem (tandem x y) z)
    (fun _ => Prod.ext rfl (Prod.ext rfl (add_zero _)))
  have eq : sendBy e (tandem (tandem x y) z) = tandem x (tandem y z) := push_assoc x y z
  rw [eq,d.trip_pad] at h
  exact h

lemma feed_right [AddCommGroup C] (x : Node G A) (y : Node G B) (z : Node G C) (f : A → B) :
    d.feed x (tandem z y) (fun a => (0,f a)) = d.feed x y f := by
  simpa only [send_swap,send_refl,d.feed_left] using
    d.feed_transport x (tandem y z) (fun a => (f a,0)) (fun a => (0,f a))
      (.refl _) (Equiv.prodComm ..) (fun _ _ => rfl)
end

section
variable [AddCommGroup A]

lemma loop (x : Node G A) (y : Node G B) (f : A → B) (g : B → A)
    (hg : ∀ a b, g (a+b) = g a + g b)
    (hf : ∀ a b, f (a + g b) = f a)
    (c : Equiv.Perm A) (hc : ∀ a, c a = a + g (f a)) :
    d.shakes x c ≤ 2 * (d.feed x y f + d.feed y x g) := by
  unfold shakes
  rw [← d.trip_pad c x x y, ← d.shakes_upper y x g]
  apply d.commutator _ (lowerWire f) (upperWire g)
  rintro ⟨a,b⟩
  change (c a + g b,b + f (c a + g b)) = (a + g (b + f a), b + f a)
  rw [hf,hc,hf,hg]
  exact Prod.ext (by dsimp; abel) rfl

lemma through [AddCommGroup C] (x : Node G A) (y : Node G B) (z : Node G C)
    (f : A → B) (g : B → C) (hg : ∀ a b, g (a+b) = g a + g b) :
    d.feed x z (fun a => g (f a)) ≤ 2 * (d.feed x y f + d.feed y z g) := by
  have h := d.loop (tandem x z) y (fun a => f a.1) (fun b => (0,g b))
    (fun a b => Prod.ext (zero_add _).symm (hg a b))
    (fun a _ => congrArg f (add_zero a.1))
    (lowerWire (fun a => g (f a))) (fun _ => Prod.ext (add_zero _).symm rfl)
  rw [d.feed_fst, d.feed_right] at h
  exact h

lemma feed_col [AddCommGroup C] (x : Node G A) (y : Node G B) (z : Node G C)
    (f : A → B × C) :
    d.feed x (tandem y z) f ≤
      d.feed x y (fun a => (f a).1) + d.feed x z (fun a => (f a).2) := by
  have h := d.feed_add x (tandem y z) (fun a => ((f a).1,0)) (fun a => (0,(f a).2))
  rw [d.feed_left,d.feed_right] at h
  exact le_trans (le_of_eq (congrArg _ (funext fun _ => Prod.ext
    (add_zero _).symm (zero_add _).symm))) h

lemma feed_row [AddCommGroup C] (x : Node G A) (y : Node G B) (z : Node G C)
    (f : A × B →+ C) :
    d.feed (tandem x y) z f ≤
      d.feed x z (fun a => f (a,0)) + d.feed y z (fun b => f (0,b)) := by
  have h := d.feed_add (tandem x y) z (fun a => f (a.1,0)) (fun a => f (0,a.2))
  rw [d.feed_fst x z y (fun a => f (a,0)),d.feed_snd y z x (fun b => f (0,b))] at h
  simpa [← map_add] using h
end

end Fog

end OAI.NumberTheory.Langlands.BlochKato.Cal
