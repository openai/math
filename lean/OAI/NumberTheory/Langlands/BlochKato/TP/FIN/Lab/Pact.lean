module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Dial

/-!
# Pact

Three congruences for the cleared movement matrix on a tile or product of tiles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def in2 (x y z : R) : Prop := ∃ a b, z = x*a + y*b

/-- X,Y low x,y leg products. H high x. fee movement clearing factor.
DR low x decoder composed with the down-step on the high interval.
DH high x decoder. DY low y decoder. C cleared movement.
e effective weights, s positive parts of signed weights. -/
structure Pact (w : ℕ) (e s : ι → ℕ) (X Y H fee : R)
    (DR DH DY C : Matrix ι ι R) : Prop where
  low : ∀ i j, in2 (X^w) (Y^w) ((DR * C - (H^w * fee) • DY) i j)
  high : ∀ i, ∃ g, (H^e i ∣ g * Y^s i) ∧
    ∀ j, H^e i ∣ (DH * C) i j - g * DY i j
  surge : ∃ L : Matrix ι ι R, ∀ i j, X ∣ (C * L - (1 : Matrix ι ι R)) i j

lemma Pact.trivial [Subsingleton R] {w : ℕ} {e s : ι → ℕ} {X Y H fee : R}
    {DR DH DY C : Matrix ι ι R} : Pact w e s X Y H fee DR DH DY C :=
  ⟨fun _ _ => ⟨0,0,Subsingleton.elim ..⟩,
    fun _ => ⟨0,⟨0,Subsingleton.elim ..⟩,fun _ => ⟨0,Subsingleton.elim ..⟩⟩,
    ⟨0,fun _ _ => ⟨0,Subsingleton.elim ..⟩⟩⟩

variable {I : Type*} {B : I → Type*} [∀ i, CommRing (B i)]

lemma pi_dvd {x y : ∀ k, B k} (h : ∀ k, x k ∣ y k) : x ∣ y := by
  choose a ha using h
  exact ⟨a, funext ha⟩

lemma pi_in2 {x y z : ∀ k, B k} (h : ∀ k, in2 (x k) (y k) (z k)) : in2 x y z := by
  choose a b hab using h
  exact ⟨a,b,funext hab⟩

def piMatrix {m n : Type*} (A : ∀ k, Matrix m n (B k)) : Matrix m n (∀ k, B k) :=
  Matrix.of fun i j k => A k i j

lemma Pact.pi {w : ℕ} {e s : ι → ℕ} {X Y H fee : ∀ k, B k}
    {DR DH DY C : Matrix ι ι (∀ k, B k)}
    (h : ∀ k, let f := Pi.evalRingHom B k
      Pact w e s (X k) (Y k) (H k) (fee k) (DR.map f) (DH.map f) (DY.map f) (C.map f)) :
    Pact w e s X Y H fee DR DH DY C where
  low i j := pi_in2 fun k => by
    have := (h k).low i j
    rw [← Matrix.map_mul] at this
    exact this
  high i := by
    choose g hg hc using fun k => (h k).high i
    refine ⟨g,pi_dvd hg,fun j => pi_dvd fun k => ?_⟩
    have := hc k j
    rw [← Matrix.map_mul] at this
    exact this
  surge := by
    choose L hL using fun k => (h k).surge
    refine ⟨piMatrix L,fun i j => pi_dvd fun k => ?_⟩
    let f := Pi.evalRingHom B k
    have := hL k i j
    rw [← show (piMatrix L).map (Pi.evalRingHom B k) = L k from rfl, ← Matrix.map_mul,
        ← Matrix.map_one f (map_zero f) (map_one f)] at this
    exact this

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
