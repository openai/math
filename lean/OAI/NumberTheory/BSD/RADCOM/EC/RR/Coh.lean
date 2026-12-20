module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Pic
public import OAI.NumberTheory.BSD.RADCOM.EC.RR.Euler
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Cohomology inputs for width RR

`RRAux.Coh` groups the ordinary cohomology methods needed in our RR argument,
including applications to Euler characteristics (defined here). It is a proof
obligation; to be provided upon cohomology service.

* `euler_divisor`: Euler characteristic changes by that on the divisor.
* `of_fibers`: concentration and good base change whenever cohomology
  concentrated in geometric fibers.
* `external_concentrated`, `external_vanishes`: Künneth concentration
  and vanishing consequences.
-/

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

@[expose] public noncomputable def AG.Line.euler
    {F : Type} [Field F] {X : Space F} (L : Line X) : ℝ :=
  RRAux.euler F L.H

namespace RRAux

/-- Ordinary AG inputs to width RR. -/
public class Coh : Prop where
  euler_pt {F : Type} [Field F] (L : Line (pt F)) :
    L.euler = 1

  euler_iso {F : Type} [Field F] {X Y : Space F}
    [X.Admissible] [Y.Admissible] (L : Line X) (e : Y ≅ X) :
    L.euler = (L.pull e.hom).euler

  euler_divisor {F : Type} [Field F] {X Y : Space F}
    [X.Projective] [Y.Projective] (L T : Line X) {s : X.Fn}
    (hs : s ∈ T.sects) (hc : X.Cartier s) (f : Y ⟶ X)
    (hi : ∀ {R}, Function.Injective (fun y : Y R => f y))
    (hz : ∀ {R} (x : X R), s x = 0 ↔ ∃ y, f y = x) :
    L.euler = (L - T).euler + (L.pull f).euler

  of_fibers {A : Type} [CommRing A] {X : Space A} [X.Projective]
    (L : Line X) (q : ℕ)
    (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
      (L.base φ).Concentrated q) :
    L.Concentrated q ∧ L.GoodBaseChange

  of_pic {F : Type} [Field F] {X : Space F} [X.Admissible]
    {L M : Line X} (h : L.pic = M.pic) {q : ℕ} :
    Subsingleton (M.H q) → Subsingleton (L.H q)

  of_pull {F : Type} [Field F] {X : Space F} [X.Admissible]
    (L : Line X) (f g : X ⟶ X) {q : ℕ}
    (hi : Function.Injective (L.Hpull (g ≫ f) q)) :
    Subsingleton ((L.pull f).H q) → Subsingleton (L.H q)

  external_concentrated {F : Type} [Field F] {ι : Type} [Fintype ι]
    {X : ι → Space F} [∀ i, (X i).Projective]
    (L : ∀ i, Line (X i)) (q : ι → ℕ)
    (h : ∀ i, (L i).Concentrated (q i)) :
    (∑ i, (L i).pull (proj X i)).Concentrated (∑ i, q i)

  external_vanishes {F : Type} [Field F] {ι : Type} [Fintype ι]
    {X : ι → Space F} [∀ i, (X i).Projective]
    (L : ∀ i, Line (X i)) (j : ι)
    (h : (L j).Vanishes) :
    (∑ i, (L i).pull (proj X i)).Vanishes

  projective_pi {A : Type} [CommRing A] {ι : Type} [Finite ι]
    (X : ι → Space A) [∀ i, (X i).Projective] :
    (Space.pi X).Projective

  finrank_sects {F : Type} [Field F] {X : Space F} [X.Admissible] (L : Line X) :
    Module.finrank F L.sects = Module.finrank F (L.H 0)

end RRAux
end OAI.NumberTheory.BSD.RADCOM
