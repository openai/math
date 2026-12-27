module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Calibration

/-!
# The archimedean prefix test

This gives the taper matching predicate, here at **one reduction**.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra

open CategoryTheory Limits Laurent Ports Thermo

variable {P : Plaza} {L : Alphabet P}
  {C : Chamber L} {D : Dock C.Z}
  {M : Menu} {S : Finset Nat.Primes}
  {N : Lookout L} {s : Scene M S}
  {A : Chronicle N.rig s.W} {I : Inventory M S C D s.W.V}

/-- Archimedean expansion y matches, up to depth k, the insertion from expansion x
of the j-th Betti column, projected to root zone U.
Measured on tape at this reduction, with respect to calibration e.

Used with Core (and corresponding data here) and i indexing the **sole** source
column. Thus z is the source expansion in Betti coordinates (rosy action for
that column followed by entry to tape is an isomorphism). For y we only test
to depth k: difference required in the tape tail. -/
def Color (e : Entry N s A I)
    (a : Test) (ha : N.fits a) (r : ℝ) (X Y : M.Entries S)
    (i : (M.systemOf X).ι) (j : (M.systemOf Y).ι)
    (U : Zone (s.W.ref s.arch)) (k : ℤ) (p : Nat.Primes) (n : ℕ)
    {T : P.Δ}
    (x : T ⟶ (I.L X a r s.arch).tape p n)
    (y : T ⟶ (I.L Y a r s.arch).tape p n) : Prop :=
  let b := N.shape a ha
  ∃ f g, Rosy s b (M.systemOf X) p n i f ∧ Rosy s b (M.systemOf Y) p n j g ∧
    ∃ z : T ⟶ A.L s.arch N.base b (salt p n),
      x = z ≫
        A.act (.laur s.arch) N.base ⟨b,trivial⟩ (salt p n) (snow X p n) f ≫
        e.enter X a ha r s.arch p n ∧
      imageSubobject
        (y - (z ≫ A.spot s.arch N.base b (salt p n) U ≫
          A.act (.laur s.arch) N.base ⟨b,trivial⟩ (salt p n) (snow Y p n) g ≫
          e.enter Y a ha r s.arch p n))
        ≤ (I.L Y a r s.arch).depth p n k

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra
