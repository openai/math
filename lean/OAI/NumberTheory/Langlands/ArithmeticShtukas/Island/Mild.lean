module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Island
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Fuse

/-!
# Geometry shared by the D and EP paid eras
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Island

open LatticeModifications Supply

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {Z : Finset ℕ} {σ : Type}

structure Mild (d : Island l y) (P : Legend.Patch l) (L : Legend l y Z σ) (f : Face) :
    Prop where
  palm {I : Type} (U : UFrame I) :
    Vesper.Delight U f (fun _ => d.v)
      (fun t => t.Fits f ∧ P.OpenAt L t.venue)
      (fun _ => d.v.Anchor L.O L.loc Z)
  anchor (e) (z : d.v.a.End) : d.v.Guest z.val Z (d.venue e) →
    d.v.Anchor L.O L.loc Z z (d.venue e)
  fits (e) : (d.T e).Fits f
  atEP (e) : P.OpenAt L (d.venue e)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Island
