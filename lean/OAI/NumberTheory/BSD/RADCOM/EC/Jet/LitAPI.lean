module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Defs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult

open Filter AG

class Pencil : Prop where
  cover {E : Curve} {s : Finset ℕ} {A L M : HMat ℕ} {u v : LitMult E}
    (hA : A.Width s) (hL : L.Width s) (hM : M.Width s)
    (hpos : (A-L-M).PosDefOn s)
    (hu : ∀ᶠ D in divFilter, u D ∈ (E.dLine D L).sects)
    (hv : ∀ᶠ D in divFilter, v D ∈ (E.dLine D M).sects)
    (hb : ∀ᶠ D in divFilter, ∀ x : E.world (LR.self KB), u D x ≠ 0 ∨ v D x ≠ 0) :
    ImgLE A 0 1 ![L,M] ![u,v]

  cover_at {E : Curve} {s : Finset ℕ} {A L M : HMat ℕ} {u v : LitMult E}
    {p : Nat.Primes} {w : Abs (some p)} (hg : E.Good p) (b : ℝ)
    (hA : A.Width s) (hL : L.Width s) (hM : M.Width s)
    (hpos : (A-L-M).PosDefOn s)
    (hu : ∀ᶠ D in divFilter, (E.dLine D L).Small w (u D))
    (hv : ∀ᶠ D in divFilter, (E.dLine D M).Small w (v D))
    (hb : ∀ᶠ D in divFilter, ∀ x : E.world (LR.self KB),
      (E.dLine D L).size w (u D) x = 1 ∨ (E.dLine D M).size w (v D) x = 1) :
    ImgLEAt w b A 0 1 ![L,M] ![u,v]

end OAI.NumberTheory.BSD.RADCOM.LitMult
