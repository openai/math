module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Promotion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Silence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectWire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial.Price


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Columns Log Real _root_.CategoryTheory CategoryTheory

/-- Wire at profile X, slot S. -/
structure Query where
  x : ℝ
  X : Pole
  S : Pane arch
  v : ℝ
  m : ℕ
  below : S.Below X
  level : S.depth = S.depth.width • Pole.atBase arch
  one_le : 1 ≤ v
  wide : X.width ≤ exp v
  deep : S.depth.width ≤ exp v
  large : 1 < m
  small : log m ≤ exp v

namespace Query

variable (q : Query) (R : Realization) [R.World]

abbrev W := (R.sWire q.x).obj q.X

abbrev L := q.S.obj (R.sWire q.x)

abbrev read : q.W R ⟶ q.L R := q.S.read (R.sWire q.x) q.X

abbrev emit (f : Local arch ℤ) : q.L R ⟶ q.L R :=
  Columns.emit (R.binary_sWire q.x) q.S f

end Query

abbrev residue (A : Coeff) (p : Nat.Primes) (n : ℕ) (x : PlaceOver arch) :=
  (A.act p (ArchSector.toPlace.symm x).gal).map (PadicInt.toZModPow n)

variable (R : Realization) [R.World] {A B C : Coeff} {i : A ⟶ B} {j : B ⟶ C}

variable (s : Matrix.Splitting i.matrix j.matrix)

/-- Off-diagonal. -/
abbrev offDiag (p : Nat.Primes) (n : ℕ) (x : PlaceOver arch) :=
  s.r.castInt _ * residue B p n x * s.s.castInt _

/-- Answer to a proxy query. -/
structure Answer (q : Query) (c : C.ι) where
  F (a : A.ι) : q.W R ⟶ q.L R
  z (a : A.ι) : q.W R ⟶ q.W R

  square (p : Nat.Primes) (n : ℕ) (hd : p.val ^ n ∣ q.m)
      (a : A.ι)
      (σ : A.ι → Local arch ℤ) (τ : Local arch ℤ)
      (hσ : ∀ x b, ((σ b x : ℤ) : ZMod (p.val ^ n)) = residue A p n x a b)
      (hτ : ∀ x, ((τ x : ℤ) : ZMod (p.val ^ n)) = offDiag s p n x a c) :
    Congruent (p.val ^ n)
      (F a)
      ((∑ b, z b ≫ q.read R ≫ q.emit R (σ b)) + q.read R ≫ q.emit R τ)

/-- A full set of answers with sharp price. -/
structure Output where
  ans (q : Query) (c : C.ι) : Answer R s q c
  cost (c : C.ι) : ∃ K : ℝ, 0 ≤ K ∧ ∀ q a,
    Factorial.Price q.m ((ans q c).F a).raw (exp (K*q.v)) (exp (-q.v))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy
