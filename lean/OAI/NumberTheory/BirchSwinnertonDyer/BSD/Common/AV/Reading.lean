module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Viscosity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs

/-!
# Rank zero through readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open P4 _root_.CategoryTheory CategoryTheory
open Function
open Module hiding Finite

namespace AV

variable (A : AV ℚ) (p : Nat.Primes) {ι : Type}

local notation "Γ" => GalAbs ℚ
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "W" => MatRep.V (A.cof.matRep p)

def keyPlus (y : A.cof.plus) : Γ → A.cof.ι → K :=
  (W).coboundary (A.cof.inc K y.val)

abbrev keys (y : Basis ι ℤ A.cof.plus) (z : ι → (W).Z1) : ι ⊕ ι → Γ → A.cof.ι → K :=
  Sum.elim (fun i => A.keyPlus p (y i)) (fun i => z i)

/-- Restriction of Galois actions at p. -/
abbrev restrictor := GalAbs.restrict (ratPlace p).prolong

/-- A test on local cohomology in the Lie dual. -/
abbrev Score := (A.cof.atPrime p p).V.H1 →ₗ[K] A.LieOver K →ₗ[K] K

abbrev hear (o : A.Score p) := o.comp ((W).restH1 (restrictor p))

/-- Readings in Lie basis b of tests on columns z. -/
abbrev grid (o : A.Score p) (b : Basis ι ℚ A.Lie) (z : ι → (W).Z1) : Matrix ι ι K :=
  Matrix.of fun i j => A.hear p o (CRep.H1.mk (z j)) (A.lieBasisOver K b i)

open scoped _root_.Matrix

/-- The rank-zero package for a score (ultimately dual exponential via de Rham pairing). -/
structure Reaches (o : A.Score p) : Prop where
  rigid : A.cof.Rigid p
  rank {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ A.Lie) (z : ι → (W).Z1) :
    (A.grid p o b z).det ≠ 0 → A.rank = 0
  full [Finite A.Sha] : A.rank = 0 → A.cof.Full p
  det [Finite A.Sha] (rk : A.rank = 0) {ι : Type} [Fintype ι] [DecidableEq ι]
      (b : Basis ι ℚ A.Lie) (z : ι → (W).Z1)
      (y : Basis ι ℤ A.cof.plus) (hz : ∀ i, z i qbarConj = 0) :
    (A.grid p o b z).det ≠ 0 ↔ LinearIndependent K (A.keys p y z)
  formula [Finite A.Sha] {ι : Type} [Fintype ι] [DecidableEq ι]
      (b : Basis ι ℚ A.Lie) (z : ι → (W).Z1)
      (hne : (A.grid p o b z).det ≠ 0) (y : Basis ι ℤ A.cof.plus) (hz : ∀ i, z i qbarConj = 0)
      (hb : A.IsNeronBasis b) {S : Finset Nat.Primes} (sm : A.cof.Small (insert p S) p)
      (off : p ∉ S → A.GoodAt (ratPlace p)) :
    ∃ m e : ℚ, A.B * A.euler.DS S 0 = (A.pitch b y).det * m ∧
      A.euler.DS S 0 = e * A.euler.DS (insert p S : Finset Nat.Primes) 0 ∧
      ((e : K) * (A.grid p o b z).det).valuation =
        A.cof.Mag (insert p S) p (A.keys p y z) + padicValRat p m

lemma keyPlus_apply (y : A.cof.plus) (g : Γ) :
    A.keyPlus p y g =
      let x := A.cof.inc K y.val
      (A.cof.matRep p).rational.act g *ᵥ x - x := rfl

lemma cof_mem_plusOver (x : A.cof.ι → K) :
    x ∈ A.cof.plusOver K ↔ (W).ρ qbarConj x = x := by
  change _ ↔ (A.cof.matRep p).rational.act qbarConj *ᵥ x = _
  rw [Coeff.mem_plusOver,MatRep.rational_act]
  congr! 2
  change _ = (A.cof.act p qbarConj).map _
  rw [Coeff.act_conj]
  ext i j
  exact (map_intCast (algebraMap R K) (A.cof.conj i j)).symm

lemma keyPlus_strict (y : A.cof.plus) : A.keyPlus p y ∈ A.cof.sDrops p :=
  ⟨((W).coboundary _).prop, sub_eq_zero.mpr
    ((A.cof_mem_plusOver p _).mp (A.cof.plusInc K y).prop)⟩

lemma keys_strict (y : Basis ι ℤ A.cof.plus) (z : ι → (W).Z1)
    (hz : ∀ i, z i qbarConj = 0) (i) :
    A.keys p y z i ∈ A.cof.sDrops p := by
  cases i with
  | inl _ => exact A.keyPlus_strict p _
  | inr i => exact ⟨(z i).prop,hz i⟩

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
