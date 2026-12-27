module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodCoords

/-!
# Conjugate de Rham expansions

To say that applying all conjugates of a geometric map to a
de Rham vector x gives a prescribed sum of conjugate algebraic
numbers times de Rham vectors at the target.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CategoryTheory Common Hodge

open scoped _root_.Matrix

variable {V W : Coeff} (f : GeoMap V W) {p : Nat.Primes}

def DRFormula (x : DR (base p) (V.localRep p).V)
    {ι : Type*} [Fintype ι] (a : ι → AlgebraicClosure ℚ)
    (y : ι → DR (base p) (W.localRep p).V) : Prop :=
  ∀ g, (f.conj g).castInt (BDR p) *ᵥ Periods.col p x.val =
    ∑ i, algebraMap (PadicAlgCl p) (BDR p) ((ratPlace p).prolong (g (a i))) •
      Periods.col p (y i).val

abbrev conjV (p : Nat.Primes) (g : GalAbs ℚ) :
    (V.localRep p).V →ₗ[ℚ_[p]] (W.localRep p).V :=
  ((f.conj g).castInt ℚ_[p]).mulVecLin

lemma col_conjV (g : GalAbs ℚ) (x : Periods p (V.localRep p).V) :
    Periods.col p (Periods.map p (f.conjV p g) x) =
      (f.conj g).castInt (BDR p) *ᵥ Periods.col p x := by
  rw [Periods.col_map, show ((f.conj g).castInt ℚ_[p]).map (algebraMap ℚ_[p] (BDR p)) =
    (f.conj g).castInt (BDR p) by ext; simp]

def emb (p : Nat.Primes) : AlgebraicClosure ℚ →+* BDR p :=
  (algebraMap (PadicAlgCl p) (BDR p)).comp (ratPlace p).prolong.toRingHom

lemma DRFormula_iff_periods (x : DR (base p) (V.localRep p).V)
    {ι : Type*} [Fintype ι] (a : ι → AlgebraicClosure ℚ)
    (y : ι → DR (base p) (W.localRep p).V) :
    f.DRFormula x a y ↔
      ∀ g, Periods.map p (f.conjV p g) x.val = ∑ i, emb p (g (a i)) • (y i).val := by
  unfold DRFormula
  refine forall_congr' fun g => ?_
  rw [← (Periods.col_injective p W.ι).eq_iff, col_conjV, map_sum]
  simp only [map_smul]
  rfl

/-- Trivial expansion for an equivariant map. -/
lemma DRFormula_geo (t : V ⟶ W) (x : DR (base p) (V.localRep p).V) :
    t.geo.DRFormula x (fun _ : Unit => 1)
      (fun _ => DR.map (base p) (t.isEquivariant.atPrime p p).Vhom x) := by
  rw [DRFormula_iff_periods]
  intro
  simp only [map_one, one_smul, Fintype.sum_unique]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap
