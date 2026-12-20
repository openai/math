module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Theory
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.GW
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.L



@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Crystal

variable {p : ℕ} [Fact p.Prime]

-- From OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Lattice (repeated here to limit imports).
variable (p) in
lemma witt_charZero (k : Type) [Field k] [CharP k p] : CharZero (WittVector p k) := by
  let W := WittVector p k
  let f : W →+* k := WittVector.constantCoeff
  have prime : p.Prime := Fact.out
  obtain ⟨q,hq⟩ := CharP.exists W
  rcases CharP.char_is_prime_or_zero W q with h|rfl
  · have d : p ∣ q := (CharP.cast_eq_zero_iff k p q).mp (by
      rw [← map_natCast f, CharP.cast_eq_zero W q, map_zero])
    obtain e | rfl := (Nat.dvd_prime h).mp d
    · exact (prime.ne_one e).elim
    · exact (WittVector.p_nonzero p k (CharP.cast_eq_zero W p)).elim
  · exact CharP.charP_to_charZero W

def orbitProd {I : Type*} [Fintype I] [DecidableEq I] (V : Matrix I I (GW p))
    {k : Type} [Field k] [CharP k p] [Finite k]
    (d : ℕ) (a : kˣ) : Matrix I I (WittVector p k) :=
  ((List.range d).map fun i => V.map (GW.evalTeich p (a^(p^i)))).prod

class CrystalTrace : Prop where
  traceSum_eq [Theory] {p : ℕ} [Fact p.Prime]
    {A : AGp (Sp (G p))} {U : A.UVE}
    (m : Model p (rGW p) U)
    (k : Type) [Field k] [CharP k p] [Finite k] [Fintype kˣ]
    (d : ℕ) (h : Nat.card k = p^d) :
    (p : FractionRing (WittVector p k)) ^ d * (traceSum A k : ℚ) =
      algebraMap (WittVector p k) _
        (∑ a : kˣ, (orbitProd (m.C.V (.id _) (σGW p)) d a).trace)

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
