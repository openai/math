module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Operators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild.ResidualLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Raise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Raise4

/-!
The comparison now applies directly to the finite lifts
of the residual elliptic representations.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild

open Common Auto Filter UpperHalfPlane CongruenceSubgroup
open scoped ModularForm

lemma aux_two : Aux ⟨2,Nat.prime_two⟩ := by
  obtain ⟨f,a,hf,ha,h⟩ := Quasi.auxiliary4
  exact ⟨2,f,a,hf,ha,h⟩

lemma aux_three : Aux ⟨3,Nat.prime_three⟩ := by
  obtain ⟨g,a,_,tr,c,u,v⟩ := Quasi.auxiliary 3 (by decide)
  refine ⟨1,g 1,a 1,?_,u _,v _⟩
  change IsForm (Gamma 3) 1 (g 1)
  refine ⟨c _,fun γ h => ?_⟩
  obtain ⟨e,_,e',_⟩ := Gamma_mem.mp h
  rw [tr γ (Gamma0_mem.mpr e'),e,one_mul]

def Lifts (p q : Nat.Primes) : Prop :=
  Aux p ∧ q ≠ p ∧
  ∀ (σ : ℂ ≃+* Cp p) (r : GRep Gℚ (ZMod p)),
    r.Cyclo p → (2 < p.val → r qbarConj = signMat _) →
    ∃ A, Lift q σ.toRingHom r A

lemma lifts (q) : ∃ p, Lifts p q := by
  by_cases e : q.val = 2
  · exact ⟨_,aux_three,fun h => by simp [h] at e,fun σ r cy s =>
      exists_lift_three q σ r cy (s (by decide))⟩
  · exact ⟨_,aux_two,fun h => by simp [h] at e,fun σ r _ _ =>
      exists_lift_two q e _ _⟩


public theorem wild_match (E : EC ℚ) (q : Nat.Primes)
    {N : ℕ} [NeZero N] {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hf : IsCuspForm (Gamma0 N) 2 f) (ha : QSeries 1 f a) (h1 : a 1 = 1)
    (hrec : ∀ᶠ l : Nat.Primes in cofinite, ∀ n : ℕ,
      a (l * n) = (E.ap l : ℂ) * a n -
        (if l.val ∣ n then l.val * a (n/l) else 0))
    (hl : 2 < N.factorization q →
      ∑ i : ZMod q, f ∣[(2:ℤ)] GQ.lower (i.val * ((N / q : ℕ) : ℚ)) = 0) :
    max 2 (N.factorization q : ℝ) = 2 + E.swan q := by

  obtain ⟨p,aux,hq,l⟩ := lifts q
  obtain ⟨ρ,hfr,hs⟩ := exists_framed E p
  let r := ρ.extend (ZMod p)
  have cy : r.Cyclo p := hfr.cyclo.extend _
  have s (h : 2 < p.val) : r qbarConj = signMat _ := by rw [GRep.extend_apply,hs h,signMat_map]
  let σ := Geo.atPlace p
  obtain ⟨A,h⟩ := l σ r cy s
  have sw : E.swan q = A.swan (ratPlace q) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    rw [hfr.codim_eq hq ht,h.codim cy hq ht]
  rw [sw, ← h.level cy hq]
  norm_cast
  apply comparison σ.toRingHom hq.symm aux E.ap (Prepared.trivial hf.1 hl)
    ha h1 hrec (h.testable cy hq)
  filter_upwards [eventually_cofinite_ne p,E.degree_eventually] with ℓ hn hd
  refine ⟨h.tr _ _ ?_,?_⟩
  · rw [GRep.extend_tr,hfr.tr_of_two hn hd,map_intCast]
  · simpa using h.det (Frob ℓ) ℓ.val (by rw [cy,cyc_Frob hn,map_natCast,Int.cast_natCast])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Wild
