module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.OneClass.OneClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dense
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting

/-!
# Global character equalities from one class

Two density arguments by weak Chebotarev. First, from the labelled counts,
extend stamp equality to the entire preimage of the class. Thus we know it
also at powers of the Frobenius elements (exponents in the progression).
So get the character values at all powers; then a second density argument
extends these character equalities.

Thus know the dimension (zeroth power); and get character equality over
generator powers as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open Common BSDSpec.Abelian BSDSpec.Sonar.OneClass Filter

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (A B : AV K) (i : F →ₐ[K] AlgebraicClosure K) (c : Gal(F/K))

structure Reads : Prop where
  one (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    (A.ρVC ℓ).character 1 = (B.ρVC ℓ).character 1
  character (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (g : GalAbs K) {a : ℕ} :
    a.Coprime (orderOf c) → IsConj (GalAbs.quotient i g) (c ^ a) →
      (A.ρVC ℓ).character g = (B.ρVC ℓ).character g

section
variable [Places K]

lemma spread (P : GalAbs K → Prop) (closed : IsClosed {g | P g})
    (stable : ∀ g x, P g → P (x * g * x⁻¹))
    (base : ∀ᶠ v : FPlace K in cofinite,
      IsConj (GalAbs.quotient i v.arithFrob⁻¹) c → P v.arithFrob⁻¹)
    (g : GalAbs K) (hg : IsConj (GalAbs.quotient i g) c) : P g := by
  let S : Set (GalAbs K) :=
    (GalAbs.quotient i) ⁻¹' {x | ¬ IsConj x c} ∪ {g | P g}
  have hS : IsClosed S :=
    ((isClosed_discrete _).preimage (GalAbs.quotient i).continuous).union closed
  suffices g ∈ S by exact this.resolve_left (fun h => h hg)
  rw [← inv_inv g]
  apply Set.mem_preimage (f := Inv.inv) |>.mp
  refine closure_minimal ?_ (hS.preimage continuous_inv) (dense_arithFrob base g⁻¹)
  rintro _ ⟨v,hv,x,rfl⟩
  rw [Set.mem_preimage, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
  apply or_iff_not_imp_left.mpr
  intro h
  apply stable
  refine hv (IsConj.trans ?_ (not_not.mp h))
  rw [map_mul, map_mul, map_inv _ x]
  exact isConj_iff.mpr ⟨_,rfl⟩

open Polynomial in
private lemma eval_reverse (P : Polynomial ℂ) : P.reverse.eval 1 = P.eval 1 := by
  let : Invertible (1 : ℂ) := invertibleOne
  simpa using eval₂_reverse_mul_pow (RingHom.id _) (1 : ℂ) P

open Polynomial in
lemma count_eq (v : FPlace K) :
    (A.spec.count v.toPrime 1 : ℂ) = (v.q : ℂ) ^ A.dim * (A.euler v).eval 1 := by
  have nq : (v.q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt v.one_lt_q).ne'
  have h := A.spec_isAV.normalized_one v.toPrime
  rw [Points.normalized, one_mul, Prolong.q_eq, A.spec_dim, A.spec_euler,
    ofCovariant_apply, eval_comp, eval_mul, eval_C, eval_X, one_div, mul_inv_cancel₀ nq,
    eval_reverse] at h
  push_cast at h
  exact (div_eq_iff (pow_ne_zero _ nq)).mp h |>.trans (mul_comm ..)

lemma canonical (h : Matches A.spec B.spec c) :
    ∃ i : F →ₐ[K] AlgebraicClosure K, ∀ᶠ v : FPlace K in cofinite,
      IsConj (GalAbs.quotient i v.arithFrob⁻¹) c →
        A.spec.count v.toPrime 1 = B.spec.count v.toPrime 1 := by
  obtain ⟨π,φ,hπ,hφ,h⟩ := h
  obtain ⟨i,rfl⟩ := (BSDSpec.P8.restriction_iff _).mp hπ
  use i
  have ht : Tendsto (FPlace.toPrime (K := K)) cofinite cofinite :=
    FPlace.equivPrime.injective.tendsto_cofinite
  let q := GalAbs.quotient i
  have hk : IsOpen (q.toMonoidHom.ker : Set (GalAbs K)) :=
    (isOpen_discrete ({1} : Set Gal(F/K))).preimage q.continuous
  filter_upwards [ht.eventually h, ht.eventually A.spec_isAV.counted.good,
    ht.eventually B.spec_isAV.counted.good, FPlace.eventually_inertia_le hk]
    with v hv ha hb hu hc
  apply hv ha hb
  apply IsConj.trans _ hc
  obtain ⟨w,hw⟩ := hφ v.toPrime
  obtain ⟨σ,hσ⟩ := Prolong.conjugate v w
  have eq : q (σ * φ v.toPrime * σ⁻¹ * v.arithFrob⁻¹) = 1 :=
    hu ((Prolong.arithmetic_iff v w hσ _).mp hw)
  change IsConj (q _) (q _)
  rw [map_inv, map_inv]
  refine isConj_iff.mpr ⟨q σ, ?_⟩
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv] at eq
  rw [← eq]
  group

lemma detect (ℓ : Nat.Primes)
    (h : ∀ᶠ v : FPlace K in cofinite, IsConj (GalAbs.quotient i v.arithFrob⁻¹) c →
        A.spec.count v.toPrime 1 = B.spec.count v.toPrime 1)
    (g : GalAbs K) (hg : IsConj (GalAbs.quotient i g) c) (n : ℕ) :
    (A.ρV ℓ).character (g ^ n) = (B.ρV ℓ).character (g ^ n) := by
  have away := (FPlace.tendsto_p (K := K)).eventually (eventually_cofinite_ne ℓ)
  have stamps : ∀ g, IsConj (GalAbs.quotient i g) c → stamp A ℓ g = stamp B ℓ g := by
    refine spread i c _ (isClosed_eq (stamp_cont _ _) (stamp_cont _ _)) ?_ ?_
    · intro w x h; simpa only [stamp_conj] using h
    let := padicComplex ℓ
    filter_upwards [h, A.eventually_goodAt, B.eventually_goodAt, away] with v hv ha hb hn hc
    apply (algebraMap ℚ_[ℓ] ℂ).injective
    rw [stamp_frob _ _ _ hn.symm ha, stamp_frob _ _ _ hn.symm hb, ← count_eq, ← count_eq, hv hc]
  refine spread i c (fun g => (A.ρV ℓ).character (g ^ n) = (B.ρV ℓ).character (g ^ n))
    ?_ ?_ ?_ g hg
  · exact isClosed_eq ((character_cont _ _).comp (continuous_pow n))
      ((character_cont _ _).comp (continuous_pow n))
  · intro w x e
    simpa only [conj_pow, Representation.char_conj] using e
  · filter_upwards [A.eventually_goodAt, B.eventually_goodAt, away] with v ha hb hn hc
    refine character_power A B ℓ v hn.symm ha hb (orderOf_pos c) (fun k => stamps _ ?_) n
    rw [map_pow]
    have p := hc.pow (1 + orderOf c * k)
    rwa [pow_add c, pow_one, pow_mul c, pow_orderOf_eq_one, one_pow, mul_one] at p

end

lemma reads_of_matches (h : Matches A.spec B.spec c) : ∃ i, Reads A B i c := by
  let := Places.canonical K
  obtain ⟨i,hi⟩ := canonical _ _ _ h
  refine ⟨i, ?_, ?_⟩
  · intro ℓ _
    obtain ⟨g,hg⟩ := GalAbs.quotient_surjective i c
    have d := detect _ _ _ _ ℓ hi g (by rw [hg]) 0
    rw [pow_zero] at d
    rw [← map_character, ← map_character, d]
  · intro ℓ _ g a ha hg
    rw [← map_character, ← map_character]
    exact congrArg _ <| enlarge (π := (GalAbs.quotient i).toMonoidHom)
      (isClosed_eq (character_cont _ _) (character_cont _ _))
      (detect _ _ _ _ ℓ hi) ha hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
