module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.P7
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Factor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.H1.TateH1
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.DegreeOne
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps

/-!
# Input to cancellation and nonvanishing for abelian varieties

Material shared by the path with explicit costs and the simple
fixed-test path. Largely factored out of ComparatorImpl.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open BSDSpec.Abelian BSDSpec.P7 BSDSpec.Trace
open Filter Common Transfer Sums
open scoped Topology ComplexConjugate ComplexOrder

variable {K : Type} [Field K] [NumberField K] [Places K]
  (A : AV K)
  {G : Type} [Group G]

/-! ## Input: homological Tate representation -/

/-- Comes from Frobenius traces weighted by `b`, outside finitely many places. -/
def TraceInput (π : Galois K →* G) (b : G → ℂ) (c : FinitePrime K → ℂ) : Prop :=
  ∀ ℓ : Nat.Primes, ∀ [Algebra ℚ_[ℓ] ℂ], ∀ᶠ v : FPlace K in cofinite,
    c v.toPrime = (A.tateRep ℓ).char v.arithFrob * b (π v.arithFrob)

lemma aggregate_eq (c : FinitePrime K → ℂ) :
    aggregate q c = aggregate FPlace.q (fun v : FPlace K ↦ c v.toPrime) := by
  funext n
  unfold aggregate
  rw [← finsum_comp_equiv FPlace.equivPrime]
  simp only [_root_.Set.mem_ofPred_eq, show ∀ v : FPlace K, FPlace.equivPrime v = v.toPrime from fun _ ↦ rfl,
    Prolong.q_eq]

/-! ## Weighted trace sums -/

open Polynomial

private lemma coeff_reverse_one (f : Polynomial ℂ) : f.reverse.coeff 1 = f.nextCoeff := by
  rw [coeff_reverse, nextCoeff]
  split
  · apply coeff_eq_zero_of_natDegree_lt
    rw [‹f.natDegree = 0›]
    decide
  · rw [revAt_le (by omega)]

private lemma roots_sum (V : Rho (Galois K)) (v : FPlace K) (h : v.inertia ≤ V.ρ.ker) :
    (frobPoly true V.ρ v).roots.sum = V.char v.arithFrob⁻¹ := by
  rw [frobPoly_unramified _ _ _ h, FPlace.frob_true]
  exact V.sum_roots _

private lemma trace_unram (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (D : EulerProduct K) (hD : IsEuler A.spec D)
    (v : FPlace K) (hv : v.p ≠ ℓ) (hu : v.inertia ≤ (A.tateRep ℓ).ρ.ker) :
    BSDSpec.P7.trace D v.toPrime = (A.tateRep ℓ).char v.arithFrob := by
  obtain ⟨H⟩ := H1.nonempty A ℓ
  let V := (A.tateRep ℓ).dual
  obtain ⟨e⟩ := H.iso_dual_tateRep A.toGS ℓ
  have hu' : v.inertia ≤ V.ρ.ker := by rwa [Rho.ker_dual]
  have hm := hD _ ℓ (mt (dvd_q_iff v ℓ).mp hv.symm) H
  have he := frobPoly_equiv true e v
  change frobPoly _ H.ρ _ = frobPoly _ V.ρ _ at he
  rw [isFactor_iff, he] at hm
  rw [BSDSpec.P7.trace, hm, coeff_reverse_one,
    (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic (frobPoly_monic ..), neg_neg,
    roots_sum _ _ hu', Rho.char_dual, inv_inv]

lemma input_trace
    (π : Galois K →* G)
    (ho : IsOpen (π.ker : Set (Galois K)))
    (b : G → ℂ) (hb : ClassFn b)
    (D : EulerProduct K) (hD : IsEuler A.spec D)
    (φ : FinitePrime K → Galois K) (hf : ∀ v, ∃ w : Prolong v, w.Arithmetic (φ v))
    (c : FinitePrime K → ℂ) (hc : ∀ᶠ v in cofinite,
      c v = BSDSpec.P7.trace D v * b (π (φ v))) :
    TraceInput A π b c := by
  intro ℓ _
  filter_upwards [FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ),
    (A.pure_tateRep ℓ).unram, FPlace.equivPrime.injective.tendsto_cofinite.eventually hc,
    FPlace.eventually_inertia_le ho] with v hv' hu hcv hv
  change c v.toPrime = BSDSpec.P7.trace D v.toPrime * b (π (φ v.toPrime)) at hcv
  obtain ⟨w, hw⟩ := hf v.toPrime
  obtain ⟨σ, hσ⟩ := w.conjugate v
  have e := MonoidHom.mem_ker.mp (hv ((w.arithmetic_iff v hσ _).mp hw))
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv] at e
  rw [hcv, trace_unram A ℓ D hD v hv' hu, ← e, hb]

/-! ## Twist factors -/

namespace TwistLocal

variable {τ : Rho (Galois K)}

abbrev rep (τ : Rho (Galois K)) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :=
  (A.tateRep ℓ).dual.tprod τ

structure Packet (τ : Rho (Galois K)) (s : FinitePrime K → Multiset ℂ) : Prop where
  mixed v : MixedAt (IntermediateField.adjoin ℚ (Set.range τ.char)) (q v) (1/2) (s v)
  roots (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : ℓ ≠ v.p →
    s v.toPrime = (frobPoly true (rep A τ ℓ).ρ v).roots

lemma exists_packet (h : τ.Artin) : ∃ s, Packet A τ s := by
  choose s hs ht using Schur.degree_one A.toGS τ h
    (IntermediateField.adjoin ℚ (Set.range τ.char))
    (fun _ ↦ IntermediateField.subset_adjoin _ _ (Set.mem_range_self _))
  refine ⟨s ∘ FPlace.equivPrime.symm, fun v ↦ ?_, fun v ℓ _ h ↦ ?_⟩
  · obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    rw [Function.comp_apply, Equiv.symm_apply_apply, ← FPlace.toPrime, Prolong.q_eq]
    exact hs v
  · rw [Function.comp_apply, FPlace.toPrime, Equiv.symm_apply_apply]
    exact ht v ℓ h

variable {A} {s : FinitePrime K → Multiset ℂ}

lemma Packet.valid (p : Packet A τ s) : Log.Valid q s (1/2) where
  bound v x h := (p.mixed v).bound x h (.id ℂ)
  card_le := by
    refine ⟨2 * A.dim * τ.dim, fun v ↦ ?_⟩
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    obtain ⟨ℓ,h⟩ := exists_ne v.p
    let := padicComplex ℓ
    rw [← FPlace.toPrime, p.roots v ℓ h]
    exact (card_roots' _).trans ((frobPoly_natDegree_le ..).trans_eq
      (show (rep A τ ℓ).dim = _ by simp [rep, GS.dim_tateRep]))

lemma Packet.real (p : Packet A τ s) (h : ∀ g, conj (τ.char g) = τ.char g) :
    (Log.euler s).IsReal := by
  intro v
  have hh : ∀ x ∈ IntermediateField.adjoin ℚ (Set.range τ.char), conj x = x := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨g,rfl⟩ := hx; exact h g
    | _ => simp [*]
  rw [Log.euler, Log.map_ofMultiset, map_eq_of_moments (p.mixed v).moment _ hh]

def D (s : FinitePrime K → Multiset ℂ) : EulerProduct K :=
  fun v ↦ (Log.euler s v).reverse

omit [Places K] in
lemma factor (s : FinitePrime K → Multiset ℂ) :
    (D s).factor = Log.factors q s := by
  let := (goodQ_q K).base
  funext v z
  exact (Log.factor_eq s v z).symm

lemma Packet.twist (p : Packet A τ s) (D' : EulerProduct K) :
    IsTwist A.spec τ.ρ D' ↔ D' = D s := by
  have aux (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
      (h : ℓ ≠ v.p) (H : H1 A.spec ℓ) (P : ℂ[X]) :
      IsFactor v.toPrime (H.ρ.tprod τ.ρ) P ↔ P = D s v.toPrime := by
    obtain ⟨e⟩ := (H.iso_dual_tateRep A.toGS ℓ).tprod (.refl τ)
    have he := frobPoly_equiv true e v
    change frobPoly _ (H.ρ.tprod τ.ρ) _ = frobPoly _ (rep A τ ℓ).ρ _ at he
    rw [isFactor_iff, he, D, Log.euler, p.roots v ℓ h, ofMultiset_apply,
      ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (frobPoly_monic ..)]
  constructor
  · intro h
    funext v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    obtain ⟨ℓ,hℓ⟩ := exists_ne v.p
    let := padicComplex ℓ
    obtain ⟨H⟩ := H1.nonempty A ℓ
    exact (aux v ℓ hℓ H _).mp (h _ ℓ (mt (dvd_q_iff v ℓ).mp hℓ) H)
  · rintro rfl v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    intro ℓ _ hℓ H
    exact (aux v ℓ (mt (dvd_q_iff v ℓ).mpr hℓ) H _).mpr rfl

lemma Packet.input (p : Packet A τ s) (h : τ.Artin)
    (π : Galois K →* G) (b : G → ℂ)
    (ht : ∀ g, τ.char g⁻¹ = b (π g)) :
    TraceInput A π b (fun v ↦ (s v).sum) := by
  intro ℓ _
  filter_upwards [FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ),
    (A.pure_tateRep ℓ).unram, FPlace.eventually_inertia_le h] with v hv hu hu'
  have hh : v.inertia ≤ (rep A τ ℓ).ρ.ker :=
    (le_inf (by rwa [Rho.ker_dual]) hu').trans (Rho.le_ker_tprod ..)
  rw [p.roots v ℓ hv.symm, roots_sum _ _ hh,
    rep, Rho.char_tprod, Rho.char_dual, inv_inv, ht]

end TwistLocal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
