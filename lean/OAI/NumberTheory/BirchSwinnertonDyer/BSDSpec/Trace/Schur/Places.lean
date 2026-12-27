module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Reconstruction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian
open BSD BSD.Common

private lemma finite_pull {G H : Type} [Group G] [Group H]
    (τ : Rho G) (ht : Finite (G ⧸ τ.ρ.ker)) (f : H →* G) :
    Finite (H ⧸ (τ.pull f).ρ.ker) := by
  rw [← Subgroup.finiteIndex_iff_finite_quotient, Subgroup.finiteIndex_iff,
    ← Subgroup.relIndex_top_right] at ht ⊢
  rw [τ.ker_pull]
  simpa using Subgroup.relIndex_comap_ne_zero f ht

variable {ι K : Type} [Field K] [NumberField K] [Places K]

private lemma local_roots (v : FPlace K) (U : Rho v.decomp) :
    LocalRoots (standard K) v U
      ((fixed (localInertia v.Completion)
        (U.pull v.loc.toMonoidHom.rangeRestrict)).roots (geo v.Completion)) := by
  let f : GalAbs v.Completion →* v.decomp := v.loc.toMonoidHom.rangeRestrict
  let I := localInertia v.Completion
  refine ⟨f (geo v.Completion), inertiaSpace (U.pull f).ρ I,
    (fixed I (U.pull f)).ρ (geo v.Completion),
    map_inv v.loc _, ?_, fun _ => rfl, rfl⟩
  intro x
  rw [mem_fixed]
  constructor
  · intro h i hi
    obtain ⟨t,ht,eq⟩ := hi
    have : f t = i := Subtype.ext eq
    rw [← this]
    exact h t ht
  · exact fun h t ht => h (f t) ⟨t,ht,rfl⟩

section
variable (A : ι → GS K) [∀ i, (A i).IsAV] (r : Recipe ι) (d : ℕ)

private lemma place_scene (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (hne : ℓ ≠ v.p) (W : Rho (Galois K)) (h : Realizes (fun i => (A i).spec) r d ℓ W) :
    Scene ℓ (fun i => (A i).asAVBundle.bc (algebraMap K v.Completion)) r d
      (invMonoidHom.comp (cyclo v.Completion ℓ))
      (W.pull v.loc.toMonoidHom) := by
  let B i := (A i).asAVBundle.bc (algebraMap K v.Completion)
  have cyc (g) : cyclo v.Completion ℓ g = cyclo K ℓ (v.loc g) :=
    (cyclo_restrict ℓ v.prolong _).symm
  refine ⟨?_, ?_, ?_, fun i => polar ℓ (B i), ?_, ?_⟩
  · have := v.charP_localRes
    rw [Ne, CharP.cast_eq_zero_iff _ v.p.val, Nat.prime_dvd_prime_iff_eq v.p.2 ℓ.2]
    exact fun h => hne (Subtype.ext h.symm)
  · intro g hg
    change (cyclo _ ℓ g)⁻¹ = 1
    rw [cyc, cyclo_inertia v hne.symm (show v.loc g ∈ v.inertia from ⟨g,hg,rfl⟩), inv_one]
  · change (cyclo _ ℓ _)⁻¹ = (qsize v.Completion : ℂ)
    rw [geo, map_inv, inv_inv, cyc, qsize, v.card_localRes]
    exact cyclo_frob v hne.symm
  · intro i
    have s : Soft ℓ ((B i).tateRep ℓ) := (B i).soft_tateRep ℓ
    exact s.dual.congr (polar ℓ (B i)).symm
  · refine (((realizes_iff A r d ℓ _).mp h).pullback v.loc.toMonoidHom).replace ?_
    intro i
    rw [Rho.pull_dual]
    have bc : (((A i).tateRep ℓ).pull v.loc.toMonoidHom).Iso ((B i).tateRep ℓ) :=
      ⟨(A i).resVpC ℓ v.prolong⟩
    exact bc.dual.trans (polar ℓ (B i)).symm

theorem exists_local [Finite ι] (v : FPlace K) :
    ∃ L, Local (fun i => (A i).spec) r d (standard K) v L := by
  obtain ⟨L,h⟩ := exists_family
    (fun i => (A i).asAVBundle.bc (algebraMap K v.Completion)) r d
  let f : GalAbs v.Completion →* v.decomp := v.loc.toMonoidHom.rangeRestrict
  refine ⟨fun τ => L (τ.pull f), fun τ ht => ?_⟩
  obtain ⟨wt,eq,conj⟩ := h _ (finite_pull τ ht f)
  rw [qsize, v.card_localRes] at wt
  refine ⟨wt, ?_, fun τ' σ ht' hs => conj _ _ (finite_pull τ' ht' f) (fun _ => hs _)⟩
  intro ℓ _ hne W hW
  beta_reduce
  rw [← eq (place_scene A r d v ℓ hne W hW)]
  exact local_roots v _
end

lemma LocalRoots.eq_frob (v : FPlace K) (U : Rho (Galois K)) {Λ : Multiset ℂ}
    (h : LocalRoots (standard K) v (U.pull v.decomp.subtype) Λ) :
    Λ = (frobPoly true U.ρ v).roots := by
  obtain ⟨g,P,f,hg,hP,hf,rfl⟩ := h
  have e : P = inertiaSpace U.ρ v.inertia := by
    ext x
    rw [hP, mem_inertiaSpace]
    exact ⟨fun h i hi => h ⟨i, v.inertia_le_decomp hi⟩ hi, fun h i hi => h i hi⟩
  subst P
  rw [frobPoly_eq]
  have : f = frobOp true U.ρ v := by
    ext x
    rw [hf]
    change U.ρ (g : Galois K) x = U.ρ v.arithFrob⁻¹ x
    rw [hg]
  rw [this]

variable {A : ι → Points K} {r : Recipe ι} {d : ℕ} {v : FPlace K}
    {L : Rho v.decomp → Multiset ℂ}

lemma Local.eq_frob (h : Local A r d (standard K) v L)
    {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] (hne : ℓ ≠ v.p)
    {W : Rho (Galois K)} (hw : Realizes A r d ℓ W)
    (τ : Rho (Galois K)) (ht : τ.Artin) :
    L (τ.pull v.decomp.subtype) = (frobPoly true (W.tprod τ).ρ v).roots :=
  LocalRoots.eq_frob v _ ((h _ (finite_pull τ ht.finite_quotient _)).2.1 ℓ hne W hw)

lemma Local.mixed (h : Local A r d (standard K) v L)
    (τ : Rho (Galois K)) (ht : τ.Artin) (E : IntermediateField ℚ ℂ)
    (he : ∀ g, τ.char g ∈ E) :
    MixedAt E v.q ((d:ℝ)/2) (L (τ.pull v.decomp.subtype)) := by
  have fin := finite_pull τ ht.finite_quotient v.decomp.subtype
  obtain ⟨hw,-,eq⟩ := h _ fin
  refine ⟨moments_iff.mpr ?_, fun z hz => (hw z hz).1, ?_⟩
  · exact fun σ hσ => eq _ σ.toRingHom fin (fun _ => hσ _ (he _))
  · intro z hz σ
    obtain ⟨_,k,hk,n⟩ := hw z hz
    rw [n σ]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast v.one_lt_q.le)
      (by gcongr)

private def single : Recipe Unit where
  trace t := t () 1
  equivariant _ _ := rfl

theorem degree_one_proof (A : GS K) [A.IsAV]
    (τ : Rho (Galois K)) (ht : τ.Artin)
    (E : IntermediateField ℚ ℂ) (he : ∀ g, τ.char g ∈ E) (v : FPlace K) :
    ∃ Λ, MixedAt E v.q (1/2) Λ ∧
      ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ], ℓ ≠ v.p →
        Λ = (frobPoly true ((A.ρVC ℓ).dual.tprod τ.ρ) v).roots := by
  obtain ⟨L,h⟩ := exists_local (fun _ => A) single 1 v
  refine ⟨L (τ.pull v.decomp.subtype), by simpa using h.mixed τ ht E he, ?_⟩
  intro ℓ _ hne
  exact h.eq_frob hne
    (realizes_dual (fun _ => A) single 1 ℓ (A.tateRep ℓ)
      (.letter ()) (fun g => by simp [single])) τ ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
