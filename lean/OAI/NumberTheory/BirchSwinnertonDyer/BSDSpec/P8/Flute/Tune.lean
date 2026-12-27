module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Unique
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps

/-!
# Obtaining the realization and twist statement
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open CategoryTheory Filter Abelian Trace BSD BSD.Common
open scoped TensorProduct RepNotation

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

public lemma factor_iso {v : FinitePrime K} {V W : Rho (Galois K)} {f}
    (i : V.Iso W) : IsFactor v V.ρ f ↔ IsFactor v W.ρ f := by
  let := Places.canonical K
  obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
  obtain ⟨i⟩ := i
  change IsFactor v.toPrime _ _ ↔ IsFactor v.toPrime _ _
  rw [isFactor_iff, isFactor_iff, frobPoly_equiv true i]

public lemma artin_model (A : AV K) (e : A.spec.Coeff) (he : IsIdempotentElem e)
    (τ : Rho Gal(F/K)) (D) :
    IsArtin A.spec e τ.ρ D ↔
      ∀ π, Restriction π → ∀ v (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ], ¬ ℓ.val ∣ q v →
        IsFactor v ((model A e ℓ).tprod (τ.pull π)).ρ (D v) := by
  constructor
  · intro h π hπ v ℓ _ hv
    obtain ⟨H⟩ := H1.nonempty A ℓ
    obtain ⟨p,hp,r,hr,f⟩ := h π hπ v ℓ hv H
    exact (factor_iso ((restricted_model A e ℓ he H hp hr).tprod (.refl (τ.pull π)))).mp f
  · intro h π hπ v ℓ _ hv H
    obtain ⟨p,hp,r,hr,-⟩ := H.exists_range A e
    exact ⟨p,hp,r,hr,
      (factor_iso ((restricted_model A e ℓ he H hp hr).tprod (.refl (τ.pull π)))).mpr
        (h π hπ v ℓ hv)⟩

variable {a b : ℕ → ℂ} {N : ℕ}

lemma twist (A : AV ℚ) (e : A.spec.Coeff) (he : IsIdempotentElem e)
    (ha : Attached a b A.spec e) (τ : Rho Gal(F/K)) (D) :
    IsTwist a b τ D ↔ IsArtin (A.spec.over K) (over _ K e) τ.ρ D := by
  refine Iff.trans ?_ (artin_model (A.bc (algebraMap ℚ K)) (over _ K e) (he.map _) τ D).symm
  constructor
  · intro h π hπ v ℓ _ hv
    obtain ⟨r,hr⟩ := exists_restrict (K := K)
    exact (factor_iso ((model_bc A e ℓ hr).tprod (.refl _))).mp
      (h r hr π hπ v ℓ hv _ (ha.rep_model A e he))
  · intro h r hr π hπ v ℓ _ hv V hV
    have i := ((hV.unique (ha.rep_model A e he)).pull r).trans (model_bc A e ℓ hr)
    exact (factor_iso (i.tprod (.refl _))).mpr (h π hπ v ℓ hv)

lemma ev (n : ℕ) (hn : 0 < n) : ∀ᶠ v : FinitePrime ℚ in cofinite, ¬ q v ∣ n := by
  let := Places.canonical ℚ
  have lim : Tendsto (fun v : FinitePrime ℚ => (FPlace.equivPrime.symm v).p.val)
      cofinite atTop :=
    Nat.cofinite_eq_atTop ▸
      (Subtype.val_injective.tendsto_cofinite.comp (FPlace.tendsto_p.comp
        FPlace.equivPrime.symm.injective.tendsto_cofinite))
  filter_upwards [lim.eventually (eventually_gt_atTop n)] with v hv
  obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
  rw [Equiv.symm_apply_apply] at hv
  exact fun h => (Nat.le_of_dvd hn (((dvd_q_iff v v.p).mpr rfl).trans h)).not_gt hv

@[expose] public def StrongNote (a b : ℕ → ℂ) (N : ℕ) (A : AV ℚ) (e : A.spec.Coeff) : Prop :=
  ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    (model A e ℓ).dim = 2 ∧ ∀ v, ¬ q v ∣ ℓ.val * N → Good a b (model A e ℓ) v

variable [NeZero N] {A : AV ℚ} {e : A.spec.Coeff}

public lemma StrongNote.attached (h : StrongNote a b N A e) (he : IsIdempotentElem e) :
    Attached a b A.spec e :=
  fun ℓ _ => ⟨_, (summand_iff A e ℓ he _).mpr (.refl _),
    (ev _ (Nat.mul_pos ℓ.prop.pos (NeZero.pos N))).mono (h ℓ).2⟩

public lemma StrongNote.note (h : StrongNote a b N A e) (he : IsIdempotentElem e)
    (B : AV ℚ) (f : B.spec.Coeff) (hf : IsIdempotentElem f)
    (hb : Attached a b B.spec f) : Note a b N B.spec f where
  exists_rep _ _ := ⟨_,hb.rep_model B f hf⟩
  unique _ _ _ _ := Rep.unique
  equivalence ℓ _ V :=
    let m : Rep a b ℓ (model B f ℓ) := hb.rep_model B f hf
    Iff.trans ⟨fun r => r.unique m, fun i => m.congr i.symm⟩ (summand_iff B f ℓ hf V).symm
  full ℓ _ V r := by
    have i := r.unique ((h.attached he).rep_model A e he)
    exact ⟨i.dim_eq.trans (h ℓ).1, fun v hv => ((h ℓ).2 v hv).congr i.symm⟩
  bc K _ _ := ⟨(B.bc (algebraMap ℚ K)).spec_isAV,hf.map _,exists_restrict⟩
  match_twist := twist B f hf hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
