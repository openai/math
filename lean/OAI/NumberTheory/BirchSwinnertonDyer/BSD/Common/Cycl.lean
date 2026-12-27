module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs

/-!
# Cyclotomic target and character duality helpers
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
namespace CRep

variable {R : Type} [CommRing R]

section
variable {F : Type} [Field F] [CharZero F]

/-- Cyclotomic coefficients of order n. -/
structure IsCycl (T : CRep R (GalAbs F)) (n : ℕ) [NeZero n] : Prop where
  cyclic : CyclicOf n T
  rho (g : GalAbs F) (x : T) : T.ρ g x = (cycMod F n g).val.val • x

/-- Cyclotomic coefficients over ℤp (lattice hypotheses separately). -/
structure IsCyclP {p : Nat.Primes} (T : CRep ℤ_[p] (GalAbs F)) : Prop where
  rank : Module.finrank ℤ_[p] T = 1
  rho (g : GalAbs F) (x : T) : T.ρ g x = (cyc F p g).val • x

variable {n : ℕ} [NeZero n] {p : Nat.Primes}
  {L : Type} [Field L] [CharZero L] [Algebra F L]
  (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)

lemma IsCycl.restrict {T : CRep R (GalAbs F)} (h : T.IsCycl n) :
    (T.res (GalAbs.restrict i)).IsCycl n := by
  refine ⟨h.cyclic, fun g x => (h.rho (GalAbs.restrict i g) x).trans ?_⟩
  rw [cycMod_restrict g (GalAbs.restrict i g) i.toRingHom
    (fun x => (GalAbs.restrict_apply i g x).symm)]

lemma IsCyclP.restrict {T : CRep ℤ_[p] (GalAbs F)} (h : T.IsCyclP) :
    (T.res (GalAbs.restrict i)).IsCyclP := by
  refine ⟨h.rank, fun g x => (h.rho (GalAbs.restrict i g) x).trans ?_⟩
  rw [cyc_restrict p g (GalAbs.restrict i g) i.toRingHom
    (fun x => (GalAbs.restrict_apply i g x).symm)]
end

section
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  (r : Ref K) (v : Place K) {n : ℕ} [NeZero n] {p : Nat.Primes}

lemma IsCycl.restLoc {T : CRep R (GalAbs K)} (h : T.IsCycl n) :
    (T.res (r.loc v)).IsCycl n := h.restrict (r v)

lemma IsCyclP.restLoc {T : CRep ℤ_[p] (GalAbs K)} (h : T.IsCyclP) :
    (T.res (r.loc v)).IsCyclP := h.restrict (r v)

lemma IsCycl.loc {T : CRep R (GalS K S)} (h : T.absGal.IsCycl n) :
    (T.loc r v).IsCycl n := h.restLoc r v

lemma IsCyclP.loc {T : CRep ℤ_[p] (GalS K S)} (h : T.absGal.IsCyclP) :
    (T.loc r v).IsCyclP := h.restLoc r v

end
end CRep

namespace CyclicOf
open Function

variable {R A B Y : Type} [CommRing R]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup Y]
  [Module R A] [Module R B] [Module R Y]
  {n : ℕ} (h : CyclicOf n Y)
  {P : A →ₗ[R] B →ₗ[R] Y}

include h

lemma killed_left' (nd : P.SeparatingLeft) : KilledBy n A :=
  fun a => nd _ (fun b => by rw [map_nsmul,LinearMap.smul_apply]; exact h.killed _)

lemma killed_left (nd : P.Nondegenerate) : KilledBy n A :=
  h.killed_left' nd.1

lemma killed_right (nd : P.Nondegenerate) : KilledBy n B :=
  h.killed_left' (P := P.flip) nd.2

@[expose] def pairDual (P : A →ₗ[R] B →ₗ[R] Y) : A →+ QModZ.Dual B where
  toFun a := h.embed.comp (P a).toAddMonoidHom
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

lemma pairDual_apply (a b) : h.pairDual P a b = h.embed (P a b) := rfl

lemma pairDual_injective (nd : P.SeparatingLeft) : Injective (h.pairDual P) := by
  rw [injective_iff_map_eq_zero]
  exact fun a ha => nd a fun b =>
    h.injective_embed ((DFunLike.congr_fun ha b).trans h.embed.map_zero.symm)

lemma card_le_left [Finite B] (nd : P.SeparatingLeft) : Nat.card A ≤ Nat.card B := by
  rw [← QModZ.card_dual B]
  exact Nat.card_le_card_of_injective _ (h.pairDual_injective nd)

variable [Finite A] [Finite B]

lemma card_pair (nd : P.Nondegenerate) : Nat.card A = Nat.card B :=
  (h.card_le_left nd.1).antisymm (h.card_le_left (P := P.flip) nd.2)

omit [Finite A] in
lemma pairDual_bijective_of_card (nd : P.SeparatingLeft) (e : Nat.card A = Nat.card B) :
    Bijective (h.pairDual P) := by
  rw [Nat.bijective_iff_injective_and_card,QModZ.card_dual]
  exact ⟨h.pairDual_injective nd,e⟩

lemma pairDual_bijective (nd : P.Nondegenerate) : Bijective (h.pairDual P) :=
  h.pairDual_bijective_of_card nd.1 (h.card_pair nd)

omit [Finite A] in
lemma nondegenerate (nd : P.SeparatingLeft) (e : Nat.card A = Nat.card B) :
    P.Nondegenerate := by
  refine ⟨nd,fun b hb => QModZ.eq_zero fun f => ?_⟩
  obtain ⟨a,rfl⟩ := (h.pairDual_bijective_of_card nd e).2 f
  rw [pairDual_apply,hb,map_zero]

lemma exists_left (nd : P.Nondegenerate) (f : B →+ Y) : ∃ a, ∀ b, P a b = f b := by
  obtain ⟨a,ea⟩ := (h.pairDual_bijective nd).2 (h.embed.comp f)
  exact ⟨a,fun b => h.injective_embed (DFunLike.congr_fun ea b)⟩

lemma exists_right (nd : P.Nondegenerate) (f : A →+ Y) : ∃ b, ∀ a, P a b = f a :=
  h.exists_left (P := P.flip) ⟨nd.2,nd.1⟩ _

lemma bijective_left (nd : P.Nondegenerate) : Bijective P := by
  constructor
  · rw [injective_iff_map_eq_zero]
    exact fun a ha => nd.1 a fun b => DFunLike.congr_fun ha b
  · intro f
    obtain ⟨a,e⟩ := h.exists_left nd f.toAddMonoidHom
    exact ⟨a,LinearMap.ext e⟩

lemma bijective_right (nd : P.Nondegenerate) : Bijective P.flip :=
  h.bijective_left ⟨nd.2,nd.1⟩

end CyclicOf

variable {p : Nat.Primes} {n : ℕ}

lemma KilledBy.padic {A : Type*} [AddCommGroup A] [Module ℤ_[p] A]
    (k : KilledBy (p.val ^ n) A) (z : ℤ_[p]) (x : A) :
    z • x = (PadicInt.toZModPow n z).val • x := by
  let a := (PadicInt.toZModPow n z).val
  have h : z - a ∈ RingHom.ker (PadicInt.toZModPow n) := by simp [a]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h
  obtain ⟨u,e⟩ := h
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p],← sub_eq_zero,← sub_smul,e,
      mul_smul,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,k]

lemma CRep.isCycl_padic {K : Type} [Field K] [CharZero K]
    {T : CRep ℤ_[p] (GalAbs K)} (c : CyclicOf (p.val ^ n) T)
    (h : ∀ g x, T.ρ g x = (cyc K p g).val • x) :
    T.IsCycl (p.val ^ n) := by
  refine ⟨c,fun g x => ?_⟩
  rw [h,c.killed.padic,cyc_toZModPow]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
