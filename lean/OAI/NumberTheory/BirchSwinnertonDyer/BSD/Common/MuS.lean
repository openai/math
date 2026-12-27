module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace

/-!
# Roots of unity with ramification restrictions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Function

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ} [NeZero n]

lemma muRep.rho_eq_cycMod (σ : GalAbs K) (x : muRep K n) :
    (muRep K n).ρ σ x = (cycMod K n σ).val.val • x := by
  apply ext
  rw [val_ρ, val_nsmul]
  exact cycMod_spec σ (pow_val x)
end

variable (K : Type) [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} (n : ℕ)

lemma muRep.unram (hn : SupportedOn S n) :
    (muRep K n).UnramOutside ↑S := by
  have : NeZero n := ⟨hn.ne_zero⟩
  intro v hv σ hσ
  apply LinearMap.ext
  intro x
  rw [rho_eq_cycMod, cycMod_inertia v (mt (hn v.p) hv) hσ]
  by_cases h : n = 1
  · subst n
    have := (killedBy K 1).subsingleton
    exact Subsingleton.elim _ _
  · have : Fact (1 < n) := ⟨by have := hn.ne_zero; omega⟩
    rw [Units.val_one, ZMod.val_one, one_smul]
    rfl

/-- μ as a `GalS` module. The absolute module is definitionally `muRep`. -/
abbrev muS (hn : SupportedOn S n) : CRep ℤ (GalS K S) :=
  (muRep K n).descend (muRep.unram K n hn)

namespace muS

variable (hn : SupportedOn S n)

lemma absGal_eq : (muS K n hn).absGal = muRep K n := rfl

lemma card : Nat.card (muS K n hn) = n :=
  letI : NeZero n := ⟨hn.ne_zero⟩
  muRep.card K n

lemma admissible : Admissible S (muS K n hn) := by
  unfold Admissible
  rw [card]
  exact hn

/-- Identification at a place by the reference prolongation. -/
def atPlace (r : Ref K) (v : Place K) :
    (muS K n hn).loc r v ⟶ muRep v.Completion n :=
  muRep.along n (r v)

instance (r : Ref K) (v : Place K) : IsIso (atPlace K n hn r v) := by
  let : NeZero n := ⟨hn.ne_zero⟩
  exact inferInstanceAs (IsIso (muRep.along n (r v)))

variable {m : ℕ}

def inclusion (d : m ∣ n) : muS K m (hn.of_dvd d) ⟶ muS K n hn :=
  (muRep.inclusion K d).descend ..

def enlargeIso {T : Finset Nat.Primes} (h : S ⊆ T) :
    (muS K n hn).enlargeS h ≅ muS K n (hn.mono h) where
  hom := CRep.ofRes _ (GalRam.proj_surjective K _) (𝟙 (muRep K n))
  inv := CRep.ofRes _ (GalRam.proj_surjective K _) (𝟙 (muRep K n))
  hom_inv_id := CRep.hom_ext fun _ => rfl
  inv_hom_id := CRep.hom_ext fun _ => rfl

end muS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
