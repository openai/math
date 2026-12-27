module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Fees
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Back
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Exp

/-! # Admitted marks and cocycles in specification coordinates -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec

open BSDSpec.Samples P4 Common CRep

variable (V : Coeff) (p : Nat.Primes)

lemma same (z : localGal p → V.ι → ℚ_[p]) :
    InExp atlas (profile V) p z ↔
    ∃ x : (V.localRep p).V.Z1,
      H1.mk x ∈ (V.bub p).range ∧ z = fun g => x g := by
  exact inExp_iff ..

public lemma local_iff (q) (z : localGal q → V.ι → ℚ_[p]) :
    LocalCondition atlas (profile V) p q z ↔ z ∈ V.sponge p q := by
  unfold LocalCondition
  by_cases h : q = p
  · subst q
    rw [_root_.dite_eq_left rfl]
    change InExp _ _ _ _ ↔ _
    rw [same]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (V.mem_sponge p p x).mpr (by rwa [V.sheet_self])
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, by rw [← V.sheet_self]; exact hx, rfl⟩
  · rw [_root_.dite_eq_right h]
    constructor
    · rintro ⟨w, rfl⟩
      exact (V.mem_sponge p q ((V.atPrime q p).V.coboundary w)).mpr
        (by rw [H1.mk_coboundary]; exact Submodule.zero_mem _)
    · rintro ⟨x, hx, rfl⟩
      change H1.mk x ∈ V.sheet p q at hx
      rw [V.sheet_of_ne h, Submodule.mem_bot, H1.mk_eq_zero_iff] at hx
      obtain ⟨w, rfl⟩ := hx
      exact ⟨w, rfl⟩

public lemma locally_iff (z : GalAbs ℚ → V.ι → ℚ_[p]) :
    Locally atlas (profile V) p z ↔ z ∈ V.dwells p :=
  (forall_congr' (fun q => local_iff V p q _)).trans (V.mem_dwells p z).symm

public lemma strict_iff (z : GalAbs ℚ → V.ι → ℚ_[p]) :
    Strict atlas (profile V) p z ↔ z ∈ V.pool p :=
  and_congr Iff.rfl (locally_iff V p z)

public lemma admitted_iff {V} (s : Symbol V) :
    Admitted atlas (markEquiv V s) ↔ s.Backed ∧ s.BK :=
  and_congr (backed_iff s) (forall_congr' fun p => locally_iff V p (s.z p))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec
