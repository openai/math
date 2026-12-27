module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Warm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp

/-!
# From BK symbol to the lift periods

Applies also at n = 1 on elliptic samples; used for soundness bounds
on the extension and the fax input.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Integral

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Common.Hodge _root_.CategoryTheory CategoryTheory _root_.Matrix Matrix

variable {A : Coeff} {s : Symbol A} (h : s.Integral)
  (p ℓ : Nat.Primes)

private lemma projects :
    (h.p.atPrimeV p ℓ).hom (h.lift _) = Pi.single () 1 := by
  change h.p.matrix.castInt _ *ᵥ h.lift _ = _
  rw [p_matrix, castInt_fromCols, fromCols_mulVec]
  ext ⟨⟩
  simp [lift]

private lemma hears_bk (hk : s.BK) :
    ∃ c : (A.atPrime p ℓ).V.Z1,
      CRep.H1.mk c ∈ A.sheet ℓ p ∧
      ∀ g, (h.E.atPrime p ℓ).V.ρ g (h.lift _) - h.lift _ = (h.i.atPrimeV p ℓ).hom (c g) := by
  obtain ⟨c,hc,he⟩ := (A.mem_dwells ℓ _).mp (hk ℓ) p
  refine ⟨c,hc,fun g => ?_⟩
  have : c g = s.z ℓ ((ratPlace p).loc g) := congrFun he g
  rw [this]
  exact (h.hears _ _).symm

theorem warm (hk : s.BK) : Coeff.Warm h.p where
  period_lift p := by
    obtain ⟨c,hc,he⟩ := h.hears_bk p p hk
    rw [Coeff.sheet_self] at hc
    obtain ⟨u,hu⟩ := hc
    have hi : h.i.localV p ≫ h.p.localV p = 0 := by
      rw [← Coeff.comp_localV,
        show h.i ≫ h.p = 0 from Coeff.hom_ext h.splitting.zero, Coeff.zero_localV]
    obtain ⟨d,hφ,hπ,-⟩ := ((bkExp_eq_iff u c).mp hu).lift _ _ he _ hi
    rw [← h.projects p p]
    exact ⟨d,hφ,hπ⟩
  fixed_lift p ℓ hne := by
    obtain ⟨c,hc,he⟩ := h.hears_bk p ℓ hk
    rw [Coeff.sheet_of_ne _ hne.symm] at hc
    obtain ⟨x,rfl⟩ := (CRep.H1.mk_eq_zero_iff _).mp hc
    refine ⟨h.lift _ - (h.i.atPrimeV p ℓ).hom x, ?_, fun g => ?_⟩
    · rw [map_sub, h.projects, sub_eq_self]
      exact ((Coeff.V_exact h.splitting p ℓ).2.1 _).mpr ⟨_,rfl⟩
    · rw [map_sub, ← sub_eq_zero, sub_sub_sub_comm, he,
        ← (h.i.atPrimeV p ℓ).comm, ← map_sub]
      exact sub_self _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Integral
