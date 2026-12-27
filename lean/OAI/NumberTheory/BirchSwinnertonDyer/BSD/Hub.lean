module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Westerly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Thaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Backed

/-!
# Positive samples with local conditions

Path backing ensures strict cocycles; BK-backed symbols proffer
vectors in the pool, the strict cocycles satisfying local conditions.
In the major range (n ≥ 2, or n ≥ 1 outside elliptic), **every**
backed symbol is BK-backed.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

theorem Symbol.Backed.strict {V : Coeff} {m : Symbol V} (h : m.Backed)
    (p : Nat.Primes) : m.z p ∈ V.sDrops p := by
  exact ⟨⟨h.continuous p, fun g k => (h.cocycle p g k).trans (add_comm ..)⟩, h.z_conj p⟩

theorem Symbol.Backed.mem_pool {V : Coeff} {m : Symbol V} (h : m.Backed)
    (hk : m.BK) (p : Nat.Primes) : m.z p ∈ V.pool p :=
  ⟨h.strict p, hk p⟩

end BSD.P4

namespace BSD.P6.SampleSeed
open P4

variable (Y : SampleSeed) (n : ℕ)

theorem major.pos {Y : SampleSeed} {n : ℕ} (h : Y.major n) : 0 < n := by
  cases Y <;> simp only [major] at h <;> omega

/-- Expected dimension (without a choice of basis). -/
@[expose] def ready (p : Nat.Primes) : Prop := (Y.obj n).Frost p

theorem tangent_rank (hn : 0 < n) (p : Nat.Primes) :
    Module.finrank ℚ_[p] ((Y.obj n).tangent p) = Fintype.card Y.coeff.ι := by
  exact (LinearEquiv.ofBijective _ (Y.mk_bijective n hn p)).finrank_eq.symm.trans
    (Module.finrank_eq_card_basis (Y.bp n p))

theorem rank_le (hn : 0 < n) (p : Nat.Primes) :
    Fintype.card Y.coeff.ι ≤ Module.finrank ℚ_[p] ((Y.obj n).pool p) := by
  rw [← Y.tangent_rank n hn p]
  obtain ⟨S,h⟩ := Y.exists_supports; exact (Y.flow n hn).le_pool ((h.falls n).small p)

theorem ready_iff_rank (hn : 0 < n) (p : Nat.Primes) :
    Y.ready n p ↔ Module.finrank ℚ_[p] ((Y.obj n).pool p) = Fintype.card Y.coeff.ι := by
  rw [ready, Coeff.Frost, Y.tangent_rank n hn p]

theorem finite_pool (hn : 0 < n) (p : Nat.Primes) :
    Module.Finite ℚ_[p] ((Y.obj n).pool p) := by
  obtain ⟨S,h⟩ := Y.exists_supports; exact (Y.flow n hn).finite_pool ((h.falls n).small p)

theorem ready_iff_full (hm : Y.major n) (p : Nat.Primes) :
    Y.ready n p ↔ (Y.obj n).Full p := by
  exact (Y.clean n hm).frost_iff p

theorem bk (hm : Y.major n) {x : Symbol (Y.obj n)} (hb : x.Backed) : x.BK := by
  intro p
  suffices x.z p ∈ (Y.obj n).pool p from this.2
  rw [(Y.clean n hm).pool_eq]; exact hb.strict p

end BSD.P6.SampleSeed

end OAI.NumberTheory.BirchSwinnertonDyer
