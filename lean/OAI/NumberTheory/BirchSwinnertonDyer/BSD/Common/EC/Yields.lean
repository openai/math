module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Parity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Crosslink

/-!
# Unit tests with fixed choices

Three applications of the independence of representatives.

* Starting with primitivity input, transport to the ledger
  and obtain zero tickets at a large prime.
* Conversely, at such primes zero tickets imply primitivity.
  We transport to all supports.
* Even at small primes, zero tickets give the power test;
  again extend to all supports.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed

variable {E : EC ℚ} {B : Basin} {S : Finset Primes} {U : Office S} {n : ℕ}
variable {p : Primes} {τ : Branch p} {c h : Λ p}

private lemma test_weight (τ : Branch p) :
    ∃ n : ℕ, 2 ≤ n ∧ (n : Branch p) = τ :=
  ⟨τ.val + period p * 2, by have := period_pos p; omega, by simp⟩

namespace Earn
variable (t : E.Earn B S U)

/-- At a large prime the ledger tests as a unit iff the ticket
is zero. -/
private theorem test (hn : 2 ≤ n)
    (g : (t.desk p n).Book 1 h)
    (hb : (t.desk p n).b = 1) :
    Associated (algebraMap _ (Λ p) (t.desk p n).b) h ↔ t.ticket n p = 0 := by
  have := Tight.isLocalHom (weight p n)
  rw [Associated.comm, hb, map_one, associated_one_iff_isUnit,
    ← isUnit_map_iff (weight p n), PadicInt.isUnit_iff,
    t.price hn rfl g (by simp), hb, map_one, mul_one, norm_one, mul_one,
    ← rate_zero p, rate_inj]

theorem ticket_zero (hp : p ∉ U.away) (h : E.Stamped p) (hn : 2 ≤ n) :
    t.ticket n p = 0 := by
  obtain ⟨_,_,_,_,_,_,f,ha⟩ := h n
  obtain ⟨hb,_,g⟩ := t.tight p hp n
  apply (t.test hn g.window hb).mp
  simpa using f.travels ha g.window

theorem generate (hp : p ∉ U.away) (h : ∀ n, 2 ≤ n → t.ticket n p = 0) :
    E.Generating p := by
  intro T τ
  obtain ⟨n,hn,rfl⟩ := test_weight τ
  obtain ⟨hb,_,f⟩ := t.tight p hp n
  have ha := (t.test hn f.window hb).mpr (h n hn)
  intro _ _ _ hz _ hd
  exact f.widens ha hz hd

theorem power (h : ∀ n, 2 ≤ n → t.ticket n p = 0) : E.Parity p where
  power := by
    intro _ τ _ _ _ _ _ _ f n hn ht
    subst τ
    obtain ⟨c,_,g,hc⟩ := t.regular p hn
    have cr := associated_of_norm.mpr ((g.cross f).map (weight p n))
    simp only [map_mul,weight_base,norm_mul] at cr
    rw [t.price hn rfl g hc, h n hn, rate_zero, one_mul, norm_mul,
      mul_comm ‖weight p n c‖] at cr
    have ne := mul_ne_zero (norm_ne_zero_iff.mpr (t.desk p n).kato.ne)
      (norm_ne_zero_iff.mpr hc)
    rw [norm_mul, mul_comm]
    exact mul_left_cancel₀ ne cr
  presentation := by
    intro T τ
    obtain ⟨n,hn,rfl⟩ := test_weight τ
    intro _ _ _ _ hz hd
    obtain ⟨_,_,g,hc⟩ := hz.regular hd (E.rigid_positive hn p) (t.full hn p)
    exact ⟨_,_,g,fun h => hc (by rw [h,map_zero])⟩

end Earn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
