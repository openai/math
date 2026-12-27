module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Begins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aural
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Whole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Forecast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.VoucherAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol.Integral.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Input

/-!
# Path certificate implementation
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory _root_.Matrix Matrix
open P4 Common TruncPath
open scoped Analytic
namespace P6.SampleSeed
variable [on : HighOn] {Y : SampleSeed} {n : ℕ} (h : 0 < n)
  {s : Symbol (Y.obj n)} (W : s.Whole) (hk : s.BK)

include hk in
lemma stamp : Coeff.Stamp W.integral.i W.integral.p where
  on := on
  split := ⟨W.integral.splitting⟩
  sound := (W.integral.warm hk).sound W.integral.splitting (Y.primary n).sound
  kTrivial := Coeff.kTrivial_triv _
  vouch := W.voucher.vouch

@[instance_reducible] def mark : Marking (Y.primary n) where
  E := ⟨_, (stamp W hk).isPrimary (Y.primary n).property⟩
  ι := ⟨W.integral.i⟩
  π := ⟨W.integral.p⟩
  splitting := W.integral.splitting
  invariant := W.integral.invariant
  designated := (stamp W hk).designated
  input := input h _ _ (W.integral.warm hk) (stamp W hk)

lemma mark_lift (R : Type*) [Ring R] :
    (fun i => ((mark h W hk).lift i : R)) = W.integral.lift R :=
  W.integral.cast_s_col R

lemma hears (p : Nat.Primes) : (mark h W hk).Hears p (s.z p) := by
  intro g
  rw [mark_lift]
  exact W.integral.hears _ _

lemma begins : Hol.Begins (mark h W hk) s.arch := by
  obtain ⟨F,hF⟩ := (Y.primary n).exists_candidate
  refine ⟨_, Primary.candidate_coupon (Y.primary n) (mark h W hk).E Primary.unit
    W.integral.i W.integral.p (stamp W hk).split (stamp W hk).kTrivial W.voucher hF,
    Submodule.mem_sup_left ?_⟩
  rw [Hol.adjust, mark_lift]
  exact W.north_mem

public theorem pathCert_impl (Y : SampleSeed) (n : ℕ) (h : 0 < n)
    {s : Symbol (Y.obj n)} (W : s.Whole) (hk : s.BK) :
    ∃ m : Marking (Y.primary n),
      (∀ p, m.Hears p (s.z p)) ∧ Hol.Begins m s.arch := by
  exact ⟨mark h W hk, hears h W hk, begins h W hk⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
