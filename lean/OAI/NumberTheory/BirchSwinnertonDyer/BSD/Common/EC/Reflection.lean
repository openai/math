module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Exception
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ledger
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Horizon

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P6 Patch Brand CategoryTheory _root_.Matrix Matrix
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {A E : EC ℚ} {τ σ : Branch p}

public theorem Tilt.reflect (T : Tilt A E τ σ) (hn : T.n = 1)
    {S D y b z} (h : A.Kato S τ y b z)
    (hd : Model S (A.gear p (wind τ)) D) :
    ∃ k : ℤ, IsUnit k ∧ E.Kato S σ (T.mat *ᵥ y) (k*b) (T.push z) ∧
      ∃ Δ, Model S (E.gear p (wind σ)) Δ ∧ ∀ c r,
        Δ.Credit (E.columns S σ (T.mat *ᵥ y) (c • T.push z)) r →
        D.Credit (A.columns S τ y (T.f.symm c • z)) (T.f.symm r) := by
  obtain ⟨L⟩ := T.exists_link h.vane (T.vane hn h.vane)
  refine ⟨L.k,L.unit hn,T.kato L h,?_⟩

  have qp : T.rev.castInt (Λ p) * T.P = 1 := by
    rw [Tilt.P,← castInt_mul,T.rev_mat,hn,one_smul,castInt_one]
  have pq : T.P * T.rev.castInt (Λ p) = 1 := by
    rw [Tilt.P,← castInt_mul,T.mat_rev,hn,one_smul,castInt_one]
  obtain ⟨Δ,hΔ,hc⟩ := hd.rewire T.f.toRingEquiv
    (A.card_shape.trans E.card_shape.symm) T.conjugate qp pq (Fin 2)
  refine ⟨Δ,hΔ, fun c r => hc _ _ _ (fun l g => ?_)⟩
  fin_cases l
  · exact congrFun (T.push_mast y) g
  · change T.push (A.fare p (wind τ) S • T.f.symm c • z) g =
        (E.fare p (wind σ) S • c • T.push z) g
    rw [T.push_smul,T.push_smul,T.map_fare,T.f.apply_symm_apply]

public theorem exception_tilt {S} {hs : A.Eligible p S} {q : Ideal (Λ p)} [q.IsPrime]
    (h : hs.Except τ q) (hp : (p.val:Λ p) ∉ q) :
    ∃ (E : EC ℚ) (T : Tilt A E τ 1), T.n = 1 ∧ ∀ x ∈ q, weight p 1 (T.f x) = 0 := by
  obtain ⟨d,α,f,cont,w,h⟩ := h.slide hp
  obtain ⟨E,T,hn,rfl⟩ := Tilt.twist A α f cont w
  exact ⟨E,T,hn,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
