module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLimit

/-!
# Coordinate limit for p-adic logarithm

Same principle as `Comparator.Kato.Needle`; here on any Weierstrass equation
over the local field, directly in the cubic point model.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

open Filter Topology
open Nat (Primes)
open scoped Analytic

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable (V : WeierstrassCurve K) [V.IsElliptic]

theorem tendsto_padicLog (p : Primes) (hp : ‖(p.val : K)‖ < 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ P : (grp V).bounded,
      Tendsto (fun n : ℕ => p.val^n • m • P.val) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => t (p.val^n • m • P.val) / p.val^n) atTop
        (𝓝 (m * dt V ((grp V).padicLog P))) := by
  obtain ⟨m,hm,lim⟩ := (grp V).exists_tendsto_padicLog p hp
  refine ⟨m, hm, fun P => ⟨(lim P).1, ?_⟩⟩
  have d (v : (grp V).Lie) : (atInf V).dlie (inf_zero V) (ct V) v = dt V v :=
    (dlie_inf V (f := .id K) v).1
  have l := (lim P).2 (atInf V) (inf_zero V) (ct V)
  rw [d, nsmul_eq_mul] at l
  refine l.congr' ?_
  filter_upwards [(lim P).1.eventually ((atInf V).eventually_contains (inf_zero V))]
    with n hn
  rw [(inf_coord V hn).1, (inf_coord V (inf_zero V)).1, t_zero, sub_zero, div_eq_inv_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
