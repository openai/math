module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Models
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.MPS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Pay

/-!
# The target and descent

Target of the induction. Descend by removing auxiliaries of nonzero cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common Brand Function
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset Primes} {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p}
    {P : Primes → Polynomial ℤ_[p]}
    {m n : Finset Tape} {k : Type} [Field k]

theorem Frame.sail (h : Frame S ρ P (sign τ)) (hm : Mobile p m) :
    Tour p (arena S m) (sail ρ τ m) :=
  hm.tour_sail ρ τ h.mem h.ready

/-- Induction data common to all patches: primal columns with Euler norm
on their determinant. -/
structure Voyage (S : Finset Primes) (ρ : RepMat Γ ι ℤ_[p]) (τ : Branch p)
    (P : Primes → Polynomial ℤ_[p]) (L : Type) [Fintype L] where
  frame : Frame S ρ P (sign τ)
  size : Fintype.card L = Fintype.card ι
  cols (m : Finset Tape) : L → G × ι → Board p m
  primal {m : Finset Tape} (hm : Mobile p m) (i : L) :
    Primal (arena S m) (sail ρ τ m) (curry (cols m i))
  norm {m n : Finset Tape} (hn : Mobile p n) (e : m ⊆ n) (u : L → G × ι) :
    dropTo p e (wedge (cols n) u) =
      (∏ q ∈ n \ m, cost ρ τ m q) * wedge (cols m) u

namespace Voyage

variable {L : Type} [Fintype L] (v : Voyage S ρ τ P L)

/-- Target. Paying the Euler multiple of the solution wedge. -/
def Target (T : Submonoid (Board p m)) : Prop :=
  ∀ D, Flat (arena S m) (sail ρ τ m) D →
    Pay T (due S P τ m • wedge (v.cols m)) D.psi

/-- Descend by removing tapes of nonzero cost.
The specialized Plücker coordinates have a factor of the cost, which
cancels the one from the Euler norm. -/
theorem descend_center (π : Board p m →+* k)
    (hn : Mobile p n) (e : m ⊆ n)
    (hc : ∀ q ∈ n \ m, cost ρ τ m q ≠ 0)
    (up : v.Target (till (π.comp (dropTo p e)))) :
    v.Target (till π) := by
  intro D d
  obtain ⟨E, de⟩ := (v.frame.sail hn).exists_flat
  have lowered := de.map (dropTo_surjective p e)
  rw [dropTo_sail] at lowered
  obtain ⟨a, ha⟩ := lowered.enlarge d (v.frame.sail (hn.subset e)) (hn.valid v.frame.mem)
    (arena_mono S e) v.size
  rw [hn.arena_sdiff] at ha
  refine (up E de).descend (dropTo p e) (fun _ h => h)
    (Finset.prod_ne_zero_iff.mpr hc) (u := a) ?_ ?_
  · intro u
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, dropTo_due, v.norm hn e]
    exact mul_left_comm ..
  · intro u; rw [← E.psi_map, ha, mul_assoc]
    rfl

/-- Target at a center follows from the target at every principal generization. -/
theorem center (π : Board p m →+* k)
    (test : ∀ (K : Type) [Field K] (ψ : Board p m →+* K),
      (RingHom.ker ψ).IsPrincipal → RingHom.ker ψ ≤ RingHom.ker π → v.Target (till ψ)) :
    v.Target (till π) :=
  fun D d => Pay.at_center π (fun _ _ ψ h le => test _ ψ h le D d)

end Voyage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
