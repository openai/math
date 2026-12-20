module
public import OAI.NumberTheory.EllipticRank.Ambient.Budget
public import OAI.NumberTheory.RankCircuits.Archive.Foundation

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Filing
open Igneous OAI.NumberTheory.EllipticRank.Casting

set_option synthInstance.maxSize 4096

/-- Stage with final parameters `z.params`. -/
abbrev stage (z : Filing) (h : 10^12 ≤ z.K0) : Soundstage where
  k := z.k
  kit := z.staff.kit
  K0 := z.K0
  n := Camp.main.n
  bar := Camp.main.r.v
  L := z.lanes
  primes := Camp.main.primes
  q := z.params.q
  size := {
    complex := z.ambient.complex
    bound_K0 := ⟨h,z.bound_K0.2⟩
    bar := rfl
    n := rfl
    lanes := z.lanes_card
    q_mem := z.params.q_mem
    small := z.params.small
    num := fun p hp => (Camp.main.mem_primes p).mp hp
    log_dg := z.params.fits.log_dg
    rd := z.params.fits.rd
    kit := z.params.fits.kit
    ram := z.params.fits.ram }

lemma finish_stage (z : Filing) (h) : (z.stage h).finish = z.params := rfl

end OAI.NumberTheory.RankCircuits.Filing
