module

public import OAI.NumberTheory.Langlands.Bose.NuAPI
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
import OAI.NumberTheory.Langlands.Bose.Moment
import OAI.NumberTheory.Langlands.Bose.ProfilePL
import OAI.NumberTheory.Langlands.Bose.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaBose

/-! # Closure for Bose measure calculus -/

public section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Filter Topology ArithmeticIntersections.Measurements

theorem nuAPI : NuAPI where
  law _ := {
    mono := nu_mono
    le := nu_le
    tendsto := tendsto_nu
    tendsto_zero := tendsto_nu_zero
    integrable_sq := nu_integrable_sq
    integrable_linear := fun b => (nu_calls b).integrable_linear
    integrable_call := fun b v _ hc => nu_integrable_call b v hc
  }

theorem slabAPI : SlabAPI where
  law := slab_law

theorem betaAPI : BetaAPI where
  le_liquid3 _ := by rw [← Λ_eq_liquid3]; apply nu_le
  tendsto hf := by rw [← Λ_eq_liquid3] at hf ⊢; exact tendsto_nu hf
  finite hs := by
    rw [← Λ_eq_liquid3]
    exact (Λ_lt_top (by simpa [← Set.mem_compl_iff, ← interior_compl,
      mem_interior_iff_mem_nhds])).ne
  integrable_pl _ _ hf hz := (nu_calls _).integrable_pl hf hz
  integrable_kernel := by
    intro b _ m c h
    refine (nu_calls b).integrable_pl ((c.pl.max m.pl).sub (.aff _)) ?_
    filter_upwards [h.near] with z hz
    rw [maskKernel, max_eq_left hz.1.le, hz.2, sub_self, Pi.zero_apply]

end OAI.NumberTheory.Langlands.Bose
