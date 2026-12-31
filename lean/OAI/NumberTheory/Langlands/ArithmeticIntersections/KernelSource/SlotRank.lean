module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FocusSlopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Cage

/-!
# Comparing slot quotients and residues
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Filter
open scoped Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {R : Arith} {k : KernelSource R G} {w : ℝ} {f : Profile G}

theorem slot_eq_residue (h : (k.T w).Rational (k.ker w f)) :
    (k.slot w f).obj = (k.residue w f).obj := by
  rw [residue_eq h]
  rfl

variable [BorelSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {l : Filter (Profile G)}

theorem RankLaws.rk_slot (hk : k.RankLaws) (hw : f.mass ≤ w)
    (h : (k.T w).Rational (k.ker w f)) :
    R.rk (k.slot w f).obj = k.mult * f.mass := by
  rw [slot_eq_residue h, ← Arith.Bundle.rank_eq_rk]
  exact hk.rank_residue hw h

theorem aims_of_le {z : TimeGroup G} (hl : l ≤ k.focusing w z) :
    k.Aims l (fun _ => w) z (fun f => f) :=
  aims_const.mpr (tendsto_id.mono_left hl)

theorem mass_norm_one (hl : l ≤ k.focusing w 1) :
    Tendsto (fun f => f.moment / f.mass) l (𝓝 1) := by
  simpa using (aims_of_le hl).moment_div_mass

variable [T2Space G] [SecondCountableTopology G]

theorem RankLaws.eventually_rk_slot (hk : k.RankLaws) (hw : 0 < w)
    {z : TimeGroup G} (hl : l ≤ k.focusing w z) :
    ∀ᶠ f in l, R.rk (k.slot w f).obj = k.mult * f.mass := by
  have h := aims_of_le hl
  filter_upwards [h.mass_lt tendsto_const_nhds hw, h.rational hk hw tendsto_const_nhds]
    with f hf hr using hk.rk_slot hf.le hr

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
