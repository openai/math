module

import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.Estimate
public import OAI.NumberTheory.Langlands.BidSlot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb

/-!
# Small slot bargain

Form of the one-slot estimate in `BidSlot` using the projection
map from a kernel source tape to its slot, and a radix that maps
to the slot isomorphically on the generic fiber. Note how the
slot enters the proof but the resulting bargain cut is computed
entirely from data on tapes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac NNReal Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {k : KernelSource R G}

variable (k)

/-- The cut winning a slot bargain cleanly up to a penalty.
Here `g` will be a tape radix. -/
def lot [R.Coherent] (A : R.Bundle) (J : CutTilt A.Cut)
    {u w} (f : Profile G) (g : Mor (k.T u).gen (k.T w).gen)
    (n : ((k.T w).tensor A).Cut) (t : ℝ≥0) : ((k.T u).tensor A).Cut :=
  let D := ((k.T w).tensor A).degree
  let x := k.ker w f
  let q := (D + ((k.T w).maskCharge A J x t).charges).topOpt ⊥ n f.moment
  (g ▷ₐ A.gen).pull (q ⊔ (tRight A.gen).sub x)


variable {k} [R.Ambient] [DeviationAPI] [ChargeTensorAPI]

theorem lot_estimate (A B : R.Bundle) (J : CutTilt A.Cut)
    {i : Mor B.obj A.obj} (hi : i.Monic)
    {v w δ : ℝ} (hδ : 0 ≤ δ) (hfee : v + δ + 1 ≤ w)
    {f : Profile G} (hr : (k.T w).Rational (k.ker w f))
    (hT : (k.T w).Neutral) (hA : A.Neutral)
    {n : Sb ((k.T w).tensor A).obj} (hn : NeutralObj n.obj)
    (hker : R.capacity f.moment (k.slotProj w f ▷ₐ A.obj).ker.obj = 0)
    {d e : ℝ} (hd : R.Owes f.moment n (k.cage w f i.range) d)
    (he : R.capacity f.moment ((k.slot w f).obj ⊗ₒ i.range.obj) ≤ R.chi f.moment n.obj + e)
    {u} (g : Mor (k.T u).gen (k.T w).gen)
    (hg : g.pull (k.ker w f) = ⊥)
    (hu : (k.T u).rank = (k.slot w f).rank) :
    ∃ t,
      δ * dist (k.lot A J f g (((k.T w).tensor A).fiber n) t)
          ((tLeft (k.T u).gen).sub (A.highBid B J i v)) ≤
        4 * ((k.slot w f).dAbs w * B.rank) + (2+δ)*(d+(e+d)) +
          δ * ((k.slot w f).rank * dist (A.highBid B J i (v+δ+δ)) (A.highBid B J i v)) := by
  let π := (k.T w).map (k.slot w f) (k.slotProj w f)
  have ep : π.Epic := (k.T w).epic_map _ (k.slotProj_epic w f)
  have ek : π.ker = k.ker w f := by
    dsimp only [π,slotProj, Bundle.dropProj]
    rw [← Bundle.fiber_ker, Sb.ker_proj]
    exact hr.fiber_sat
  have eg : (g ≫ₐ π).IsIso := by
    have hm : (g ≫ₐ π).Monic := by rw [Mor.monic_iff_ker, Mor.ker_seq, ek, hg]
    exact hm.isIso ((len_faithful _).epic_of_rk (((len _).rk_monic hm).trans hu))

  rw [cage_slotProj] at hd
  obtain ⟨K,hK,hfit,h⟩ := hd
  have hcap :
      R.capacity f.moment ((tLeft (k.slot w f).obj).sub i.range).obj ≤
        R.chi f.moment K.obj + (e+d) := by
    rw [R.capacity_tLeft]
    linarith only [h, he]
  obtain ⟨t,ht⟩ := Bundle.slot_estimate _ _ A B J hi ep n K hn
    ((hT.tensor hA).isSat_of_neutral hn rfl) hK (Mor.push_le_iff.mpr hfit) f.moment_nonneg
    (fun P hp => (R.chi_le_capacity_obj _ hp).trans (le_of_eq hker))
    (sub_le_iff_le_add'.mp h)
    (fun V hv => (R.chi_le_capacity_obj _ hv).trans hcap) hδ hfee
  refine ⟨t, le_trans ?_ ht⟩
  rw [lot, ← ek]
  exact mul_le_mul_of_nonneg_left (Mor.mask_dist eg _ _) hδ

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
